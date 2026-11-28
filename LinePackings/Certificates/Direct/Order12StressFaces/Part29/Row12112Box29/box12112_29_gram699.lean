module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_29_gram699_run : box12112_29_gram698_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram698_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram698_left

private def box12112_29_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram698_left 0 0 2 3 (41425312911852) false).map Grid.toRows)
private def box12112_29_gram699_left : Option (Grid 12) := box12112_29_gram699_leftRows.map Grid.ofRows
private theorem box12112_29_gram699_left_eq : splitChild? row12112Orientation.signs box12112_29_gram698_left 0 0 2 3 (41425312911852) false = box12112_29_gram699_left := by decide +kernel

private def box12112_29_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram698_left 0 0 2 3 (41425312911852) true).map Grid.toRows)
private def box12112_29_gram699_right : Option (Grid 12) := box12112_29_gram699_rightRows.map Grid.ofRows
private theorem box12112_29_gram699_right_eq : splitChild? row12112Orientation.signs box12112_29_gram698_left 0 0 2 3 (41425312911852) true = box12112_29_gram699_right := by decide +kernel

private def box12112_29_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram699_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_29_gram700_run0 : Option (Grid 12) := box12112_29_gram700_run0Rows.map Grid.ofRows
private theorem box12112_29_gram700_run0_eq : (box12112_29_gram699_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_29_gram700_run0 := by decide +kernel

private theorem box12112_29_gram700_run : box12112_29_gram699_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_29_gram700_run0 :=
  box12112_29_gram700_run0_eq

private def box12112_29_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram700_run0 0 0 3 6 (33128308897353) false).map Grid.toRows)
private def box12112_29_gram700_left : Option (Grid 12) := box12112_29_gram700_leftRows.map Grid.ofRows
private theorem box12112_29_gram700_left_eq : splitChild? row12112Orientation.signs box12112_29_gram700_run0 0 0 3 6 (33128308897353) false = box12112_29_gram700_left := by decide +kernel

private def box12112_29_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram700_run0 0 0 3 6 (33128308897353) true).map Grid.toRows)
private def box12112_29_gram700_right : Option (Grid 12) := box12112_29_gram700_rightRows.map Grid.ofRows
private theorem box12112_29_gram700_right_eq : splitChild? row12112Orientation.signs box12112_29_gram700_run0 0 0 3 6 (33128308897353) true = box12112_29_gram700_right := by decide +kernel

private def box12112_29_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram700_left.bind (run row12112Orientation.signs 6 0x7285b1657563516376326532))).map Grid.toRows)
private def box12112_29_gram701_run0 : Option (Grid 12) := box12112_29_gram701_run0Rows.map Grid.ofRows
private theorem box12112_29_gram701_run0_eq : (box12112_29_gram700_left.bind (run row12112Orientation.signs 6 0x7285b1657563516376326532)) = box12112_29_gram701_run0 := by decide +kernel

private theorem box12112_29_gram701_run : box12112_29_gram700_left.bind (run row12112Orientation.signs 6 0x7285b1657563516376326532) = box12112_29_gram701_run0 :=
  box12112_29_gram701_run0_eq

private def box12112_29_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram701_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram701_left : Option (Grid 12) := box12112_29_gram701_leftRows.map Grid.ofRows
private theorem box12112_29_gram701_left_eq : splitChild? row12112Orientation.signs box12112_29_gram701_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram701_left := by decide +kernel

private def box12112_29_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram701_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram701_right : Option (Grid 12) := box12112_29_gram701_rightRows.map Grid.ofRows
private theorem box12112_29_gram701_right_eq : splitChild? row12112Orientation.signs box12112_29_gram701_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram701_right := by decide +kernel

private def box12112_29_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram701_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b3729172713272858673b263763275327285b37275327283b2635082))).map Grid.toRows)
private def box12112_29_gram702_run0 : Option (Grid 12) := box12112_29_gram702_run0Rows.map Grid.ofRows
private theorem box12112_29_gram702_run0_eq : (box12112_29_gram701_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b3729172713272858673b263763275327285b37275327283b2635082)) = box12112_29_gram702_run0 := by decide +kernel

private theorem box12112_29_gram702_run : box12112_29_gram701_left.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b3729172713272858673b263763275327285b37275327283b2635082) = box12112_29_gram702_run0 :=
  box12112_29_gram702_run0_eq

private def box12112_29_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram702_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram702_left : Option (Grid 12) := box12112_29_gram702_leftRows.map Grid.ofRows
private theorem box12112_29_gram702_left_eq : splitChild? row12112Orientation.signs box12112_29_gram702_run0 0 0 2 3 (35376218787846) false = box12112_29_gram702_left := by decide +kernel

private def box12112_29_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram702_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram702_right : Option (Grid 12) := box12112_29_gram702_rightRows.map Grid.ofRows
private theorem box12112_29_gram702_right_eq : splitChild? row12112Orientation.signs box12112_29_gram702_run0 0 0 2 3 (35376218787846) true = box12112_29_gram702_right := by decide +kernel

private def box12112_29_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram702_left.bind (run row12112Orientation.signs 32 0x51bab1a4a15454bab432b1324251431054bab4324251405154bab4324251431054bab563b263b372405154ba7285b563b263b372753242107283b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_29_gram703_run0 : Option (Grid 12) := box12112_29_gram703_run0Rows.map Grid.ofRows
private theorem box12112_29_gram703_run0_eq : (box12112_29_gram702_left.bind (run row12112Orientation.signs 32 0x51bab1a4a15454bab432b1324251431054bab4324251405154bab4324251431054bab563b263b372405154ba7285b563b263b372753242107283b2635163b3726532613251322130)) = box12112_29_gram703_run0 := by decide +kernel

private def box12112_29_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram703_run0.bind (run row12112Orientation.signs 4 0x51bab1a4a15454ba))).map Grid.toRows)
private def box12112_29_gram703_run32 : Option (Grid 12) := box12112_29_gram703_run32Rows.map Grid.ofRows
private theorem box12112_29_gram703_run32_eq : (box12112_29_gram703_run0.bind (run row12112Orientation.signs 4 0x51bab1a4a15454ba)) = box12112_29_gram703_run32 := by decide +kernel

private theorem box12112_29_gram703_run : box12112_29_gram702_left.bind (run row12112Orientation.signs 36 0x51bab1a4a15454bab432b1324251431054bab4324251405154bab4324251431054bab563b263b372405154ba7285b563b263b372753242107283b2635163b3726532613251322130) = box12112_29_gram703_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51bab1a4a15454bab432b1324251431054bab4324251405154bab4324251431054bab563b263b372405154ba7285b563b263b372753242107283b2635163b3726532613251322130 box12112_29_gram703_run0_eq (box12112_29_gram703_run32_eq)

def box12112_29_gram703 : Tree 12 := .close 36 0x51bab1a4a15454bab432b1324251431054bab4324251405154bab4324251431054bab563b263b372405154ba7285b563b263b372753242107283b2635163b3726532613251322130
private theorem box12112_29_gram703_checked : box12112_29_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram702_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram703_run (by decide +kernel)

private def box12112_29_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram702_right.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b372936280625062b832a6326532b13281325132603292712130))).map Grid.toRows)
private def box12112_29_gram704_run0 : Option (Grid 12) := box12112_29_gram704_run0Rows.map Grid.ofRows
private theorem box12112_29_gram704_run0_eq : (box12112_29_gram702_right.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b372936280625062b832a6326532b13281325132603292712130)) = box12112_29_gram704_run0 := by decide +kernel

private theorem box12112_29_gram704_run : box12112_29_gram702_right.bind (run row12112Orientation.signs 30 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b372936280625062b832a6326532b13281325132603292712130) = box12112_29_gram704_run0 :=
  box12112_29_gram704_run0_eq

def box12112_29_gram704 : Tree 12 := .close 30 0xb1a2a152a2b1a251a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0635382b372936280625062b832a6326532b13281325132603292712130
private theorem box12112_29_gram704_checked : box12112_29_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram702_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram704_run (by decide +kernel)

def box12112_29_gram702 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b372b263b3729172713272858673b263763275327285b37275327283b2635082 2 3 (35376218787846) box12112_29_gram703 box12112_29_gram704
private theorem box12112_29_gram702_checked : box12112_29_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram701_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram702_run box12112_29_gram702_left_eq box12112_29_gram702_right_eq box12112_29_gram703_checked box12112_29_gram704_checked

private def box12112_29_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram701_right.bind (run row12112Orientation.signs 16 0xa285b372a3b6a8b5b873b563b263b372b263b372b263b3727283b26350828652))).map Grid.toRows)
private def box12112_29_gram705_run0 : Option (Grid 12) := box12112_29_gram705_run0Rows.map Grid.ofRows
private theorem box12112_29_gram705_run0_eq : (box12112_29_gram701_right.bind (run row12112Orientation.signs 16 0xa285b372a3b6a8b5b873b563b263b372b263b372b263b3727283b26350828652)) = box12112_29_gram705_run0 := by decide +kernel

private theorem box12112_29_gram705_run : box12112_29_gram701_right.bind (run row12112Orientation.signs 16 0xa285b372a3b6a8b5b873b563b263b372b263b372b263b3727283b26350828652) = box12112_29_gram705_run0 :=
  box12112_29_gram705_run0_eq

private def box12112_29_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram705_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram705_left : Option (Grid 12) := box12112_29_gram705_leftRows.map Grid.ofRows
private theorem box12112_29_gram705_left_eq : splitChild? row12112Orientation.signs box12112_29_gram705_run0 0 0 2 3 (35376218787846) false = box12112_29_gram705_left := by decide +kernel

private def box12112_29_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram705_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram705_right : Option (Grid 12) := box12112_29_gram705_rightRows.map Grid.ofRows
private theorem box12112_29_gram705_right_eq : splitChild? row12112Orientation.signs box12112_29_gram705_run0 0 0 2 3 (35376218787846) true = box12112_29_gram705_right := by decide +kernel

private def box12112_29_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram705_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a13242514310a186a8b5a365b873b563a653a253b372b832653281324051421054969586a3b57283b563b263816351635382b37286326532613250322130))).map Grid.toRows)
private def box12112_29_gram706_run0 : Option (Grid 12) := box12112_29_gram706_run0Rows.map Grid.ofRows
private theorem box12112_29_gram706_run0_eq : (box12112_29_gram705_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a13242514310a186a8b5a365b873b563a653a253b372b832653281324051421054969586a3b57283b563b263816351635382b37286326532613250322130)) = box12112_29_gram706_run0 := by decide +kernel

private def box12112_29_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram706_run0.bind (run row12112Orientation.signs 2 0xb1a4b432))).map Grid.toRows)
private def box12112_29_gram706_run32 : Option (Grid 12) := box12112_29_gram706_run32Rows.map Grid.ofRows
private theorem box12112_29_gram706_run32_eq : (box12112_29_gram706_run0.bind (run row12112Orientation.signs 2 0xb1a4b432)) = box12112_29_gram706_run32 := by decide +kernel

private theorem box12112_29_gram706_run : box12112_29_gram705_left.bind (run row12112Orientation.signs 34 0xb1a4b432b132a13242514310a186a8b5a365b873b563a653a253b372b832653281324051421054969586a3b57283b563b263816351635382b37286326532613250322130) = box12112_29_gram706_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a4b432b132a13242514310a186a8b5a365b873b563a653a253b372b832653281324051421054969586a3b57283b563b263816351635382b37286326532613250322130 box12112_29_gram706_run0_eq (box12112_29_gram706_run32_eq)

def box12112_29_gram706 : Tree 12 := .close 34 0xb1a4b432b132a13242514310a186a8b5a365b873b563a653a253b372b832653281324051421054969586a3b57283b563b263816351635382b37286326532613250322130
private theorem box12112_29_gram706_checked : box12112_29_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram705_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram706_run (by decide +kernel)

private def box12112_29_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram705_right.bind (run row12112Orientation.signs 32 0xb1a4b432a132a2b142b14251a150431054baa0b8a8b5a3b5b1a5b563b372b832b432b13242514031a15054baa0b8a8b5b563b26343b2b372b0324251421054baa3b6a0b6a3657283b563b263b06380625062b832a6326532513260322130))).map Grid.toRows)
private def box12112_29_gram707_run0 : Option (Grid 12) := box12112_29_gram707_run0Rows.map Grid.ofRows
private theorem box12112_29_gram707_run0_eq : (box12112_29_gram705_right.bind (run row12112Orientation.signs 32 0xb1a4b432a132a2b142b14251a150431054baa0b8a8b5a3b5b1a5b563b372b832b432b13242514031a15054baa0b8a8b5b563b26343b2b372b0324251421054baa3b6a0b6a3657283b563b263b06380625062b832a6326532513260322130)) = box12112_29_gram707_run0 := by decide +kernel

private def box12112_29_gram707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram707_run0.bind (run row12112Orientation.signs 15 0xb1a4b432a132a2b142b14251a150431054baa0b8a8b5a3b5b1a5b563b372))).map Grid.toRows)
private def box12112_29_gram707_run32 : Option (Grid 12) := box12112_29_gram707_run32Rows.map Grid.ofRows
private theorem box12112_29_gram707_run32_eq : (box12112_29_gram707_run0.bind (run row12112Orientation.signs 15 0xb1a4b432a132a2b142b14251a150431054baa0b8a8b5a3b5b1a5b563b372)) = box12112_29_gram707_run32 := by decide +kernel

private theorem box12112_29_gram707_run : box12112_29_gram705_right.bind (run row12112Orientation.signs 47 0xb1a4b432a132a2b142b14251a150431054baa0b8a8b5a3b5b1a5b563b372b832b432b13242514031a15054baa0b8a8b5b563b26343b2b372b0324251421054baa3b6a0b6a3657283b563b263b06380625062b832a6326532513260322130) = box12112_29_gram707_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a4b432a132a2b142b14251a150431054baa0b8a8b5a3b5b1a5b563b372b832b432b13242514031a15054baa0b8a8b5b563b26343b2b372b0324251421054baa3b6a0b6a3657283b563b263b06380625062b832a6326532513260322130 box12112_29_gram707_run0_eq (box12112_29_gram707_run32_eq)

def box12112_29_gram707 : Tree 12 := .close 47 0xb1a4b432a132a2b142b14251a150431054baa0b8a8b5a3b5b1a5b563b372b832b432b13242514031a15054baa0b8a8b5b563b26343b2b372b0324251421054baa3b6a0b6a3657283b563b263b06380625062b832a6326532513260322130
private theorem box12112_29_gram707_checked : box12112_29_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram705_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram707_run (by decide +kernel)

def box12112_29_gram705 : Tree 12 := .split 16 0xa285b372a3b6a8b5b873b563b263b372b263b372b263b3727283b26350828652 2 3 (35376218787846) box12112_29_gram706 box12112_29_gram707
private theorem box12112_29_gram705_checked : box12112_29_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram701_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram705_run box12112_29_gram705_left_eq box12112_29_gram705_right_eq box12112_29_gram706_checked box12112_29_gram707_checked

def box12112_29_gram701 : Tree 12 := .split 6 0x7285b1657563516376326532 2 8 (-153078703905424) box12112_29_gram702 box12112_29_gram705
private theorem box12112_29_gram701_checked : box12112_29_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram700_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram701_run box12112_29_gram701_left_eq box12112_29_gram701_right_eq box12112_29_gram702_checked box12112_29_gram705_checked

private def box12112_29_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram700_right.bind (run row12112Orientation.signs 10 0xb2637285b165b372753272857563b26351636532))).map Grid.toRows)
private def box12112_29_gram708_run0 : Option (Grid 12) := box12112_29_gram708_run0Rows.map Grid.ofRows
private theorem box12112_29_gram708_run0_eq : (box12112_29_gram700_right.bind (run row12112Orientation.signs 10 0xb2637285b165b372753272857563b26351636532)) = box12112_29_gram708_run0 := by decide +kernel

private theorem box12112_29_gram708_run : box12112_29_gram700_right.bind (run row12112Orientation.signs 10 0xb2637285b165b372753272857563b26351636532) = box12112_29_gram708_run0 :=
  box12112_29_gram708_run0_eq

private def box12112_29_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram708_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram708_left : Option (Grid 12) := box12112_29_gram708_leftRows.map Grid.ofRows
private theorem box12112_29_gram708_left_eq : splitChild? row12112Orientation.signs box12112_29_gram708_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram708_left := by decide +kernel

private def box12112_29_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram708_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram708_right : Option (Grid 12) := box12112_29_gram708_rightRows.map Grid.ofRows
private theorem box12112_29_gram708_right_eq : splitChild? row12112Orientation.signs box12112_29_gram708_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram708_right := by decide +kernel

private def box12112_29_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram708_left.bind (run row12112Orientation.signs 10 0xb3727285b263b372753272857283b2635082b372))).map Grid.toRows)
private def box12112_29_gram709_run0 : Option (Grid 12) := box12112_29_gram709_run0Rows.map Grid.ofRows
private theorem box12112_29_gram709_run0_eq : (box12112_29_gram708_left.bind (run row12112Orientation.signs 10 0xb3727285b263b372753272857283b2635082b372)) = box12112_29_gram709_run0 := by decide +kernel

private theorem box12112_29_gram709_run : box12112_29_gram708_left.bind (run row12112Orientation.signs 10 0xb3727285b263b372753272857283b2635082b372) = box12112_29_gram709_run0 :=
  box12112_29_gram709_run0_eq

private def box12112_29_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram709_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram709_left : Option (Grid 12) := box12112_29_gram709_leftRows.map Grid.ofRows
private theorem box12112_29_gram709_left_eq : splitChild? row12112Orientation.signs box12112_29_gram709_run0 0 0 2 3 (35376218787846) false = box12112_29_gram709_left := by decide +kernel

private def box12112_29_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram709_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram709_right : Option (Grid 12) := box12112_29_gram709_rightRows.map Grid.ofRows
private theorem box12112_29_gram709_right_eq : splitChild? row12112Orientation.signs box12112_29_gram709_run0 0 0 2 3 (35376218787846) true = box12112_29_gram709_right := by decide +kernel

private def box12112_29_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram709_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b372b432423140314310b26343b2b3724251405154bab563b263b372b4324251431054ba7285b563b263b37275324051421054ba72857283b563b2635163b372506275326532613251322130))).map Grid.toRows)
private def box12112_29_gram710_run0 : Option (Grid 12) := box12112_29_gram710_run0Rows.map Grid.ofRows
private theorem box12112_29_gram710_run0_eq : (box12112_29_gram709_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b372b432423140314310b26343b2b3724251405154bab563b263b372b4324251431054ba7285b563b263b37275324051421054ba72857283b563b2635163b372506275326532613251322130)) = box12112_29_gram710_run0 := by decide +kernel

private def box12112_29_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram710_run0.bind (run row12112Orientation.signs 14 0xb1a4a154b432b1324231431054ba43b2b372b432423140314310b263))).map Grid.toRows)
private def box12112_29_gram710_run32 : Option (Grid 12) := box12112_29_gram710_run32Rows.map Grid.ofRows
private theorem box12112_29_gram710_run32_eq : (box12112_29_gram710_run0.bind (run row12112Orientation.signs 14 0xb1a4a154b432b1324231431054ba43b2b372b432423140314310b263)) = box12112_29_gram710_run32 := by decide +kernel

private theorem box12112_29_gram710_run : box12112_29_gram709_left.bind (run row12112Orientation.signs 46 0xb1a4a154b432b1324231431054ba43b2b372b432423140314310b26343b2b3724251405154bab563b263b372b4324251431054ba7285b563b263b37275324051421054ba72857283b563b2635163b372506275326532613251322130) = box12112_29_gram710_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a4a154b432b1324231431054ba43b2b372b432423140314310b26343b2b3724251405154bab563b263b372b4324251431054ba7285b563b263b37275324051421054ba72857283b563b2635163b372506275326532613251322130 box12112_29_gram710_run0_eq (box12112_29_gram710_run32_eq)

def box12112_29_gram710 : Tree 12 := .close 46 0xb1a4a154b432b1324231431054ba43b2b372b432423140314310b26343b2b3724251405154bab563b263b372b4324251431054ba7285b563b263b37275324051421054ba72857283b563b2635163b372506275326532613251322130
private theorem box12112_29_gram710_checked : box12112_29_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram709_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram710_run (by decide +kernel)

private def box12112_29_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram709_right.bind (run row12112Orientation.signs 30 0x51bab1a5a1949183b563b3729362b1329271a1505120a0b8a0b6a8b57283b563b263b063538291725062b832a6326532813271325132803260322130))).map Grid.toRows)
private def box12112_29_gram711_run0 : Option (Grid 12) := box12112_29_gram711_run0Rows.map Grid.ofRows
private theorem box12112_29_gram711_run0_eq : (box12112_29_gram709_right.bind (run row12112Orientation.signs 30 0x51bab1a5a1949183b563b3729362b1329271a1505120a0b8a0b6a8b57283b563b263b063538291725062b832a6326532813271325132803260322130)) = box12112_29_gram711_run0 := by decide +kernel

private theorem box12112_29_gram711_run : box12112_29_gram709_right.bind (run row12112Orientation.signs 30 0x51bab1a5a1949183b563b3729362b1329271a1505120a0b8a0b6a8b57283b563b263b063538291725062b832a6326532813271325132803260322130) = box12112_29_gram711_run0 :=
  box12112_29_gram711_run0_eq

def box12112_29_gram711 : Tree 12 := .close 30 0x51bab1a5a1949183b563b3729362b1329271a1505120a0b8a0b6a8b57283b563b263b063538291725062b832a6326532813271325132803260322130
private theorem box12112_29_gram711_checked : box12112_29_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram709_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram711_run (by decide +kernel)

def box12112_29_gram709 : Tree 12 := .split 10 0xb3727285b263b372753272857283b2635082b372 2 3 (35376218787846) box12112_29_gram710 box12112_29_gram711
private theorem box12112_29_gram709_checked : box12112_29_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram708_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram709_run box12112_29_gram709_left_eq box12112_29_gram709_right_eq box12112_29_gram710_checked box12112_29_gram711_checked

private def box12112_29_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram708_right.bind (run row12112Orientation.signs 18 0xa253a3b5b563b372b263b372a3b6a285b263b372a632a3b6b263b3727283b263b3728652))).map Grid.toRows)
private def box12112_29_gram712_run0 : Option (Grid 12) := box12112_29_gram712_run0Rows.map Grid.ofRows
private theorem box12112_29_gram712_run0_eq : (box12112_29_gram708_right.bind (run row12112Orientation.signs 18 0xa253a3b5b563b372b263b372a3b6a285b263b372a632a3b6b263b3727283b263b3728652)) = box12112_29_gram712_run0 := by decide +kernel

private theorem box12112_29_gram712_run : box12112_29_gram708_right.bind (run row12112Orientation.signs 18 0xa253a3b5b563b372b263b372a3b6a285b263b372a632a3b6b263b3727283b263b3728652) = box12112_29_gram712_run0 :=
  box12112_29_gram712_run0_eq

private def box12112_29_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram712_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram712_left : Option (Grid 12) := box12112_29_gram712_leftRows.map Grid.ofRows
private theorem box12112_29_gram712_left_eq : splitChild? row12112Orientation.signs box12112_29_gram712_run0 0 0 2 3 (35376218787846) false = box12112_29_gram712_left := by decide +kernel

private def box12112_29_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram712_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram712_right : Option (Grid 12) := box12112_29_gram712_rightRows.map Grid.ofRows
private theorem box12112_29_gram712_right_eq : splitChild? row12112Orientation.signs box12112_29_gram712_run0 0 0 2 3 (35376218787846) true = box12112_29_gram712_right := by decide +kernel

private def box12112_29_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram712_left.bind (run row12112Orientation.signs 21 0x51baa1b8a186a8b5b873b563b372b8326532b132813251327283816351635382b372a632863261322130))).map Grid.toRows)
private def box12112_29_gram713_run0 : Option (Grid 12) := box12112_29_gram713_run0Rows.map Grid.ofRows
private theorem box12112_29_gram713_run0_eq : (box12112_29_gram712_left.bind (run row12112Orientation.signs 21 0x51baa1b8a186a8b5b873b563b372b8326532b132813251327283816351635382b372a632863261322130)) = box12112_29_gram713_run0 := by decide +kernel

private theorem box12112_29_gram713_run : box12112_29_gram712_left.bind (run row12112Orientation.signs 21 0x51baa1b8a186a8b5b873b563b372b8326532b132813251327283816351635382b372a632863261322130) = box12112_29_gram713_run0 :=
  box12112_29_gram713_run0_eq

def box12112_29_gram713 : Tree 12 := .close 21 0x51baa1b8a186a8b5b873b563b372b8326532b132813251327283816351635382b372a632863261322130
private theorem box12112_29_gram713_checked : box12112_29_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram712_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram713_run (by decide +kernel)

private def box12112_29_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram712_right.bind (run row12112Orientation.signs 14 0x5283532151bab1a5b563b372b132a132a3657283a152653251322130))).map Grid.toRows)
private def box12112_29_gram714_run0 : Option (Grid 12) := box12112_29_gram714_run0Rows.map Grid.ofRows
private theorem box12112_29_gram714_run0_eq : (box12112_29_gram712_right.bind (run row12112Orientation.signs 14 0x5283532151bab1a5b563b372b132a132a3657283a152653251322130)) = box12112_29_gram714_run0 := by decide +kernel

private theorem box12112_29_gram714_run : box12112_29_gram712_right.bind (run row12112Orientation.signs 14 0x5283532151bab1a5b563b372b132a132a3657283a152653251322130) = box12112_29_gram714_run0 :=
  box12112_29_gram714_run0_eq

def box12112_29_gram714 : Tree 12 := .close 14 0x5283532151bab1a5b563b372b132a132a3657283a152653251322130
private theorem box12112_29_gram714_checked : box12112_29_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram712_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram714_run (by decide +kernel)

def box12112_29_gram712 : Tree 12 := .split 18 0xa253a3b5b563b372b263b372a3b6a285b263b372a632a3b6b263b3727283b263b3728652 2 3 (35376218787846) box12112_29_gram713 box12112_29_gram714
private theorem box12112_29_gram712_checked : box12112_29_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram708_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram712_run box12112_29_gram712_left_eq box12112_29_gram712_right_eq box12112_29_gram713_checked box12112_29_gram714_checked

def box12112_29_gram708 : Tree 12 := .split 10 0xb2637285b165b372753272857563b26351636532 2 8 (-153078703905424) box12112_29_gram709 box12112_29_gram712
private theorem box12112_29_gram708_checked : box12112_29_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram700_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram708_run box12112_29_gram708_left_eq box12112_29_gram708_right_eq box12112_29_gram709_checked box12112_29_gram712_checked

def box12112_29_gram700 : Tree 12 := .split 1 0x7283 3 6 (33128308897353) box12112_29_gram701 box12112_29_gram708
private theorem box12112_29_gram700_checked : box12112_29_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram699_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram700_run box12112_29_gram700_left_eq box12112_29_gram700_right_eq box12112_29_gram701_checked box12112_29_gram708_checked

private def box12112_29_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram699_right.bind (run row12112Orientation.signs 10 0x728575327285756376327283b162613251322130))).map Grid.toRows)
private def box12112_29_gram715_run0 : Option (Grid 12) := box12112_29_gram715_run0Rows.map Grid.ofRows
private theorem box12112_29_gram715_run0_eq : (box12112_29_gram699_right.bind (run row12112Orientation.signs 10 0x728575327285756376327283b162613251322130)) = box12112_29_gram715_run0 := by decide +kernel

private theorem box12112_29_gram715_run : box12112_29_gram699_right.bind (run row12112Orientation.signs 10 0x728575327285756376327283b162613251322130) = box12112_29_gram715_run0 :=
  box12112_29_gram715_run0_eq

private def box12112_29_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram715_run0 0 0 3 6 (33128308897353) false).map Grid.toRows)
private def box12112_29_gram715_left : Option (Grid 12) := box12112_29_gram715_leftRows.map Grid.ofRows
private theorem box12112_29_gram715_left_eq : splitChild? row12112Orientation.signs box12112_29_gram715_run0 0 0 3 6 (33128308897353) false = box12112_29_gram715_left := by decide +kernel

private def box12112_29_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram715_run0 0 0 3 6 (33128308897353) true).map Grid.toRows)
private def box12112_29_gram715_right : Option (Grid 12) := box12112_29_gram715_rightRows.map Grid.ofRows
private theorem box12112_29_gram715_right_eq : splitChild? row12112Orientation.signs box12112_29_gram715_run0 0 0 3 6 (33128308897353) true = box12112_29_gram715_right := by decide +kernel

private def box12112_29_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram715_left.bind (run row12112Orientation.signs 15 0xb263b37293629271b263b372b263b372a0528673b2635063763261326032))).map Grid.toRows)
private def box12112_29_gram716_run0 : Option (Grid 12) := box12112_29_gram716_run0Rows.map Grid.ofRows
private theorem box12112_29_gram716_run0_eq : (box12112_29_gram715_left.bind (run row12112Orientation.signs 15 0xb263b37293629271b263b372b263b372a0528673b2635063763261326032)) = box12112_29_gram716_run0 := by decide +kernel

private theorem box12112_29_gram716_run : box12112_29_gram715_left.bind (run row12112Orientation.signs 15 0xb263b37293629271b263b372b263b372a0528673b2635063763261326032) = box12112_29_gram716_run0 :=
  box12112_29_gram716_run0_eq

private def box12112_29_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram716_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram716_left : Option (Grid 12) := box12112_29_gram716_leftRows.map Grid.ofRows
private theorem box12112_29_gram716_left_eq : splitChild? row12112Orientation.signs box12112_29_gram716_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram716_left := by decide +kernel

private def box12112_29_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram716_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram716_right : Option (Grid 12) := box12112_29_gram716_rightRows.map Grid.ofRows
private theorem box12112_29_gram716_right_eq : splitChild? row12112Orientation.signs box12112_29_gram716_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram716_right := by decide +kernel

private def box12112_29_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram716_left.bind (run row12112Orientation.signs 32 0xb1a4a164a6b3a653b432b13243916481b321a321a1502130a3b8a0b83298a3b742978196a8b5b1a574839183b563b263b063b872b3729362805265325032849143919271a05151209286a2857285a1947583728391837183b263425353825082b3728152b8328632b1328132))).map Grid.toRows)
private def box12112_29_gram717_run0 : Option (Grid 12) := box12112_29_gram717_run0Rows.map Grid.ofRows
private theorem box12112_29_gram717_run0_eq : (box12112_29_gram716_left.bind (run row12112Orientation.signs 32 0xb1a4a164a6b3a653b432b13243916481b321a321a1502130a3b8a0b83298a3b742978196a8b5b1a574839183b563b263b063b872b3729362805265325032849143919271a05151209286a2857285a1947583728391837183b263425353825082b3728152b8328632b1328132)) = box12112_29_gram717_run0 := by decide +kernel

private def box12112_29_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram717_run0.bind (run row12112Orientation.signs 22 0xb1a4a164a6b3a653b432b13243916481b321a321a1502130a3b8a0b83298a3b742978196a8b5b1a574839183))).map Grid.toRows)
private def box12112_29_gram717_run32 : Option (Grid 12) := box12112_29_gram717_run32Rows.map Grid.ofRows
private theorem box12112_29_gram717_run32_eq : (box12112_29_gram717_run0.bind (run row12112Orientation.signs 22 0xb1a4a164a6b3a653b432b13243916481b321a321a1502130a3b8a0b83298a3b742978196a8b5b1a574839183)) = box12112_29_gram717_run32 := by decide +kernel

private theorem box12112_29_gram717_run : box12112_29_gram716_left.bind (run row12112Orientation.signs 54 0xb1a4a164a6b3a653b432b13243916481b321a321a1502130a3b8a0b83298a3b742978196a8b5b1a574839183b563b263b063b872b3729362805265325032849143919271a05151209286a2857285a1947583728391837183b263425353825082b3728152b8328632b1328132) = box12112_29_gram717_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb1a4a164a6b3a653b432b13243916481b321a321a1502130a3b8a0b83298a3b742978196a8b5b1a574839183b563b263b063b872b3729362805265325032849143919271a05151209286a2857285a1947583728391837183b263425353825082b3728152b8328632b1328132 box12112_29_gram717_run0_eq (box12112_29_gram717_run32_eq)

def box12112_29_gram717 : Tree 12 := .close 54 0xb1a4a164a6b3a653b432b13243916481b321a321a1502130a3b8a0b83298a3b742978196a8b5b1a574839183b563b263b063b872b3729362805265325032849143919271a05151209286a2857285a1947583728391837183b263425353825082b3728152b8328632b1328132
private theorem box12112_29_gram717_checked : box12112_29_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram716_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram717_run (by decide +kernel)

private def box12112_29_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram716_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b37271327285))).map Grid.toRows)
private def box12112_29_gram718_run0 : Option (Grid 12) := box12112_29_gram718_run0Rows.map Grid.ofRows
private theorem box12112_29_gram718_run0_eq : (box12112_29_gram716_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b37271327285)) = box12112_29_gram718_run0 := by decide +kernel

private theorem box12112_29_gram718_run : box12112_29_gram716_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b37271327285) = box12112_29_gram718_run0 :=
  box12112_29_gram718_run0_eq

private def box12112_29_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram718_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram718_left : Option (Grid 12) := box12112_29_gram718_leftRows.map Grid.ofRows
private theorem box12112_29_gram718_left_eq : splitChild? row12112Orientation.signs box12112_29_gram718_run0 0 0 2 3 (47474407035858) false = box12112_29_gram718_left := by decide +kernel

private def box12112_29_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram718_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram718_right : Option (Grid 12) := box12112_29_gram718_rightRows.map Grid.ofRows
private theorem box12112_29_gram718_right_eq : splitChild? row12112Orientation.signs box12112_29_gram718_run0 0 0 2 3 (47474407035858) true = box12112_29_gram718_right := by decide +kernel

private def box12112_29_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram718_left.bind (run row12112Orientation.signs 14 0x805151bab1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram719_run0 : Option (Grid 12) := box12112_29_gram719_run0Rows.map Grid.ofRows
private theorem box12112_29_gram719_run0_eq : (box12112_29_gram718_left.bind (run row12112Orientation.signs 14 0x805151bab1a5a1949183b563b37293626532b1328132513292712130)) = box12112_29_gram719_run0 := by decide +kernel

private theorem box12112_29_gram719_run : box12112_29_gram718_left.bind (run row12112Orientation.signs 14 0x805151bab1a5a1949183b563b37293626532b1328132513292712130) = box12112_29_gram719_run0 :=
  box12112_29_gram719_run0_eq

def box12112_29_gram719 : Tree 12 := .close 14 0x805151bab1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_29_gram719_checked : box12112_29_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram718_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram719_run (by decide +kernel)

private def box12112_29_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram718_right.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b5636532b132813251322130))).map Grid.toRows)
private def box12112_29_gram720_run0 : Option (Grid 12) := box12112_29_gram720_run0Rows.map Grid.ofRows
private theorem box12112_29_gram720_run0_eq : (box12112_29_gram718_right.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b5636532b132813251322130)) = box12112_29_gram720_run0 := by decide +kernel

private theorem box12112_29_gram720_run : box12112_29_gram718_right.bind (run row12112Orientation.signs 10 0x51bab1a5a1949183b5636532b132813251322130) = box12112_29_gram720_run0 :=
  box12112_29_gram720_run0_eq

def box12112_29_gram720 : Tree 12 := .close 10 0x51bab1a5a1949183b5636532b132813251322130
private theorem box12112_29_gram720_checked : box12112_29_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram718_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram720_run (by decide +kernel)

def box12112_29_gram718 : Tree 12 := .split 8 0xb263b372b263b372b263b37271327285 2 3 (47474407035858) box12112_29_gram719 box12112_29_gram720
private theorem box12112_29_gram718_checked : box12112_29_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram716_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram718_run box12112_29_gram718_left_eq box12112_29_gram718_right_eq box12112_29_gram719_checked box12112_29_gram720_checked

def box12112_29_gram716 : Tree 12 := .split 15 0xb263b37293629271b263b372b263b372a0528673b2635063763261326032 2 8 (-153078703905424) box12112_29_gram717 box12112_29_gram718
private theorem box12112_29_gram716_checked : box12112_29_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram715_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram716_run box12112_29_gram716_left_eq box12112_29_gram716_right_eq box12112_29_gram717_checked box12112_29_gram718_checked

private def box12112_29_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram715_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b37293629271b2636532))).map Grid.toRows)
private def box12112_29_gram721_run0 : Option (Grid 12) := box12112_29_gram721_run0Rows.map Grid.ofRows
private theorem box12112_29_gram721_run0_eq : (box12112_29_gram715_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b37293629271b2636532)) = box12112_29_gram721_run0 := by decide +kernel

private theorem box12112_29_gram721_run : box12112_29_gram715_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372b263b37293629271b2636532) = box12112_29_gram721_run0 :=
  box12112_29_gram721_run0_eq

private def box12112_29_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram721_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram721_left : Option (Grid 12) := box12112_29_gram721_leftRows.map Grid.ofRows
private theorem box12112_29_gram721_left_eq : splitChild? row12112Orientation.signs box12112_29_gram721_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram721_left := by decide +kernel

private def box12112_29_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram721_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram721_right : Option (Grid 12) := box12112_29_gram721_rightRows.map Grid.ofRows
private theorem box12112_29_gram721_right_eq : splitChild? row12112Orientation.signs box12112_29_gram721_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram721_right := by decide +kernel

private def box12112_29_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram721_left.bind (run row12112Orientation.signs 22 0x51bab1a5b563b372a1526532a2b15120b1a57285a194758372839183b563b263516353825082b372b1328132))).map Grid.toRows)
private def box12112_29_gram722_run0 : Option (Grid 12) := box12112_29_gram722_run0Rows.map Grid.ofRows
private theorem box12112_29_gram722_run0_eq : (box12112_29_gram721_left.bind (run row12112Orientation.signs 22 0x51bab1a5b563b372a1526532a2b15120b1a57285a194758372839183b563b263516353825082b372b1328132)) = box12112_29_gram722_run0 := by decide +kernel

private theorem box12112_29_gram722_run : box12112_29_gram721_left.bind (run row12112Orientation.signs 22 0x51bab1a5b563b372a1526532a2b15120b1a57285a194758372839183b563b263516353825082b372b1328132) = box12112_29_gram722_run0 :=
  box12112_29_gram722_run0_eq

def box12112_29_gram722 : Tree 12 := .close 22 0x51bab1a5b563b372a1526532a2b15120b1a57285a194758372839183b563b263516353825082b372b1328132
private theorem box12112_29_gram722_checked : box12112_29_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram721_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram722_run (by decide +kernel)

private def box12112_29_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram721_right.bind (run row12112Orientation.signs 3 0xb263b3727285))).map Grid.toRows)
private def box12112_29_gram723_run0 : Option (Grid 12) := box12112_29_gram723_run0Rows.map Grid.ofRows
private theorem box12112_29_gram723_run0_eq : (box12112_29_gram721_right.bind (run row12112Orientation.signs 3 0xb263b3727285)) = box12112_29_gram723_run0 := by decide +kernel

private theorem box12112_29_gram723_run : box12112_29_gram721_right.bind (run row12112Orientation.signs 3 0xb263b3727285) = box12112_29_gram723_run0 :=
  box12112_29_gram723_run0_eq

private def box12112_29_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram723_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram723_left : Option (Grid 12) := box12112_29_gram723_leftRows.map Grid.ofRows
private theorem box12112_29_gram723_left_eq : splitChild? row12112Orientation.signs box12112_29_gram723_run0 0 0 2 3 (47474407035858) false = box12112_29_gram723_left := by decide +kernel

private def box12112_29_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram723_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram723_right : Option (Grid 12) := box12112_29_gram723_rightRows.map Grid.ofRows
private theorem box12112_29_gram723_right_eq : splitChild? row12112Orientation.signs box12112_29_gram723_run0 0 0 2 3 (47474407035858) true = box12112_29_gram723_right := by decide +kernel

private def box12112_29_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram723_left.bind (run row12112Orientation.signs 26 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5a1949183b563b263b37293626532b13281327132513292712130))).map Grid.toRows)
private def box12112_29_gram724_run0 : Option (Grid 12) := box12112_29_gram724_run0Rows.map Grid.ofRows
private theorem box12112_29_gram724_run0_eq : (box12112_29_gram723_left.bind (run row12112Orientation.signs 26 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5a1949183b563b263b37293626532b13281327132513292712130)) = box12112_29_gram724_run0 := by decide +kernel

private theorem box12112_29_gram724_run : box12112_29_gram723_left.bind (run row12112Orientation.signs 26 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5a1949183b563b263b37293626532b13281327132513292712130) = box12112_29_gram724_run0 :=
  box12112_29_gram724_run0_eq

def box12112_29_gram724 : Tree 12 := .close 26 0x51bab1a5a1949183b563b3729362a152b132a2b19271b321b1a5a1949183b563b263b37293626532b13281327132513292712130
private theorem box12112_29_gram724_checked : box12112_29_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram723_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram724_run (by decide +kernel)

private def box12112_29_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram723_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b17293628132713251322130))).map Grid.toRows)
private def box12112_29_gram725_run0 : Option (Grid 12) := box12112_29_gram725_run0Rows.map Grid.ofRows
private theorem box12112_29_gram725_run0_eq : (box12112_29_gram723_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b17293628132713251322130)) = box12112_29_gram725_run0 := by decide +kernel

private theorem box12112_29_gram725_run : box12112_29_gram723_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b563b17293628132713251322130) = box12112_29_gram725_run0 :=
  box12112_29_gram725_run0_eq

def box12112_29_gram725 : Tree 12 := .close 11 0x51bab1a5a1949183b563b17293628132713251322130
private theorem box12112_29_gram725_checked : box12112_29_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram723_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram725_run (by decide +kernel)

def box12112_29_gram723 : Tree 12 := .split 3 0xb263b3727285 2 3 (47474407035858) box12112_29_gram724 box12112_29_gram725
private theorem box12112_29_gram723_checked : box12112_29_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram721_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram723_run box12112_29_gram723_left_eq box12112_29_gram723_right_eq box12112_29_gram724_checked box12112_29_gram725_checked

def box12112_29_gram721 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372b263b37293629271b2636532 2 8 (-153078703905424) box12112_29_gram722 box12112_29_gram723
private theorem box12112_29_gram721_checked : box12112_29_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram715_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram721_run box12112_29_gram721_left_eq box12112_29_gram721_right_eq box12112_29_gram722_checked box12112_29_gram723_checked

def box12112_29_gram715 : Tree 12 := .split 10 0x728575327285756376327283b162613251322130 3 6 (33128308897353) box12112_29_gram716 box12112_29_gram721
private theorem box12112_29_gram715_checked : box12112_29_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram699_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram715_run box12112_29_gram715_left_eq box12112_29_gram715_right_eq box12112_29_gram716_checked box12112_29_gram721_checked

def box12112_29_gram699 : Tree 12 := .split 0 0x0 2 3 (41425312911852) box12112_29_gram700 box12112_29_gram715
theorem box12112_29_gram699_checked : box12112_29_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram698_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram699_run box12112_29_gram699_left_eq box12112_29_gram699_right_eq box12112_29_gram700_checked box12112_29_gram715_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
