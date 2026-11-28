module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram661_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_27_gram662_run0 : Option (Grid 12) := box12112_27_gram662_run0Rows.map Grid.ofRows
private theorem box12112_27_gram662_run0_eq : (box12112_27_gram661_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_27_gram662_run0 := by decide +kernel

private theorem box12112_27_gram662_run : box12112_27_gram661_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_27_gram662_run0 :=
  box12112_27_gram662_run0_eq

private def box12112_27_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram662_run0 0 0 2 8 (-141186272924060) false).map Grid.toRows)
private def box12112_27_gram662_left : Option (Grid 12) := box12112_27_gram662_leftRows.map Grid.ofRows
private theorem box12112_27_gram662_left_eq : splitChild? row12112Orientation.signs box12112_27_gram662_run0 0 0 2 8 (-141186272924060) false = box12112_27_gram662_left := by decide +kernel

private def box12112_27_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram662_run0 0 0 2 8 (-141186272924060) true).map Grid.toRows)
private def box12112_27_gram662_right : Option (Grid 12) := box12112_27_gram662_rightRows.map Grid.ofRows
private theorem box12112_27_gram662_right_eq : splitChild? row12112Orientation.signs box12112_27_gram662_run0 0 0 2 8 (-141186272924060) true = box12112_27_gram662_right := by decide +kernel

private theorem box12112_27_gram663_run : box12112_27_gram662_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram662_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram662_left

private def box12112_27_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram662_left 0 0 2 3 (40611498548930) false).map Grid.toRows)
private def box12112_27_gram663_left : Option (Grid 12) := box12112_27_gram663_leftRows.map Grid.ofRows
private theorem box12112_27_gram663_left_eq : splitChild? row12112Orientation.signs box12112_27_gram662_left 0 0 2 3 (40611498548930) false = box12112_27_gram663_left := by decide +kernel

private def box12112_27_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram662_left 0 0 2 3 (40611498548930) true).map Grid.toRows)
private def box12112_27_gram663_right : Option (Grid 12) := box12112_27_gram663_rightRows.map Grid.ofRows
private theorem box12112_27_gram663_right_eq : splitChild? row12112Orientation.signs box12112_27_gram662_left 0 0 2 3 (40611498548930) true = box12112_27_gram663_right := by decide +kernel

private def box12112_27_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram663_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_27_gram664_run0 : Option (Grid 12) := box12112_27_gram664_run0Rows.map Grid.ofRows
private theorem box12112_27_gram664_run0_eq : (box12112_27_gram663_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_27_gram664_run0 := by decide +kernel

private theorem box12112_27_gram664_run : box12112_27_gram663_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_27_gram664_run0 :=
  box12112_27_gram664_run0_eq

private def box12112_27_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram664_run0 0 0 3 6 (32307654408944) false).map Grid.toRows)
private def box12112_27_gram664_left : Option (Grid 12) := box12112_27_gram664_leftRows.map Grid.ofRows
private theorem box12112_27_gram664_left_eq : splitChild? row12112Orientation.signs box12112_27_gram664_run0 0 0 3 6 (32307654408944) false = box12112_27_gram664_left := by decide +kernel

private def box12112_27_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram664_run0 0 0 3 6 (32307654408944) true).map Grid.toRows)
private def box12112_27_gram664_right : Option (Grid 12) := box12112_27_gram664_rightRows.map Grid.ofRows
private theorem box12112_27_gram664_right_eq : splitChild? row12112Orientation.signs box12112_27_gram664_run0 0 0 3 6 (32307654408944) true = box12112_27_gram664_right := by decide +kernel

private def box12112_27_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram664_left.bind (run row12112Orientation.signs 16 0xb263b163b372b263b3727285b263b372753272857563b2635163763265326132))).map Grid.toRows)
private def box12112_27_gram665_run0 : Option (Grid 12) := box12112_27_gram665_run0Rows.map Grid.ofRows
private theorem box12112_27_gram665_run0_eq : (box12112_27_gram664_left.bind (run row12112Orientation.signs 16 0xb263b163b372b263b3727285b263b372753272857563b2635163763265326132)) = box12112_27_gram665_run0 := by decide +kernel

private theorem box12112_27_gram665_run : box12112_27_gram664_left.bind (run row12112Orientation.signs 16 0xb263b163b372b263b3727285b263b372753272857563b2635163763265326132) = box12112_27_gram665_run0 :=
  box12112_27_gram665_run0_eq

private def box12112_27_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram665_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram665_left : Option (Grid 12) := box12112_27_gram665_leftRows.map Grid.ofRows
private theorem box12112_27_gram665_left_eq : splitChild? row12112Orientation.signs box12112_27_gram665_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram665_left := by decide +kernel

private def box12112_27_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram665_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram665_right : Option (Grid 12) := box12112_27_gram665_rightRows.map Grid.ofRows
private theorem box12112_27_gram665_right_eq : splitChild? row12112Orientation.signs box12112_27_gram665_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram665_right := by decide +kernel

private def box12112_27_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram665_left.bind (run row12112Orientation.signs 10 0xb372b263b3727132728575327283b2635082b372))).map Grid.toRows)
private def box12112_27_gram666_run0 : Option (Grid 12) := box12112_27_gram666_run0Rows.map Grid.ofRows
private theorem box12112_27_gram666_run0_eq : (box12112_27_gram665_left.bind (run row12112Orientation.signs 10 0xb372b263b3727132728575327283b2635082b372)) = box12112_27_gram666_run0 := by decide +kernel

private theorem box12112_27_gram666_run : box12112_27_gram665_left.bind (run row12112Orientation.signs 10 0xb372b263b3727132728575327283b2635082b372) = box12112_27_gram666_run0 :=
  box12112_27_gram666_run0_eq

private def box12112_27_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram666_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram666_left : Option (Grid 12) := box12112_27_gram666_leftRows.map Grid.ofRows
private theorem box12112_27_gram666_left_eq : splitChild? row12112Orientation.signs box12112_27_gram666_run0 0 0 2 3 (34420791643567) false = box12112_27_gram666_left := by decide +kernel

private def box12112_27_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram666_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram666_right : Option (Grid 12) := box12112_27_gram666_rightRows.map Grid.ofRows
private theorem box12112_27_gram666_right_eq : splitChild? row12112Orientation.signs box12112_27_gram666_run0 0 0 2 3 (34420791643567) true = box12112_27_gram666_right := by decide +kernel

private def box12112_27_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram666_left.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054ba7285b563b263b3727532b43242514051421054bab563b2635163b372506265326132513260322130))).map Grid.toRows)
private def box12112_27_gram667_run0 : Option (Grid 12) := box12112_27_gram667_run0Rows.map Grid.ofRows
private theorem box12112_27_gram667_run0_eq : (box12112_27_gram666_left.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054ba7285b563b263b3727532b43242514051421054bab563b2635163b372506265326132513260322130)) = box12112_27_gram667_run0 := by decide +kernel

private def box12112_27_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram667_run0.bind (run row12112Orientation.signs 7 0x541054ba51bab1a4a154b432b132))).map Grid.toRows)
private def box12112_27_gram667_run32 : Option (Grid 12) := box12112_27_gram667_run32Rows.map Grid.ofRows
private theorem box12112_27_gram667_run32_eq : (box12112_27_gram667_run0.bind (run row12112Orientation.signs 7 0x541054ba51bab1a4a154b432b132)) = box12112_27_gram667_run32 := by decide +kernel

private theorem box12112_27_gram667_run : box12112_27_gram666_left.bind (run row12112Orientation.signs 39 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054ba7285b563b263b3727532b43242514051421054bab563b2635163b372506265326132513260322130) = box12112_27_gram667_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054ba7285b563b263b3727532b43242514051421054bab563b2635163b372506265326132513260322130 box12112_27_gram667_run0_eq (box12112_27_gram667_run32_eq)

def box12112_27_gram667 : Tree 12 := .close 39 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054ba7285b563b263b3727532b43242514051421054bab563b2635163b372506265326132513260322130
private theorem box12112_27_gram667_checked : box12112_27_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram666_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram667_run (by decide +kernel)

private def box12112_27_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram666_right.bind (run row12112Orientation.signs 31 0xa0525032a2b1a05153215021a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0639362806250628652b832a6326532b13281325132603292712130))).map Grid.toRows)
private def box12112_27_gram668_run0 : Option (Grid 12) := box12112_27_gram668_run0Rows.map Grid.ofRows
private theorem box12112_27_gram668_run0_eq : (box12112_27_gram666_right.bind (run row12112Orientation.signs 31 0xa0525032a2b1a05153215021a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0639362806250628652b832a6326532b13281325132603292712130)) = box12112_27_gram668_run0 := by decide +kernel

private theorem box12112_27_gram668_run : box12112_27_gram666_right.bind (run row12112Orientation.signs 31 0xa0525032a2b1a05153215021a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0639362806250628652b832a6326532b13281325132603292712130) = box12112_27_gram668_run0 :=
  box12112_27_gram668_run0_eq

def box12112_27_gram668 : Tree 12 := .close 31 0xa0525032a2b1a05153215021a150512051baa0b8a0b6a8b5b1a5a1949183b563b263b0639362806250628652b832a6326532b13281325132603292712130
private theorem box12112_27_gram668_checked : box12112_27_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram666_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram668_run (by decide +kernel)

def box12112_27_gram666 : Tree 12 := .split 10 0xb372b263b3727132728575327283b2635082b372 2 3 (34420791643567) box12112_27_gram667 box12112_27_gram668
private theorem box12112_27_gram666_checked : box12112_27_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram665_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram666_run box12112_27_gram666_left_eq box12112_27_gram666_right_eq box12112_27_gram667_checked box12112_27_gram668_checked

private def box12112_27_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram665_right.bind (run row12112Orientation.signs 17 0xa253a3b5b563b372b263b372b263a3b69286b372a6328632a3b67283b263b3728652))).map Grid.toRows)
private def box12112_27_gram669_run0 : Option (Grid 12) := box12112_27_gram669_run0Rows.map Grid.ofRows
private theorem box12112_27_gram669_run0_eq : (box12112_27_gram665_right.bind (run row12112Orientation.signs 17 0xa253a3b5b563b372b263b372b263a3b69286b372a6328632a3b67283b263b3728652)) = box12112_27_gram669_run0 := by decide +kernel

private theorem box12112_27_gram669_run : box12112_27_gram665_right.bind (run row12112Orientation.signs 17 0xa253a3b5b563b372b263b372b263a3b69286b372a6328632a3b67283b263b3728652) = box12112_27_gram669_run0 :=
  box12112_27_gram669_run0_eq

private def box12112_27_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram669_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram669_left : Option (Grid 12) := box12112_27_gram669_leftRows.map Grid.ofRows
private theorem box12112_27_gram669_left_eq : splitChild? row12112Orientation.signs box12112_27_gram669_run0 0 0 2 3 (34420791643567) false = box12112_27_gram669_left := by decide +kernel

private def box12112_27_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram669_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram669_right : Option (Grid 12) := box12112_27_gram669_rightRows.map Grid.ofRows
private theorem box12112_27_gram669_right_eq : splitChild? row12112Orientation.signs box12112_27_gram669_run0 0 0 2 3 (34420791643567) true = box12112_27_gram669_right := by decide +kernel

private def box12112_27_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram669_left.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b873b5635163b372a186a8b57283b873b563b26381635382b832a63286326532b13261322130))).map Grid.toRows)
private def box12112_27_gram670_run0 : Option (Grid 12) := box12112_27_gram670_run0Rows.map Grid.ofRows
private theorem box12112_27_gram670_run0_eq : (box12112_27_gram669_left.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b873b5635163b372a186a8b57283b873b563b26381635382b832a63286326532b13261322130)) = box12112_27_gram670_run0 := by decide +kernel

private theorem box12112_27_gram670_run : box12112_27_gram669_left.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b873b5635163b372a186a8b57283b873b563b26381635382b832a63286326532b13261322130) = box12112_27_gram670_run0 :=
  box12112_27_gram670_run0_eq

def box12112_27_gram670 : Tree 12 := .close 23 0x51baa1b8a8b5b1a5b873b5635163b372a186a8b57283b873b563b26381635382b832a63286326532b13261322130
private theorem box12112_27_gram670_checked : box12112_27_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram669_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram670_run (by decide +kernel)

private def box12112_27_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram669_right.bind (run row12112Orientation.signs 10 0x51bab1a5a19491839362a152b132813251322130))).map Grid.toRows)
private def box12112_27_gram671_run0 : Option (Grid 12) := box12112_27_gram671_run0Rows.map Grid.ofRows
private theorem box12112_27_gram671_run0_eq : (box12112_27_gram669_right.bind (run row12112Orientation.signs 10 0x51bab1a5a19491839362a152b132813251322130)) = box12112_27_gram671_run0 := by decide +kernel

private theorem box12112_27_gram671_run : box12112_27_gram669_right.bind (run row12112Orientation.signs 10 0x51bab1a5a19491839362a152b132813251322130) = box12112_27_gram671_run0 :=
  box12112_27_gram671_run0_eq

def box12112_27_gram671 : Tree 12 := .close 10 0x51bab1a5a19491839362a152b132813251322130
private theorem box12112_27_gram671_checked : box12112_27_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram669_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram671_run (by decide +kernel)

def box12112_27_gram669 : Tree 12 := .split 17 0xa253a3b5b563b372b263b372b263a3b69286b372a6328632a3b67283b263b3728652 2 3 (34420791643567) box12112_27_gram670 box12112_27_gram671
private theorem box12112_27_gram669_checked : box12112_27_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram665_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram669_run box12112_27_gram669_left_eq box12112_27_gram669_right_eq box12112_27_gram670_checked box12112_27_gram671_checked

def box12112_27_gram665 : Tree 12 := .split 16 0xb263b163b372b263b3727285b263b372753272857563b2635163763265326132 2 8 (-152481891742646) box12112_27_gram666 box12112_27_gram669
private theorem box12112_27_gram665_checked : box12112_27_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram664_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram665_run box12112_27_gram665_left_eq box12112_27_gram665_right_eq box12112_27_gram666_checked box12112_27_gram669_checked

private def box12112_27_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram664_right.bind (run row12112Orientation.signs 12 0x72857563b263b3727285b16576837563b263516365326132))).map Grid.toRows)
private def box12112_27_gram672_run0 : Option (Grid 12) := box12112_27_gram672_run0Rows.map Grid.ofRows
private theorem box12112_27_gram672_run0_eq : (box12112_27_gram664_right.bind (run row12112Orientation.signs 12 0x72857563b263b3727285b16576837563b263516365326132)) = box12112_27_gram672_run0 := by decide +kernel

private theorem box12112_27_gram672_run : box12112_27_gram664_right.bind (run row12112Orientation.signs 12 0x72857563b263b3727285b16576837563b263516365326132) = box12112_27_gram672_run0 :=
  box12112_27_gram672_run0_eq

private def box12112_27_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram672_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram672_left : Option (Grid 12) := box12112_27_gram672_leftRows.map Grid.ofRows
private theorem box12112_27_gram672_left_eq : splitChild? row12112Orientation.signs box12112_27_gram672_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram672_left := by decide +kernel

private def box12112_27_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram672_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram672_right : Option (Grid 12) := box12112_27_gram672_rightRows.map Grid.ofRows
private theorem box12112_27_gram672_right_eq : splitChild? row12112Orientation.signs box12112_27_gram672_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram672_right := by decide +kernel

private def box12112_27_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram672_left.bind (run row12112Orientation.signs 12 0x8673b263b3727285b263b372763275327283b2635082b372))).map Grid.toRows)
private def box12112_27_gram673_run0 : Option (Grid 12) := box12112_27_gram673_run0Rows.map Grid.ofRows
private theorem box12112_27_gram673_run0_eq : (box12112_27_gram672_left.bind (run row12112Orientation.signs 12 0x8673b263b3727285b263b372763275327283b2635082b372)) = box12112_27_gram673_run0 := by decide +kernel

private theorem box12112_27_gram673_run : box12112_27_gram672_left.bind (run row12112Orientation.signs 12 0x8673b263b3727285b263b372763275327283b2635082b372) = box12112_27_gram673_run0 :=
  box12112_27_gram673_run0_eq

private def box12112_27_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram673_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram673_left : Option (Grid 12) := box12112_27_gram673_leftRows.map Grid.ofRows
private theorem box12112_27_gram673_left_eq : splitChild? row12112Orientation.signs box12112_27_gram673_run0 0 0 2 3 (34420791643567) false = box12112_27_gram673_left := by decide +kernel

private def box12112_27_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram673_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram673_right : Option (Grid 12) := box12112_27_gram673_rightRows.map Grid.ofRows
private theorem box12112_27_gram673_right_eq : splitChild? row12112Orientation.signs box12112_27_gram673_run0 0 0 2 3 (34420791643567) true = box12112_27_gram673_right := by decide +kernel

private def box12112_27_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram673_left.bind (run row12112Orientation.signs 32 0x51bab1a4a154b563b372b432b132431054bab563b263b372b43242514051431054ba7285b263b3727532b43242514051421054bab563b2635163b37250626532613251322130))).map Grid.toRows)
private def box12112_27_gram674_run0 : Option (Grid 12) := box12112_27_gram674_run0Rows.map Grid.ofRows
private theorem box12112_27_gram674_run0_eq : (box12112_27_gram673_left.bind (run row12112Orientation.signs 32 0x51bab1a4a154b563b372b432b132431054bab563b263b372b43242514051431054ba7285b263b3727532b43242514051421054bab563b2635163b37250626532613251322130)) = box12112_27_gram674_run0 := by decide +kernel

private def box12112_27_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram674_run0.bind (run row12112Orientation.signs 3 0x51bab1a4a154))).map Grid.toRows)
private def box12112_27_gram674_run32 : Option (Grid 12) := box12112_27_gram674_run32Rows.map Grid.ofRows
private theorem box12112_27_gram674_run32_eq : (box12112_27_gram674_run0.bind (run row12112Orientation.signs 3 0x51bab1a4a154)) = box12112_27_gram674_run32 := by decide +kernel

private theorem box12112_27_gram674_run : box12112_27_gram673_left.bind (run row12112Orientation.signs 35 0x51bab1a4a154b563b372b432b132431054bab563b263b372b43242514051431054ba7285b263b3727532b43242514051421054bab563b2635163b37250626532613251322130) = box12112_27_gram674_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51bab1a4a154b563b372b432b132431054bab563b263b372b43242514051431054ba7285b263b3727532b43242514051421054bab563b2635163b37250626532613251322130 box12112_27_gram674_run0_eq (box12112_27_gram674_run32_eq)

def box12112_27_gram674 : Tree 12 := .close 35 0x51bab1a4a154b563b372b432b132431054bab563b263b372b43242514051431054ba7285b263b3727532b43242514051421054bab563b2635163b37250626532613251322130
private theorem box12112_27_gram674_checked : box12112_27_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram673_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram674_run (by decide +kernel)

private def box12112_27_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram673_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b37293629271a1505120a0b8a0b6a8b57283b563b063538280625062b832a6326532b13281327132513260322130))).map Grid.toRows)
private def box12112_27_gram675_run0 : Option (Grid 12) := box12112_27_gram675_run0Rows.map Grid.ofRows
private theorem box12112_27_gram675_run0_eq : (box12112_27_gram673_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b37293629271a1505120a0b8a0b6a8b57283b563b063538280625062b832a6326532b13281327132513260322130)) = box12112_27_gram675_run0 := by decide +kernel

private theorem box12112_27_gram675_run : box12112_27_gram673_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b37293629271a1505120a0b8a0b6a8b57283b563b063538280625062b832a6326532b13281327132513260322130) = box12112_27_gram675_run0 :=
  box12112_27_gram675_run0_eq

def box12112_27_gram675 : Tree 12 := .close 28 0x51bab1a5a1949183b563b37293629271a1505120a0b8a0b6a8b57283b563b063538280625062b832a6326532b13281327132513260322130
private theorem box12112_27_gram675_checked : box12112_27_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram673_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram675_run (by decide +kernel)

def box12112_27_gram673 : Tree 12 := .split 12 0x8673b263b3727285b263b372763275327283b2635082b372 2 3 (34420791643567) box12112_27_gram674 box12112_27_gram675
private theorem box12112_27_gram673_checked : box12112_27_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram672_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram673_run box12112_27_gram673_left_eq box12112_27_gram673_right_eq box12112_27_gram674_checked box12112_27_gram675_checked

private def box12112_27_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram672_right.bind (run row12112Orientation.signs 16 0xa253b372a3b5b563b263b372a3b6b2638163b372a63286327283b263b3728652))).map Grid.toRows)
private def box12112_27_gram676_run0 : Option (Grid 12) := box12112_27_gram676_run0Rows.map Grid.ofRows
private theorem box12112_27_gram676_run0_eq : (box12112_27_gram672_right.bind (run row12112Orientation.signs 16 0xa253b372a3b5b563b263b372a3b6b2638163b372a63286327283b263b3728652)) = box12112_27_gram676_run0 := by decide +kernel

private theorem box12112_27_gram676_run : box12112_27_gram672_right.bind (run row12112Orientation.signs 16 0xa253b372a3b5b563b263b372a3b6b2638163b372a63286327283b263b3728652) = box12112_27_gram676_run0 :=
  box12112_27_gram676_run0_eq

private def box12112_27_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram676_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram676_left : Option (Grid 12) := box12112_27_gram676_leftRows.map Grid.ofRows
private theorem box12112_27_gram676_left_eq : splitChild? row12112Orientation.signs box12112_27_gram676_run0 0 0 2 3 (34420791643567) false = box12112_27_gram676_left := by decide +kernel

private def box12112_27_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram676_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram676_right : Option (Grid 12) := box12112_27_gram676_rightRows.map Grid.ofRows
private theorem box12112_27_gram676_right_eq : splitChild? row12112Orientation.signs box12112_27_gram676_run0 0 0 2 3 (34420791643567) true = box12112_27_gram676_right := by decide +kernel

private def box12112_27_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram676_left.bind (run row12112Orientation.signs 17 0x51baa1b8a186a8b5b873b56351635382b372b832a63286326532b132813261322130))).map Grid.toRows)
private def box12112_27_gram677_run0 : Option (Grid 12) := box12112_27_gram677_run0Rows.map Grid.ofRows
private theorem box12112_27_gram677_run0_eq : (box12112_27_gram676_left.bind (run row12112Orientation.signs 17 0x51baa1b8a186a8b5b873b56351635382b372b832a63286326532b132813261322130)) = box12112_27_gram677_run0 := by decide +kernel

private theorem box12112_27_gram677_run : box12112_27_gram676_left.bind (run row12112Orientation.signs 17 0x51baa1b8a186a8b5b873b56351635382b372b832a63286326532b132813261322130) = box12112_27_gram677_run0 :=
  box12112_27_gram677_run0_eq

def box12112_27_gram677 : Tree 12 := .close 17 0x51baa1b8a186a8b5b873b56351635382b372b832a63286326532b132813261322130
private theorem box12112_27_gram677_checked : box12112_27_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram676_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram677_run (by decide +kernel)

private def box12112_27_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram676_right.bind (run row12112Orientation.signs 7 0x51bab1a5a152b532b13251322130))).map Grid.toRows)
private def box12112_27_gram678_run0 : Option (Grid 12) := box12112_27_gram678_run0Rows.map Grid.ofRows
private theorem box12112_27_gram678_run0_eq : (box12112_27_gram676_right.bind (run row12112Orientation.signs 7 0x51bab1a5a152b532b13251322130)) = box12112_27_gram678_run0 := by decide +kernel

private theorem box12112_27_gram678_run : box12112_27_gram676_right.bind (run row12112Orientation.signs 7 0x51bab1a5a152b532b13251322130) = box12112_27_gram678_run0 :=
  box12112_27_gram678_run0_eq

def box12112_27_gram678 : Tree 12 := .close 7 0x51bab1a5a152b532b13251322130
private theorem box12112_27_gram678_checked : box12112_27_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram676_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram678_run (by decide +kernel)

def box12112_27_gram676 : Tree 12 := .split 16 0xa253b372a3b5b563b263b372a3b6b2638163b372a63286327283b263b3728652 2 3 (34420791643567) box12112_27_gram677 box12112_27_gram678
private theorem box12112_27_gram676_checked : box12112_27_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram672_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram676_run box12112_27_gram676_left_eq box12112_27_gram676_right_eq box12112_27_gram677_checked box12112_27_gram678_checked

def box12112_27_gram672 : Tree 12 := .split 12 0x72857563b263b3727285b16576837563b263516365326132 2 8 (-152481891742646) box12112_27_gram673 box12112_27_gram676
private theorem box12112_27_gram672_checked : box12112_27_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram664_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram672_run box12112_27_gram672_left_eq box12112_27_gram672_right_eq box12112_27_gram673_checked box12112_27_gram676_checked

def box12112_27_gram664 : Tree 12 := .split 2 0x72832130 3 6 (32307654408944) box12112_27_gram665 box12112_27_gram672
private theorem box12112_27_gram664_checked : box12112_27_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram663_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram664_run box12112_27_gram664_left_eq box12112_27_gram664_right_eq box12112_27_gram665_checked box12112_27_gram672_checked

private def box12112_27_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram663_right.bind (run row12112Orientation.signs 12 0x7285753272857521728572837563b1626532613251322130))).map Grid.toRows)
private def box12112_27_gram679_run0 : Option (Grid 12) := box12112_27_gram679_run0Rows.map Grid.ofRows
private theorem box12112_27_gram679_run0_eq : (box12112_27_gram663_right.bind (run row12112Orientation.signs 12 0x7285753272857521728572837563b1626532613251322130)) = box12112_27_gram679_run0 := by decide +kernel

private theorem box12112_27_gram679_run : box12112_27_gram663_right.bind (run row12112Orientation.signs 12 0x7285753272857521728572837563b1626532613251322130) = box12112_27_gram679_run0 :=
  box12112_27_gram679_run0_eq

private def box12112_27_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram679_run0 0 0 3 6 (32307654408944) false).map Grid.toRows)
private def box12112_27_gram679_left : Option (Grid 12) := box12112_27_gram679_leftRows.map Grid.ofRows
private theorem box12112_27_gram679_left_eq : splitChild? row12112Orientation.signs box12112_27_gram679_run0 0 0 3 6 (32307654408944) false = box12112_27_gram679_left := by decide +kernel

private def box12112_27_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram679_run0 0 0 3 6 (32307654408944) true).map Grid.toRows)
private def box12112_27_gram679_right : Option (Grid 12) := box12112_27_gram679_rightRows.map Grid.ofRows
private theorem box12112_27_gram679_right_eq : splitChild? row12112Orientation.signs box12112_27_gram679_run0 0 0 3 6 (32307654408944) true = box12112_27_gram679_right := by decide +kernel

private def box12112_27_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram679_left.bind (run row12112Orientation.signs 24 0xa8b5b563b263b372b832b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b263))).map Grid.toRows)
private def box12112_27_gram680_run0 : Option (Grid 12) := box12112_27_gram680_run0Rows.map Grid.ofRows
private theorem box12112_27_gram680_run0_eq : (box12112_27_gram679_left.bind (run row12112Orientation.signs 24 0xa8b5b563b263b372b832b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b263)) = box12112_27_gram680_run0 := by decide +kernel

private theorem box12112_27_gram680_run : box12112_27_gram679_left.bind (run row12112Orientation.signs 24 0xa8b5b563b263b372b832b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b263) = box12112_27_gram680_run0 :=
  box12112_27_gram680_run0_eq

private def box12112_27_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram680_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram680_left : Option (Grid 12) := box12112_27_gram680_leftRows.map Grid.ofRows
private theorem box12112_27_gram680_left_eq : splitChild? row12112Orientation.signs box12112_27_gram680_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram680_left := by decide +kernel

private def box12112_27_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram680_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram680_right : Option (Grid 12) := box12112_27_gram680_rightRows.map Grid.ofRows
private theorem box12112_27_gram680_right_eq : splitChild? row12112Orientation.signs box12112_27_gram680_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram680_right := by decide +kernel

private def box12112_27_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram680_left.bind (run row12112Orientation.signs 22 0x51bab1a5b563b372a1726532b1327132a7215120a2857285a194758372839183718353825082b37281528132))).map Grid.toRows)
private def box12112_27_gram681_run0 : Option (Grid 12) := box12112_27_gram681_run0Rows.map Grid.ofRows
private theorem box12112_27_gram681_run0_eq : (box12112_27_gram680_left.bind (run row12112Orientation.signs 22 0x51bab1a5b563b372a1726532b1327132a7215120a2857285a194758372839183718353825082b37281528132)) = box12112_27_gram681_run0 := by decide +kernel

private theorem box12112_27_gram681_run : box12112_27_gram680_left.bind (run row12112Orientation.signs 22 0x51bab1a5b563b372a1726532b1327132a7215120a2857285a194758372839183718353825082b37281528132) = box12112_27_gram681_run0 :=
  box12112_27_gram681_run0_eq

def box12112_27_gram681 : Tree 12 := .close 22 0x51bab1a5b563b372a1726532b1327132a7215120a2857285a194758372839183718353825082b37281528132
private theorem box12112_27_gram681_checked : box12112_27_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram680_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram681_run (by decide +kernel)

private def box12112_27_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram680_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b3727132728591838132))).map Grid.toRows)
private def box12112_27_gram682_run0 : Option (Grid 12) := box12112_27_gram682_run0Rows.map Grid.ofRows
private theorem box12112_27_gram682_run0_eq : (box12112_27_gram680_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b3727132728591838132)) = box12112_27_gram682_run0 := by decide +kernel

private theorem box12112_27_gram682_run : box12112_27_gram680_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b3727132728591838132) = box12112_27_gram682_run0 :=
  box12112_27_gram682_run0_eq

private def box12112_27_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram682_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram682_left : Option (Grid 12) := box12112_27_gram682_leftRows.map Grid.ofRows
private theorem box12112_27_gram682_left_eq : splitChild? row12112Orientation.signs box12112_27_gram682_run0 0 0 2 3 (46802205454293) false = box12112_27_gram682_left := by decide +kernel

private def box12112_27_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram682_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram682_right : Option (Grid 12) := box12112_27_gram682_rightRows.map Grid.ofRows
private theorem box12112_27_gram682_right_eq : splitChild? row12112Orientation.signs box12112_27_gram682_run0 0 0 2 3 (46802205454293) true = box12112_27_gram682_right := by decide +kernel

private def box12112_27_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram682_left.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram683_run0 : Option (Grid 12) := box12112_27_gram683_run0Rows.map Grid.ofRows
private theorem box12112_27_gram683_run0_eq : (box12112_27_gram682_left.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563b37293626532b1328132513292712130)) = box12112_27_gram683_run0 := by decide +kernel

private theorem box12112_27_gram683_run : box12112_27_gram682_left.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563b37293626532b1328132513292712130) = box12112_27_gram683_run0 :=
  box12112_27_gram683_run0_eq

def box12112_27_gram683 : Tree 12 := .close 13 0x51bab1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_27_gram683_checked : box12112_27_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram682_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram683_run (by decide +kernel)

private def box12112_27_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram682_right.bind (run row12112Orientation.signs 9 0x51bab1a5a1949183b563b132813251322130))).map Grid.toRows)
private def box12112_27_gram684_run0 : Option (Grid 12) := box12112_27_gram684_run0Rows.map Grid.ofRows
private theorem box12112_27_gram684_run0_eq : (box12112_27_gram682_right.bind (run row12112Orientation.signs 9 0x51bab1a5a1949183b563b132813251322130)) = box12112_27_gram684_run0 := by decide +kernel

private theorem box12112_27_gram684_run : box12112_27_gram682_right.bind (run row12112Orientation.signs 9 0x51bab1a5a1949183b563b132813251322130) = box12112_27_gram684_run0 :=
  box12112_27_gram684_run0_eq

def box12112_27_gram684 : Tree 12 := .close 9 0x51bab1a5a1949183b563b132813251322130
private theorem box12112_27_gram684_checked : box12112_27_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram682_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram684_run (by decide +kernel)

def box12112_27_gram682 : Tree 12 := .split 11 0xb372b263b372b263b372b263b3727132728591838132 2 3 (46802205454293) box12112_27_gram683 box12112_27_gram684
private theorem box12112_27_gram682_checked : box12112_27_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram680_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram682_run box12112_27_gram682_left_eq box12112_27_gram682_right_eq box12112_27_gram683_checked box12112_27_gram684_checked

def box12112_27_gram680 : Tree 12 := .split 24 0xa8b5b563b263b372b832b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b37293629271b263 2 8 (-152481891742646) box12112_27_gram681 box12112_27_gram682
private theorem box12112_27_gram680_checked : box12112_27_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram679_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram680_run box12112_27_gram680_left_eq box12112_27_gram680_right_eq box12112_27_gram681_checked box12112_27_gram682_checked

private def box12112_27_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram679_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b37293629271b263b372b2636532))).map Grid.toRows)
private def box12112_27_gram685_run0 : Option (Grid 12) := box12112_27_gram685_run0Rows.map Grid.ofRows
private theorem box12112_27_gram685_run0_eq : (box12112_27_gram679_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b37293629271b263b372b2636532)) = box12112_27_gram685_run0 := by decide +kernel

private theorem box12112_27_gram685_run : box12112_27_gram679_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b37293629271b263b372b2636532) = box12112_27_gram685_run0 :=
  box12112_27_gram685_run0_eq

private def box12112_27_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram685_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram685_left : Option (Grid 12) := box12112_27_gram685_leftRows.map Grid.ofRows
private theorem box12112_27_gram685_left_eq : splitChild? row12112Orientation.signs box12112_27_gram685_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram685_left := by decide +kernel

private def box12112_27_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram685_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram685_right : Option (Grid 12) := box12112_27_gram685_rightRows.map Grid.ofRows
private theorem box12112_27_gram685_right_eq : splitChild? row12112Orientation.signs box12112_27_gram685_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram685_right := by decide +kernel

private def box12112_27_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram685_left.bind (run row12112Orientation.signs 16 0x51bab1a5b563b372a152a2b15120b1a5a1949183b563b26353825082b1328132))).map Grid.toRows)
private def box12112_27_gram686_run0 : Option (Grid 12) := box12112_27_gram686_run0Rows.map Grid.ofRows
private theorem box12112_27_gram686_run0_eq : (box12112_27_gram685_left.bind (run row12112Orientation.signs 16 0x51bab1a5b563b372a152a2b15120b1a5a1949183b563b26353825082b1328132)) = box12112_27_gram686_run0 := by decide +kernel

private theorem box12112_27_gram686_run : box12112_27_gram685_left.bind (run row12112Orientation.signs 16 0x51bab1a5b563b372a152a2b15120b1a5a1949183b563b26353825082b1328132) = box12112_27_gram686_run0 :=
  box12112_27_gram686_run0_eq

def box12112_27_gram686 : Tree 12 := .close 16 0x51bab1a5b563b372a152a2b15120b1a5a1949183b563b26353825082b1328132
private theorem box12112_27_gram686_checked : box12112_27_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram685_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram686_run (by decide +kernel)

private def box12112_27_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram685_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285))).map Grid.toRows)
private def box12112_27_gram687_run0 : Option (Grid 12) := box12112_27_gram687_run0Rows.map Grid.ofRows
private theorem box12112_27_gram687_run0_eq : (box12112_27_gram685_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285)) = box12112_27_gram687_run0 := by decide +kernel

private theorem box12112_27_gram687_run : box12112_27_gram685_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285) = box12112_27_gram687_run0 :=
  box12112_27_gram687_run0_eq

private def box12112_27_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram687_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram687_left : Option (Grid 12) := box12112_27_gram687_leftRows.map Grid.ofRows
private theorem box12112_27_gram687_left_eq : splitChild? row12112Orientation.signs box12112_27_gram687_run0 0 0 2 3 (46802205454293) false = box12112_27_gram687_left := by decide +kernel

private def box12112_27_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram687_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram687_right : Option (Grid 12) := box12112_27_gram687_rightRows.map Grid.ofRows
private theorem box12112_27_gram687_right_eq : splitChild? row12112Orientation.signs box12112_27_gram687_run0 0 0 2 3 (46802205454293) true = box12112_27_gram687_right := by decide +kernel

private def box12112_27_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram687_left.bind (run row12112Orientation.signs 17 0x51bab1a5a152b132a2b1b1a5a1949183b563b263b3729362b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram688_run0 : Option (Grid 12) := box12112_27_gram688_run0Rows.map Grid.ofRows
private theorem box12112_27_gram688_run0_eq : (box12112_27_gram687_left.bind (run row12112Orientation.signs 17 0x51bab1a5a152b132a2b1b1a5a1949183b563b263b3729362b1328132513292712130)) = box12112_27_gram688_run0 := by decide +kernel

private theorem box12112_27_gram688_run : box12112_27_gram687_left.bind (run row12112Orientation.signs 17 0x51bab1a5a152b132a2b1b1a5a1949183b563b263b3729362b1328132513292712130) = box12112_27_gram688_run0 :=
  box12112_27_gram688_run0_eq

def box12112_27_gram688 : Tree 12 := .close 17 0x51bab1a5a152b132a2b1b1a5a1949183b563b263b3729362b1328132513292712130
private theorem box12112_27_gram688_checked : box12112_27_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram687_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram688_run (by decide +kernel)

private def box12112_27_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram687_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130))).map Grid.toRows)
private def box12112_27_gram689_run0 : Option (Grid 12) := box12112_27_gram689_run0Rows.map Grid.ofRows
private theorem box12112_27_gram689_run0_eq : (box12112_27_gram687_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130)) = box12112_27_gram689_run0 := by decide +kernel

private theorem box12112_27_gram689_run : box12112_27_gram687_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130) = box12112_27_gram689_run0 :=
  box12112_27_gram689_run0_eq

def box12112_27_gram689 : Tree 12 := .close 10 0xb1a5a1949183b56393626532b132813251322130
private theorem box12112_27_gram689_checked : box12112_27_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram687_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram689_run (by decide +kernel)

def box12112_27_gram687 : Tree 12 := .split 4 0xb372b263b3727285 2 3 (46802205454293) box12112_27_gram688 box12112_27_gram689
private theorem box12112_27_gram687_checked : box12112_27_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram685_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram687_run box12112_27_gram687_left_eq box12112_27_gram687_right_eq box12112_27_gram688_checked box12112_27_gram689_checked

def box12112_27_gram685 : Tree 12 := .split 11 0xb372b263b372b263b37293629271b263b372b2636532 2 8 (-152481891742646) box12112_27_gram686 box12112_27_gram687
private theorem box12112_27_gram685_checked : box12112_27_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram679_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram685_run box12112_27_gram685_left_eq box12112_27_gram685_right_eq box12112_27_gram686_checked box12112_27_gram687_checked

def box12112_27_gram679 : Tree 12 := .split 12 0x7285753272857521728572837563b1626532613251322130 3 6 (32307654408944) box12112_27_gram680 box12112_27_gram685
private theorem box12112_27_gram679_checked : box12112_27_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram663_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram679_run box12112_27_gram679_left_eq box12112_27_gram679_right_eq box12112_27_gram680_checked box12112_27_gram685_checked

def box12112_27_gram663 : Tree 12 := .split 0 0x0 2 3 (40611498548930) box12112_27_gram664 box12112_27_gram679
private theorem box12112_27_gram663_checked : box12112_27_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram662_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram663_run box12112_27_gram663_left_eq box12112_27_gram663_right_eq box12112_27_gram664_checked box12112_27_gram679_checked

private def box12112_27_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram662_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_27_gram690_run0 : Option (Grid 12) := box12112_27_gram690_run0Rows.map Grid.ofRows
private theorem box12112_27_gram690_run0_eq : (box12112_27_gram662_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_27_gram690_run0 := by decide +kernel

private theorem box12112_27_gram690_run : box12112_27_gram662_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_27_gram690_run0 :=
  box12112_27_gram690_run0_eq

private def box12112_27_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram690_run0 0 0 2 3 (40611498548930) false).map Grid.toRows)
private def box12112_27_gram690_left : Option (Grid 12) := box12112_27_gram690_leftRows.map Grid.ofRows
private theorem box12112_27_gram690_left_eq : splitChild? row12112Orientation.signs box12112_27_gram690_run0 0 0 2 3 (40611498548930) false = box12112_27_gram690_left := by decide +kernel

private def box12112_27_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram690_run0 0 0 2 3 (40611498548930) true).map Grid.toRows)
private def box12112_27_gram690_right : Option (Grid 12) := box12112_27_gram690_rightRows.map Grid.ofRows
private theorem box12112_27_gram690_right_eq : splitChild? row12112Orientation.signs box12112_27_gram690_run0 0 0 2 3 (40611498548930) true = box12112_27_gram690_right := by decide +kernel

private def box12112_27_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram690_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b132a1325132a2b8a186a8b5a3b5a365a265b873b563b372b832a632b5326532a2b8a3b65386a8b5a265b873b563b263b372b83265328132b2638163b3728632b1657283b263516353828652653261322130))).map Grid.toRows)
private def box12112_27_gram691_run0 : Option (Grid 12) := box12112_27_gram691_run0Rows.map Grid.ofRows
private theorem box12112_27_gram691_run0_eq : (box12112_27_gram690_left.bind (run row12112Orientation.signs 32 0x51baa1b8b1a5b132a1325132a2b8a186a8b5a3b5a365a265b873b563b372b832a632b5326532a2b8a3b65386a8b5a265b873b563b263b372b83265328132b2638163b3728632b1657283b263516353828652653261322130)) = box12112_27_gram691_run0 := by decide +kernel

private def box12112_27_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram691_run0.bind (run row12112Orientation.signs 12 0x51baa1b8b1a5b132a1325132a2b8a186a8b5a3b5a365a265))).map Grid.toRows)
private def box12112_27_gram691_run32 : Option (Grid 12) := box12112_27_gram691_run32Rows.map Grid.ofRows
private theorem box12112_27_gram691_run32_eq : (box12112_27_gram691_run0.bind (run row12112Orientation.signs 12 0x51baa1b8b1a5b132a1325132a2b8a186a8b5a3b5a365a265)) = box12112_27_gram691_run32 := by decide +kernel

private theorem box12112_27_gram691_run : box12112_27_gram690_left.bind (run row12112Orientation.signs 44 0x51baa1b8b1a5b132a1325132a2b8a186a8b5a3b5a365a265b873b563b372b832a632b5326532a2b8a3b65386a8b5a265b873b563b263b372b83265328132b2638163b3728632b1657283b263516353828652653261322130) = box12112_27_gram691_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x51baa1b8b1a5b132a1325132a2b8a186a8b5a3b5a365a265b873b563b372b832a632b5326532a2b8a3b65386a8b5a265b873b563b263b372b83265328132b2638163b3728632b1657283b263516353828652653261322130 box12112_27_gram691_run0_eq (box12112_27_gram691_run32_eq)

def box12112_27_gram691 : Tree 12 := .close 44 0x51baa1b8b1a5b132a1325132a2b8a186a8b5a3b5a365a265b873b563b372b832a632b5326532a2b8a3b65386a8b5a265b873b563b263b372b83265328132b2638163b3728632b1657283b263516353828652653261322130
private theorem box12112_27_gram691_checked : box12112_27_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram690_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram691_run (by decide +kernel)

private def box12112_27_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram690_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_27_gram692_run0 : Option (Grid 12) := box12112_27_gram692_run0Rows.map Grid.ofRows
private theorem box12112_27_gram692_run0_eq : (box12112_27_gram690_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_27_gram692_run0 := by decide +kernel

private theorem box12112_27_gram692_run : box12112_27_gram690_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_27_gram692_run0 :=
  box12112_27_gram692_run0_eq

private def box12112_27_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram692_run0 0 0 3 6 (32307654408944) false).map Grid.toRows)
private def box12112_27_gram692_left : Option (Grid 12) := box12112_27_gram692_leftRows.map Grid.ofRows
private theorem box12112_27_gram692_left_eq : splitChild? row12112Orientation.signs box12112_27_gram692_run0 0 0 3 6 (32307654408944) false = box12112_27_gram692_left := by decide +kernel

private def box12112_27_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram692_run0 0 0 3 6 (32307654408944) true).map Grid.toRows)
private def box12112_27_gram692_right : Option (Grid 12) := box12112_27_gram692_rightRows.map Grid.ofRows
private theorem box12112_27_gram692_right_eq : splitChild? row12112Orientation.signs box12112_27_gram692_run0 0 0 3 6 (32307654408944) true = box12112_27_gram692_right := by decide +kernel

private def box12112_27_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram692_left.bind (run row12112Orientation.signs 17 0xb263b372b2638163b3728673b263b163b37276327283b26372857563768365326132))).map Grid.toRows)
private def box12112_27_gram693_run0 : Option (Grid 12) := box12112_27_gram693_run0Rows.map Grid.ofRows
private theorem box12112_27_gram693_run0_eq : (box12112_27_gram692_left.bind (run row12112Orientation.signs 17 0xb263b372b2638163b3728673b263b163b37276327283b26372857563768365326132)) = box12112_27_gram693_run0 := by decide +kernel

private theorem box12112_27_gram693_run : box12112_27_gram692_left.bind (run row12112Orientation.signs 17 0xb263b372b2638163b3728673b263b163b37276327283b26372857563768365326132) = box12112_27_gram693_run0 :=
  box12112_27_gram693_run0_eq

private def box12112_27_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram693_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram693_left : Option (Grid 12) := box12112_27_gram693_leftRows.map Grid.ofRows
private theorem box12112_27_gram693_left_eq : splitChild? row12112Orientation.signs box12112_27_gram693_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram693_left := by decide +kernel

private def box12112_27_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram693_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram693_right : Option (Grid 12) := box12112_27_gram693_rightRows.map Grid.ofRows
private theorem box12112_27_gram693_right_eq : splitChild? row12112Orientation.signs box12112_27_gram693_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram693_right := by decide +kernel

private def box12112_27_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram693_left.bind (run row12112Orientation.signs 18 0x9183b3729362a8b5a285b873b563b263b372b8329271a8b57283b873b5635382b3728132))).map Grid.toRows)
private def box12112_27_gram694_run0 : Option (Grid 12) := box12112_27_gram694_run0Rows.map Grid.ofRows
private theorem box12112_27_gram694_run0_eq : (box12112_27_gram693_left.bind (run row12112Orientation.signs 18 0x9183b3729362a8b5a285b873b563b263b372b8329271a8b57283b873b5635382b3728132)) = box12112_27_gram694_run0 := by decide +kernel

private theorem box12112_27_gram694_run : box12112_27_gram693_left.bind (run row12112Orientation.signs 18 0x9183b3729362a8b5a285b873b563b263b372b8329271a8b57283b873b5635382b3728132) = box12112_27_gram694_run0 :=
  box12112_27_gram694_run0_eq

private def box12112_27_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram694_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram694_left : Option (Grid 12) := box12112_27_gram694_leftRows.map Grid.ofRows
private theorem box12112_27_gram694_left_eq : splitChild? row12112Orientation.signs box12112_27_gram694_run0 0 0 2 3 (46802205454293) false = box12112_27_gram694_left := by decide +kernel

private def box12112_27_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram694_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram694_right : Option (Grid 12) := box12112_27_gram694_rightRows.map Grid.ofRows
private theorem box12112_27_gram694_right_eq : splitChild? row12112Orientation.signs box12112_27_gram694_run0 0 0 2 3 (46802205454293) true = box12112_27_gram694_right := by decide +kernel

private def box12112_27_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram694_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_27_gram695_run0 : Option (Grid 12) := box12112_27_gram695_run0Rows.map Grid.ofRows
private theorem box12112_27_gram695_run0_eq : (box12112_27_gram694_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130)) = box12112_27_gram695_run0 := by decide +kernel

private theorem box12112_27_gram695_run : box12112_27_gram694_left.bind (run row12112Orientation.signs 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130) = box12112_27_gram695_run0 :=
  box12112_27_gram695_run0_eq

def box12112_27_gram695 : Tree 12 := .close 15 0xb1a5a1949183b5635382a1825182b37293626532b1328132513292712130
private theorem box12112_27_gram695_checked : box12112_27_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram694_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram695_run (by decide +kernel)

private def box12112_27_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram694_right.bind (run row12112Orientation.signs 8 0xb1a5a19491839362b132813251322130))).map Grid.toRows)
private def box12112_27_gram696_run0 : Option (Grid 12) := box12112_27_gram696_run0Rows.map Grid.ofRows
private theorem box12112_27_gram696_run0_eq : (box12112_27_gram694_right.bind (run row12112Orientation.signs 8 0xb1a5a19491839362b132813251322130)) = box12112_27_gram696_run0 := by decide +kernel

private theorem box12112_27_gram696_run : box12112_27_gram694_right.bind (run row12112Orientation.signs 8 0xb1a5a19491839362b132813251322130) = box12112_27_gram696_run0 :=
  box12112_27_gram696_run0_eq

def box12112_27_gram696 : Tree 12 := .close 8 0xb1a5a19491839362b132813251322130
private theorem box12112_27_gram696_checked : box12112_27_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram694_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram696_run (by decide +kernel)

def box12112_27_gram694 : Tree 12 := .split 18 0x9183b3729362a8b5a285b873b563b263b372b8329271a8b57283b873b5635382b3728132 2 3 (46802205454293) box12112_27_gram695 box12112_27_gram696
private theorem box12112_27_gram694_checked : box12112_27_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram693_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram694_run box12112_27_gram694_left_eq box12112_27_gram694_right_eq box12112_27_gram695_checked box12112_27_gram696_checked

private def box12112_27_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram693_right.bind (run row12112Orientation.signs 18 0x31b6b1a5b563b372a1526532b1325132a2b8b3875386a8b57283b873b563b372b8328632))).map Grid.toRows)
private def box12112_27_gram697_run0 : Option (Grid 12) := box12112_27_gram697_run0Rows.map Grid.ofRows
private theorem box12112_27_gram697_run0_eq : (box12112_27_gram693_right.bind (run row12112Orientation.signs 18 0x31b6b1a5b563b372a1526532b1325132a2b8b3875386a8b57283b873b563b372b8328632)) = box12112_27_gram697_run0 := by decide +kernel

private theorem box12112_27_gram697_run : box12112_27_gram693_right.bind (run row12112Orientation.signs 18 0x31b6b1a5b563b372a1526532b1325132a2b8b3875386a8b57283b873b563b372b8328632) = box12112_27_gram697_run0 :=
  box12112_27_gram697_run0_eq

def box12112_27_gram697 : Tree 12 := .close 18 0x31b6b1a5b563b372a1526532b1325132a2b8b3875386a8b57283b873b563b372b8328632
private theorem box12112_27_gram697_checked : box12112_27_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram693_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram697_run (by decide +kernel)

def box12112_27_gram693 : Tree 12 := .split 17 0xb263b372b2638163b3728673b263b163b37276327283b26372857563768365326132 2 8 (-129890654105475) box12112_27_gram694 box12112_27_gram697
private theorem box12112_27_gram693_checked : box12112_27_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram692_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram693_run box12112_27_gram693_left_eq box12112_27_gram693_right_eq box12112_27_gram694_checked box12112_27_gram697_checked

private def box12112_27_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram692_right.bind (run row12112Orientation.signs 16 0xb873b263b372b2638163b37286328673b263b163b37276327283b26372857563))).map Grid.toRows)
private def box12112_27_gram698_run0 : Option (Grid 12) := box12112_27_gram698_run0Rows.map Grid.ofRows
private theorem box12112_27_gram698_run0_eq : (box12112_27_gram692_right.bind (run row12112Orientation.signs 16 0xb873b263b372b2638163b37286328673b263b163b37276327283b26372857563)) = box12112_27_gram698_run0 := by decide +kernel

private theorem box12112_27_gram698_run : box12112_27_gram692_right.bind (run row12112Orientation.signs 16 0xb873b263b372b2638163b37286328673b263b163b37276327283b26372857563) = box12112_27_gram698_run0 :=
  box12112_27_gram698_run0_eq

private def box12112_27_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram698_run0 0 0 2 8 (-129890654105475) false).map Grid.toRows)
private def box12112_27_gram698_left : Option (Grid 12) := box12112_27_gram698_leftRows.map Grid.ofRows
private theorem box12112_27_gram698_left_eq : splitChild? row12112Orientation.signs box12112_27_gram698_run0 0 0 2 8 (-129890654105475) false = box12112_27_gram698_left := by decide +kernel

private def box12112_27_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram698_run0 0 0 2 8 (-129890654105475) true).map Grid.toRows)
private def box12112_27_gram698_right : Option (Grid 12) := box12112_27_gram698_rightRows.map Grid.ofRows
private theorem box12112_27_gram698_right_eq : splitChild? row12112Orientation.signs box12112_27_gram698_run0 0 0 2 8 (-129890654105475) true = box12112_27_gram698_right := by decide +kernel

private def box12112_27_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram698_left.bind (run row12112Orientation.signs 11 0xa152a253a3b5b563a3b6b372a6326532513292867283))).map Grid.toRows)
private def box12112_27_gram699_run0 : Option (Grid 12) := box12112_27_gram699_run0Rows.map Grid.ofRows
private theorem box12112_27_gram699_run0_eq : (box12112_27_gram698_left.bind (run row12112Orientation.signs 11 0xa152a253a3b5b563a3b6b372a6326532513292867283)) = box12112_27_gram699_run0 := by decide +kernel

private theorem box12112_27_gram699_run : box12112_27_gram698_left.bind (run row12112Orientation.signs 11 0xa152a253a3b5b563a3b6b372a6326532513292867283) = box12112_27_gram699_run0 :=
  box12112_27_gram699_run0_eq

private def box12112_27_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram699_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram699_left : Option (Grid 12) := box12112_27_gram699_leftRows.map Grid.ofRows
private theorem box12112_27_gram699_left_eq : splitChild? row12112Orientation.signs box12112_27_gram699_run0 0 0 2 3 (46802205454293) false = box12112_27_gram699_left := by decide +kernel

private def box12112_27_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram699_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram699_right : Option (Grid 12) := box12112_27_gram699_rightRows.map Grid.ofRows
private theorem box12112_27_gram699_right_eq : splitChild? row12112Orientation.signs box12112_27_gram699_run0 0 0 2 3 (46802205454293) true = box12112_27_gram699_right := by decide +kernel

private def box12112_27_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram699_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130))).map Grid.toRows)
private def box12112_27_gram700_run0 : Option (Grid 12) := box12112_27_gram700_run0Rows.map Grid.ofRows
private theorem box12112_27_gram700_run0_eq : (box12112_27_gram699_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130)) = box12112_27_gram700_run0 := by decide +kernel

private theorem box12112_27_gram700_run : box12112_27_gram699_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382518291626532b1328132613251322130) = box12112_27_gram700_run0 :=
  box12112_27_gram700_run0_eq

def box12112_27_gram700 : Tree 12 := .close 12 0xb1a5a194b5635382518291626532b1328132613251322130
private theorem box12112_27_gram700_checked : box12112_27_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram699_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram700_run (by decide +kernel)

private def box12112_27_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram699_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538251829362b132813251322130))).map Grid.toRows)
private def box12112_27_gram701_run0 : Option (Grid 12) := box12112_27_gram701_run0Rows.map Grid.ofRows
private theorem box12112_27_gram701_run0_eq : (box12112_27_gram699_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538251829362b132813251322130)) = box12112_27_gram701_run0 := by decide +kernel

private theorem box12112_27_gram701_run : box12112_27_gram699_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563538251829362b132813251322130) = box12112_27_gram701_run0 :=
  box12112_27_gram701_run0_eq

def box12112_27_gram701 : Tree 12 := .close 11 0xb1a5a1949183b563538251829362b132813251322130
private theorem box12112_27_gram701_checked : box12112_27_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram699_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram701_run (by decide +kernel)

def box12112_27_gram699 : Tree 12 := .split 11 0xa152a253a3b5b563a3b6b372a6326532513292867283 2 3 (46802205454293) box12112_27_gram700 box12112_27_gram701
private theorem box12112_27_gram699_checked : box12112_27_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram698_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram699_run box12112_27_gram699_left_eq box12112_27_gram699_right_eq box12112_27_gram700_checked box12112_27_gram701_checked

private def box12112_27_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram698_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b563b8328632))).map Grid.toRows)
private def box12112_27_gram702_run0 : Option (Grid 12) := box12112_27_gram702_run0Rows.map Grid.ofRows
private theorem box12112_27_gram702_run0_eq : (box12112_27_gram698_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b563b8328632)) = box12112_27_gram702_run0 := by decide +kernel

private theorem box12112_27_gram702_run : box12112_27_gram698_right.bind (run row12112Orientation.signs 15 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b563b8328632) = box12112_27_gram702_run0 :=
  box12112_27_gram702_run0_eq

def box12112_27_gram702 : Tree 12 := .close 15 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b563b8328632
private theorem box12112_27_gram702_checked : box12112_27_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram698_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram702_run (by decide +kernel)

def box12112_27_gram698 : Tree 12 := .split 16 0xb873b263b372b2638163b37286328673b263b163b37276327283b26372857563 2 8 (-129890654105475) box12112_27_gram699 box12112_27_gram702
private theorem box12112_27_gram698_checked : box12112_27_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram692_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram698_run box12112_27_gram698_left_eq box12112_27_gram698_right_eq box12112_27_gram699_checked box12112_27_gram702_checked

def box12112_27_gram692 : Tree 12 := .split 1 0x2130 3 6 (32307654408944) box12112_27_gram693 box12112_27_gram698
private theorem box12112_27_gram692_checked : box12112_27_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram690_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram692_run box12112_27_gram692_left_eq box12112_27_gram692_right_eq box12112_27_gram693_checked box12112_27_gram698_checked

def box12112_27_gram690 : Tree 12 := .split 1 0x7285 2 3 (40611498548930) box12112_27_gram691 box12112_27_gram692
private theorem box12112_27_gram690_checked : box12112_27_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram662_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram690_run box12112_27_gram690_left_eq box12112_27_gram690_right_eq box12112_27_gram691_checked box12112_27_gram692_checked

def box12112_27_gram662 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-141186272924060) box12112_27_gram663 box12112_27_gram690
theorem box12112_27_gram662_checked : box12112_27_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram661_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram662_run box12112_27_gram662_left_eq box12112_27_gram662_right_eq box12112_27_gram663_checked box12112_27_gram690_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
