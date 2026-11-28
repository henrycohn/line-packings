module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram658_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_18_gram659_run0 : Option (Grid 12) := box12112_18_gram659_run0Rows.map Grid.ofRows
private theorem box12112_18_gram659_run0_eq : (box12112_18_gram658_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_18_gram659_run0 := by decide +kernel

private theorem box12112_18_gram659_run : box12112_18_gram658_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_18_gram659_run0 :=
  box12112_18_gram659_run0_eq

private def box12112_18_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram659_run0 0 0 2 8 (-69312436210029) false).map Grid.toRows)
private def box12112_18_gram659_left : Option (Grid 12) := box12112_18_gram659_leftRows.map Grid.ofRows
private theorem box12112_18_gram659_left_eq : splitChild? row12112Orientation.signs box12112_18_gram659_run0 0 0 2 8 (-69312436210029) false = box12112_18_gram659_left := by decide +kernel

private def box12112_18_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram659_run0 0 0 2 8 (-69312436210029) true).map Grid.toRows)
private def box12112_18_gram659_right : Option (Grid 12) := box12112_18_gram659_rightRows.map Grid.ofRows
private theorem box12112_18_gram659_right_eq : splitChild? row12112Orientation.signs box12112_18_gram659_run0 0 0 2 8 (-69312436210029) true = box12112_18_gram659_right := by decide +kernel

private theorem box12112_18_gram660_run : box12112_18_gram659_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram659_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram659_left

private def box12112_18_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram659_left 0 0 2 3 (55705598872568) false).map Grid.toRows)
private def box12112_18_gram660_left : Option (Grid 12) := box12112_18_gram660_leftRows.map Grid.ofRows
private theorem box12112_18_gram660_left_eq : splitChild? row12112Orientation.signs box12112_18_gram659_left 0 0 2 3 (55705598872568) false = box12112_18_gram660_left := by decide +kernel

private def box12112_18_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram659_left 0 0 2 3 (55705598872568) true).map Grid.toRows)
private def box12112_18_gram660_right : Option (Grid 12) := box12112_18_gram660_rightRows.map Grid.ofRows
private theorem box12112_18_gram660_right_eq : splitChild? row12112Orientation.signs box12112_18_gram659_left 0 0 2 3 (55705598872568) true = box12112_18_gram660_right := by decide +kernel

private def box12112_18_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram660_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_18_gram661_run0 : Option (Grid 12) := box12112_18_gram661_run0Rows.map Grid.ofRows
private theorem box12112_18_gram661_run0_eq : (box12112_18_gram660_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_18_gram661_run0 := by decide +kernel

private theorem box12112_18_gram661_run : box12112_18_gram660_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_18_gram661_run0 :=
  box12112_18_gram661_run0_eq

private def box12112_18_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram661_run0 0 0 3 6 (40573503311110) false).map Grid.toRows)
private def box12112_18_gram661_left : Option (Grid 12) := box12112_18_gram661_leftRows.map Grid.ofRows
private theorem box12112_18_gram661_left_eq : splitChild? row12112Orientation.signs box12112_18_gram661_run0 0 0 3 6 (40573503311110) false = box12112_18_gram661_left := by decide +kernel

private def box12112_18_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram661_run0 0 0 3 6 (40573503311110) true).map Grid.toRows)
private def box12112_18_gram661_right : Option (Grid 12) := box12112_18_gram661_rightRows.map Grid.ofRows
private theorem box12112_18_gram661_right_eq : splitChild? row12112Orientation.signs box12112_18_gram661_run0 0 0 3 6 (40573503311110) true = box12112_18_gram661_right := by decide +kernel

private def box12112_18_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram661_left.bind (run row12112Orientation.signs 26 0x21b7b1a572837183b563b263726381636532813261325132b130213053863286b37676838163b063638260825162863265326132))).map Grid.toRows)
private def box12112_18_gram662_run0 : Option (Grid 12) := box12112_18_gram662_run0Rows.map Grid.ofRows
private theorem box12112_18_gram662_run0_eq : (box12112_18_gram661_left.bind (run row12112Orientation.signs 26 0x21b7b1a572837183b563b263726381636532813261325132b130213053863286b37676838163b063638260825162863265326132)) = box12112_18_gram662_run0 := by decide +kernel

private theorem box12112_18_gram662_run : box12112_18_gram661_left.bind (run row12112Orientation.signs 26 0x21b7b1a572837183b563b263726381636532813261325132b130213053863286b37676838163b063638260825162863265326132) = box12112_18_gram662_run0 :=
  box12112_18_gram662_run0_eq

def box12112_18_gram662 : Tree 12 := .close 26 0x21b7b1a572837183b563b263726381636532813261325132b130213053863286b37676838163b063638260825162863265326132
private theorem box12112_18_gram662_checked : box12112_18_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram661_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram662_run (by decide +kernel)

private def box12112_18_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram661_right.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_18_gram663_run0 : Option (Grid 12) := box12112_18_gram663_run0Rows.map Grid.ofRows
private theorem box12112_18_gram663_run0_eq : (box12112_18_gram661_right.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_18_gram663_run0 := by decide +kernel

private theorem box12112_18_gram663_run : box12112_18_gram661_right.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_18_gram663_run0 :=
  box12112_18_gram663_run0_eq

def box12112_18_gram663 : Tree 12 := .close 3 0x865286326532
private theorem box12112_18_gram663_checked : box12112_18_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram661_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram663_run (by decide +kernel)

def box12112_18_gram661 : Tree 12 := .split 3 0x865265322130 3 6 (40573503311110) box12112_18_gram662 box12112_18_gram663
private theorem box12112_18_gram661_checked : box12112_18_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram660_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram661_run box12112_18_gram661_left_eq box12112_18_gram661_right_eq box12112_18_gram662_checked box12112_18_gram663_checked

private theorem box12112_18_gram664_run : box12112_18_gram660_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram660_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram660_right

private def box12112_18_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram660_right 0 0 3 6 (40573503311110) false).map Grid.toRows)
private def box12112_18_gram664_left : Option (Grid 12) := box12112_18_gram664_leftRows.map Grid.ofRows
private theorem box12112_18_gram664_left_eq : splitChild? row12112Orientation.signs box12112_18_gram660_right 0 0 3 6 (40573503311110) false = box12112_18_gram664_left := by decide +kernel

private def box12112_18_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram660_right 0 0 3 6 (40573503311110) true).map Grid.toRows)
private def box12112_18_gram664_right : Option (Grid 12) := box12112_18_gram664_rightRows.map Grid.ofRows
private theorem box12112_18_gram664_right_eq : splitChild? row12112Orientation.signs box12112_18_gram660_right 0 0 3 6 (40573503311110) true = box12112_18_gram664_right := by decide +kernel

private def box12112_18_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram664_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_18_gram665_run0 : Option (Grid 12) := box12112_18_gram665_run0Rows.map Grid.ofRows
private theorem box12112_18_gram665_run0_eq : (box12112_18_gram664_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_18_gram665_run0 := by decide +kernel

private theorem box12112_18_gram665_run : box12112_18_gram664_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_18_gram665_run0 :=
  box12112_18_gram665_run0_eq

private def box12112_18_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram665_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram665_left : Option (Grid 12) := box12112_18_gram665_leftRows.map Grid.ofRows
private theorem box12112_18_gram665_left_eq : splitChild? row12112Orientation.signs box12112_18_gram665_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram665_left := by decide +kernel

private def box12112_18_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram665_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram665_right : Option (Grid 12) := box12112_18_gram665_rightRows.map Grid.ofRows
private theorem box12112_18_gram665_right_eq : splitChild? row12112Orientation.signs box12112_18_gram665_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram665_right := by decide +kernel

private theorem box12112_18_gram666_run : box12112_18_gram665_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram665_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram665_left

private def box12112_18_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram665_left 0 0 2 3 (71899694877895) false).map Grid.toRows)
private def box12112_18_gram666_left : Option (Grid 12) := box12112_18_gram666_leftRows.map Grid.ofRows
private theorem box12112_18_gram666_left_eq : splitChild? row12112Orientation.signs box12112_18_gram665_left 0 0 2 3 (71899694877895) false = box12112_18_gram666_left := by decide +kernel

private def box12112_18_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram665_left 0 0 2 3 (71899694877895) true).map Grid.toRows)
private def box12112_18_gram666_right : Option (Grid 12) := box12112_18_gram666_rightRows.map Grid.ofRows
private theorem box12112_18_gram666_right_eq : splitChild? row12112Orientation.signs box12112_18_gram665_left 0 0 2 3 (71899694877895) true = box12112_18_gram666_right := by decide +kernel

private def box12112_18_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram666_left.bind (run row12112Orientation.signs 32 0x51baa2b8b387a8b5b873b563b263a152b832b132a2b8b387a8b5b873b563b263b832b387b873b263b8325132b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b3725386b27676837283726386326532813276835382b162865281526532613251322130))).map Grid.toRows)
private def box12112_18_gram667_run0 : Option (Grid 12) := box12112_18_gram667_run0Rows.map Grid.ofRows
private theorem box12112_18_gram667_run0_eq : (box12112_18_gram666_left.bind (run row12112Orientation.signs 32 0x51baa2b8b387a8b5b873b563b263a152b832b132a2b8b387a8b5b873b563b263b832b387b873b263b8325132b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b3725386b27676837283726386326532813276835382b162865281526532613251322130)) = box12112_18_gram667_run0 := by decide +kernel

private def box12112_18_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram667_run0.bind (run row12112Orientation.signs 32 0x51baa2b8b387a8b5b873b563b263a152b832b132a2b8b387a8b5b873b563b263b832b387b873b263b8325132b3875386b873b263b8326532b3875386b873b263b8326532b387))).map Grid.toRows)
private def box12112_18_gram667_run32 : Option (Grid 12) := box12112_18_gram667_run32Rows.map Grid.ofRows
private theorem box12112_18_gram667_run32_eq : (box12112_18_gram667_run0.bind (run row12112Orientation.signs 32 0x51baa2b8b387a8b5b873b563b263a152b832b132a2b8b387a8b5b873b563b263b832b387b873b263b8325132b3875386b873b263b8326532b3875386b873b263b8326532b387)) = box12112_18_gram667_run32 := by decide +kernel

private def box12112_18_gram667_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram667_run32.bind (run row12112Orientation.signs 3 0x51baa2b8b387))).map Grid.toRows)
private def box12112_18_gram667_run64 : Option (Grid 12) := box12112_18_gram667_run64Rows.map Grid.ofRows
private theorem box12112_18_gram667_run64_eq : (box12112_18_gram667_run32.bind (run row12112Orientation.signs 3 0x51baa2b8b387)) = box12112_18_gram667_run64 := by decide +kernel

private theorem box12112_18_gram667_run : box12112_18_gram666_left.bind (run row12112Orientation.signs 67 0x51baa2b8b387a8b5b873b563b263a152b832b132a2b8b387a8b5b873b563b263b832b387b873b263b8325132b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b3725386b27676837283726386326532813276835382b162865281526532613251322130) = box12112_18_gram667_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0x51baa2b8b387a8b5b873b563b263a152b832b132a2b8b387a8b5b873b563b263b832b387b873b263b8325132b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b3725386b27676837283726386326532813276835382b162865281526532613251322130 box12112_18_gram667_run0_eq (run_from_eq row12112Orientation.signs 32 3 0x51baa2b8b387a8b5b873b563b263a152b832b132a2b8b387a8b5b873b563b263b832b387b873b263b8325132b3875386b873b263b8326532b3875386b873b263b8326532b387 box12112_18_gram667_run32_eq (box12112_18_gram667_run64_eq))

private def box12112_18_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram667_run64 0 0 3 6 (28664644672305) false).map Grid.toRows)
private def box12112_18_gram667_left : Option (Grid 12) := box12112_18_gram667_leftRows.map Grid.ofRows
private theorem box12112_18_gram667_left_eq : splitChild? row12112Orientation.signs box12112_18_gram667_run64 0 0 3 6 (28664644672305) false = box12112_18_gram667_left := by decide +kernel

private def box12112_18_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram667_run64 0 0 3 6 (28664644672305) true).map Grid.toRows)
private def box12112_18_gram667_right : Option (Grid 12) := box12112_18_gram667_rightRows.map Grid.ofRows
private theorem box12112_18_gram667_right_eq : splitChild? row12112Orientation.signs box12112_18_gram667_run64 0 0 3 6 (28664644672305) true = box12112_18_gram667_right := by decide +kernel

private def box12112_18_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram667_left.bind (run row12112Orientation.signs 23 0x815281328251325151baa1b5b1a5b5636532b132513251bab3875386b873b863b563b2638163a1526532b1326132))).map Grid.toRows)
private def box12112_18_gram668_run0 : Option (Grid 12) := box12112_18_gram668_run0Rows.map Grid.ofRows
private theorem box12112_18_gram668_run0_eq : (box12112_18_gram667_left.bind (run row12112Orientation.signs 23 0x815281328251325151baa1b5b1a5b5636532b132513251bab3875386b873b863b563b2638163a1526532b1326132)) = box12112_18_gram668_run0 := by decide +kernel

private theorem box12112_18_gram668_run : box12112_18_gram667_left.bind (run row12112Orientation.signs 23 0x815281328251325151baa1b5b1a5b5636532b132513251bab3875386b873b863b563b2638163a1526532b1326132) = box12112_18_gram668_run0 :=
  box12112_18_gram668_run0_eq

def box12112_18_gram668 : Tree 12 := .close 23 0x815281328251325151baa1b5b1a5b5636532b132513251bab3875386b873b863b563b2638163a1526532b1326132
private theorem box12112_18_gram668_checked : box12112_18_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram667_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram668_run (by decide +kernel)

private def box12112_18_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram667_right.bind (run row12112Orientation.signs 20 0xb1a551a4b563a15265325132546151baa2b85386a8b5b1a5b863b563b263a15286326532b1326132))).map Grid.toRows)
private def box12112_18_gram669_run0 : Option (Grid 12) := box12112_18_gram669_run0Rows.map Grid.ofRows
private theorem box12112_18_gram669_run0_eq : (box12112_18_gram667_right.bind (run row12112Orientation.signs 20 0xb1a551a4b563a15265325132546151baa2b85386a8b5b1a5b863b563b263a15286326532b1326132)) = box12112_18_gram669_run0 := by decide +kernel

private theorem box12112_18_gram669_run : box12112_18_gram667_right.bind (run row12112Orientation.signs 20 0xb1a551a4b563a15265325132546151baa2b85386a8b5b1a5b863b563b263a15286326532b1326132) = box12112_18_gram669_run0 :=
  box12112_18_gram669_run0_eq

def box12112_18_gram669 : Tree 12 := .close 20 0xb1a551a4b563a15265325132546151baa2b85386a8b5b1a5b863b563b263a15286326532b1326132
private theorem box12112_18_gram669_checked : box12112_18_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram667_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram669_run (by decide +kernel)

def box12112_18_gram667 : Tree 12 := .split 67 0x51baa2b8b387a8b5b873b563b263a152b832b132a2b8b387a8b5b873b563b263b832b387b873b263b8325132b3875386b873b263b8326532b3875386b873b263b8326532b387b873b263b832b387b263b832b387b873b263b372b832b263b372b263b3725386b27676837283726386326532813276835382b162865281526532613251322130 3 6 (28664644672305) box12112_18_gram668 box12112_18_gram669
private theorem box12112_18_gram667_checked : box12112_18_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram666_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram667_run box12112_18_gram667_left_eq box12112_18_gram667_right_eq box12112_18_gram668_checked box12112_18_gram669_checked

private def box12112_18_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram666_right.bind (run row12112Orientation.signs 9 0x927175217283b16286526132513272302130))).map Grid.toRows)
private def box12112_18_gram670_run0 : Option (Grid 12) := box12112_18_gram670_run0Rows.map Grid.ofRows
private theorem box12112_18_gram670_run0_eq : (box12112_18_gram666_right.bind (run row12112Orientation.signs 9 0x927175217283b16286526132513272302130)) = box12112_18_gram670_run0 := by decide +kernel

private theorem box12112_18_gram670_run : box12112_18_gram666_right.bind (run row12112Orientation.signs 9 0x927175217283b16286526132513272302130) = box12112_18_gram670_run0 :=
  box12112_18_gram670_run0_eq

private def box12112_18_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram670_run0 0 0 3 6 (28664644672305) false).map Grid.toRows)
private def box12112_18_gram670_left : Option (Grid 12) := box12112_18_gram670_leftRows.map Grid.ofRows
private theorem box12112_18_gram670_left_eq : splitChild? row12112Orientation.signs box12112_18_gram670_run0 0 0 3 6 (28664644672305) false = box12112_18_gram670_left := by decide +kernel

private def box12112_18_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram670_run0 0 0 3 6 (28664644672305) true).map Grid.toRows)
private def box12112_18_gram670_right : Option (Grid 12) := box12112_18_gram670_rightRows.map Grid.ofRows
private theorem box12112_18_gram670_right_eq : splitChild? row12112Orientation.signs box12112_18_gram670_run0 0 0 3 6 (28664644672305) true = box12112_18_gram670_right := by decide +kernel

private def box12112_18_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram670_left.bind (run row12112Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box12112_18_gram671_run0 : Option (Grid 12) := box12112_18_gram671_run0Rows.map Grid.ofRows
private theorem box12112_18_gram671_run0_eq : (box12112_18_gram670_left.bind (run row12112Orientation.signs 2 0x90626032)) = box12112_18_gram671_run0 := by decide +kernel

private theorem box12112_18_gram671_run : box12112_18_gram670_left.bind (run row12112Orientation.signs 2 0x90626032) = box12112_18_gram671_run0 :=
  box12112_18_gram671_run0_eq

private def box12112_18_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram671_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram671_left : Option (Grid 12) := box12112_18_gram671_leftRows.map Grid.ofRows
private theorem box12112_18_gram671_left_eq : splitChild? row12112Orientation.signs box12112_18_gram671_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram671_left := by decide +kernel

private def box12112_18_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram671_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram671_right : Option (Grid 12) := box12112_18_gram671_rightRows.map Grid.ofRows
private theorem box12112_18_gram671_right_eq : splitChild? row12112Orientation.signs box12112_18_gram671_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram671_right := by decide +kernel

private def box12112_18_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram671_left.bind (run row12112Orientation.signs 11 0x86909071728591837063936275217683728386328132))).map Grid.toRows)
private def box12112_18_gram672_run0 : Option (Grid 12) := box12112_18_gram672_run0Rows.map Grid.ofRows
private theorem box12112_18_gram672_run0_eq : (box12112_18_gram671_left.bind (run row12112Orientation.signs 11 0x86909071728591837063936275217683728386328132)) = box12112_18_gram672_run0 := by decide +kernel

private theorem box12112_18_gram672_run : box12112_18_gram671_left.bind (run row12112Orientation.signs 11 0x86909071728591837063936275217683728386328132) = box12112_18_gram672_run0 :=
  box12112_18_gram672_run0_eq

private def box12112_18_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram672_run0 0 0 2 3 (79996742880558) false).map Grid.toRows)
private def box12112_18_gram672_left : Option (Grid 12) := box12112_18_gram672_leftRows.map Grid.ofRows
private theorem box12112_18_gram672_left_eq : splitChild? row12112Orientation.signs box12112_18_gram672_run0 0 0 2 3 (79996742880558) false = box12112_18_gram672_left := by decide +kernel

private def box12112_18_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram672_run0 0 0 2 3 (79996742880558) true).map Grid.toRows)
private def box12112_18_gram672_right : Option (Grid 12) := box12112_18_gram672_rightRows.map Grid.ofRows
private theorem box12112_18_gram672_right_eq : splitChild? row12112Orientation.signs box12112_18_gram672_run0 0 0 2 3 (79996742880558) true = box12112_18_gram672_right := by decide +kernel

private def box12112_18_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram672_left.bind (run row12112Orientation.signs 19 0xb1a5a194b5635182b372b1726532813271325132b27676837283918381635382936286322130))).map Grid.toRows)
private def box12112_18_gram673_run0 : Option (Grid 12) := box12112_18_gram673_run0Rows.map Grid.ofRows
private theorem box12112_18_gram673_run0_eq : (box12112_18_gram672_left.bind (run row12112Orientation.signs 19 0xb1a5a194b5635182b372b1726532813271325132b27676837283918381635382936286322130)) = box12112_18_gram673_run0 := by decide +kernel

private theorem box12112_18_gram673_run : box12112_18_gram672_left.bind (run row12112Orientation.signs 19 0xb1a5a194b5635182b372b1726532813271325132b27676837283918381635382936286322130) = box12112_18_gram673_run0 :=
  box12112_18_gram673_run0_eq

def box12112_18_gram673 : Tree 12 := .close 19 0xb1a5a194b5635182b372b1726532813271325132b27676837283918381635382936286322130
private theorem box12112_18_gram673_checked : box12112_18_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram672_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram673_run (by decide +kernel)

private def box12112_18_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram672_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342539362813292712130))).map Grid.toRows)
private def box12112_18_gram674_run0 : Option (Grid 12) := box12112_18_gram674_run0Rows.map Grid.ofRows
private theorem box12112_18_gram674_run0_eq : (box12112_18_gram672_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342539362813292712130)) = box12112_18_gram674_run0 := by decide +kernel

private theorem box12112_18_gram674_run : box12112_18_gram672_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918342539362813292712130) = box12112_18_gram674_run0 :=
  box12112_18_gram674_run0_eq

def box12112_18_gram674 : Tree 12 := .close 12 0x619464304031432143914210918342539362813292712130
private theorem box12112_18_gram674_checked : box12112_18_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram672_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram674_run (by decide +kernel)

def box12112_18_gram672 : Tree 12 := .split 11 0x86909071728591837063936275217683728386328132 2 3 (79996742880558) box12112_18_gram673 box12112_18_gram674
private theorem box12112_18_gram672_checked : box12112_18_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram671_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram672_run box12112_18_gram672_left_eq box12112_18_gram672_right_eq box12112_18_gram673_checked box12112_18_gram674_checked

private def box12112_18_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram671_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251bab1a5b563b372b172a152a285b263b372a8b5b873b863b563b263b3729362b263b372b276a194768372837183658291825182863265328132813072857583538286528032))).map Grid.toRows)
private def box12112_18_gram675_run0 : Option (Grid 12) := box12112_18_gram675_run0Rows.map Grid.ofRows
private theorem box12112_18_gram675_run0_eq : (box12112_18_gram671_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251bab1a5b563b372b172a152a285b263b372a8b5b873b863b563b263b3729362b263b372b276a194768372837183658291825182863265328132813072857583538286528032)) = box12112_18_gram675_run0 := by decide +kernel

private def box12112_18_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram675_run0.bind (run row12112Orientation.signs 7 0xb1a5a1949183815251bab1a5b563))).map Grid.toRows)
private def box12112_18_gram675_run32 : Option (Grid 12) := box12112_18_gram675_run32Rows.map Grid.ofRows
private theorem box12112_18_gram675_run32_eq : (box12112_18_gram675_run0.bind (run row12112Orientation.signs 7 0xb1a5a1949183815251bab1a5b563)) = box12112_18_gram675_run32 := by decide +kernel

private theorem box12112_18_gram675_run : box12112_18_gram671_right.bind (run row12112Orientation.signs 39 0xb1a5a1949183815251bab1a5b563b372b172a152a285b263b372a8b5b873b863b563b263b3729362b263b372b276a194768372837183658291825182863265328132813072857583538286528032) = box12112_18_gram675_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a5a1949183815251bab1a5b563b372b172a152a285b263b372a8b5b873b863b563b263b3729362b263b372b276a194768372837183658291825182863265328132813072857583538286528032 box12112_18_gram675_run0_eq (box12112_18_gram675_run32_eq)

def box12112_18_gram675 : Tree 12 := .close 39 0xb1a5a1949183815251bab1a5b563b372b172a152a285b263b372a8b5b873b863b563b263b3729362b263b372b276a194768372837183658291825182863265328132813072857583538286528032
private theorem box12112_18_gram675_checked : box12112_18_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram671_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram675_run (by decide +kernel)

def box12112_18_gram671 : Tree 12 := .split 2 0x90626032 2 8 (-103808708221116) box12112_18_gram672 box12112_18_gram675
private theorem box12112_18_gram671_checked : box12112_18_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram670_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram671_run box12112_18_gram671_left_eq box12112_18_gram671_right_eq box12112_18_gram672_checked box12112_18_gram675_checked

private def box12112_18_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram670_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_18_gram676_run0 : Option (Grid 12) := box12112_18_gram676_run0Rows.map Grid.ofRows
private theorem box12112_18_gram676_run0_eq : (box12112_18_gram670_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_18_gram676_run0 := by decide +kernel

private theorem box12112_18_gram676_run : box12112_18_gram670_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_18_gram676_run0 :=
  box12112_18_gram676_run0_eq

private def box12112_18_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram676_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram676_left : Option (Grid 12) := box12112_18_gram676_leftRows.map Grid.ofRows
private theorem box12112_18_gram676_left_eq : splitChild? row12112Orientation.signs box12112_18_gram676_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram676_left := by decide +kernel

private def box12112_18_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram676_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram676_right : Option (Grid 12) := box12112_18_gram676_rightRows.map Grid.ofRows
private theorem box12112_18_gram676_right_eq : splitChild? row12112Orientation.signs box12112_18_gram676_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram676_right := by decide +kernel

private def box12112_18_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram676_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_18_gram677_run0 : Option (Grid 12) := box12112_18_gram677_run0Rows.map Grid.ofRows
private theorem box12112_18_gram677_run0_eq : (box12112_18_gram676_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_18_gram677_run0 := by decide +kernel

private theorem box12112_18_gram677_run : box12112_18_gram676_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_18_gram677_run0 :=
  box12112_18_gram677_run0_eq

private def box12112_18_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram677_run0 0 0 2 3 (79996742880558) false).map Grid.toRows)
private def box12112_18_gram677_left : Option (Grid 12) := box12112_18_gram677_leftRows.map Grid.ofRows
private theorem box12112_18_gram677_left_eq : splitChild? row12112Orientation.signs box12112_18_gram677_run0 0 0 2 3 (79996742880558) false = box12112_18_gram677_left := by decide +kernel

private def box12112_18_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram677_run0 0 0 2 3 (79996742880558) true).map Grid.toRows)
private def box12112_18_gram677_right : Option (Grid 12) := box12112_18_gram677_rightRows.map Grid.ofRows
private theorem box12112_18_gram677_right_eq : splitChild? row12112Orientation.signs box12112_18_gram677_run0 0 0 2 3 (79996742880558) true = box12112_18_gram677_right := by decide +kernel

private def box12112_18_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram677_left.bind (run row12112Orientation.signs 20 0x71b6b1a5a194b5635182b372b172763265328132713272839183b263538293628152813261325132))).map Grid.toRows)
private def box12112_18_gram678_run0 : Option (Grid 12) := box12112_18_gram678_run0Rows.map Grid.ofRows
private theorem box12112_18_gram678_run0_eq : (box12112_18_gram677_left.bind (run row12112Orientation.signs 20 0x71b6b1a5a194b5635182b372b172763265328132713272839183b263538293628152813261325132)) = box12112_18_gram678_run0 := by decide +kernel

private theorem box12112_18_gram678_run : box12112_18_gram677_left.bind (run row12112Orientation.signs 20 0x71b6b1a5a194b5635182b372b172763265328132713272839183b263538293628152813261325132) = box12112_18_gram678_run0 :=
  box12112_18_gram678_run0_eq

def box12112_18_gram678 : Tree 12 := .close 20 0x71b6b1a5a194b5635182b372b172763265328132713272839183b263538293628152813261325132
private theorem box12112_18_gram678_checked : box12112_18_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram677_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram678_run (by decide +kernel)

private def box12112_18_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram677_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132603292712130))).map Grid.toRows)
private def box12112_18_gram679_run0 : Option (Grid 12) := box12112_18_gram679_run0Rows.map Grid.ofRows
private theorem box12112_18_gram679_run0_eq : (box12112_18_gram677_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132603292712130)) = box12112_18_gram679_run0 := by decide +kernel

private theorem box12112_18_gram679_run : box12112_18_gram677_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132603292712130) = box12112_18_gram679_run0 :=
  box12112_18_gram679_run0_eq

def box12112_18_gram679 : Tree 12 := .close 12 0x619464304031432143914210918393628132603292712130
private theorem box12112_18_gram679_checked : box12112_18_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram677_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram679_run (by decide +kernel)

def box12112_18_gram677 : Tree 12 := .split 3 0x728575217283 2 3 (79996742880558) box12112_18_gram678 box12112_18_gram679
private theorem box12112_18_gram677_checked : box12112_18_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram676_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram677_run box12112_18_gram677_left_eq box12112_18_gram677_right_eq box12112_18_gram678_checked box12112_18_gram679_checked

private def box12112_18_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram676_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152b132a2b15461a25151bab1a5b563b263b372a152a2b1b1a5b563b263b372b172b263b372b276a19476837283718365829182518286328132813072857583538286528032))).map Grid.toRows)
private def box12112_18_gram680_run0 : Option (Grid 12) := box12112_18_gram680_run0Rows.map Grid.ofRows
private theorem box12112_18_gram680_run0_eq : (box12112_18_gram676_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152b132a2b15461a25151bab1a5b563b263b372a152a2b1b1a5b563b263b372b172b263b372b276a19476837283718365829182518286328132813072857583538286528032)) = box12112_18_gram680_run0 := by decide +kernel

private def box12112_18_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram680_run0.bind (run row12112Orientation.signs 5 0x51a4a1b2a152b132a2b1))).map Grid.toRows)
private def box12112_18_gram680_run32 : Option (Grid 12) := box12112_18_gram680_run32Rows.map Grid.ofRows
private theorem box12112_18_gram680_run32_eq : (box12112_18_gram680_run0.bind (run row12112Orientation.signs 5 0x51a4a1b2a152b132a2b1)) = box12112_18_gram680_run32 := by decide +kernel

private theorem box12112_18_gram680_run : box12112_18_gram676_right.bind (run row12112Orientation.signs 37 0x51a4a1b2a152b132a2b15461a25151bab1a5b563b263b372a152a2b1b1a5b563b263b372b172b263b372b276a19476837283718365829182518286328132813072857583538286528032) = box12112_18_gram680_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51a4a1b2a152b132a2b15461a25151bab1a5b563b263b372a152a2b1b1a5b563b263b372b172b263b372b276a19476837283718365829182518286328132813072857583538286528032 box12112_18_gram680_run0_eq (box12112_18_gram680_run32_eq)

def box12112_18_gram680 : Tree 12 := .close 37 0x51a4a1b2a152b132a2b15461a25151bab1a5b563b263b372a152a2b1b1a5b563b263b372b172b263b372b276a19476837283718365829182518286328132813072857583538286528032
private theorem box12112_18_gram680_checked : box12112_18_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram676_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram680_run (by decide +kernel)

def box12112_18_gram676 : Tree 12 := .split 1 0x6532 2 8 (-103808708221116) box12112_18_gram677 box12112_18_gram680
private theorem box12112_18_gram676_checked : box12112_18_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram670_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram676_run box12112_18_gram676_left_eq box12112_18_gram676_right_eq box12112_18_gram677_checked box12112_18_gram680_checked

def box12112_18_gram670 : Tree 12 := .split 9 0x927175217283b16286526132513272302130 3 6 (28664644672305) box12112_18_gram671 box12112_18_gram676
private theorem box12112_18_gram670_checked : box12112_18_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram666_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram670_run box12112_18_gram670_left_eq box12112_18_gram670_right_eq box12112_18_gram671_checked box12112_18_gram676_checked

def box12112_18_gram666 : Tree 12 := .split 0 0x0 2 3 (71899694877895) box12112_18_gram667 box12112_18_gram670
private theorem box12112_18_gram666_checked : box12112_18_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram665_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram666_run box12112_18_gram666_left_eq box12112_18_gram666_right_eq box12112_18_gram667_checked box12112_18_gram670_checked

private def box12112_18_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram665_right.bind (run row12112Orientation.signs 3 0x428576838652))).map Grid.toRows)
private def box12112_18_gram681_run0 : Option (Grid 12) := box12112_18_gram681_run0Rows.map Grid.ofRows
private theorem box12112_18_gram681_run0_eq : (box12112_18_gram665_right.bind (run row12112Orientation.signs 3 0x428576838652)) = box12112_18_gram681_run0 := by decide +kernel

private theorem box12112_18_gram681_run : box12112_18_gram665_right.bind (run row12112Orientation.signs 3 0x428576838652) = box12112_18_gram681_run0 :=
  box12112_18_gram681_run0_eq

private def box12112_18_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram681_run0 0 0 2 3 (71899694877895) false).map Grid.toRows)
private def box12112_18_gram681_left : Option (Grid 12) := box12112_18_gram681_leftRows.map Grid.ofRows
private theorem box12112_18_gram681_left_eq : splitChild? row12112Orientation.signs box12112_18_gram681_run0 0 0 2 3 (71899694877895) false = box12112_18_gram681_left := by decide +kernel

private def box12112_18_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram681_run0 0 0 2 3 (71899694877895) true).map Grid.toRows)
private def box12112_18_gram681_right : Option (Grid 12) := box12112_18_gram681_rightRows.map Grid.ofRows
private theorem box12112_18_gram681_right_eq : splitChild? row12112Orientation.signs box12112_18_gram681_run0 0 0 2 3 (71899694877895) true = box12112_18_gram681_right := by decide +kernel

private def box12112_18_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram681_left.bind (run row12112Orientation.signs 2 0x83628632))).map Grid.toRows)
private def box12112_18_gram682_run0 : Option (Grid 12) := box12112_18_gram682_run0Rows.map Grid.ofRows
private theorem box12112_18_gram682_run0_eq : (box12112_18_gram681_left.bind (run row12112Orientation.signs 2 0x83628632)) = box12112_18_gram682_run0 := by decide +kernel

private theorem box12112_18_gram682_run : box12112_18_gram681_left.bind (run row12112Orientation.signs 2 0x83628632) = box12112_18_gram682_run0 :=
  box12112_18_gram682_run0_eq

def box12112_18_gram682 : Tree 12 := .close 2 0x83628632
private theorem box12112_18_gram682_checked : box12112_18_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram681_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram682_run (by decide +kernel)

private def box12112_18_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram681_right.bind (run row12112Orientation.signs 32 0xb142b432b1324231432143104210b387b873b26343b2408142514031b38754969586b873b863b263806343b265324251b387549695865386b873b863b26365325132b3875386b873b863b37265325386b276768372837263b16286326532813261322130))).map Grid.toRows)
private def box12112_18_gram683_run0 : Option (Grid 12) := box12112_18_gram683_run0Rows.map Grid.ofRows
private theorem box12112_18_gram683_run0_eq : (box12112_18_gram681_right.bind (run row12112Orientation.signs 32 0xb142b432b1324231432143104210b387b873b26343b2408142514031b38754969586b873b863b263806343b265324251b387549695865386b873b863b26365325132b3875386b873b863b37265325386b276768372837263b16286326532813261322130)) = box12112_18_gram683_run0 := by decide +kernel

private def box12112_18_gram683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram683_run0.bind (run row12112Orientation.signs 18 0xb142b432b1324231432143104210b387b873b26343b2408142514031b38754969586b873))).map Grid.toRows)
private def box12112_18_gram683_run32 : Option (Grid 12) := box12112_18_gram683_run32Rows.map Grid.ofRows
private theorem box12112_18_gram683_run32_eq : (box12112_18_gram683_run0.bind (run row12112Orientation.signs 18 0xb142b432b1324231432143104210b387b873b26343b2408142514031b38754969586b873)) = box12112_18_gram683_run32 := by decide +kernel

private theorem box12112_18_gram683_run : box12112_18_gram681_right.bind (run row12112Orientation.signs 50 0xb142b432b1324231432143104210b387b873b26343b2408142514031b38754969586b873b863b263806343b265324251b387549695865386b873b863b26365325132b3875386b873b863b37265325386b276768372837263b16286326532813261322130) = box12112_18_gram683_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xb142b432b1324231432143104210b387b873b26343b2408142514031b38754969586b873b863b263806343b265324251b387549695865386b873b863b26365325132b3875386b873b863b37265325386b276768372837263b16286326532813261322130 box12112_18_gram683_run0_eq (box12112_18_gram683_run32_eq)

def box12112_18_gram683 : Tree 12 := .close 50 0xb142b432b1324231432143104210b387b873b26343b2408142514031b38754969586b873b863b263806343b265324251b387549695865386b873b863b26365325132b3875386b873b863b37265325386b276768372837263b16286326532813261322130
private theorem box12112_18_gram683_checked : box12112_18_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram681_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram683_run (by decide +kernel)

def box12112_18_gram681 : Tree 12 := .split 3 0x428576838652 2 3 (71899694877895) box12112_18_gram682 box12112_18_gram683
private theorem box12112_18_gram681_checked : box12112_18_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram665_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram681_run box12112_18_gram681_left_eq box12112_18_gram681_right_eq box12112_18_gram682_checked box12112_18_gram683_checked

def box12112_18_gram665 : Tree 12 := .split 4 0x5120506365326032 2 8 (-92309950884087) box12112_18_gram666 box12112_18_gram681
private theorem box12112_18_gram665_checked : box12112_18_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram664_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram665_run box12112_18_gram665_left_eq box12112_18_gram665_right_eq box12112_18_gram666_checked box12112_18_gram681_checked

private def box12112_18_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram664_right.bind (run row12112Orientation.signs 6 0x726351207683506365326032))).map Grid.toRows)
private def box12112_18_gram684_run0 : Option (Grid 12) := box12112_18_gram684_run0Rows.map Grid.ofRows
private theorem box12112_18_gram684_run0_eq : (box12112_18_gram664_right.bind (run row12112Orientation.signs 6 0x726351207683506365326032)) = box12112_18_gram684_run0 := by decide +kernel

private theorem box12112_18_gram684_run : box12112_18_gram664_right.bind (run row12112Orientation.signs 6 0x726351207683506365326032) = box12112_18_gram684_run0 :=
  box12112_18_gram684_run0_eq

private def box12112_18_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram684_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram684_left : Option (Grid 12) := box12112_18_gram684_leftRows.map Grid.ofRows
private theorem box12112_18_gram684_left_eq : splitChild? row12112Orientation.signs box12112_18_gram684_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram684_left := by decide +kernel

private def box12112_18_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram684_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram684_right : Option (Grid 12) := box12112_18_gram684_rightRows.map Grid.ofRows
private theorem box12112_18_gram684_right_eq : splitChild? row12112Orientation.signs box12112_18_gram684_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram684_right := by decide +kernel

private theorem box12112_18_gram685_run : box12112_18_gram684_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram684_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram684_left

private def box12112_18_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram684_left 0 0 2 3 (71899694877895) false).map Grid.toRows)
private def box12112_18_gram685_left : Option (Grid 12) := box12112_18_gram685_leftRows.map Grid.ofRows
private theorem box12112_18_gram685_left_eq : splitChild? row12112Orientation.signs box12112_18_gram684_left 0 0 2 3 (71899694877895) false = box12112_18_gram685_left := by decide +kernel

private def box12112_18_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram684_left 0 0 2 3 (71899694877895) true).map Grid.toRows)
private def box12112_18_gram685_right : Option (Grid 12) := box12112_18_gram685_rightRows.map Grid.ofRows
private theorem box12112_18_gram685_right_eq : splitChild? row12112Orientation.signs box12112_18_gram684_left 0 0 2 3 (71899694877895) true = box12112_18_gram685_right := by decide +kernel

private def box12112_18_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram685_left.bind (run row12112Orientation.signs 32 0xb273b263b372b321b1a5b563b263b372b1726532713251325386a194b2637263b3729162653261325386928676837283b2637263638286327683b1628652653261322130))).map Grid.toRows)
private def box12112_18_gram686_run0 : Option (Grid 12) := box12112_18_gram686_run0Rows.map Grid.ofRows
private theorem box12112_18_gram686_run0_eq : (box12112_18_gram685_left.bind (run row12112Orientation.signs 32 0xb273b263b372b321b1a5b563b263b372b1726532713251325386a194b2637263b3729162653261325386928676837283b2637263638286327683b1628652653261322130)) = box12112_18_gram686_run0 := by decide +kernel

private def box12112_18_gram686_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram686_run0.bind (run row12112Orientation.signs 2 0xb273b263))).map Grid.toRows)
private def box12112_18_gram686_run32 : Option (Grid 12) := box12112_18_gram686_run32Rows.map Grid.ofRows
private theorem box12112_18_gram686_run32_eq : (box12112_18_gram686_run0.bind (run row12112Orientation.signs 2 0xb273b263)) = box12112_18_gram686_run32 := by decide +kernel

private theorem box12112_18_gram686_run : box12112_18_gram685_left.bind (run row12112Orientation.signs 34 0xb273b263b372b321b1a5b563b263b372b1726532713251325386a194b2637263b3729162653261325386928676837283b2637263638286327683b1628652653261322130) = box12112_18_gram686_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb273b263b372b321b1a5b563b263b372b1726532713251325386a194b2637263b3729162653261325386928676837283b2637263638286327683b1628652653261322130 box12112_18_gram686_run0_eq (box12112_18_gram686_run32_eq)

def box12112_18_gram686 : Tree 12 := .close 34 0xb273b263b372b321b1a5b563b263b372b1726532713251325386a194b2637263b3729162653261325386928676837283b2637263638286327683b1628652653261322130
private theorem box12112_18_gram686_checked : box12112_18_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram685_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram686_run (by decide +kernel)

private def box12112_18_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram685_right.bind (run row12112Orientation.signs 6 0x91639362b162613292712130))).map Grid.toRows)
private def box12112_18_gram687_run0 : Option (Grid 12) := box12112_18_gram687_run0Rows.map Grid.ofRows
private theorem box12112_18_gram687_run0_eq : (box12112_18_gram685_right.bind (run row12112Orientation.signs 6 0x91639362b162613292712130)) = box12112_18_gram687_run0 := by decide +kernel

private theorem box12112_18_gram687_run : box12112_18_gram685_right.bind (run row12112Orientation.signs 6 0x91639362b162613292712130) = box12112_18_gram687_run0 :=
  box12112_18_gram687_run0_eq

private def box12112_18_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram687_run0 0 0 3 6 (52482361949914) false).map Grid.toRows)
private def box12112_18_gram687_left : Option (Grid 12) := box12112_18_gram687_leftRows.map Grid.ofRows
private theorem box12112_18_gram687_left_eq : splitChild? row12112Orientation.signs box12112_18_gram687_run0 0 0 3 6 (52482361949914) false = box12112_18_gram687_left := by decide +kernel

private def box12112_18_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram687_run0 0 0 3 6 (52482361949914) true).map Grid.toRows)
private def box12112_18_gram687_right : Option (Grid 12) := box12112_18_gram687_rightRows.map Grid.ofRows
private theorem box12112_18_gram687_right_eq : splitChild? row12112Orientation.signs box12112_18_gram687_run0 0 0 3 6 (52482361949914) true = box12112_18_gram687_right := by decide +kernel

private def box12112_18_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram687_left.bind (run row12112Orientation.signs 6 0x728575637683b26381636132))).map Grid.toRows)
private def box12112_18_gram688_run0 : Option (Grid 12) := box12112_18_gram688_run0Rows.map Grid.ofRows
private theorem box12112_18_gram688_run0_eq : (box12112_18_gram687_left.bind (run row12112Orientation.signs 6 0x728575637683b26381636132)) = box12112_18_gram688_run0 := by decide +kernel

private theorem box12112_18_gram688_run : box12112_18_gram687_left.bind (run row12112Orientation.signs 6 0x728575637683b26381636132) = box12112_18_gram688_run0 :=
  box12112_18_gram688_run0_eq

private def box12112_18_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram688_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram688_left : Option (Grid 12) := box12112_18_gram688_leftRows.map Grid.ofRows
private theorem box12112_18_gram688_left_eq : splitChild? row12112Orientation.signs box12112_18_gram688_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram688_left := by decide +kernel

private def box12112_18_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram688_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram688_right : Option (Grid 12) := box12112_18_gram688_rightRows.map Grid.ofRows
private theorem box12112_18_gram688_right_eq : splitChild? row12112Orientation.signs box12112_18_gram688_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram688_right := by decide +kernel

private theorem box12112_18_gram689_run : box12112_18_gram688_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram688_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram688_left

private def box12112_18_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram688_left 0 0 2 3 (79996742880558) false).map Grid.toRows)
private def box12112_18_gram689_left : Option (Grid 12) := box12112_18_gram689_leftRows.map Grid.ofRows
private theorem box12112_18_gram689_left_eq : splitChild? row12112Orientation.signs box12112_18_gram688_left 0 0 2 3 (79996742880558) false = box12112_18_gram689_left := by decide +kernel

private def box12112_18_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram688_left 0 0 2 3 (79996742880558) true).map Grid.toRows)
private def box12112_18_gram689_right : Option (Grid 12) := box12112_18_gram689_rightRows.map Grid.ofRows
private theorem box12112_18_gram689_right_eq : splitChild? row12112Orientation.signs box12112_18_gram688_left 0 0 2 3 (79996742880558) true = box12112_18_gram689_right := by decide +kernel

private def box12112_18_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram689_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b1726532713251327283b2635382916261322130))).map Grid.toRows)
private def box12112_18_gram690_run0 : Option (Grid 12) := box12112_18_gram690_run0Rows.map Grid.ofRows
private theorem box12112_18_gram690_run0_eq : (box12112_18_gram689_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b1726532713251327283b2635382916261322130)) = box12112_18_gram690_run0 := by decide +kernel

private theorem box12112_18_gram690_run : box12112_18_gram689_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b1726532713251327283b2635382916261322130) = box12112_18_gram690_run0 :=
  box12112_18_gram690_run0_eq

def box12112_18_gram690 : Tree 12 := .close 14 0xb1a5a194b563b372b1726532713251327283b2635382916261322130
private theorem box12112_18_gram690_checked : box12112_18_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram689_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram690_run (by decide +kernel)

private def box12112_18_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram689_right.bind (run row12112Orientation.signs 13 0x6194643040314321425343914210918393628132603292712130))).map Grid.toRows)
private def box12112_18_gram691_run0 : Option (Grid 12) := box12112_18_gram691_run0Rows.map Grid.ofRows
private theorem box12112_18_gram691_run0_eq : (box12112_18_gram689_right.bind (run row12112Orientation.signs 13 0x6194643040314321425343914210918393628132603292712130)) = box12112_18_gram691_run0 := by decide +kernel

private theorem box12112_18_gram691_run : box12112_18_gram689_right.bind (run row12112Orientation.signs 13 0x6194643040314321425343914210918393628132603292712130) = box12112_18_gram691_run0 :=
  box12112_18_gram691_run0_eq

def box12112_18_gram691 : Tree 12 := .close 13 0x6194643040314321425343914210918393628132603292712130
private theorem box12112_18_gram691_checked : box12112_18_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram689_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram691_run (by decide +kernel)

def box12112_18_gram689 : Tree 12 := .split 0 0x0 2 3 (79996742880558) box12112_18_gram690 box12112_18_gram691
private theorem box12112_18_gram689_checked : box12112_18_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram688_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram689_run box12112_18_gram689_left_eq box12112_18_gram689_right_eq box12112_18_gram690_checked box12112_18_gram691_checked

private def box12112_18_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram688_right.bind (run row12112Orientation.signs 25 0xb273b263b372b321b1a5b563b263b372b17265325386a194b26391825182b372863265328132513281307283538286528032))).map Grid.toRows)
private def box12112_18_gram692_run0 : Option (Grid 12) := box12112_18_gram692_run0Rows.map Grid.ofRows
private theorem box12112_18_gram692_run0_eq : (box12112_18_gram688_right.bind (run row12112Orientation.signs 25 0xb273b263b372b321b1a5b563b263b372b17265325386a194b26391825182b372863265328132513281307283538286528032)) = box12112_18_gram692_run0 := by decide +kernel

private theorem box12112_18_gram692_run : box12112_18_gram688_right.bind (run row12112Orientation.signs 25 0xb273b263b372b321b1a5b563b263b372b17265325386a194b26391825182b372863265328132513281307283538286528032) = box12112_18_gram692_run0 :=
  box12112_18_gram692_run0_eq

def box12112_18_gram692 : Tree 12 := .close 25 0xb273b263b372b321b1a5b563b263b372b17265325386a194b26391825182b372863265328132513281307283538286528032
private theorem box12112_18_gram692_checked : box12112_18_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram688_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram692_run (by decide +kernel)

def box12112_18_gram688 : Tree 12 := .split 6 0x728575637683b26381636132 2 8 (-103808708221116) box12112_18_gram689 box12112_18_gram692
private theorem box12112_18_gram688_checked : box12112_18_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram687_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram688_run box12112_18_gram688_left_eq box12112_18_gram688_right_eq box12112_18_gram689_checked box12112_18_gram692_checked

private def box12112_18_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram687_right.bind (run row12112Orientation.signs 8 0x7285a1947563b2637263916265326132))).map Grid.toRows)
private def box12112_18_gram693_run0 : Option (Grid 12) := box12112_18_gram693_run0Rows.map Grid.ofRows
private theorem box12112_18_gram693_run0_eq : (box12112_18_gram687_right.bind (run row12112Orientation.signs 8 0x7285a1947563b2637263916265326132)) = box12112_18_gram693_run0 := by decide +kernel

private theorem box12112_18_gram693_run : box12112_18_gram687_right.bind (run row12112Orientation.signs 8 0x7285a1947563b2637263916265326132) = box12112_18_gram693_run0 :=
  box12112_18_gram693_run0_eq

private def box12112_18_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram693_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram693_left : Option (Grid 12) := box12112_18_gram693_leftRows.map Grid.ofRows
private theorem box12112_18_gram693_left_eq : splitChild? row12112Orientation.signs box12112_18_gram693_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram693_left := by decide +kernel

private def box12112_18_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram693_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram693_right : Option (Grid 12) := box12112_18_gram693_rightRows.map Grid.ofRows
private theorem box12112_18_gram693_right_eq : splitChild? row12112Orientation.signs box12112_18_gram693_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram693_right := by decide +kernel

private theorem box12112_18_gram694_run : box12112_18_gram693_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram693_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram693_left

private def box12112_18_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram693_left 0 0 2 3 (79996742880558) false).map Grid.toRows)
private def box12112_18_gram694_left : Option (Grid 12) := box12112_18_gram694_leftRows.map Grid.ofRows
private theorem box12112_18_gram694_left_eq : splitChild? row12112Orientation.signs box12112_18_gram693_left 0 0 2 3 (79996742880558) false = box12112_18_gram694_left := by decide +kernel

private def box12112_18_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram693_left 0 0 2 3 (79996742880558) true).map Grid.toRows)
private def box12112_18_gram694_right : Option (Grid 12) := box12112_18_gram694_rightRows.map Grid.ofRows
private theorem box12112_18_gram694_right_eq : splitChild? row12112Orientation.signs box12112_18_gram693_left 0 0 2 3 (79996742880558) true = box12112_18_gram694_right := by decide +kernel

private def box12112_18_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram694_left.bind (run row12112Orientation.signs 12 0xb1a5b563b372b172653271325132a1947283538291626132))).map Grid.toRows)
private def box12112_18_gram695_run0 : Option (Grid 12) := box12112_18_gram695_run0Rows.map Grid.ofRows
private theorem box12112_18_gram695_run0_eq : (box12112_18_gram694_left.bind (run row12112Orientation.signs 12 0xb1a5b563b372b172653271325132a1947283538291626132)) = box12112_18_gram695_run0 := by decide +kernel

private theorem box12112_18_gram695_run : box12112_18_gram694_left.bind (run row12112Orientation.signs 12 0xb1a5b563b372b172653271325132a1947283538291626132) = box12112_18_gram695_run0 :=
  box12112_18_gram695_run0_eq

def box12112_18_gram695 : Tree 12 := .close 12 0xb1a5b563b372b172653271325132a1947283538291626132
private theorem box12112_18_gram695_checked : box12112_18_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram694_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram695_run (by decide +kernel)

private def box12112_18_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram694_right.bind (run row12112Orientation.signs 12 0x619464304031432142534391421093629162613260322130))).map Grid.toRows)
private def box12112_18_gram696_run0 : Option (Grid 12) := box12112_18_gram696_run0Rows.map Grid.ofRows
private theorem box12112_18_gram696_run0_eq : (box12112_18_gram694_right.bind (run row12112Orientation.signs 12 0x619464304031432142534391421093629162613260322130)) = box12112_18_gram696_run0 := by decide +kernel

private theorem box12112_18_gram696_run : box12112_18_gram694_right.bind (run row12112Orientation.signs 12 0x619464304031432142534391421093629162613260322130) = box12112_18_gram696_run0 :=
  box12112_18_gram696_run0_eq

def box12112_18_gram696 : Tree 12 := .close 12 0x619464304031432142534391421093629162613260322130
private theorem box12112_18_gram696_checked : box12112_18_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram694_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram696_run (by decide +kernel)

def box12112_18_gram694 : Tree 12 := .split 0 0x0 2 3 (79996742880558) box12112_18_gram695 box12112_18_gram696
private theorem box12112_18_gram694_checked : box12112_18_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram693_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram694_run box12112_18_gram694_left_eq box12112_18_gram694_right_eq box12112_18_gram695_checked box12112_18_gram696_checked

private def box12112_18_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram693_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b26365825182b372b17265328132713251328130728353828032))).map Grid.toRows)
private def box12112_18_gram697_run0 : Option (Grid 12) := box12112_18_gram697_run0Rows.map Grid.ofRows
private theorem box12112_18_gram697_run0_eq : (box12112_18_gram693_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b26365825182b372b17265328132713251328130728353828032)) = box12112_18_gram697_run0 := by decide +kernel

private theorem box12112_18_gram697_run : box12112_18_gram693_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b26365825182b372b17265328132713251328130728353828032) = box12112_18_gram697_run0 :=
  box12112_18_gram697_run0_eq

def box12112_18_gram697 : Tree 12 := .close 16 0x21b7b1a5b563b26365825182b372b17265328132713251328130728353828032
private theorem box12112_18_gram697_checked : box12112_18_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram693_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram697_run (by decide +kernel)

def box12112_18_gram693 : Tree 12 := .split 8 0x7285a1947563b2637263916265326132 2 8 (-103808708221116) box12112_18_gram694 box12112_18_gram697
private theorem box12112_18_gram693_checked : box12112_18_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram687_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram693_run box12112_18_gram693_left_eq box12112_18_gram693_right_eq box12112_18_gram694_checked box12112_18_gram697_checked

def box12112_18_gram687 : Tree 12 := .split 6 0x91639362b162613292712130 3 6 (52482361949914) box12112_18_gram688 box12112_18_gram693
private theorem box12112_18_gram687_checked : box12112_18_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram685_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram687_run box12112_18_gram687_left_eq box12112_18_gram687_right_eq box12112_18_gram688_checked box12112_18_gram693_checked

def box12112_18_gram685 : Tree 12 := .split 0 0x0 2 3 (71899694877895) box12112_18_gram686 box12112_18_gram687
private theorem box12112_18_gram685_checked : box12112_18_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram684_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram685_run box12112_18_gram685_left_eq box12112_18_gram685_right_eq box12112_18_gram686_checked box12112_18_gram687_checked

private def box12112_18_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram684_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_18_gram698_run0 : Option (Grid 12) := box12112_18_gram698_run0Rows.map Grid.ofRows
private theorem box12112_18_gram698_run0_eq : (box12112_18_gram684_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_18_gram698_run0 := by decide +kernel

private theorem box12112_18_gram698_run : box12112_18_gram684_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_18_gram698_run0 :=
  box12112_18_gram698_run0_eq

private def box12112_18_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram698_run0 0 0 2 3 (71899694877895) false).map Grid.toRows)
private def box12112_18_gram698_left : Option (Grid 12) := box12112_18_gram698_leftRows.map Grid.ofRows
private theorem box12112_18_gram698_left_eq : splitChild? row12112Orientation.signs box12112_18_gram698_run0 0 0 2 3 (71899694877895) false = box12112_18_gram698_left := by decide +kernel

private def box12112_18_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram698_run0 0 0 2 3 (71899694877895) true).map Grid.toRows)
private def box12112_18_gram698_right : Option (Grid 12) := box12112_18_gram698_rightRows.map Grid.ofRows
private theorem box12112_18_gram698_right_eq : splitChild? row12112Orientation.signs box12112_18_gram698_run0 0 0 2 3 (71899694877895) true = box12112_18_gram698_right := by decide +kernel

private def box12112_18_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram698_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_18_gram699_run0 : Option (Grid 12) := box12112_18_gram699_run0Rows.map Grid.ofRows
private theorem box12112_18_gram699_run0_eq : (box12112_18_gram698_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_18_gram699_run0 := by decide +kernel

private theorem box12112_18_gram699_run : box12112_18_gram698_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_18_gram699_run0 :=
  box12112_18_gram699_run0_eq

def box12112_18_gram699 : Tree 12 := .close 1 0x8632
private theorem box12112_18_gram699_checked : box12112_18_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram698_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram699_run (by decide +kernel)

private def box12112_18_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram698_right.bind (run row12112Orientation.signs 21 0x543243814281846154614251213064985498958632865186846561838163658263826182863281322130))).map Grid.toRows)
private def box12112_18_gram700_run0 : Option (Grid 12) := box12112_18_gram700_run0Rows.map Grid.ofRows
private theorem box12112_18_gram700_run0_eq : (box12112_18_gram698_right.bind (run row12112Orientation.signs 21 0x543243814281846154614251213064985498958632865186846561838163658263826182863281322130)) = box12112_18_gram700_run0 := by decide +kernel

private theorem box12112_18_gram700_run : box12112_18_gram698_right.bind (run row12112Orientation.signs 21 0x543243814281846154614251213064985498958632865186846561838163658263826182863281322130) = box12112_18_gram700_run0 :=
  box12112_18_gram700_run0_eq

def box12112_18_gram700 : Tree 12 := .close 21 0x543243814281846154614251213064985498958632865186846561838163658263826182863281322130
private theorem box12112_18_gram700_checked : box12112_18_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram698_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram700_run (by decide +kernel)

def box12112_18_gram698 : Tree 12 := .split 1 0x8652 2 3 (71899694877895) box12112_18_gram699 box12112_18_gram700
private theorem box12112_18_gram698_checked : box12112_18_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram684_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram698_run box12112_18_gram698_left_eq box12112_18_gram698_right_eq box12112_18_gram699_checked box12112_18_gram700_checked

def box12112_18_gram684 : Tree 12 := .split 6 0x726351207683506365326032 2 8 (-92309950884087) box12112_18_gram685 box12112_18_gram698
private theorem box12112_18_gram684_checked : box12112_18_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram664_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram684_run box12112_18_gram684_left_eq box12112_18_gram684_right_eq box12112_18_gram685_checked box12112_18_gram698_checked

def box12112_18_gram664 : Tree 12 := .split 0 0x0 3 6 (40573503311110) box12112_18_gram665 box12112_18_gram684
private theorem box12112_18_gram664_checked : box12112_18_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram660_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram664_run box12112_18_gram664_left_eq box12112_18_gram664_right_eq box12112_18_gram665_checked box12112_18_gram684_checked

def box12112_18_gram660 : Tree 12 := .split 0 0x0 2 3 (55705598872568) box12112_18_gram661 box12112_18_gram664
private theorem box12112_18_gram660_checked : box12112_18_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram659_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram660_run box12112_18_gram660_left_eq box12112_18_gram660_right_eq box12112_18_gram661_checked box12112_18_gram664_checked

private def box12112_18_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram659_right.bind (run row12112Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12112_18_gram701_run0 : Option (Grid 12) := box12112_18_gram701_run0Rows.map Grid.ofRows
private theorem box12112_18_gram701_run0_eq : (box12112_18_gram659_right.bind (run row12112Orientation.signs 2 0x65828632)) = box12112_18_gram701_run0 := by decide +kernel

private theorem box12112_18_gram701_run : box12112_18_gram659_right.bind (run row12112Orientation.signs 2 0x65828632) = box12112_18_gram701_run0 :=
  box12112_18_gram701_run0_eq

private def box12112_18_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram701_run0 0 0 2 3 (55705598872568) false).map Grid.toRows)
private def box12112_18_gram701_left : Option (Grid 12) := box12112_18_gram701_leftRows.map Grid.ofRows
private theorem box12112_18_gram701_left_eq : splitChild? row12112Orientation.signs box12112_18_gram701_run0 0 0 2 3 (55705598872568) false = box12112_18_gram701_left := by decide +kernel

private def box12112_18_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram701_run0 0 0 2 3 (55705598872568) true).map Grid.toRows)
private def box12112_18_gram701_right : Option (Grid 12) := box12112_18_gram701_rightRows.map Grid.ofRows
private theorem box12112_18_gram701_right_eq : splitChild? row12112Orientation.signs box12112_18_gram701_run0 0 0 2 3 (55705598872568) true = box12112_18_gram701_right := by decide +kernel

private def box12112_18_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram701_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_18_gram702_run0 : Option (Grid 12) := box12112_18_gram702_run0Rows.map Grid.ofRows
private theorem box12112_18_gram702_run0_eq : (box12112_18_gram701_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_18_gram702_run0 := by decide +kernel

private theorem box12112_18_gram702_run : box12112_18_gram701_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_18_gram702_run0 :=
  box12112_18_gram702_run0_eq

def box12112_18_gram702 : Tree 12 := .close 1 0x6532
private theorem box12112_18_gram702_checked : box12112_18_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram701_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram702_run (by decide +kernel)

private def box12112_18_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram701_right.bind (run row12112Orientation.signs 3 0x836286526532))).map Grid.toRows)
private def box12112_18_gram703_run0 : Option (Grid 12) := box12112_18_gram703_run0Rows.map Grid.ofRows
private theorem box12112_18_gram703_run0_eq : (box12112_18_gram701_right.bind (run row12112Orientation.signs 3 0x836286526532)) = box12112_18_gram703_run0 := by decide +kernel

private theorem box12112_18_gram703_run : box12112_18_gram701_right.bind (run row12112Orientation.signs 3 0x836286526532) = box12112_18_gram703_run0 :=
  box12112_18_gram703_run0_eq

def box12112_18_gram703 : Tree 12 := .close 3 0x836286526532
private theorem box12112_18_gram703_checked : box12112_18_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram701_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram703_run (by decide +kernel)

def box12112_18_gram701 : Tree 12 := .split 2 0x65828632 2 3 (55705598872568) box12112_18_gram702 box12112_18_gram703
private theorem box12112_18_gram701_checked : box12112_18_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram659_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram701_run box12112_18_gram701_left_eq box12112_18_gram701_right_eq box12112_18_gram702_checked box12112_18_gram703_checked

def box12112_18_gram659 : Tree 12 := .split 2 0x61306032 2 8 (-69312436210029) box12112_18_gram660 box12112_18_gram701
theorem box12112_18_gram659_checked : box12112_18_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram658_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram659_run box12112_18_gram659_left_eq box12112_18_gram659_right_eq box12112_18_gram660_checked box12112_18_gram701_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
