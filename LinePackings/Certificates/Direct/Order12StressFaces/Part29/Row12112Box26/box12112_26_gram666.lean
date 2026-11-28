module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram665_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_26_gram666_run0 : Option (Grid 12) := box12112_26_gram666_run0Rows.map Grid.ofRows
private theorem box12112_26_gram666_run0_eq : (box12112_26_gram665_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_26_gram666_run0 := by decide +kernel

private theorem box12112_26_gram666_run : box12112_26_gram665_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_26_gram666_run0 :=
  box12112_26_gram666_run0_eq

private def box12112_26_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram666_run0 0 0 2 8 (-140865401964690) false).map Grid.toRows)
private def box12112_26_gram666_left : Option (Grid 12) := box12112_26_gram666_leftRows.map Grid.ofRows
private theorem box12112_26_gram666_left_eq : splitChild? row12112Orientation.signs box12112_26_gram666_run0 0 0 2 8 (-140865401964690) false = box12112_26_gram666_left := by decide +kernel

private def box12112_26_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram666_run0 0 0 2 8 (-140865401964690) true).map Grid.toRows)
private def box12112_26_gram666_right : Option (Grid 12) := box12112_26_gram666_rightRows.map Grid.ofRows
private theorem box12112_26_gram666_right_eq : splitChild? row12112Orientation.signs box12112_26_gram666_run0 0 0 2 8 (-140865401964690) true = box12112_26_gram666_right := by decide +kernel

private theorem box12112_26_gram667_run : box12112_26_gram666_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram666_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram666_left

private def box12112_26_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram666_left 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram667_left : Option (Grid 12) := box12112_26_gram667_leftRows.map Grid.ofRows
private theorem box12112_26_gram667_left_eq : splitChild? row12112Orientation.signs box12112_26_gram666_left 0 0 2 3 (40203911896087) false = box12112_26_gram667_left := by decide +kernel

private def box12112_26_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram666_left 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram667_right : Option (Grid 12) := box12112_26_gram667_rightRows.map Grid.ofRows
private theorem box12112_26_gram667_right_eq : splitChild? row12112Orientation.signs box12112_26_gram666_left 0 0 2 3 (40203911896087) true = box12112_26_gram667_right := by decide +kernel

private def box12112_26_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram667_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_26_gram668_run0 : Option (Grid 12) := box12112_26_gram668_run0Rows.map Grid.ofRows
private theorem box12112_26_gram668_run0_eq : (box12112_26_gram667_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_26_gram668_run0 := by decide +kernel

private theorem box12112_26_gram668_run : box12112_26_gram667_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_26_gram668_run0 :=
  box12112_26_gram668_run0_eq

private def box12112_26_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram668_run0 0 0 3 6 (31898843939491) false).map Grid.toRows)
private def box12112_26_gram668_left : Option (Grid 12) := box12112_26_gram668_leftRows.map Grid.ofRows
private theorem box12112_26_gram668_left_eq : splitChild? row12112Orientation.signs box12112_26_gram668_run0 0 0 3 6 (31898843939491) false = box12112_26_gram668_left := by decide +kernel

private def box12112_26_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram668_run0 0 0 3 6 (31898843939491) true).map Grid.toRows)
private def box12112_26_gram668_right : Option (Grid 12) := box12112_26_gram668_rightRows.map Grid.ofRows
private theorem box12112_26_gram668_right_eq : splitChild? row12112Orientation.signs box12112_26_gram668_run0 0 0 3 6 (31898843939491) true = box12112_26_gram668_right := by decide +kernel

private def box12112_26_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram668_left.bind (run row12112Orientation.signs 14 0x7285b263b372b263b37275327285b1657563b2635163763265326132))).map Grid.toRows)
private def box12112_26_gram669_run0 : Option (Grid 12) := box12112_26_gram669_run0Rows.map Grid.ofRows
private theorem box12112_26_gram669_run0_eq : (box12112_26_gram668_left.bind (run row12112Orientation.signs 14 0x7285b263b372b263b37275327285b1657563b2635163763265326132)) = box12112_26_gram669_run0 := by decide +kernel

private theorem box12112_26_gram669_run : box12112_26_gram668_left.bind (run row12112Orientation.signs 14 0x7285b263b372b263b37275327285b1657563b2635163763265326132) = box12112_26_gram669_run0 :=
  box12112_26_gram669_run0_eq

private def box12112_26_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram669_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram669_left : Option (Grid 12) := box12112_26_gram669_leftRows.map Grid.ofRows
private theorem box12112_26_gram669_left_eq : splitChild? row12112Orientation.signs box12112_26_gram669_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram669_left := by decide +kernel

private def box12112_26_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram669_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram669_right : Option (Grid 12) := box12112_26_gram669_rightRows.map Grid.ofRows
private theorem box12112_26_gram669_right_eq : splitChild? row12112Orientation.signs box12112_26_gram669_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram669_right := by decide +kernel

private def box12112_26_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram669_left.bind (run row12112Orientation.signs 11 0x7132b263b3727285b263b37275327283b2635082b372))).map Grid.toRows)
private def box12112_26_gram670_run0 : Option (Grid 12) := box12112_26_gram670_run0Rows.map Grid.ofRows
private theorem box12112_26_gram670_run0_eq : (box12112_26_gram669_left.bind (run row12112Orientation.signs 11 0x7132b263b3727285b263b37275327283b2635082b372)) = box12112_26_gram670_run0 := by decide +kernel

private theorem box12112_26_gram670_run : box12112_26_gram669_left.bind (run row12112Orientation.signs 11 0x7132b263b3727285b263b37275327283b2635082b372) = box12112_26_gram670_run0 :=
  box12112_26_gram670_run0_eq

private def box12112_26_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram670_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram670_left : Option (Grid 12) := box12112_26_gram670_leftRows.map Grid.ofRows
private theorem box12112_26_gram670_left_eq : splitChild? row12112Orientation.signs box12112_26_gram670_run0 0 0 2 3 (33943101999207) false = box12112_26_gram670_left := by decide +kernel

private def box12112_26_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram670_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram670_right : Option (Grid 12) := box12112_26_gram670_rightRows.map Grid.ofRows
private theorem box12112_26_gram670_right_eq : splitChild? row12112Orientation.signs box12112_26_gram670_run0 0 0 2 3 (33943101999207) true = box12112_26_gram670_right := by decide +kernel

private def box12112_26_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram670_left.bind (run row12112Orientation.signs 27 0x51bab1a4a154b563b432b132431054bab43242514051431054bab372b43242514051421054bab563b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_26_gram671_run0 : Option (Grid 12) := box12112_26_gram671_run0Rows.map Grid.ofRows
private theorem box12112_26_gram671_run0_eq : (box12112_26_gram670_left.bind (run row12112Orientation.signs 27 0x51bab1a4a154b563b432b132431054bab43242514051431054bab372b43242514051421054bab563b2635163b3726532613251322130)) = box12112_26_gram671_run0 := by decide +kernel

private theorem box12112_26_gram671_run : box12112_26_gram670_left.bind (run row12112Orientation.signs 27 0x51bab1a4a154b563b432b132431054bab43242514051431054bab372b43242514051421054bab563b2635163b3726532613251322130) = box12112_26_gram671_run0 :=
  box12112_26_gram671_run0_eq

def box12112_26_gram671 : Tree 12 := .close 27 0x51bab1a4a154b563b432b132431054bab43242514051431054bab372b43242514051421054bab563b2635163b3726532613251322130
private theorem box12112_26_gram671_checked : box12112_26_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram670_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram671_run (by decide +kernel)

private def box12112_26_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram670_right.bind (run row12112Orientation.signs 29 0xa0525032a2b1a05153215021a15051baa0b8a0b6a8b5b1a5a1949183b563b0639362806250628652b832a6326532b13281325132603292712130))).map Grid.toRows)
private def box12112_26_gram672_run0 : Option (Grid 12) := box12112_26_gram672_run0Rows.map Grid.ofRows
private theorem box12112_26_gram672_run0_eq : (box12112_26_gram670_right.bind (run row12112Orientation.signs 29 0xa0525032a2b1a05153215021a15051baa0b8a0b6a8b5b1a5a1949183b563b0639362806250628652b832a6326532b13281325132603292712130)) = box12112_26_gram672_run0 := by decide +kernel

private theorem box12112_26_gram672_run : box12112_26_gram670_right.bind (run row12112Orientation.signs 29 0xa0525032a2b1a05153215021a15051baa0b8a0b6a8b5b1a5a1949183b563b0639362806250628652b832a6326532b13281325132603292712130) = box12112_26_gram672_run0 :=
  box12112_26_gram672_run0_eq

def box12112_26_gram672 : Tree 12 := .close 29 0xa0525032a2b1a05153215021a15051baa0b8a0b6a8b5b1a5a1949183b563b0639362806250628652b832a6326532b13281325132603292712130
private theorem box12112_26_gram672_checked : box12112_26_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram670_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram672_run (by decide +kernel)

def box12112_26_gram670 : Tree 12 := .split 11 0x7132b263b3727285b263b37275327283b2635082b372 2 3 (33943101999207) box12112_26_gram671 box12112_26_gram672
private theorem box12112_26_gram670_checked : box12112_26_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram669_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram670_run box12112_26_gram670_left_eq box12112_26_gram670_right_eq box12112_26_gram671_checked box12112_26_gram672_checked

private def box12112_26_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram669_right.bind (run row12112Orientation.signs 14 0xa253a3b5b563b372a3b6b2638163b372a63286327283b263b3728652))).map Grid.toRows)
private def box12112_26_gram673_run0 : Option (Grid 12) := box12112_26_gram673_run0Rows.map Grid.ofRows
private theorem box12112_26_gram673_run0_eq : (box12112_26_gram669_right.bind (run row12112Orientation.signs 14 0xa253a3b5b563b372a3b6b2638163b372a63286327283b263b3728652)) = box12112_26_gram673_run0 := by decide +kernel

private theorem box12112_26_gram673_run : box12112_26_gram669_right.bind (run row12112Orientation.signs 14 0xa253a3b5b563b372a3b6b2638163b372a63286327283b263b3728652) = box12112_26_gram673_run0 :=
  box12112_26_gram673_run0_eq

private def box12112_26_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram673_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram673_left : Option (Grid 12) := box12112_26_gram673_leftRows.map Grid.ofRows
private theorem box12112_26_gram673_left_eq : splitChild? row12112Orientation.signs box12112_26_gram673_run0 0 0 2 3 (33943101999207) false = box12112_26_gram673_left := by decide +kernel

private def box12112_26_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram673_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram673_right : Option (Grid 12) := box12112_26_gram673_rightRows.map Grid.ofRows
private theorem box12112_26_gram673_right_eq : splitChild? row12112Orientation.signs box12112_26_gram673_run0 0 0 2 3 (33943101999207) true = box12112_26_gram673_right := by decide +kernel

private def box12112_26_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram673_left.bind (run row12112Orientation.signs 17 0x51baa1b8a186a8b5b873b56351635382b372b832a63286326532b132813261322130))).map Grid.toRows)
private def box12112_26_gram674_run0 : Option (Grid 12) := box12112_26_gram674_run0Rows.map Grid.ofRows
private theorem box12112_26_gram674_run0_eq : (box12112_26_gram673_left.bind (run row12112Orientation.signs 17 0x51baa1b8a186a8b5b873b56351635382b372b832a63286326532b132813261322130)) = box12112_26_gram674_run0 := by decide +kernel

private theorem box12112_26_gram674_run : box12112_26_gram673_left.bind (run row12112Orientation.signs 17 0x51baa1b8a186a8b5b873b56351635382b372b832a63286326532b132813261322130) = box12112_26_gram674_run0 :=
  box12112_26_gram674_run0_eq

def box12112_26_gram674 : Tree 12 := .close 17 0x51baa1b8a186a8b5b873b56351635382b372b832a63286326532b132813261322130
private theorem box12112_26_gram674_checked : box12112_26_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram673_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram674_run (by decide +kernel)

private def box12112_26_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram673_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130))).map Grid.toRows)
private def box12112_26_gram675_run0 : Option (Grid 12) := box12112_26_gram675_run0Rows.map Grid.ofRows
private theorem box12112_26_gram675_run0_eq : (box12112_26_gram673_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130)) = box12112_26_gram675_run0 := by decide +kernel

private theorem box12112_26_gram675_run : box12112_26_gram673_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130) = box12112_26_gram675_run0 :=
  box12112_26_gram675_run0_eq

def box12112_26_gram675 : Tree 12 := .close 6 0x51bab1a5a152b13251322130
private theorem box12112_26_gram675_checked : box12112_26_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram673_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram675_run (by decide +kernel)

def box12112_26_gram673 : Tree 12 := .split 14 0xa253a3b5b563b372a3b6b2638163b372a63286327283b263b3728652 2 3 (33943101999207) box12112_26_gram674 box12112_26_gram675
private theorem box12112_26_gram673_checked : box12112_26_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram669_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram673_run box12112_26_gram673_left_eq box12112_26_gram673_right_eq box12112_26_gram674_checked box12112_26_gram675_checked

def box12112_26_gram669 : Tree 12 := .split 14 0x7285b263b372b263b37275327285b1657563b2635163763265326132 2 8 (-152183712950926) box12112_26_gram670 box12112_26_gram673
private theorem box12112_26_gram669_checked : box12112_26_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram668_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram669_run box12112_26_gram669_left_eq box12112_26_gram669_right_eq box12112_26_gram670_checked box12112_26_gram673_checked

private def box12112_26_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram668_right.bind (run row12112Orientation.signs 8 0xb263b3727285b1657563b26351636532))).map Grid.toRows)
private def box12112_26_gram676_run0 : Option (Grid 12) := box12112_26_gram676_run0Rows.map Grid.ofRows
private theorem box12112_26_gram676_run0_eq : (box12112_26_gram668_right.bind (run row12112Orientation.signs 8 0xb263b3727285b1657563b26351636532)) = box12112_26_gram676_run0 := by decide +kernel

private theorem box12112_26_gram676_run : box12112_26_gram668_right.bind (run row12112Orientation.signs 8 0xb263b3727285b1657563b26351636532) = box12112_26_gram676_run0 :=
  box12112_26_gram676_run0_eq

private def box12112_26_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram676_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram676_left : Option (Grid 12) := box12112_26_gram676_leftRows.map Grid.ofRows
private theorem box12112_26_gram676_left_eq : splitChild? row12112Orientation.signs box12112_26_gram676_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram676_left := by decide +kernel

private def box12112_26_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram676_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram676_right : Option (Grid 12) := box12112_26_gram676_rightRows.map Grid.ofRows
private theorem box12112_26_gram676_right_eq : splitChild? row12112Orientation.signs box12112_26_gram676_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram676_right := by decide +kernel

private def box12112_26_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram676_left.bind (run row12112Orientation.signs 10 0xb263b372b263b3727285b263753272835082b372))).map Grid.toRows)
private def box12112_26_gram677_run0 : Option (Grid 12) := box12112_26_gram677_run0Rows.map Grid.ofRows
private theorem box12112_26_gram677_run0_eq : (box12112_26_gram676_left.bind (run row12112Orientation.signs 10 0xb263b372b263b3727285b263753272835082b372)) = box12112_26_gram677_run0 := by decide +kernel

private theorem box12112_26_gram677_run : box12112_26_gram676_left.bind (run row12112Orientation.signs 10 0xb263b372b263b3727285b263753272835082b372) = box12112_26_gram677_run0 :=
  box12112_26_gram677_run0_eq

private def box12112_26_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram677_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram677_left : Option (Grid 12) := box12112_26_gram677_leftRows.map Grid.ofRows
private theorem box12112_26_gram677_left_eq : splitChild? row12112Orientation.signs box12112_26_gram677_run0 0 0 2 3 (33943101999207) false = box12112_26_gram677_left := by decide +kernel

private def box12112_26_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram677_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram677_right : Option (Grid 12) := box12112_26_gram677_rightRows.map Grid.ofRows
private theorem box12112_26_gram677_right_eq : splitChild? row12112Orientation.signs box12112_26_gram677_run0 0 0 2 3 (33943101999207) true = box12112_26_gram677_right := by decide +kernel

private def box12112_26_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram677_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b372b43242514051431054ba7285b563b263b3727532b43242514051421054bab563b2635163b372506265326132513260322130))).map Grid.toRows)
private def box12112_26_gram678_run0 : Option (Grid 12) := box12112_26_gram678_run0Rows.map Grid.ofRows
private theorem box12112_26_gram678_run0_eq : (box12112_26_gram677_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054ba43b2b372b43242514051431054ba7285b563b263b3727532b43242514051421054bab563b2635163b372506265326132513260322130)) = box12112_26_gram678_run0 := by decide +kernel

private def box12112_26_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram678_run0.bind (run row12112Orientation.signs 2 0xb1a4a154))).map Grid.toRows)
private def box12112_26_gram678_run32 : Option (Grid 12) := box12112_26_gram678_run32Rows.map Grid.ofRows
private theorem box12112_26_gram678_run32_eq : (box12112_26_gram678_run0.bind (run row12112Orientation.signs 2 0xb1a4a154)) = box12112_26_gram678_run32 := by decide +kernel

private theorem box12112_26_gram678_run : box12112_26_gram677_left.bind (run row12112Orientation.signs 34 0xb1a4a154b432b1324231431054ba43b2b372b43242514051431054ba7285b563b263b3727532b43242514051421054bab563b2635163b372506265326132513260322130) = box12112_26_gram678_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a4a154b432b1324231431054ba43b2b372b43242514051431054ba7285b563b263b3727532b43242514051421054bab563b2635163b372506265326132513260322130 box12112_26_gram678_run0_eq (box12112_26_gram678_run32_eq)

def box12112_26_gram678 : Tree 12 := .close 34 0xb1a4a154b432b1324231431054ba43b2b372b43242514051431054ba7285b563b263b3727532b43242514051421054bab563b2635163b372506265326132513260322130
private theorem box12112_26_gram678_checked : box12112_26_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram677_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram678_run (by decide +kernel)

private def box12112_26_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram677_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b3729362b1329271a1505120a0b8a0b6a8b5b563b263b06391725062b832a6326532813271325132803260322130))).map Grid.toRows)
private def box12112_26_gram679_run0 : Option (Grid 12) := box12112_26_gram679_run0Rows.map Grid.ofRows
private theorem box12112_26_gram679_run0_eq : (box12112_26_gram677_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b3729362b1329271a1505120a0b8a0b6a8b5b563b263b06391725062b832a6326532813271325132803260322130)) = box12112_26_gram679_run0 := by decide +kernel

private theorem box12112_26_gram679_run : box12112_26_gram677_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b3729362b1329271a1505120a0b8a0b6a8b5b563b263b06391725062b832a6326532813271325132803260322130) = box12112_26_gram679_run0 :=
  box12112_26_gram679_run0_eq

def box12112_26_gram679 : Tree 12 := .close 28 0x51bab1a5a1949183b563b3729362b1329271a1505120a0b8a0b6a8b5b563b263b06391725062b832a6326532813271325132803260322130
private theorem box12112_26_gram679_checked : box12112_26_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram677_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram679_run (by decide +kernel)

def box12112_26_gram677 : Tree 12 := .split 10 0xb263b372b263b3727285b263753272835082b372 2 3 (33943101999207) box12112_26_gram678 box12112_26_gram679
private theorem box12112_26_gram677_checked : box12112_26_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram676_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram677_run box12112_26_gram677_left_eq box12112_26_gram677_right_eq box12112_26_gram678_checked box12112_26_gram679_checked

private def box12112_26_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram676_right.bind (run row12112Orientation.signs 16 0xa2b8a8b5a3b5a285b873b563b263b372b832a3b6b263b3727283b263b3728652))).map Grid.toRows)
private def box12112_26_gram680_run0 : Option (Grid 12) := box12112_26_gram680_run0Rows.map Grid.ofRows
private theorem box12112_26_gram680_run0_eq : (box12112_26_gram676_right.bind (run row12112Orientation.signs 16 0xa2b8a8b5a3b5a285b873b563b263b372b832a3b6b263b3727283b263b3728652)) = box12112_26_gram680_run0 := by decide +kernel

private theorem box12112_26_gram680_run : box12112_26_gram676_right.bind (run row12112Orientation.signs 16 0xa2b8a8b5a3b5a285b873b563b263b372b832a3b6b263b3727283b263b3728652) = box12112_26_gram680_run0 :=
  box12112_26_gram680_run0_eq

private def box12112_26_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram680_run0 0 0 2 3 (33943101999207) false).map Grid.toRows)
private def box12112_26_gram680_left : Option (Grid 12) := box12112_26_gram680_leftRows.map Grid.ofRows
private theorem box12112_26_gram680_left_eq : splitChild? row12112Orientation.signs box12112_26_gram680_run0 0 0 2 3 (33943101999207) false = box12112_26_gram680_left := by decide +kernel

private def box12112_26_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram680_run0 0 0 2 3 (33943101999207) true).map Grid.toRows)
private def box12112_26_gram680_right : Option (Grid 12) := box12112_26_gram680_rightRows.map Grid.ofRows
private theorem box12112_26_gram680_right_eq : splitChild? row12112Orientation.signs box12112_26_gram680_run0 0 0 2 3 (33943101999207) true = box12112_26_gram680_right := by decide +kernel

private def box12112_26_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram680_left.bind (run row12112Orientation.signs 17 0x51baa1b8a186a8b5b873b563816351635382b372b832a63286326532b13261322130))).map Grid.toRows)
private def box12112_26_gram681_run0 : Option (Grid 12) := box12112_26_gram681_run0Rows.map Grid.ofRows
private theorem box12112_26_gram681_run0_eq : (box12112_26_gram680_left.bind (run row12112Orientation.signs 17 0x51baa1b8a186a8b5b873b563816351635382b372b832a63286326532b13261322130)) = box12112_26_gram681_run0 := by decide +kernel

private theorem box12112_26_gram681_run : box12112_26_gram680_left.bind (run row12112Orientation.signs 17 0x51baa1b8a186a8b5b873b563816351635382b372b832a63286326532b13261322130) = box12112_26_gram681_run0 :=
  box12112_26_gram681_run0_eq

def box12112_26_gram681 : Tree 12 := .close 17 0x51baa1b8a186a8b5b873b563816351635382b372b832a63286326532b13261322130
private theorem box12112_26_gram681_checked : box12112_26_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram680_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram681_run (by decide +kernel)

private def box12112_26_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram680_right.bind (run row12112Orientation.signs 9 0x51bab1a5b5635382a1526532b13251322130))).map Grid.toRows)
private def box12112_26_gram682_run0 : Option (Grid 12) := box12112_26_gram682_run0Rows.map Grid.ofRows
private theorem box12112_26_gram682_run0_eq : (box12112_26_gram680_right.bind (run row12112Orientation.signs 9 0x51bab1a5b5635382a1526532b13251322130)) = box12112_26_gram682_run0 := by decide +kernel

private theorem box12112_26_gram682_run : box12112_26_gram680_right.bind (run row12112Orientation.signs 9 0x51bab1a5b5635382a1526532b13251322130) = box12112_26_gram682_run0 :=
  box12112_26_gram682_run0_eq

def box12112_26_gram682 : Tree 12 := .close 9 0x51bab1a5b5635382a1526532b13251322130
private theorem box12112_26_gram682_checked : box12112_26_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram680_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram682_run (by decide +kernel)

def box12112_26_gram680 : Tree 12 := .split 16 0xa2b8a8b5a3b5a285b873b563b263b372b832a3b6b263b3727283b263b3728652 2 3 (33943101999207) box12112_26_gram681 box12112_26_gram682
private theorem box12112_26_gram680_checked : box12112_26_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram676_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram680_run box12112_26_gram680_left_eq box12112_26_gram680_right_eq box12112_26_gram681_checked box12112_26_gram682_checked

def box12112_26_gram676 : Tree 12 := .split 8 0xb263b3727285b1657563b26351636532 2 8 (-152183712950926) box12112_26_gram677 box12112_26_gram680
private theorem box12112_26_gram676_checked : box12112_26_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram668_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram676_run box12112_26_gram676_left_eq box12112_26_gram676_right_eq box12112_26_gram677_checked box12112_26_gram680_checked

def box12112_26_gram668 : Tree 12 := .split 2 0x72832130 3 6 (31898843939491) box12112_26_gram669 box12112_26_gram676
private theorem box12112_26_gram668_checked : box12112_26_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram667_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram668_run box12112_26_gram668_left_eq box12112_26_gram668_right_eq box12112_26_gram669_checked box12112_26_gram676_checked

private def box12112_26_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram667_right.bind (run row12112Orientation.signs 12 0x72857532728575327521728575217283b162613251322130))).map Grid.toRows)
private def box12112_26_gram683_run0 : Option (Grid 12) := box12112_26_gram683_run0Rows.map Grid.ofRows
private theorem box12112_26_gram683_run0_eq : (box12112_26_gram667_right.bind (run row12112Orientation.signs 12 0x72857532728575327521728575217283b162613251322130)) = box12112_26_gram683_run0 := by decide +kernel

private theorem box12112_26_gram683_run : box12112_26_gram667_right.bind (run row12112Orientation.signs 12 0x72857532728575327521728575217283b162613251322130) = box12112_26_gram683_run0 :=
  box12112_26_gram683_run0_eq

private def box12112_26_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram683_run0 0 0 3 6 (31898843939491) false).map Grid.toRows)
private def box12112_26_gram683_left : Option (Grid 12) := box12112_26_gram683_leftRows.map Grid.ofRows
private theorem box12112_26_gram683_left_eq : splitChild? row12112Orientation.signs box12112_26_gram683_run0 0 0 3 6 (31898843939491) false = box12112_26_gram683_left := by decide +kernel

private def box12112_26_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram683_run0 0 0 3 6 (31898843939491) true).map Grid.toRows)
private def box12112_26_gram683_right : Option (Grid 12) := box12112_26_gram683_rightRows.map Grid.ofRows
private theorem box12112_26_gram683_right_eq : splitChild? row12112Orientation.signs box12112_26_gram683_run0 0 0 3 6 (31898843939491) true = box12112_26_gram683_right := by decide +kernel

private def box12112_26_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram683_left.bind (run row12112Orientation.signs 16 0xb372b263b372b263b372b263b372b263b372b263b372b263b37293629271b263))).map Grid.toRows)
private def box12112_26_gram684_run0 : Option (Grid 12) := box12112_26_gram684_run0Rows.map Grid.ofRows
private theorem box12112_26_gram684_run0_eq : (box12112_26_gram683_left.bind (run row12112Orientation.signs 16 0xb372b263b372b263b372b263b372b263b372b263b372b263b37293629271b263)) = box12112_26_gram684_run0 := by decide +kernel

private theorem box12112_26_gram684_run : box12112_26_gram683_left.bind (run row12112Orientation.signs 16 0xb372b263b372b263b372b263b372b263b372b263b372b263b37293629271b263) = box12112_26_gram684_run0 :=
  box12112_26_gram684_run0_eq

private def box12112_26_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram684_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram684_left : Option (Grid 12) := box12112_26_gram684_leftRows.map Grid.ofRows
private theorem box12112_26_gram684_left_eq : splitChild? row12112Orientation.signs box12112_26_gram684_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram684_left := by decide +kernel

private def box12112_26_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram684_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram684_right : Option (Grid 12) := box12112_26_gram684_rightRows.map Grid.ofRows
private theorem box12112_26_gram684_right_eq : splitChild? row12112Orientation.signs box12112_26_gram684_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram684_right := by decide +kernel

private def box12112_26_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram684_left.bind (run row12112Orientation.signs 18 0x51bab1a5b563b372a1526532a2b15120b1a5a19472839183b563b26353825082b1328132))).map Grid.toRows)
private def box12112_26_gram685_run0 : Option (Grid 12) := box12112_26_gram685_run0Rows.map Grid.ofRows
private theorem box12112_26_gram685_run0_eq : (box12112_26_gram684_left.bind (run row12112Orientation.signs 18 0x51bab1a5b563b372a1526532a2b15120b1a5a19472839183b563b26353825082b1328132)) = box12112_26_gram685_run0 := by decide +kernel

private theorem box12112_26_gram685_run : box12112_26_gram684_left.bind (run row12112Orientation.signs 18 0x51bab1a5b563b372a1526532a2b15120b1a5a19472839183b563b26353825082b1328132) = box12112_26_gram685_run0 :=
  box12112_26_gram685_run0_eq

def box12112_26_gram685 : Tree 12 := .close 18 0x51bab1a5b563b372a1526532a2b15120b1a5a19472839183b563b26353825082b1328132
private theorem box12112_26_gram685_checked : box12112_26_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram684_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram685_run (by decide +kernel)

private def box12112_26_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram684_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285))).map Grid.toRows)
private def box12112_26_gram686_run0 : Option (Grid 12) := box12112_26_gram686_run0Rows.map Grid.ofRows
private theorem box12112_26_gram686_run0_eq : (box12112_26_gram684_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285)) = box12112_26_gram686_run0 := by decide +kernel

private theorem box12112_26_gram686_run : box12112_26_gram684_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285) = box12112_26_gram686_run0 :=
  box12112_26_gram686_run0_eq

private def box12112_26_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram686_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram686_left : Option (Grid 12) := box12112_26_gram686_leftRows.map Grid.ofRows
private theorem box12112_26_gram686_left_eq : splitChild? row12112Orientation.signs box12112_26_gram686_run0 0 0 2 3 (46464721792967) false = box12112_26_gram686_left := by decide +kernel

private def box12112_26_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram686_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram686_right : Option (Grid 12) := box12112_26_gram686_rightRows.map Grid.ofRows
private theorem box12112_26_gram686_right_eq : splitChild? row12112Orientation.signs box12112_26_gram686_run0 0 0 2 3 (46464721792967) true = box12112_26_gram686_right := by decide +kernel

private def box12112_26_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram686_left.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram687_run0 : Option (Grid 12) := box12112_26_gram687_run0Rows.map Grid.ofRows
private theorem box12112_26_gram687_run0_eq : (box12112_26_gram686_left.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b56393626532b1328132513292712130)) = box12112_26_gram687_run0 := by decide +kernel

private theorem box12112_26_gram687_run : box12112_26_gram686_left.bind (run row12112Orientation.signs 12 0x51bab1a5a1949183b56393626532b1328132513292712130) = box12112_26_gram687_run0 :=
  box12112_26_gram687_run0_eq

def box12112_26_gram687 : Tree 12 := .close 12 0x51bab1a5a1949183b56393626532b1328132513292712130
private theorem box12112_26_gram687_checked : box12112_26_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram686_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram687_run (by decide +kernel)

private def box12112_26_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram686_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5636532b132813251322130))).map Grid.toRows)
private def box12112_26_gram688_run0 : Option (Grid 12) := box12112_26_gram688_run0Rows.map Grid.ofRows
private theorem box12112_26_gram688_run0_eq : (box12112_26_gram686_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5636532b132813251322130)) = box12112_26_gram688_run0 := by decide +kernel

private theorem box12112_26_gram688_run : box12112_26_gram686_right.bind (run row12112Orientation.signs 9 0xb1a5a1949183b5636532b132813251322130) = box12112_26_gram688_run0 :=
  box12112_26_gram688_run0_eq

def box12112_26_gram688 : Tree 12 := .close 9 0xb1a5a1949183b5636532b132813251322130
private theorem box12112_26_gram688_checked : box12112_26_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram686_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram688_run (by decide +kernel)

def box12112_26_gram686 : Tree 12 := .split 4 0xb372b263b3727285 2 3 (46464721792967) box12112_26_gram687 box12112_26_gram688
private theorem box12112_26_gram686_checked : box12112_26_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram684_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram686_run box12112_26_gram686_left_eq box12112_26_gram686_right_eq box12112_26_gram687_checked box12112_26_gram688_checked

def box12112_26_gram684 : Tree 12 := .split 16 0xb372b263b372b263b372b263b372b263b372b263b372b263b37293629271b263 2 8 (-152183712950926) box12112_26_gram685 box12112_26_gram686
private theorem box12112_26_gram684_checked : box12112_26_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram683_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram684_run box12112_26_gram684_left_eq box12112_26_gram684_right_eq box12112_26_gram685_checked box12112_26_gram686_checked

private def box12112_26_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram683_right.bind (run row12112Orientation.signs 9 0xb263b372b263b37293629271b263b372b263))).map Grid.toRows)
private def box12112_26_gram689_run0 : Option (Grid 12) := box12112_26_gram689_run0Rows.map Grid.ofRows
private theorem box12112_26_gram689_run0_eq : (box12112_26_gram683_right.bind (run row12112Orientation.signs 9 0xb263b372b263b37293629271b263b372b263)) = box12112_26_gram689_run0 := by decide +kernel

private theorem box12112_26_gram689_run : box12112_26_gram683_right.bind (run row12112Orientation.signs 9 0xb263b372b263b37293629271b263b372b263) = box12112_26_gram689_run0 :=
  box12112_26_gram689_run0_eq

private def box12112_26_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram689_run0 0 0 2 8 (-152183712950926) false).map Grid.toRows)
private def box12112_26_gram689_left : Option (Grid 12) := box12112_26_gram689_leftRows.map Grid.ofRows
private theorem box12112_26_gram689_left_eq : splitChild? row12112Orientation.signs box12112_26_gram689_run0 0 0 2 8 (-152183712950926) false = box12112_26_gram689_left := by decide +kernel

private def box12112_26_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram689_run0 0 0 2 8 (-152183712950926) true).map Grid.toRows)
private def box12112_26_gram689_right : Option (Grid 12) := box12112_26_gram689_rightRows.map Grid.ofRows
private theorem box12112_26_gram689_right_eq : splitChild? row12112Orientation.signs box12112_26_gram689_run0 0 0 2 8 (-152183712950926) true = box12112_26_gram689_right := by decide +kernel

private def box12112_26_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram689_left.bind (run row12112Orientation.signs 19 0x51bab1a5b563b372a152b132a2b1b3215120b1a57285a1949183b56353825082b372b1328132))).map Grid.toRows)
private def box12112_26_gram690_run0 : Option (Grid 12) := box12112_26_gram690_run0Rows.map Grid.ofRows
private theorem box12112_26_gram690_run0_eq : (box12112_26_gram689_left.bind (run row12112Orientation.signs 19 0x51bab1a5b563b372a152b132a2b1b3215120b1a57285a1949183b56353825082b372b1328132)) = box12112_26_gram690_run0 := by decide +kernel

private theorem box12112_26_gram690_run : box12112_26_gram689_left.bind (run row12112Orientation.signs 19 0x51bab1a5b563b372a152b132a2b1b3215120b1a57285a1949183b56353825082b372b1328132) = box12112_26_gram690_run0 :=
  box12112_26_gram690_run0_eq

def box12112_26_gram690 : Tree 12 := .close 19 0x51bab1a5b563b372a152b132a2b1b3215120b1a57285a1949183b56353825082b372b1328132
private theorem box12112_26_gram690_checked : box12112_26_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram689_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram690_run (by decide +kernel)

private def box12112_26_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram689_right.bind (run row12112Orientation.signs 2 0xb3727285))).map Grid.toRows)
private def box12112_26_gram691_run0 : Option (Grid 12) := box12112_26_gram691_run0Rows.map Grid.ofRows
private theorem box12112_26_gram691_run0_eq : (box12112_26_gram689_right.bind (run row12112Orientation.signs 2 0xb3727285)) = box12112_26_gram691_run0 := by decide +kernel

private theorem box12112_26_gram691_run : box12112_26_gram689_right.bind (run row12112Orientation.signs 2 0xb3727285) = box12112_26_gram691_run0 :=
  box12112_26_gram691_run0_eq

private def box12112_26_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram691_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram691_left : Option (Grid 12) := box12112_26_gram691_leftRows.map Grid.ofRows
private theorem box12112_26_gram691_left_eq : splitChild? row12112Orientation.signs box12112_26_gram691_run0 0 0 2 3 (46464721792967) false = box12112_26_gram691_left := by decide +kernel

private def box12112_26_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram691_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram691_right : Option (Grid 12) := box12112_26_gram691_rightRows.map Grid.ofRows
private theorem box12112_26_gram691_right_eq : splitChild? row12112Orientation.signs box12112_26_gram691_run0 0 0 2 3 (46464721792967) true = box12112_26_gram691_right := by decide +kernel

private def box12112_26_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram691_left.bind (run row12112Orientation.signs 16 0x51baa152a2b1b1a5a1949183b563b263b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram692_run0 : Option (Grid 12) := box12112_26_gram692_run0Rows.map Grid.ofRows
private theorem box12112_26_gram692_run0_eq : (box12112_26_gram691_left.bind (run row12112Orientation.signs 16 0x51baa152a2b1b1a5a1949183b563b263b37293626532b1328132513292712130)) = box12112_26_gram692_run0 := by decide +kernel

private theorem box12112_26_gram692_run : box12112_26_gram691_left.bind (run row12112Orientation.signs 16 0x51baa152a2b1b1a5a1949183b563b263b37293626532b1328132513292712130) = box12112_26_gram692_run0 :=
  box12112_26_gram692_run0_eq

def box12112_26_gram692 : Tree 12 := .close 16 0x51baa152a2b1b1a5a1949183b563b263b37293626532b1328132513292712130
private theorem box12112_26_gram692_checked : box12112_26_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram691_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram692_run (by decide +kernel)

private def box12112_26_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram691_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130))).map Grid.toRows)
private def box12112_26_gram693_run0 : Option (Grid 12) := box12112_26_gram693_run0Rows.map Grid.ofRows
private theorem box12112_26_gram693_run0_eq : (box12112_26_gram691_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130)) = box12112_26_gram693_run0 := by decide +kernel

private theorem box12112_26_gram693_run : box12112_26_gram691_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b56393626532b132813251322130) = box12112_26_gram693_run0 :=
  box12112_26_gram693_run0_eq

def box12112_26_gram693 : Tree 12 := .close 10 0xb1a5a1949183b56393626532b132813251322130
private theorem box12112_26_gram693_checked : box12112_26_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram691_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram693_run (by decide +kernel)

def box12112_26_gram691 : Tree 12 := .split 2 0xb3727285 2 3 (46464721792967) box12112_26_gram692 box12112_26_gram693
private theorem box12112_26_gram691_checked : box12112_26_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram689_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram691_run box12112_26_gram691_left_eq box12112_26_gram691_right_eq box12112_26_gram692_checked box12112_26_gram693_checked

def box12112_26_gram689 : Tree 12 := .split 9 0xb263b372b263b37293629271b263b372b263 2 8 (-152183712950926) box12112_26_gram690 box12112_26_gram691
private theorem box12112_26_gram689_checked : box12112_26_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram683_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram689_run box12112_26_gram689_left_eq box12112_26_gram689_right_eq box12112_26_gram690_checked box12112_26_gram691_checked

def box12112_26_gram683 : Tree 12 := .split 12 0x72857532728575327521728575217283b162613251322130 3 6 (31898843939491) box12112_26_gram684 box12112_26_gram689
private theorem box12112_26_gram683_checked : box12112_26_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram667_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram683_run box12112_26_gram683_left_eq box12112_26_gram683_right_eq box12112_26_gram684_checked box12112_26_gram689_checked

def box12112_26_gram667 : Tree 12 := .split 0 0x0 2 3 (40203911896087) box12112_26_gram668 box12112_26_gram683
private theorem box12112_26_gram667_checked : box12112_26_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram666_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram667_run box12112_26_gram667_left_eq box12112_26_gram667_right_eq box12112_26_gram668_checked box12112_26_gram683_checked

private def box12112_26_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram666_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_26_gram694_run0 : Option (Grid 12) := box12112_26_gram694_run0Rows.map Grid.ofRows
private theorem box12112_26_gram694_run0_eq : (box12112_26_gram666_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_26_gram694_run0 := by decide +kernel

private theorem box12112_26_gram694_run : box12112_26_gram666_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_26_gram694_run0 :=
  box12112_26_gram694_run0_eq

private def box12112_26_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram694_run0 0 0 2 3 (40203911896087) false).map Grid.toRows)
private def box12112_26_gram694_left : Option (Grid 12) := box12112_26_gram694_leftRows.map Grid.ofRows
private theorem box12112_26_gram694_left_eq : splitChild? row12112Orientation.signs box12112_26_gram694_run0 0 0 2 3 (40203911896087) false = box12112_26_gram694_left := by decide +kernel

private def box12112_26_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram694_run0 0 0 2 3 (40203911896087) true).map Grid.toRows)
private def box12112_26_gram694_right : Option (Grid 12) := box12112_26_gram694_rightRows.map Grid.ofRows
private theorem box12112_26_gram694_right_eq : splitChild? row12112Orientation.signs box12112_26_gram694_run0 0 0 2 3 (40203911896087) true = box12112_26_gram694_right := by decide +kernel

private def box12112_26_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram694_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b372b832b5325386a186a8b5a632b5326532b1325132a2b8a3b65386a8b5b873b563b263b372b83265328132b2638163b372a6328632b1657283b263516353828652653261322130))).map Grid.toRows)
private def box12112_26_gram695_run0 : Option (Grid 12) := box12112_26_gram695_run0Rows.map Grid.ofRows
private theorem box12112_26_gram695_run0_eq : (box12112_26_gram694_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b372b832b5325386a186a8b5a632b5326532b1325132a2b8a3b65386a8b5b873b563b263b372b83265328132b2638163b372a6328632b1657283b263516353828652653261322130)) = box12112_26_gram695_run0 := by decide +kernel

private def box12112_26_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram695_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5b1a5b873b372b832b5325386))).map Grid.toRows)
private def box12112_26_gram695_run32 : Option (Grid 12) := box12112_26_gram695_run32Rows.map Grid.ofRows
private theorem box12112_26_gram695_run32_eq : (box12112_26_gram695_run0.bind (run row12112Orientation.signs 9 0x51baa1b8a8b5b1a5b873b372b832b5325386)) = box12112_26_gram695_run32 := by decide +kernel

private theorem box12112_26_gram695_run : box12112_26_gram694_left.bind (run row12112Orientation.signs 41 0x51baa1b8a8b5b1a5b873b372b832b5325386a186a8b5a632b5326532b1325132a2b8a3b65386a8b5b873b563b263b372b83265328132b2638163b372a6328632b1657283b263516353828652653261322130) = box12112_26_gram695_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x51baa1b8a8b5b1a5b873b372b832b5325386a186a8b5a632b5326532b1325132a2b8a3b65386a8b5b873b563b263b372b83265328132b2638163b372a6328632b1657283b263516353828652653261322130 box12112_26_gram695_run0_eq (box12112_26_gram695_run32_eq)

def box12112_26_gram695 : Tree 12 := .close 41 0x51baa1b8a8b5b1a5b873b372b832b5325386a186a8b5a632b5326532b1325132a2b8a3b65386a8b5b873b563b263b372b83265328132b2638163b372a6328632b1657283b263516353828652653261322130
private theorem box12112_26_gram695_checked : box12112_26_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram694_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram695_run (by decide +kernel)

private def box12112_26_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram694_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_26_gram696_run0 : Option (Grid 12) := box12112_26_gram696_run0Rows.map Grid.ofRows
private theorem box12112_26_gram696_run0_eq : (box12112_26_gram694_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_26_gram696_run0 := by decide +kernel

private theorem box12112_26_gram696_run : box12112_26_gram694_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_26_gram696_run0 :=
  box12112_26_gram696_run0_eq

private def box12112_26_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram696_run0 0 0 3 6 (31898843939491) false).map Grid.toRows)
private def box12112_26_gram696_left : Option (Grid 12) := box12112_26_gram696_leftRows.map Grid.ofRows
private theorem box12112_26_gram696_left_eq : splitChild? row12112Orientation.signs box12112_26_gram696_run0 0 0 3 6 (31898843939491) false = box12112_26_gram696_left := by decide +kernel

private def box12112_26_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram696_run0 0 0 3 6 (31898843939491) true).map Grid.toRows)
private def box12112_26_gram696_right : Option (Grid 12) := box12112_26_gram696_rightRows.map Grid.ofRows
private theorem box12112_26_gram696_right_eq : splitChild? row12112Orientation.signs box12112_26_gram696_run0 0 0 3 6 (31898843939491) true = box12112_26_gram696_right := by decide +kernel

private def box12112_26_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram696_left.bind (run row12112Orientation.signs 14 0xb263b372b263b3728673b263b163b37276327283b263728575637683))).map Grid.toRows)
private def box12112_26_gram697_run0 : Option (Grid 12) := box12112_26_gram697_run0Rows.map Grid.ofRows
private theorem box12112_26_gram697_run0_eq : (box12112_26_gram696_left.bind (run row12112Orientation.signs 14 0xb263b372b263b3728673b263b163b37276327283b263728575637683)) = box12112_26_gram697_run0 := by decide +kernel

private theorem box12112_26_gram697_run : box12112_26_gram696_left.bind (run row12112Orientation.signs 14 0xb263b372b263b3728673b263b163b37276327283b263728575637683) = box12112_26_gram697_run0 :=
  box12112_26_gram697_run0_eq

private def box12112_26_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram697_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram697_left : Option (Grid 12) := box12112_26_gram697_leftRows.map Grid.ofRows
private theorem box12112_26_gram697_left_eq : splitChild? row12112Orientation.signs box12112_26_gram697_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram697_left := by decide +kernel

private def box12112_26_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram697_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram697_right : Option (Grid 12) := box12112_26_gram697_rightRows.map Grid.ofRows
private theorem box12112_26_gram697_right_eq : splitChild? row12112Orientation.signs box12112_26_gram697_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram697_right := by decide +kernel

private def box12112_26_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram697_left.bind (run row12112Orientation.signs 13 0xb263b372a285b263b3727132a8b57283b873b5635382b372b832))).map Grid.toRows)
private def box12112_26_gram698_run0 : Option (Grid 12) := box12112_26_gram698_run0Rows.map Grid.ofRows
private theorem box12112_26_gram698_run0_eq : (box12112_26_gram697_left.bind (run row12112Orientation.signs 13 0xb263b372a285b263b3727132a8b57283b873b5635382b372b832)) = box12112_26_gram698_run0 := by decide +kernel

private theorem box12112_26_gram698_run : box12112_26_gram697_left.bind (run row12112Orientation.signs 13 0xb263b372a285b263b3727132a8b57283b873b5635382b372b832) = box12112_26_gram698_run0 :=
  box12112_26_gram698_run0_eq

private def box12112_26_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram698_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram698_left : Option (Grid 12) := box12112_26_gram698_leftRows.map Grid.ofRows
private theorem box12112_26_gram698_left_eq : splitChild? row12112Orientation.signs box12112_26_gram698_run0 0 0 2 3 (46464721792967) false = box12112_26_gram698_left := by decide +kernel

private def box12112_26_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram698_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram698_right : Option (Grid 12) := box12112_26_gram698_rightRows.map Grid.ofRows
private theorem box12112_26_gram698_right_eq : splitChild? row12112Orientation.signs box12112_26_gram698_run0 0 0 2 3 (46464721792967) true = box12112_26_gram698_right := by decide +kernel

private def box12112_26_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram698_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram699_run0 : Option (Grid 12) := box12112_26_gram699_run0Rows.map Grid.ofRows
private theorem box12112_26_gram699_run0_eq : (box12112_26_gram698_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130)) = box12112_26_gram699_run0 := by decide +kernel

private theorem box12112_26_gram699_run : box12112_26_gram698_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130) = box12112_26_gram699_run0 :=
  box12112_26_gram699_run0_eq

def box12112_26_gram699 : Tree 12 := .close 14 0xb1a5a1949183b5635382b3729362a1526532b1328132513292712130
private theorem box12112_26_gram699_checked : box12112_26_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram698_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram699_run (by decide +kernel)

private def box12112_26_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram698_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_26_gram700_run0 : Option (Grid 12) := box12112_26_gram700_run0Rows.map Grid.ofRows
private theorem box12112_26_gram700_run0_eq : (box12112_26_gram698_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_26_gram700_run0 := by decide +kernel

private theorem box12112_26_gram700_run : box12112_26_gram698_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_26_gram700_run0 :=
  box12112_26_gram700_run0_eq

def box12112_26_gram700 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_26_gram700_checked : box12112_26_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram698_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram700_run (by decide +kernel)

def box12112_26_gram698 : Tree 12 := .split 13 0xb263b372a285b263b3727132a8b57283b873b5635382b372b832 2 3 (46464721792967) box12112_26_gram699 box12112_26_gram700
private theorem box12112_26_gram698_checked : box12112_26_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram697_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram698_run box12112_26_gram698_left_eq box12112_26_gram698_right_eq box12112_26_gram699_checked box12112_26_gram700_checked

private def box12112_26_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram697_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b873b563b8328632))).map Grid.toRows)
private def box12112_26_gram701_run0 : Option (Grid 12) := box12112_26_gram701_run0Rows.map Grid.ofRows
private theorem box12112_26_gram701_run0_eq : (box12112_26_gram697_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b873b563b8328632)) = box12112_26_gram701_run0 := by decide +kernel

private theorem box12112_26_gram701_run : box12112_26_gram697_right.bind (run row12112Orientation.signs 16 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b873b563b8328632) = box12112_26_gram701_run0 :=
  box12112_26_gram701_run0_eq

def box12112_26_gram701 : Tree 12 := .close 16 0xb1a5b563b372a1526532b1325132a2b8b3875386a8b57283b873b563b8328632
private theorem box12112_26_gram701_checked : box12112_26_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram697_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram701_run (by decide +kernel)

def box12112_26_gram697 : Tree 12 := .split 14 0xb263b372b263b3728673b263b163b37276327283b263728575637683 2 8 (-129547090978454) box12112_26_gram698 box12112_26_gram701
private theorem box12112_26_gram697_checked : box12112_26_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram696_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram697_run box12112_26_gram697_left_eq box12112_26_gram697_right_eq box12112_26_gram698_checked box12112_26_gram701_checked

private def box12112_26_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram696_right.bind (run row12112Orientation.signs 27 0x6532b1325132a3b65386a8b5a265b873b563b372b2638163b37286328673b263b163b37276327283b263726372857683756365326132))).map Grid.toRows)
private def box12112_26_gram702_run0 : Option (Grid 12) := box12112_26_gram702_run0Rows.map Grid.ofRows
private theorem box12112_26_gram702_run0_eq : (box12112_26_gram696_right.bind (run row12112Orientation.signs 27 0x6532b1325132a3b65386a8b5a265b873b563b372b2638163b37286328673b263b163b37276327283b263726372857683756365326132)) = box12112_26_gram702_run0 := by decide +kernel

private theorem box12112_26_gram702_run : box12112_26_gram696_right.bind (run row12112Orientation.signs 27 0x6532b1325132a3b65386a8b5a265b873b563b372b2638163b37286328673b263b163b37276327283b263726372857683756365326132) = box12112_26_gram702_run0 :=
  box12112_26_gram702_run0_eq

private def box12112_26_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram702_run0 0 0 2 8 (-129547090978454) false).map Grid.toRows)
private def box12112_26_gram702_left : Option (Grid 12) := box12112_26_gram702_leftRows.map Grid.ofRows
private theorem box12112_26_gram702_left_eq : splitChild? row12112Orientation.signs box12112_26_gram702_run0 0 0 2 8 (-129547090978454) false = box12112_26_gram702_left := by decide +kernel

private def box12112_26_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram702_run0 0 0 2 8 (-129547090978454) true).map Grid.toRows)
private def box12112_26_gram702_right : Option (Grid 12) := box12112_26_gram702_rightRows.map Grid.ofRows
private theorem box12112_26_gram702_right_eq : splitChild? row12112Orientation.signs box12112_26_gram702_run0 0 0 2 8 (-129547090978454) true = box12112_26_gram702_right := by decide +kernel

private def box12112_26_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram702_left.bind (run row12112Orientation.signs 4 0xb3729286a2857283))).map Grid.toRows)
private def box12112_26_gram703_run0 : Option (Grid 12) := box12112_26_gram703_run0Rows.map Grid.ofRows
private theorem box12112_26_gram703_run0_eq : (box12112_26_gram702_left.bind (run row12112Orientation.signs 4 0xb3729286a2857283)) = box12112_26_gram703_run0 := by decide +kernel

private theorem box12112_26_gram703_run : box12112_26_gram702_left.bind (run row12112Orientation.signs 4 0xb3729286a2857283) = box12112_26_gram703_run0 :=
  box12112_26_gram703_run0_eq

private def box12112_26_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram703_run0 0 0 2 3 (46464721792967) false).map Grid.toRows)
private def box12112_26_gram703_left : Option (Grid 12) := box12112_26_gram703_leftRows.map Grid.ofRows
private theorem box12112_26_gram703_left_eq : splitChild? row12112Orientation.signs box12112_26_gram703_run0 0 0 2 3 (46464721792967) false = box12112_26_gram703_left := by decide +kernel

private def box12112_26_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram703_run0 0 0 2 3 (46464721792967) true).map Grid.toRows)
private def box12112_26_gram703_right : Option (Grid 12) := box12112_26_gram703_rightRows.map Grid.ofRows
private theorem box12112_26_gram703_right_eq : splitChild? row12112Orientation.signs box12112_26_gram703_run0 0 0 2 3 (46464721792967) true = box12112_26_gram703_right := by decide +kernel

private def box12112_26_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram703_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538251829162a1526532b1328132613251322130))).map Grid.toRows)
private def box12112_26_gram704_run0 : Option (Grid 12) := box12112_26_gram704_run0Rows.map Grid.ofRows
private theorem box12112_26_gram704_run0_eq : (box12112_26_gram703_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538251829162a1526532b1328132613251322130)) = box12112_26_gram704_run0 := by decide +kernel

private theorem box12112_26_gram704_run : box12112_26_gram703_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563538251829162a1526532b1328132613251322130) = box12112_26_gram704_run0 :=
  box12112_26_gram704_run0_eq

def box12112_26_gram704 : Tree 12 := .close 13 0xb1a5a194b563538251829162a1526532b1328132613251322130
private theorem box12112_26_gram704_checked : box12112_26_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram703_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram704_run (by decide +kernel)

private def box12112_26_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram703_right.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130))).map Grid.toRows)
private def box12112_26_gram705_run0 : Option (Grid 12) := box12112_26_gram705_run0Rows.map Grid.ofRows
private theorem box12112_26_gram705_run0_eq : (box12112_26_gram703_right.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130)) = box12112_26_gram705_run0 := by decide +kernel

private theorem box12112_26_gram705_run : box12112_26_gram703_right.bind (run row12112Orientation.signs 9 0xb1a5a194b56391626532b132613251322130) = box12112_26_gram705_run0 :=
  box12112_26_gram705_run0_eq

def box12112_26_gram705 : Tree 12 := .close 9 0xb1a5a194b56391626532b132613251322130
private theorem box12112_26_gram705_checked : box12112_26_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram703_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram705_run (by decide +kernel)

def box12112_26_gram703 : Tree 12 := .split 4 0xb3729286a2857283 2 3 (46464721792967) box12112_26_gram704 box12112_26_gram705
private theorem box12112_26_gram703_checked : box12112_26_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram702_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram703_run box12112_26_gram703_left_eq box12112_26_gram703_right_eq box12112_26_gram704_checked box12112_26_gram705_checked

private def box12112_26_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram702_right.bind (run row12112Orientation.signs 14 0x325151ba5386a186a8b5b1a5b5635382a1825182b832a63286328132))).map Grid.toRows)
private def box12112_26_gram706_run0 : Option (Grid 12) := box12112_26_gram706_run0Rows.map Grid.ofRows
private theorem box12112_26_gram706_run0_eq : (box12112_26_gram702_right.bind (run row12112Orientation.signs 14 0x325151ba5386a186a8b5b1a5b5635382a1825182b832a63286328132)) = box12112_26_gram706_run0 := by decide +kernel

private theorem box12112_26_gram706_run : box12112_26_gram702_right.bind (run row12112Orientation.signs 14 0x325151ba5386a186a8b5b1a5b5635382a1825182b832a63286328132) = box12112_26_gram706_run0 :=
  box12112_26_gram706_run0_eq

def box12112_26_gram706 : Tree 12 := .close 14 0x325151ba5386a186a8b5b1a5b5635382a1825182b832a63286328132
private theorem box12112_26_gram706_checked : box12112_26_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram702_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram706_run (by decide +kernel)

def box12112_26_gram702 : Tree 12 := .split 27 0x6532b1325132a3b65386a8b5a265b873b563b372b2638163b37286328673b263b163b37276327283b263726372857683756365326132 2 8 (-129547090978454) box12112_26_gram703 box12112_26_gram706
private theorem box12112_26_gram702_checked : box12112_26_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram696_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram702_run box12112_26_gram702_left_eq box12112_26_gram702_right_eq box12112_26_gram703_checked box12112_26_gram706_checked

def box12112_26_gram696 : Tree 12 := .split 1 0x2130 3 6 (31898843939491) box12112_26_gram697 box12112_26_gram702
private theorem box12112_26_gram696_checked : box12112_26_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram694_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram696_run box12112_26_gram696_left_eq box12112_26_gram696_right_eq box12112_26_gram697_checked box12112_26_gram702_checked

def box12112_26_gram694 : Tree 12 := .split 1 0x7285 2 3 (40203911896087) box12112_26_gram695 box12112_26_gram696
private theorem box12112_26_gram694_checked : box12112_26_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram666_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram694_run box12112_26_gram694_left_eq box12112_26_gram694_right_eq box12112_26_gram695_checked box12112_26_gram696_checked

def box12112_26_gram666 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-140865401964690) box12112_26_gram667 box12112_26_gram694
theorem box12112_26_gram666_checked : box12112_26_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram665_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram666_run box12112_26_gram666_left_eq box12112_26_gram666_right_eq box12112_26_gram667_checked box12112_26_gram694_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
