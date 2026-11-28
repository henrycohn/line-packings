module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram176_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_15_gram206_run0 : Option (Grid 12) := box12112_15_gram206_run0Rows.map Grid.ofRows
private theorem box12112_15_gram206_run0_eq : (box12112_15_gram176_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_15_gram206_run0 := by decide +kernel

private theorem box12112_15_gram206_run : box12112_15_gram176_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_15_gram206_run0 :=
  box12112_15_gram206_run0_eq

private def box12112_15_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram206_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram206_left : Option (Grid 12) := box12112_15_gram206_leftRows.map Grid.ofRows
private theorem box12112_15_gram206_left_eq : splitChild? row12112Orientation.signs box12112_15_gram206_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram206_left := by decide +kernel

private def box12112_15_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram206_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram206_right : Option (Grid 12) := box12112_15_gram206_rightRows.map Grid.ofRows
private theorem box12112_15_gram206_right_eq : splitChild? row12112Orientation.signs box12112_15_gram206_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram206_right := by decide +kernel

private theorem box12112_15_gram207_run : box12112_15_gram206_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram206_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram206_left

private def box12112_15_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram206_left 0 0 2 3 (35698171143084) false).map Grid.toRows)
private def box12112_15_gram207_left : Option (Grid 12) := box12112_15_gram207_leftRows.map Grid.ofRows
private theorem box12112_15_gram207_left_eq : splitChild? row12112Orientation.signs box12112_15_gram206_left 0 0 2 3 (35698171143084) false = box12112_15_gram207_left := by decide +kernel

private def box12112_15_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram206_left 0 0 2 3 (35698171143084) true).map Grid.toRows)
private def box12112_15_gram207_right : Option (Grid 12) := box12112_15_gram207_rightRows.map Grid.ofRows
private theorem box12112_15_gram207_right_eq : splitChild? row12112Orientation.signs box12112_15_gram206_left 0 0 2 3 (35698171143084) true = box12112_15_gram207_right := by decide +kernel

private def box12112_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram207_left.bind (run row12112Orientation.signs 7 0x4210768372838652653251322130))).map Grid.toRows)
private def box12112_15_gram208_run0 : Option (Grid 12) := box12112_15_gram208_run0Rows.map Grid.ofRows
private theorem box12112_15_gram208_run0_eq : (box12112_15_gram207_left.bind (run row12112Orientation.signs 7 0x4210768372838652653251322130)) = box12112_15_gram208_run0 := by decide +kernel

private theorem box12112_15_gram208_run : box12112_15_gram207_left.bind (run row12112Orientation.signs 7 0x4210768372838652653251322130) = box12112_15_gram208_run0 :=
  box12112_15_gram208_run0_eq

private def box12112_15_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram208_run0 0 0 3 6 (3565060736462) false).map Grid.toRows)
private def box12112_15_gram208_left : Option (Grid 12) := box12112_15_gram208_leftRows.map Grid.ofRows
private theorem box12112_15_gram208_left_eq : splitChild? row12112Orientation.signs box12112_15_gram208_run0 0 0 3 6 (3565060736462) false = box12112_15_gram208_left := by decide +kernel

private def box12112_15_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram208_run0 0 0 3 6 (3565060736462) true).map Grid.toRows)
private def box12112_15_gram208_right : Option (Grid 12) := box12112_15_gram208_rightRows.map Grid.ofRows
private theorem box12112_15_gram208_right_eq : splitChild? row12112Orientation.signs box12112_15_gram208_run0 0 0 3 6 (3565060736462) true = box12112_15_gram208_right := by decide +kernel

private def box12112_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram208_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3727283728575327285b1657563b263763265326132))).map Grid.toRows)
private def box12112_15_gram209_run0 : Option (Grid 12) := box12112_15_gram209_run0Rows.map Grid.ofRows
private theorem box12112_15_gram209_run0_eq : (box12112_15_gram208_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3727283728575327285b1657563b263763265326132)) = box12112_15_gram209_run0 := by decide +kernel

private theorem box12112_15_gram209_run : box12112_15_gram208_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3727283728575327285b1657563b263763265326132) = box12112_15_gram209_run0 :=
  box12112_15_gram209_run0_eq

private def box12112_15_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram209_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram209_left : Option (Grid 12) := box12112_15_gram209_leftRows.map Grid.ofRows
private theorem box12112_15_gram209_left_eq : splitChild? row12112Orientation.signs box12112_15_gram209_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram209_left := by decide +kernel

private def box12112_15_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram209_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram209_right : Option (Grid 12) := box12112_15_gram209_rightRows.map Grid.ofRows
private theorem box12112_15_gram209_right_eq : splitChild? row12112Orientation.signs box12112_15_gram209_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram209_right := by decide +kernel

private def box12112_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram209_left.bind (run row12112Orientation.signs 5 0x54bab563b263b3727283))).map Grid.toRows)
private def box12112_15_gram210_run0 : Option (Grid 12) := box12112_15_gram210_run0Rows.map Grid.ofRows
private theorem box12112_15_gram210_run0_eq : (box12112_15_gram209_left.bind (run row12112Orientation.signs 5 0x54bab563b263b3727283)) = box12112_15_gram210_run0 := by decide +kernel

private theorem box12112_15_gram210_run : box12112_15_gram209_left.bind (run row12112Orientation.signs 5 0x54bab563b263b3727283) = box12112_15_gram210_run0 :=
  box12112_15_gram210_run0_eq

private def box12112_15_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram210_run0 0 0 2 3 (28693373318102) false).map Grid.toRows)
private def box12112_15_gram210_left : Option (Grid 12) := box12112_15_gram210_leftRows.map Grid.ofRows
private theorem box12112_15_gram210_left_eq : splitChild? row12112Orientation.signs box12112_15_gram210_run0 0 0 2 3 (28693373318102) false = box12112_15_gram210_left := by decide +kernel

private def box12112_15_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram210_run0 0 0 2 3 (28693373318102) true).map Grid.toRows)
private def box12112_15_gram210_right : Option (Grid 12) := box12112_15_gram210_rightRows.map Grid.ofRows
private theorem box12112_15_gram210_right_eq : splitChild? row12112Orientation.signs box12112_15_gram210_run0 0 0 2 3 (28693373318102) true = box12112_15_gram210_right := by decide +kernel

private def box12112_15_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram210_left.bind (run row12112Orientation.signs 25 0x31b6b1a4b372a152b43242b14251421054baa2b8a8b57283b873b563b26351635382b372b8326532b432b132613242512130))).map Grid.toRows)
private def box12112_15_gram211_run0 : Option (Grid 12) := box12112_15_gram211_run0Rows.map Grid.ofRows
private theorem box12112_15_gram211_run0_eq : (box12112_15_gram210_left.bind (run row12112Orientation.signs 25 0x31b6b1a4b372a152b43242b14251421054baa2b8a8b57283b873b563b26351635382b372b8326532b432b132613242512130)) = box12112_15_gram211_run0 := by decide +kernel

private theorem box12112_15_gram211_run : box12112_15_gram210_left.bind (run row12112Orientation.signs 25 0x31b6b1a4b372a152b43242b14251421054baa2b8a8b57283b873b563b26351635382b372b8326532b432b132613242512130) = box12112_15_gram211_run0 :=
  box12112_15_gram211_run0_eq

def box12112_15_gram211 : Tree 12 := .close 25 0x31b6b1a4b372a152b43242b14251421054baa2b8a8b57283b873b563b26351635382b372b8326532b432b132613242512130
private theorem box12112_15_gram211_checked : box12112_15_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram210_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram211_run (by decide +kernel)

private def box12112_15_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram210_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_15_gram212_run0 : Option (Grid 12) := box12112_15_gram212_run0Rows.map Grid.ofRows
private theorem box12112_15_gram212_run0_eq : (box12112_15_gram210_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_15_gram212_run0 := by decide +kernel

private theorem box12112_15_gram212_run : box12112_15_gram210_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_15_gram212_run0 :=
  box12112_15_gram212_run0_eq

def box12112_15_gram212 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_15_gram212_checked : box12112_15_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram210_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram212_run (by decide +kernel)

def box12112_15_gram210 : Tree 12 := .split 5 0x54bab563b263b3727283 2 3 (28693373318102) box12112_15_gram211 box12112_15_gram212
private theorem box12112_15_gram210_checked : box12112_15_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram209_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram210_run box12112_15_gram210_left_eq box12112_15_gram210_right_eq box12112_15_gram211_checked box12112_15_gram212_checked

private def box12112_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram209_right.bind (run row12112Orientation.signs 29 0x51baa1b8a187a8b5a7b5b1a5b873b563b372a15275326532b13281325132a2b8b3875386a8b5a2857283b873b563816351635382b372b8328632))).map Grid.toRows)
private def box12112_15_gram213_run0 : Option (Grid 12) := box12112_15_gram213_run0Rows.map Grid.ofRows
private theorem box12112_15_gram213_run0_eq : (box12112_15_gram209_right.bind (run row12112Orientation.signs 29 0x51baa1b8a187a8b5a7b5b1a5b873b563b372a15275326532b13281325132a2b8b3875386a8b5a2857283b873b563816351635382b372b8328632)) = box12112_15_gram213_run0 := by decide +kernel

private theorem box12112_15_gram213_run : box12112_15_gram209_right.bind (run row12112Orientation.signs 29 0x51baa1b8a187a8b5a7b5b1a5b873b563b372a15275326532b13281325132a2b8b3875386a8b5a2857283b873b563816351635382b372b8328632) = box12112_15_gram213_run0 :=
  box12112_15_gram213_run0_eq

def box12112_15_gram213 : Tree 12 := .close 29 0x51baa1b8a187a8b5a7b5b1a5b873b563b372a15275326532b13281325132a2b8b3875386a8b5a2857283b873b563816351635382b372b8328632
private theorem box12112_15_gram213_checked : box12112_15_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram209_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram213_run (by decide +kernel)

def box12112_15_gram209 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b3727283728575327285b1657563b263763265326132 2 8 (-148913746987459) box12112_15_gram210 box12112_15_gram213
private theorem box12112_15_gram209_checked : box12112_15_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram208_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram209_run box12112_15_gram209_left_eq box12112_15_gram209_right_eq box12112_15_gram210_checked box12112_15_gram213_checked

private def box12112_15_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram208_right.bind (run row12112Orientation.signs 16 0xb263b372b263b163b3727283b263b3727285753272857563b263516365326132))).map Grid.toRows)
private def box12112_15_gram214_run0 : Option (Grid 12) := box12112_15_gram214_run0Rows.map Grid.ofRows
private theorem box12112_15_gram214_run0_eq : (box12112_15_gram208_right.bind (run row12112Orientation.signs 16 0xb263b372b263b163b3727283b263b3727285753272857563b263516365326132)) = box12112_15_gram214_run0 := by decide +kernel

private theorem box12112_15_gram214_run : box12112_15_gram208_right.bind (run row12112Orientation.signs 16 0xb263b372b263b163b3727283b263b3727285753272857563b263516365326132) = box12112_15_gram214_run0 :=
  box12112_15_gram214_run0_eq

private def box12112_15_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram214_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram214_left : Option (Grid 12) := box12112_15_gram214_leftRows.map Grid.ofRows
private theorem box12112_15_gram214_left_eq : splitChild? row12112Orientation.signs box12112_15_gram214_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram214_left := by decide +kernel

private def box12112_15_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram214_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram214_right : Option (Grid 12) := box12112_15_gram214_rightRows.map Grid.ofRows
private theorem box12112_15_gram214_right_eq : splitChild? row12112Orientation.signs box12112_15_gram214_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram214_right := by decide +kernel

private def box12112_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram214_left.bind (run row12112Orientation.signs 27 0xb1a4a154b453431054bab432b13242514031431054ba43b2b372b4324251403154bab563b26343b2b372425154ba7283b563b263b372))).map Grid.toRows)
private def box12112_15_gram215_run0 : Option (Grid 12) := box12112_15_gram215_run0Rows.map Grid.ofRows
private theorem box12112_15_gram215_run0_eq : (box12112_15_gram214_left.bind (run row12112Orientation.signs 27 0xb1a4a154b453431054bab432b13242514031431054ba43b2b372b4324251403154bab563b26343b2b372425154ba7283b563b263b372)) = box12112_15_gram215_run0 := by decide +kernel

private theorem box12112_15_gram215_run : box12112_15_gram214_left.bind (run row12112Orientation.signs 27 0xb1a4a154b453431054bab432b13242514031431054ba43b2b372b4324251403154bab563b26343b2b372425154ba7283b563b263b372) = box12112_15_gram215_run0 :=
  box12112_15_gram215_run0_eq

def box12112_15_gram215 : Tree 12 := .close 27 0xb1a4a154b453431054bab432b13242514031431054ba43b2b372b4324251403154bab563b26343b2b372425154ba7283b563b263b372
private theorem box12112_15_gram215_checked : box12112_15_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram214_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram215_run (by decide +kernel)

private def box12112_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram214_right.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5b873b563b372a1526532b13281325132a2b85386a8b57283b873b5638163b8328632))).map Grid.toRows)
private def box12112_15_gram216_run0 : Option (Grid 12) := box12112_15_gram216_run0Rows.map Grid.ofRows
private theorem box12112_15_gram216_run0_eq : (box12112_15_gram214_right.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5b873b563b372a1526532b13281325132a2b85386a8b57283b873b5638163b8328632)) = box12112_15_gram216_run0 := by decide +kernel

private theorem box12112_15_gram216_run : box12112_15_gram214_right.bind (run row12112Orientation.signs 20 0x51baa1b8b1a5b873b563b372a1526532b13281325132a2b85386a8b57283b873b5638163b8328632) = box12112_15_gram216_run0 :=
  box12112_15_gram216_run0_eq

def box12112_15_gram216 : Tree 12 := .close 20 0x51baa1b8b1a5b873b563b372a1526532b13281325132a2b85386a8b57283b873b5638163b8328632
private theorem box12112_15_gram216_checked : box12112_15_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram214_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram216_run (by decide +kernel)

def box12112_15_gram214 : Tree 12 := .split 16 0xb263b372b263b163b3727283b263b3727285753272857563b263516365326132 2 8 (-148913746987459) box12112_15_gram215 box12112_15_gram216
private theorem box12112_15_gram214_checked : box12112_15_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram208_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram214_run box12112_15_gram214_left_eq box12112_15_gram214_right_eq box12112_15_gram215_checked box12112_15_gram216_checked

def box12112_15_gram208 : Tree 12 := .split 7 0x4210768372838652653251322130 3 6 (3565060736462) box12112_15_gram209 box12112_15_gram214
private theorem box12112_15_gram208_checked : box12112_15_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram207_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram208_run box12112_15_gram208_left_eq box12112_15_gram208_right_eq box12112_15_gram209_checked box12112_15_gram214_checked

private def box12112_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram207_right.bind (run row12112Orientation.signs 15 0x728575327285753272855032752142107283726350638652513260322130))).map Grid.toRows)
private def box12112_15_gram217_run0 : Option (Grid 12) := box12112_15_gram217_run0Rows.map Grid.ofRows
private theorem box12112_15_gram217_run0_eq : (box12112_15_gram207_right.bind (run row12112Orientation.signs 15 0x728575327285753272855032752142107283726350638652513260322130)) = box12112_15_gram217_run0 := by decide +kernel

private theorem box12112_15_gram217_run : box12112_15_gram207_right.bind (run row12112Orientation.signs 15 0x728575327285753272855032752142107283726350638652513260322130) = box12112_15_gram217_run0 :=
  box12112_15_gram217_run0_eq

private def box12112_15_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram217_run0 0 0 3 6 (3565060736462) false).map Grid.toRows)
private def box12112_15_gram217_left : Option (Grid 12) := box12112_15_gram217_leftRows.map Grid.ofRows
private theorem box12112_15_gram217_left_eq : splitChild? row12112Orientation.signs box12112_15_gram217_run0 0 0 3 6 (3565060736462) false = box12112_15_gram217_left := by decide +kernel

private def box12112_15_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram217_run0 0 0 3 6 (3565060736462) true).map Grid.toRows)
private def box12112_15_gram217_right : Option (Grid 12) := box12112_15_gram217_rightRows.map Grid.ofRows
private theorem box12112_15_gram217_right_eq : splitChild? row12112Orientation.signs box12112_15_gram217_run0 0 0 3 6 (3565060736462) true = box12112_15_gram217_right := by decide +kernel

private def box12112_15_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram217_left.bind (run row12112Orientation.signs 7 0xb2639362b1626532613260329271))).map Grid.toRows)
private def box12112_15_gram218_run0 : Option (Grid 12) := box12112_15_gram218_run0Rows.map Grid.ofRows
private theorem box12112_15_gram218_run0_eq : (box12112_15_gram217_left.bind (run row12112Orientation.signs 7 0xb2639362b1626532613260329271)) = box12112_15_gram218_run0 := by decide +kernel

private theorem box12112_15_gram218_run : box12112_15_gram217_left.bind (run row12112Orientation.signs 7 0xb2639362b1626532613260329271) = box12112_15_gram218_run0 :=
  box12112_15_gram218_run0_eq

private def box12112_15_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram218_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram218_left : Option (Grid 12) := box12112_15_gram218_leftRows.map Grid.ofRows
private theorem box12112_15_gram218_left_eq : splitChild? row12112Orientation.signs box12112_15_gram218_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram218_left := by decide +kernel

private def box12112_15_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram218_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram218_right : Option (Grid 12) := box12112_15_gram218_rightRows.map Grid.ofRows
private theorem box12112_15_gram218_right_eq : splitChild? row12112Orientation.signs box12112_15_gram218_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram218_right := by decide +kernel

private def box12112_15_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram218_left.bind (run row12112Orientation.signs 32 0x4362643242b14251b4214321b480421054ba51ba42969286b1a56483b563b263b063b372b172b432849143914081b321869081969086b1a59183b863b563b263b3729362849192719071869092869086b263b372713270328690b263b372907172859183b26393629062753271327032b3879286a19472839183b8638152805286328132))).map Grid.toRows)
private def box12112_15_gram219_run0 : Option (Grid 12) := box12112_15_gram219_run0Rows.map Grid.ofRows
private theorem box12112_15_gram219_run0_eq : (box12112_15_gram218_left.bind (run row12112Orientation.signs 32 0x4362643242b14251b4214321b480421054ba51ba42969286b1a56483b563b263b063b372b172b432849143914081b321869081969086b1a59183b863b563b263b3729362849192719071869092869086b263b372713270328690b263b372907172859183b26393629062753271327032b3879286a19472839183b8638152805286328132)) = box12112_15_gram219_run0 := by decide +kernel

private def box12112_15_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram219_run0.bind (run row12112Orientation.signs 32 0x4362643242b14251b4214321b480421054ba51ba42969286b1a56483b563b263b063b372b172b432849143914081b321869081969086b1a59183b863b563b263b3729362))).map Grid.toRows)
private def box12112_15_gram219_run32 : Option (Grid 12) := box12112_15_gram219_run32Rows.map Grid.ofRows
private theorem box12112_15_gram219_run32_eq : (box12112_15_gram219_run0.bind (run row12112Orientation.signs 32 0x4362643242b14251b4214321b480421054ba51ba42969286b1a56483b563b263b063b372b172b432849143914081b321869081969086b1a59183b863b563b263b3729362)) = box12112_15_gram219_run32 := by decide +kernel

private def box12112_15_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram219_run32.bind (run row12112Orientation.signs 2 0x43626432))).map Grid.toRows)
private def box12112_15_gram219_run64 : Option (Grid 12) := box12112_15_gram219_run64Rows.map Grid.ofRows
private theorem box12112_15_gram219_run64_eq : (box12112_15_gram219_run32.bind (run row12112Orientation.signs 2 0x43626432)) = box12112_15_gram219_run64 := by decide +kernel

private theorem box12112_15_gram219_run : box12112_15_gram218_left.bind (run row12112Orientation.signs 66 0x4362643242b14251b4214321b480421054ba51ba42969286b1a56483b563b263b063b372b172b432849143914081b321869081969086b1a59183b863b563b263b3729362849192719071869092869086b263b372713270328690b263b372907172859183b26393629062753271327032b3879286a19472839183b8638152805286328132) = box12112_15_gram219_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0x4362643242b14251b4214321b480421054ba51ba42969286b1a56483b563b263b063b372b172b432849143914081b321869081969086b1a59183b863b563b263b3729362849192719071869092869086b263b372713270328690b263b372907172859183b26393629062753271327032b3879286a19472839183b8638152805286328132 box12112_15_gram219_run0_eq (run_from_eq row12112Orientation.signs 32 2 0x4362643242b14251b4214321b480421054ba51ba42969286b1a56483b563b263b063b372b172b432849143914081b321869081969086b1a59183b863b563b263b3729362 box12112_15_gram219_run32_eq (box12112_15_gram219_run64_eq))

def box12112_15_gram219 : Tree 12 := .close 66 0x4362643242b14251b4214321b480421054ba51ba42969286b1a56483b563b263b063b372b172b432849143914081b321869081969086b1a59183b863b563b263b3729362849192719071869092869086b263b372713270328690b263b372907172859183b26393629062753271327032b3879286a19472839183b8638152805286328132
private theorem box12112_15_gram219_checked : box12112_15_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram218_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram219_run (by decide +kernel)

private def box12112_15_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram218_right.bind (run row12112Orientation.signs 27 0xa0525032a2b1a0515031532151bab1a5b563b372a152b132a2b1b1a5b563b263b372b172b263b372b263b3727132a194728391838132))).map Grid.toRows)
private def box12112_15_gram220_run0 : Option (Grid 12) := box12112_15_gram220_run0Rows.map Grid.ofRows
private theorem box12112_15_gram220_run0_eq : (box12112_15_gram218_right.bind (run row12112Orientation.signs 27 0xa0525032a2b1a0515031532151bab1a5b563b372a152b132a2b1b1a5b563b263b372b172b263b372b263b3727132a194728391838132)) = box12112_15_gram220_run0 := by decide +kernel

private theorem box12112_15_gram220_run : box12112_15_gram218_right.bind (run row12112Orientation.signs 27 0xa0525032a2b1a0515031532151bab1a5b563b372a152b132a2b1b1a5b563b263b372b172b263b372b263b3727132a194728391838132) = box12112_15_gram220_run0 :=
  box12112_15_gram220_run0_eq

def box12112_15_gram220 : Tree 12 := .close 27 0xa0525032a2b1a0515031532151bab1a5b563b372a152b132a2b1b1a5b563b263b372b172b263b372b263b3727132a194728391838132
private theorem box12112_15_gram220_checked : box12112_15_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram220_run (by decide +kernel)

def box12112_15_gram218 : Tree 12 := .split 7 0xb2639362b1626532613260329271 2 8 (-148913746987459) box12112_15_gram219 box12112_15_gram220
private theorem box12112_15_gram218_checked : box12112_15_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram218_run box12112_15_gram218_left_eq box12112_15_gram218_right_eq box12112_15_gram219_checked box12112_15_gram220_checked

private def box12112_15_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram217_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b163b372b263b372b2639362653261329271))).map Grid.toRows)
private def box12112_15_gram221_run0 : Option (Grid 12) := box12112_15_gram221_run0Rows.map Grid.ofRows
private theorem box12112_15_gram221_run0_eq : (box12112_15_gram217_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b163b372b263b372b2639362653261329271)) = box12112_15_gram221_run0 := by decide +kernel

private theorem box12112_15_gram221_run : box12112_15_gram217_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b163b372b263b372b2639362653261329271) = box12112_15_gram221_run0 :=
  box12112_15_gram221_run0_eq

private def box12112_15_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram221_run0 0 0 2 8 (-148913746987459) false).map Grid.toRows)
private def box12112_15_gram221_left : Option (Grid 12) := box12112_15_gram221_leftRows.map Grid.ofRows
private theorem box12112_15_gram221_left_eq : splitChild? row12112Orientation.signs box12112_15_gram221_run0 0 0 2 8 (-148913746987459) false = box12112_15_gram221_left := by decide +kernel

private def box12112_15_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram221_run0 0 0 2 8 (-148913746987459) true).map Grid.toRows)
private def box12112_15_gram221_right : Option (Grid 12) := box12112_15_gram221_rightRows.map Grid.ofRows
private theorem box12112_15_gram221_right_eq : splitChild? row12112Orientation.signs box12112_15_gram221_run0 0 0 2 8 (-148913746987459) true = box12112_15_gram221_right := by decide +kernel

private def box12112_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram221_left.bind (run row12112Orientation.signs 14 0xa0525032a2b1a051532151bab1a5a1949183b5635082b372b1328132))).map Grid.toRows)
private def box12112_15_gram222_run0 : Option (Grid 12) := box12112_15_gram222_run0Rows.map Grid.ofRows
private theorem box12112_15_gram222_run0_eq : (box12112_15_gram221_left.bind (run row12112Orientation.signs 14 0xa0525032a2b1a051532151bab1a5a1949183b5635082b372b1328132)) = box12112_15_gram222_run0 := by decide +kernel

private theorem box12112_15_gram222_run : box12112_15_gram221_left.bind (run row12112Orientation.signs 14 0xa0525032a2b1a051532151bab1a5a1949183b5635082b372b1328132) = box12112_15_gram222_run0 :=
  box12112_15_gram222_run0_eq

def box12112_15_gram222 : Tree 12 := .close 14 0xa0525032a2b1a051532151bab1a5a1949183b5635082b372b1328132
private theorem box12112_15_gram222_checked : box12112_15_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram221_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram222_run (by decide +kernel)

private def box12112_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram221_right.bind (run row12112Orientation.signs 22 0xb1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b372b17271327283b263b3728132))).map Grid.toRows)
private def box12112_15_gram223_run0 : Option (Grid 12) := box12112_15_gram223_run0Rows.map Grid.ofRows
private theorem box12112_15_gram223_run0_eq : (box12112_15_gram221_right.bind (run row12112Orientation.signs 22 0xb1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b372b17271327283b263b3728132)) = box12112_15_gram223_run0 := by decide +kernel

private theorem box12112_15_gram223_run : box12112_15_gram221_right.bind (run row12112Orientation.signs 22 0xb1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b372b17271327283b263b3728132) = box12112_15_gram223_run0 :=
  box12112_15_gram223_run0_eq

def box12112_15_gram223 : Tree 12 := .close 22 0xb1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b372b17271327283b263b3728132
private theorem box12112_15_gram223_checked : box12112_15_gram223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram221_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram223_run (by decide +kernel)

def box12112_15_gram221 : Tree 12 := .split 14 0xb263b372b263b372b263b163b372b263b372b2639362653261329271 2 8 (-148913746987459) box12112_15_gram222 box12112_15_gram223
private theorem box12112_15_gram221_checked : box12112_15_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram221_run box12112_15_gram221_left_eq box12112_15_gram221_right_eq box12112_15_gram222_checked box12112_15_gram223_checked

def box12112_15_gram217 : Tree 12 := .split 15 0x728575327285753272855032752142107283726350638652513260322130 3 6 (3565060736462) box12112_15_gram218 box12112_15_gram221
private theorem box12112_15_gram217_checked : box12112_15_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram207_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram217_run box12112_15_gram217_left_eq box12112_15_gram217_right_eq box12112_15_gram218_checked box12112_15_gram221_checked

def box12112_15_gram207 : Tree 12 := .split 0 0x0 2 3 (35698171143084) box12112_15_gram208 box12112_15_gram217
private theorem box12112_15_gram207_checked : box12112_15_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram206_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram207_run box12112_15_gram207_left_eq box12112_15_gram207_right_eq box12112_15_gram208_checked box12112_15_gram217_checked

private def box12112_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram206_right.bind (run row12112Orientation.signs 32 0xb2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b372538676b3b2637263b3726532538676b3b2637263b372653276b3b263b372b263b372b263b372b1657283b26372b65386b3767683816386328652))).map Grid.toRows)
private def box12112_15_gram224_run0 : Option (Grid 12) := box12112_15_gram224_run0Rows.map Grid.ofRows
private theorem box12112_15_gram224_run0_eq : (box12112_15_gram206_right.bind (run row12112Orientation.signs 32 0xb2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b372538676b3b2637263b3726532538676b3b2637263b372653276b3b263b372b263b372b263b372b1657283b26372b65386b3767683816386328652)) = box12112_15_gram224_run0 := by decide +kernel

private def box12112_15_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram224_run0.bind (run row12112Orientation.signs 12 0xb2637263b37276b3b2637263b37276b3b2637263b37276b3))).map Grid.toRows)
private def box12112_15_gram224_run32 : Option (Grid 12) := box12112_15_gram224_run32Rows.map Grid.ofRows
private theorem box12112_15_gram224_run32_eq : (box12112_15_gram224_run0.bind (run row12112Orientation.signs 12 0xb2637263b37276b3b2637263b37276b3b2637263b37276b3)) = box12112_15_gram224_run32 := by decide +kernel

private theorem box12112_15_gram224_run : box12112_15_gram206_right.bind (run row12112Orientation.signs 44 0xb2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b372538676b3b2637263b3726532538676b3b2637263b372653276b3b263b372b263b372b263b372b1657283b26372b65386b3767683816386328652) = box12112_15_gram224_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b372538676b3b2637263b3726532538676b3b2637263b372653276b3b263b372b263b372b263b372b1657283b26372b65386b3767683816386328652 box12112_15_gram224_run0_eq (box12112_15_gram224_run32_eq)

private def box12112_15_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram224_run32 0 0 2 3 (35698171143084) false).map Grid.toRows)
private def box12112_15_gram224_left : Option (Grid 12) := box12112_15_gram224_leftRows.map Grid.ofRows
private theorem box12112_15_gram224_left_eq : splitChild? row12112Orientation.signs box12112_15_gram224_run32 0 0 2 3 (35698171143084) false = box12112_15_gram224_left := by decide +kernel

private def box12112_15_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram224_run32 0 0 2 3 (35698171143084) true).map Grid.toRows)
private def box12112_15_gram224_right : Option (Grid 12) := box12112_15_gram224_rightRows.map Grid.ofRows
private theorem box12112_15_gram224_right_eq : splitChild? row12112Orientation.signs box12112_15_gram224_run32 0 0 2 3 (35698171143084) true = box12112_15_gram224_right := by decide +kernel

private def box12112_15_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram224_left.bind (run row12112Orientation.signs 20 0x51baa187a8b5a7b5b873b5637563516375326532b132b38753867283b873b8328632813261322130))).map Grid.toRows)
private def box12112_15_gram225_run0 : Option (Grid 12) := box12112_15_gram225_run0Rows.map Grid.ofRows
private theorem box12112_15_gram225_run0_eq : (box12112_15_gram224_left.bind (run row12112Orientation.signs 20 0x51baa187a8b5a7b5b873b5637563516375326532b132b38753867283b873b8328632813261322130)) = box12112_15_gram225_run0 := by decide +kernel

private theorem box12112_15_gram225_run : box12112_15_gram224_left.bind (run row12112Orientation.signs 20 0x51baa187a8b5a7b5b873b5637563516375326532b132b38753867283b873b8328632813261322130) = box12112_15_gram225_run0 :=
  box12112_15_gram225_run0_eq

def box12112_15_gram225 : Tree 12 := .close 20 0x51baa187a8b5a7b5b873b5637563516375326532b132b38753867283b873b8328632813261322130
private theorem box12112_15_gram225_checked : box12112_15_gram225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram224_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram225_run (by decide +kernel)

private def box12112_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram224_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563b372a152b832b1325132a2b1b3215386b1a5b563b263b372a1526532b1325132a2b85386a8b5a2857283b873b563b263b372b8328632653281322130))).map Grid.toRows)
private def box12112_15_gram226_run0 : Option (Grid 12) := box12112_15_gram226_run0Rows.map Grid.ofRows
private theorem box12112_15_gram226_run0_eq : (box12112_15_gram224_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563b372a152b832b1325132a2b1b3215386b1a5b563b263b372a1526532b1325132a2b85386a8b5a2857283b873b563b263b372b8328632653281322130)) = box12112_15_gram226_run0 := by decide +kernel

private def box12112_15_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram226_run0.bind (run row12112Orientation.signs 4 0x51baa1b8a8b5b1a5))).map Grid.toRows)
private def box12112_15_gram226_run32 : Option (Grid 12) := box12112_15_gram226_run32Rows.map Grid.ofRows
private theorem box12112_15_gram226_run32_eq : (box12112_15_gram226_run0.bind (run row12112Orientation.signs 4 0x51baa1b8a8b5b1a5)) = box12112_15_gram226_run32 := by decide +kernel

private theorem box12112_15_gram226_run : box12112_15_gram224_right.bind (run row12112Orientation.signs 36 0x51baa1b8a8b5b1a5b873b563b372a152b832b1325132a2b1b3215386b1a5b563b263b372a1526532b1325132a2b85386a8b5a2857283b873b563b263b372b8328632653281322130) = box12112_15_gram226_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51baa1b8a8b5b1a5b873b563b372a152b832b1325132a2b1b3215386b1a5b563b263b372a1526532b1325132a2b85386a8b5a2857283b873b563b263b372b8328632653281322130 box12112_15_gram226_run0_eq (box12112_15_gram226_run32_eq)

def box12112_15_gram226 : Tree 12 := .close 36 0x51baa1b8a8b5b1a5b873b563b372a152b832b1325132a2b1b3215386b1a5b563b263b372a1526532b1325132a2b85386a8b5a2857283b873b563b263b372b8328632653281322130
private theorem box12112_15_gram226_checked : box12112_15_gram226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram224_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram226_run (by decide +kernel)

def box12112_15_gram224 : Tree 12 := .split 44 0xb2637263b37276b3b2637263b37276b3b2637263b37276b3b2637263b372538676b3b2637263b3726532538676b3b2637263b372653276b3b263b372b263b372b263b372b1657283b26372b65386b3767683816386328652 2 3 (35698171143084) box12112_15_gram225 box12112_15_gram226
private theorem box12112_15_gram224_checked : box12112_15_gram224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram206_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram224_run box12112_15_gram224_left_eq box12112_15_gram224_right_eq box12112_15_gram225_checked box12112_15_gram226_checked

def box12112_15_gram206 : Tree 12 := .split 4 0x5163516265326132 2 8 (-137347822306155) box12112_15_gram207 box12112_15_gram224
theorem box12112_15_gram206_checked : box12112_15_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram176_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram206_run box12112_15_gram206_left_eq box12112_15_gram206_right_eq box12112_15_gram207_checked box12112_15_gram224_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
