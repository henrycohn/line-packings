module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram746_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_31_gram788_run0 : Option (Grid 12) := box12112_31_gram788_run0Rows.map Grid.ofRows
private theorem box12112_31_gram788_run0_eq : (box12112_31_gram746_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_31_gram788_run0 := by decide +kernel

private theorem box12112_31_gram788_run : box12112_31_gram746_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_31_gram788_run0 :=
  box12112_31_gram788_run0_eq

private def box12112_31_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram788_run0 0 0 2 3 (42237112476109) false).map Grid.toRows)
private def box12112_31_gram788_left : Option (Grid 12) := box12112_31_gram788_leftRows.map Grid.ofRows
private theorem box12112_31_gram788_left_eq : splitChild? row12112Orientation.signs box12112_31_gram788_run0 0 0 2 3 (42237112476109) false = box12112_31_gram788_left := by decide +kernel

private def box12112_31_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram788_run0 0 0 2 3 (42237112476109) true).map Grid.toRows)
private def box12112_31_gram788_right : Option (Grid 12) := box12112_31_gram788_rightRows.map Grid.ofRows
private theorem box12112_31_gram788_right_eq : splitChild? row12112Orientation.signs box12112_31_gram788_run0 0 0 2 3 (42237112476109) true = box12112_31_gram788_right := by decide +kernel

private def box12112_31_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram788_left.bind (run row12112Orientation.signs 28 0xa2b8a3b65386a8b5a285b873b563b263b372b832b263b37265328132b1305386b2638163b063b372a63286327283b2638652653261322130))).map Grid.toRows)
private def box12112_31_gram789_run0 : Option (Grid 12) := box12112_31_gram789_run0Rows.map Grid.ofRows
private theorem box12112_31_gram789_run0_eq : (box12112_31_gram788_left.bind (run row12112Orientation.signs 28 0xa2b8a3b65386a8b5a285b873b563b263b372b832b263b37265328132b1305386b2638163b063b372a63286327283b2638652653261322130)) = box12112_31_gram789_run0 := by decide +kernel

private theorem box12112_31_gram789_run : box12112_31_gram788_left.bind (run row12112Orientation.signs 28 0xa2b8a3b65386a8b5a285b873b563b263b372b832b263b37265328132b1305386b2638163b063b372a63286327283b2638652653261322130) = box12112_31_gram789_run0 :=
  box12112_31_gram789_run0_eq

private def box12112_31_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram789_run0 0 0 3 6 (33953014083306) false).map Grid.toRows)
private def box12112_31_gram789_left : Option (Grid 12) := box12112_31_gram789_leftRows.map Grid.ofRows
private theorem box12112_31_gram789_left_eq : splitChild? row12112Orientation.signs box12112_31_gram789_run0 0 0 3 6 (33953014083306) false = box12112_31_gram789_left := by decide +kernel

private def box12112_31_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram789_run0 0 0 3 6 (33953014083306) true).map Grid.toRows)
private def box12112_31_gram789_right : Option (Grid 12) := box12112_31_gram789_rightRows.map Grid.ofRows
private theorem box12112_31_gram789_right_eq : splitChild? row12112Orientation.signs box12112_31_gram789_run0 0 0 3 6 (33953014083306) true = box12112_31_gram789_right := by decide +kernel

private def box12112_31_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram789_left.bind (run row12112Orientation.signs 23 0x51bab1a55163b132a132a2b85386a186a8b5a3b5a365a265b873b563b372b832a6326532a2b85386a8b5b563b263))).map Grid.toRows)
private def box12112_31_gram790_run0 : Option (Grid 12) := box12112_31_gram790_run0Rows.map Grid.ofRows
private theorem box12112_31_gram790_run0_eq : (box12112_31_gram789_left.bind (run row12112Orientation.signs 23 0x51bab1a55163b132a132a2b85386a186a8b5a3b5a365a265b873b563b372b832a6326532a2b85386a8b5b563b263)) = box12112_31_gram790_run0 := by decide +kernel

private theorem box12112_31_gram790_run : box12112_31_gram789_left.bind (run row12112Orientation.signs 23 0x51bab1a55163b132a132a2b85386a186a8b5a3b5a365a265b873b563b372b832a6326532a2b85386a8b5b563b263) = box12112_31_gram790_run0 :=
  box12112_31_gram790_run0_eq

def box12112_31_gram790 : Tree 12 := .close 23 0x51bab1a55163b132a132a2b85386a186a8b5a3b5a365a265b873b563b372b832a6326532a2b85386a8b5b563b263
private theorem box12112_31_gram790_checked : box12112_31_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram789_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram790_run (by decide +kernel)

private def box12112_31_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram789_right.bind (run row12112Orientation.signs 21 0x51bab1a5b563b132a1325132a2b85386a186a8b5a3b5a365a265b563b26381635163a632863265326132))).map Grid.toRows)
private def box12112_31_gram791_run0 : Option (Grid 12) := box12112_31_gram791_run0Rows.map Grid.ofRows
private theorem box12112_31_gram791_run0_eq : (box12112_31_gram789_right.bind (run row12112Orientation.signs 21 0x51bab1a5b563b132a1325132a2b85386a186a8b5a3b5a365a265b563b26381635163a632863265326132)) = box12112_31_gram791_run0 := by decide +kernel

private theorem box12112_31_gram791_run : box12112_31_gram789_right.bind (run row12112Orientation.signs 21 0x51bab1a5b563b132a1325132a2b85386a186a8b5a3b5a365a265b563b26381635163a632863265326132) = box12112_31_gram791_run0 :=
  box12112_31_gram791_run0_eq

def box12112_31_gram791 : Tree 12 := .close 21 0x51bab1a5b563b132a1325132a2b85386a186a8b5a3b5a365a265b563b26381635163a632863265326132
private theorem box12112_31_gram791_checked : box12112_31_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram789_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram791_run (by decide +kernel)

def box12112_31_gram789 : Tree 12 := .split 28 0xa2b8a3b65386a8b5a285b873b563b263b372b832b263b37265328132b1305386b2638163b063b372a63286327283b2638652653261322130 3 6 (33953014083306) box12112_31_gram790 box12112_31_gram791
private theorem box12112_31_gram789_checked : box12112_31_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram788_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram789_run box12112_31_gram789_left_eq box12112_31_gram789_right_eq box12112_31_gram790_checked box12112_31_gram791_checked

private def box12112_31_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram788_right.bind (run row12112Orientation.signs 5 0x7283b162865261322130))).map Grid.toRows)
private def box12112_31_gram792_run0 : Option (Grid 12) := box12112_31_gram792_run0Rows.map Grid.ofRows
private theorem box12112_31_gram792_run0_eq : (box12112_31_gram788_right.bind (run row12112Orientation.signs 5 0x7283b162865261322130)) = box12112_31_gram792_run0 := by decide +kernel

private theorem box12112_31_gram792_run : box12112_31_gram788_right.bind (run row12112Orientation.signs 5 0x7283b162865261322130) = box12112_31_gram792_run0 :=
  box12112_31_gram792_run0_eq

private def box12112_31_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram792_run0 0 0 3 6 (33953014083306) false).map Grid.toRows)
private def box12112_31_gram792_left : Option (Grid 12) := box12112_31_gram792_leftRows.map Grid.ofRows
private theorem box12112_31_gram792_left_eq : splitChild? row12112Orientation.signs box12112_31_gram792_run0 0 0 3 6 (33953014083306) false = box12112_31_gram792_left := by decide +kernel

private def box12112_31_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram792_run0 0 0 3 6 (33953014083306) true).map Grid.toRows)
private def box12112_31_gram792_right : Option (Grid 12) := box12112_31_gram792_rightRows.map Grid.ofRows
private theorem box12112_31_gram792_right_eq : splitChild? row12112Orientation.signs box12112_31_gram792_run0 0 0 3 6 (33953014083306) true = box12112_31_gram792_right := by decide +kernel

private def box12112_31_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram792_left.bind (run row12112Orientation.signs 2 0x75637683))).map Grid.toRows)
private def box12112_31_gram793_run0 : Option (Grid 12) := box12112_31_gram793_run0Rows.map Grid.ofRows
private theorem box12112_31_gram793_run0_eq : (box12112_31_gram792_left.bind (run row12112Orientation.signs 2 0x75637683)) = box12112_31_gram793_run0 := by decide +kernel

private theorem box12112_31_gram793_run : box12112_31_gram792_left.bind (run row12112Orientation.signs 2 0x75637683) = box12112_31_gram793_run0 :=
  box12112_31_gram793_run0_eq

private def box12112_31_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram793_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram793_left : Option (Grid 12) := box12112_31_gram793_leftRows.map Grid.ofRows
private theorem box12112_31_gram793_left_eq : splitChild? row12112Orientation.signs box12112_31_gram793_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram793_left := by decide +kernel

private def box12112_31_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram793_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram793_right : Option (Grid 12) := box12112_31_gram793_rightRows.map Grid.ofRows
private theorem box12112_31_gram793_right_eq : splitChild? row12112Orientation.signs box12112_31_gram793_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram793_right := by decide +kernel

private def box12112_31_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram793_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3727283b263b37271327285b2639172753272857283))).map Grid.toRows)
private def box12112_31_gram794_run0 : Option (Grid 12) := box12112_31_gram794_run0Rows.map Grid.ofRows
private theorem box12112_31_gram794_run0_eq : (box12112_31_gram793_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3727283b263b37271327285b2639172753272857283)) = box12112_31_gram794_run0 := by decide +kernel

private theorem box12112_31_gram794_run : box12112_31_gram793_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b3727283b263b37271327285b2639172753272857283) = box12112_31_gram794_run0 :=
  box12112_31_gram794_run0_eq

private def box12112_31_gram794_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram794_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram794_left : Option (Grid 12) := box12112_31_gram794_leftRows.map Grid.ofRows
private theorem box12112_31_gram794_left_eq : splitChild? row12112Orientation.signs box12112_31_gram794_run0 0 0 2 3 (48142616650169) false = box12112_31_gram794_left := by decide +kernel

private def box12112_31_gram794_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram794_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram794_right : Option (Grid 12) := box12112_31_gram794_rightRows.map Grid.ofRows
private theorem box12112_31_gram794_right_eq : splitChild? row12112Orientation.signs box12112_31_gram794_run0 0 0 2 3 (48142616650169) true = box12112_31_gram794_right := by decide +kernel

private def box12112_31_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram794_left.bind (run row12112Orientation.signs 27 0x21b7b1a5a1949183b563b263a182b372936265328132713251329286a8b5a2857283b873b563b26381635382b372b832863265322130))).map Grid.toRows)
private def box12112_31_gram795_run0 : Option (Grid 12) := box12112_31_gram795_run0Rows.map Grid.ofRows
private theorem box12112_31_gram795_run0_eq : (box12112_31_gram794_left.bind (run row12112Orientation.signs 27 0x21b7b1a5a1949183b563b263a182b372936265328132713251329286a8b5a2857283b873b563b26381635382b372b832863265322130)) = box12112_31_gram795_run0 := by decide +kernel

private theorem box12112_31_gram795_run : box12112_31_gram794_left.bind (run row12112Orientation.signs 27 0x21b7b1a5a1949183b563b263a182b372936265328132713251329286a8b5a2857283b873b563b26381635382b372b832863265322130) = box12112_31_gram795_run0 :=
  box12112_31_gram795_run0_eq

def box12112_31_gram795 : Tree 12 := .close 27 0x21b7b1a5a1949183b563b263a182b372936265328132713251329286a8b5a2857283b873b563b26381635382b372b832863265322130
private theorem box12112_31_gram795_checked : box12112_31_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram794_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram795_run (by decide +kernel)

private def box12112_31_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram794_right.bind (run row12112Orientation.signs 13 0x325151bab1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_31_gram796_run0 : Option (Grid 12) := box12112_31_gram796_run0Rows.map Grid.ofRows
private theorem box12112_31_gram796_run0_eq : (box12112_31_gram794_right.bind (run row12112Orientation.signs 13 0x325151bab1a5a1949183b56393626532b1328132513292712130)) = box12112_31_gram796_run0 := by decide +kernel

private theorem box12112_31_gram796_run : box12112_31_gram794_right.bind (run row12112Orientation.signs 13 0x325151bab1a5a1949183b56393626532b1328132513292712130) = box12112_31_gram796_run0 :=
  box12112_31_gram796_run0_eq

def box12112_31_gram796 : Tree 12 := .close 13 0x325151bab1a5a1949183b56393626532b1328132513292712130
private theorem box12112_31_gram796_checked : box12112_31_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram794_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram796_run (by decide +kernel)

def box12112_31_gram794 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b3727283b263b37271327285b2639172753272857283 2 3 (48142616650169) box12112_31_gram795 box12112_31_gram796
private theorem box12112_31_gram794_checked : box12112_31_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram793_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram794_run box12112_31_gram794_left_eq box12112_31_gram794_right_eq box12112_31_gram795_checked box12112_31_gram796_checked

private def box12112_31_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram793_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b3726532b13251325386a186a8b5b873b863b563b263b372a6326532a365b263b37281325386b2767683728381638632))).map Grid.toRows)
private def box12112_31_gram797_run0 : Option (Grid 12) := box12112_31_gram797_run0Rows.map Grid.ofRows
private theorem box12112_31_gram797_run0_eq : (box12112_31_gram793_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b3726532b13251325386a186a8b5b873b863b563b263b372a6326532a365b263b37281325386b2767683728381638632)) = box12112_31_gram797_run0 := by decide +kernel

private theorem box12112_31_gram797_run : box12112_31_gram793_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b3726532b13251325386a186a8b5b873b863b563b263b372a6326532a365b263b37281325386b2767683728381638632) = box12112_31_gram797_run0 :=
  box12112_31_gram797_run0_eq

def box12112_31_gram797 : Tree 12 := .close 27 0x51bab1a5b563b3726532b13251325386a186a8b5b873b863b563b263b372a6326532a365b263b37281325386b2767683728381638632
private theorem box12112_31_gram797_checked : box12112_31_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram793_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram797_run (by decide +kernel)

def box12112_31_gram793 : Tree 12 := .split 2 0x75637683 2 8 (-131267027983806) box12112_31_gram794 box12112_31_gram797
private theorem box12112_31_gram793_checked : box12112_31_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram792_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram793_run box12112_31_gram793_left_eq box12112_31_gram793_right_eq box12112_31_gram794_checked box12112_31_gram797_checked

private def box12112_31_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram792_right.bind (run row12112Orientation.signs 8 0xb263b37272857563b263768386526532))).map Grid.toRows)
private def box12112_31_gram798_run0 : Option (Grid 12) := box12112_31_gram798_run0Rows.map Grid.ofRows
private theorem box12112_31_gram798_run0_eq : (box12112_31_gram792_right.bind (run row12112Orientation.signs 8 0xb263b37272857563b263768386526532)) = box12112_31_gram798_run0 := by decide +kernel

private theorem box12112_31_gram798_run : box12112_31_gram792_right.bind (run row12112Orientation.signs 8 0xb263b37272857563b263768386526532) = box12112_31_gram798_run0 :=
  box12112_31_gram798_run0_eq

private def box12112_31_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram798_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram798_left : Option (Grid 12) := box12112_31_gram798_leftRows.map Grid.ofRows
private theorem box12112_31_gram798_left_eq : splitChild? row12112Orientation.signs box12112_31_gram798_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram798_left := by decide +kernel

private def box12112_31_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram798_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram798_right : Option (Grid 12) := box12112_31_gram798_rightRows.map Grid.ofRows
private theorem box12112_31_gram798_right_eq : splitChild? row12112Orientation.signs box12112_31_gram798_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram798_right := by decide +kernel

private def box12112_31_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram798_left.bind (run row12112Orientation.signs 13 0xb263b372b263b37271327283b263b372917272857283b263b372))).map Grid.toRows)
private def box12112_31_gram799_run0 : Option (Grid 12) := box12112_31_gram799_run0Rows.map Grid.ofRows
private theorem box12112_31_gram799_run0_eq : (box12112_31_gram798_left.bind (run row12112Orientation.signs 13 0xb263b372b263b37271327283b263b372917272857283b263b372)) = box12112_31_gram799_run0 := by decide +kernel

private theorem box12112_31_gram799_run : box12112_31_gram798_left.bind (run row12112Orientation.signs 13 0xb263b372b263b37271327283b263b372917272857283b263b372) = box12112_31_gram799_run0 :=
  box12112_31_gram799_run0_eq

private def box12112_31_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram799_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram799_left : Option (Grid 12) := box12112_31_gram799_leftRows.map Grid.ofRows
private theorem box12112_31_gram799_left_eq : splitChild? row12112Orientation.signs box12112_31_gram799_run0 0 0 2 3 (48142616650169) false = box12112_31_gram799_left := by decide +kernel

private def box12112_31_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram799_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram799_right : Option (Grid 12) := box12112_31_gram799_rightRows.map Grid.ofRows
private theorem box12112_31_gram799_right_eq : splitChild? row12112Orientation.signs box12112_31_gram799_run0 0 0 2 3 (48142616650169) true = box12112_31_gram799_right := by decide +kernel

private def box12112_31_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram799_left.bind (run row12112Orientation.signs 26 0x51baa186a8b5b1a5b863b563a182b372b172a6326532813271325132a3b6a8b5a2657283b863b56381635382b372863265322130))).map Grid.toRows)
private def box12112_31_gram800_run0 : Option (Grid 12) := box12112_31_gram800_run0Rows.map Grid.ofRows
private theorem box12112_31_gram800_run0_eq : (box12112_31_gram799_left.bind (run row12112Orientation.signs 26 0x51baa186a8b5b1a5b863b563a182b372b172a6326532813271325132a3b6a8b5a2657283b863b56381635382b372863265322130)) = box12112_31_gram800_run0 := by decide +kernel

private theorem box12112_31_gram800_run : box12112_31_gram799_left.bind (run row12112Orientation.signs 26 0x51baa186a8b5b1a5b863b563a182b372b172a6326532813271325132a3b6a8b5a2657283b863b56381635382b372863265322130) = box12112_31_gram800_run0 :=
  box12112_31_gram800_run0_eq

def box12112_31_gram800 : Tree 12 := .close 26 0x51baa186a8b5b1a5b863b563a182b372b172a6326532813271325132a3b6a8b5a2657283b863b56381635382b372863265322130
private theorem box12112_31_gram800_checked : box12112_31_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram799_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram800_run (by decide +kernel)

private def box12112_31_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram799_right.bind (run row12112Orientation.signs 32 0x42b342a342934263a3b2a352a2b16451a251432154ba51ba4297a3b642a5a152b132a2b1b1a5a1949183b563b263b3729362a152a2b192715461b1a5a19472839183b563b26393626532b13281326132513292712130))).map Grid.toRows)
private def box12112_31_gram801_run0 : Option (Grid 12) := box12112_31_gram801_run0Rows.map Grid.ofRows
private theorem box12112_31_gram801_run0_eq : (box12112_31_gram799_right.bind (run row12112Orientation.signs 32 0x42b342a342934263a3b2a352a2b16451a251432154ba51ba4297a3b642a5a152b132a2b1b1a5a1949183b563b263b3729362a152a2b192715461b1a5a19472839183b563b26393626532b13281326132513292712130)) = box12112_31_gram801_run0 := by decide +kernel

private def box12112_31_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram801_run0.bind (run row12112Orientation.signs 11 0x42b342a342934263a3b2a352a2b16451a251432154ba))).map Grid.toRows)
private def box12112_31_gram801_run32 : Option (Grid 12) := box12112_31_gram801_run32Rows.map Grid.ofRows
private theorem box12112_31_gram801_run32_eq : (box12112_31_gram801_run0.bind (run row12112Orientation.signs 11 0x42b342a342934263a3b2a352a2b16451a251432154ba)) = box12112_31_gram801_run32 := by decide +kernel

private theorem box12112_31_gram801_run : box12112_31_gram799_right.bind (run row12112Orientation.signs 43 0x42b342a342934263a3b2a352a2b16451a251432154ba51ba4297a3b642a5a152b132a2b1b1a5a1949183b563b263b3729362a152a2b192715461b1a5a19472839183b563b26393626532b13281326132513292712130) = box12112_31_gram801_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x42b342a342934263a3b2a352a2b16451a251432154ba51ba4297a3b642a5a152b132a2b1b1a5a1949183b563b263b3729362a152a2b192715461b1a5a19472839183b563b26393626532b13281326132513292712130 box12112_31_gram801_run0_eq (box12112_31_gram801_run32_eq)

def box12112_31_gram801 : Tree 12 := .close 43 0x42b342a342934263a3b2a352a2b16451a251432154ba51ba4297a3b642a5a152b132a2b1b1a5a1949183b563b263b3729362a152a2b192715461b1a5a19472839183b563b26393626532b13281326132513292712130
private theorem box12112_31_gram801_checked : box12112_31_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram799_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram801_run (by decide +kernel)

def box12112_31_gram799 : Tree 12 := .split 13 0xb263b372b263b37271327283b263b372917272857283b263b372 2 3 (48142616650169) box12112_31_gram800 box12112_31_gram801
private theorem box12112_31_gram799_checked : box12112_31_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram798_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram799_run box12112_31_gram799_left_eq box12112_31_gram799_right_eq box12112_31_gram800_checked box12112_31_gram801_checked

private def box12112_31_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram798_right.bind (run row12112Orientation.signs 23 0x51baa1b5b1a5b563b372a152b1325132a2b85386a8b5a265b873b863b563b263b372653253867283b263b3728632))).map Grid.toRows)
private def box12112_31_gram802_run0 : Option (Grid 12) := box12112_31_gram802_run0Rows.map Grid.ofRows
private theorem box12112_31_gram802_run0_eq : (box12112_31_gram798_right.bind (run row12112Orientation.signs 23 0x51baa1b5b1a5b563b372a152b1325132a2b85386a8b5a265b873b863b563b263b372653253867283b263b3728632)) = box12112_31_gram802_run0 := by decide +kernel

private theorem box12112_31_gram802_run : box12112_31_gram798_right.bind (run row12112Orientation.signs 23 0x51baa1b5b1a5b563b372a152b1325132a2b85386a8b5a265b873b863b563b263b372653253867283b263b3728632) = box12112_31_gram802_run0 :=
  box12112_31_gram802_run0_eq

def box12112_31_gram802 : Tree 12 := .close 23 0x51baa1b5b1a5b563b372a152b1325132a2b85386a8b5a265b873b863b563b263b372653253867283b263b3728632
private theorem box12112_31_gram802_checked : box12112_31_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram798_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram802_run (by decide +kernel)

def box12112_31_gram798 : Tree 12 := .split 8 0xb263b37272857563b263768386526532 2 8 (-131267027983806) box12112_31_gram799 box12112_31_gram802
private theorem box12112_31_gram798_checked : box12112_31_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram792_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram798_run box12112_31_gram798_left_eq box12112_31_gram798_right_eq box12112_31_gram799_checked box12112_31_gram802_checked

def box12112_31_gram792 : Tree 12 := .split 5 0x7283b162865261322130 3 6 (33953014083306) box12112_31_gram793 box12112_31_gram798
private theorem box12112_31_gram792_checked : box12112_31_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram788_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram792_run box12112_31_gram792_left_eq box12112_31_gram792_right_eq box12112_31_gram793_checked box12112_31_gram798_checked

def box12112_31_gram788 : Tree 12 := .split 1 0x7285 2 3 (42237112476109) box12112_31_gram789 box12112_31_gram792
theorem box12112_31_gram788_checked : box12112_31_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram746_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram788_run box12112_31_gram788_left_eq box12112_31_gram788_right_eq box12112_31_gram789_checked box12112_31_gram792_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
