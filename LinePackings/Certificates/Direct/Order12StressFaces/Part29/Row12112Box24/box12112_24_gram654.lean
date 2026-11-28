module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram653_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_24_gram654_run0 : Option (Grid 12) := box12112_24_gram654_run0Rows.map Grid.ofRows
private theorem box12112_24_gram654_run0_eq : (box12112_24_gram653_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_24_gram654_run0 := by decide +kernel

private theorem box12112_24_gram654_run : box12112_24_gram653_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_24_gram654_run0 :=
  box12112_24_gram654_run0_eq

private def box12112_24_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram654_run0 0 0 2 8 (-140224205541156) false).map Grid.toRows)
private def box12112_24_gram654_left : Option (Grid 12) := box12112_24_gram654_leftRows.map Grid.ofRows
private theorem box12112_24_gram654_left_eq : splitChild? row12112Orientation.signs box12112_24_gram654_run0 0 0 2 8 (-140224205541156) false = box12112_24_gram654_left := by decide +kernel

private def box12112_24_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram654_run0 0 0 2 8 (-140224205541156) true).map Grid.toRows)
private def box12112_24_gram654_right : Option (Grid 12) := box12112_24_gram654_rightRows.map Grid.ofRows
private theorem box12112_24_gram654_right_eq : splitChild? row12112Orientation.signs box12112_24_gram654_run0 0 0 2 8 (-140224205541156) true = box12112_24_gram654_right := by decide +kernel

private theorem box12112_24_gram655_run : box12112_24_gram654_left.bind (run row12112Orientation.signs 0 0x0) = box12112_24_gram654_left :=
  run_from_zero row12112Orientation.signs 0 box12112_24_gram654_left

private def box12112_24_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram654_left 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram655_left : Option (Grid 12) := box12112_24_gram655_leftRows.map Grid.ofRows
private theorem box12112_24_gram655_left_eq : splitChild? row12112Orientation.signs box12112_24_gram654_left 0 0 2 3 (39387517609917) false = box12112_24_gram655_left := by decide +kernel

private def box12112_24_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram654_left 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram655_right : Option (Grid 12) := box12112_24_gram655_rightRows.map Grid.ofRows
private theorem box12112_24_gram655_right_eq : splitChild? row12112Orientation.signs box12112_24_gram654_left 0 0 2 3 (39387517609917) true = box12112_24_gram655_right := by decide +kernel

private def box12112_24_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram655_left.bind (run row12112Orientation.signs 3 0x421072832130))).map Grid.toRows)
private def box12112_24_gram656_run0 : Option (Grid 12) := box12112_24_gram656_run0Rows.map Grid.ofRows
private theorem box12112_24_gram656_run0_eq : (box12112_24_gram655_left.bind (run row12112Orientation.signs 3 0x421072832130)) = box12112_24_gram656_run0 := by decide +kernel

private theorem box12112_24_gram656_run : box12112_24_gram655_left.bind (run row12112Orientation.signs 3 0x421072832130) = box12112_24_gram656_run0 :=
  box12112_24_gram656_run0_eq

private def box12112_24_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram656_run0 0 0 3 6 (31084252076401) false).map Grid.toRows)
private def box12112_24_gram656_left : Option (Grid 12) := box12112_24_gram656_leftRows.map Grid.ofRows
private theorem box12112_24_gram656_left_eq : splitChild? row12112Orientation.signs box12112_24_gram656_run0 0 0 3 6 (31084252076401) false = box12112_24_gram656_left := by decide +kernel

private def box12112_24_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram656_run0 0 0 3 6 (31084252076401) true).map Grid.toRows)
private def box12112_24_gram656_right : Option (Grid 12) := box12112_24_gram656_rightRows.map Grid.ofRows
private theorem box12112_24_gram656_right_eq : splitChild? row12112Orientation.signs box12112_24_gram656_run0 0 0 3 6 (31084252076401) true = box12112_24_gram656_right := by decide +kernel

private def box12112_24_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram656_left.bind (run row12112Orientation.signs 18 0x7285b263b163b3727532b263b3727285b263b372753272857563b2635163763265326132))).map Grid.toRows)
private def box12112_24_gram657_run0 : Option (Grid 12) := box12112_24_gram657_run0Rows.map Grid.ofRows
private theorem box12112_24_gram657_run0_eq : (box12112_24_gram656_left.bind (run row12112Orientation.signs 18 0x7285b263b163b3727532b263b3727285b263b372753272857563b2635163763265326132)) = box12112_24_gram657_run0 := by decide +kernel

private theorem box12112_24_gram657_run : box12112_24_gram656_left.bind (run row12112Orientation.signs 18 0x7285b263b163b3727532b263b3727285b263b372753272857563b2635163763265326132) = box12112_24_gram657_run0 :=
  box12112_24_gram657_run0_eq

private def box12112_24_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram657_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram657_left : Option (Grid 12) := box12112_24_gram657_leftRows.map Grid.ofRows
private theorem box12112_24_gram657_left_eq : splitChild? row12112Orientation.signs box12112_24_gram657_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram657_left := by decide +kernel

private def box12112_24_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram657_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram657_right : Option (Grid 12) := box12112_24_gram657_rightRows.map Grid.ofRows
private theorem box12112_24_gram657_right_eq : splitChild? row12112Orientation.signs box12112_24_gram657_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram657_right := by decide +kernel

private def box12112_24_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram657_left.bind (run row12112Orientation.signs 9 0xb372b263b372917271327285753272835082))).map Grid.toRows)
private def box12112_24_gram658_run0 : Option (Grid 12) := box12112_24_gram658_run0Rows.map Grid.ofRows
private theorem box12112_24_gram658_run0_eq : (box12112_24_gram657_left.bind (run row12112Orientation.signs 9 0xb372b263b372917271327285753272835082)) = box12112_24_gram658_run0 := by decide +kernel

private theorem box12112_24_gram658_run : box12112_24_gram657_left.bind (run row12112Orientation.signs 9 0xb372b263b372917271327285753272835082) = box12112_24_gram658_run0 :=
  box12112_24_gram658_run0_eq

private def box12112_24_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram658_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram658_left : Option (Grid 12) := box12112_24_gram658_leftRows.map Grid.ofRows
private theorem box12112_24_gram658_left_eq : splitChild? row12112Orientation.signs box12112_24_gram658_run0 0 0 2 3 (32987839547187) false = box12112_24_gram658_left := by decide +kernel

private def box12112_24_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram658_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram658_right : Option (Grid 12) := box12112_24_gram658_rightRows.map Grid.ofRows
private theorem box12112_24_gram658_right_eq : splitChild? row12112Orientation.signs box12112_24_gram658_run0 0 0 2 3 (32987839547187) true = box12112_24_gram658_right := by decide +kernel

private def box12112_24_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram658_left.bind (run row12112Orientation.signs 25 0xb1a4a154b432b132431054bab43242514051431054bab372b43242514051421054bab563b2635163b3725062653261322130))).map Grid.toRows)
private def box12112_24_gram659_run0 : Option (Grid 12) := box12112_24_gram659_run0Rows.map Grid.ofRows
private theorem box12112_24_gram659_run0_eq : (box12112_24_gram658_left.bind (run row12112Orientation.signs 25 0xb1a4a154b432b132431054bab43242514051431054bab372b43242514051421054bab563b2635163b3725062653261322130)) = box12112_24_gram659_run0 := by decide +kernel

private theorem box12112_24_gram659_run : box12112_24_gram658_left.bind (run row12112Orientation.signs 25 0xb1a4a154b432b132431054bab43242514051431054bab372b43242514051421054bab563b2635163b3725062653261322130) = box12112_24_gram659_run0 :=
  box12112_24_gram659_run0_eq

def box12112_24_gram659 : Tree 12 := .close 25 0xb1a4a154b432b132431054bab43242514051431054bab372b43242514051421054bab563b2635163b3725062653261322130
private theorem box12112_24_gram659_checked : box12112_24_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram658_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram659_run (by decide +kernel)

private def box12112_24_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram658_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_24_gram660_run0 : Option (Grid 12) := box12112_24_gram660_run0Rows.map Grid.ofRows
private theorem box12112_24_gram660_run0_eq : (box12112_24_gram658_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b56393626532b1328132513292712130)) = box12112_24_gram660_run0 := by decide +kernel

private theorem box12112_24_gram660_run : box12112_24_gram658_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b56393626532b1328132513292712130) = box12112_24_gram660_run0 :=
  box12112_24_gram660_run0_eq

def box12112_24_gram660 : Tree 12 := .close 13 0x805151bab1a5a1949183b56393626532b1328132513292712130
private theorem box12112_24_gram660_checked : box12112_24_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram658_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram660_run (by decide +kernel)

def box12112_24_gram658 : Tree 12 := .split 9 0xb372b263b372917271327285753272835082 2 3 (32987839547187) box12112_24_gram659 box12112_24_gram660
private theorem box12112_24_gram658_checked : box12112_24_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram657_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram658_run box12112_24_gram658_left_eq box12112_24_gram658_right_eq box12112_24_gram659_checked box12112_24_gram660_checked

private def box12112_24_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram657_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310403143b2425154baa186a6b2b432425154baa2b8a8b5a3b5b873b563b263b372b832b432b263b3726532813251324298a3b653869286a285b2638163b37286327283b263b3728652))).map Grid.toRows)
private def box12112_24_gram661_run0 : Option (Grid 12) := box12112_24_gram661_run0Rows.map Grid.ofRows
private theorem box12112_24_gram661_run0_eq : (box12112_24_gram657_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a3414310403143b2425154baa186a6b2b432425154baa2b8a8b5a3b5b873b563b263b372b832b432b263b3726532813251324298a3b653869286a285b2638163b37286327283b263b3728652)) = box12112_24_gram661_run0 := by decide +kernel

private def box12112_24_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram661_run0.bind (run row12112Orientation.signs 10 0xb1a4b432b132a132a3414310403143b2425154ba))).map Grid.toRows)
private def box12112_24_gram661_run32 : Option (Grid 12) := box12112_24_gram661_run32Rows.map Grid.ofRows
private theorem box12112_24_gram661_run32_eq : (box12112_24_gram661_run0.bind (run row12112Orientation.signs 10 0xb1a4b432b132a132a3414310403143b2425154ba)) = box12112_24_gram661_run32 := by decide +kernel

private theorem box12112_24_gram661_run : box12112_24_gram657_right.bind (run row12112Orientation.signs 42 0xb1a4b432b132a132a3414310403143b2425154baa186a6b2b432425154baa2b8a8b5a3b5b873b563b263b372b832b432b263b3726532813251324298a3b653869286a285b2638163b37286327283b263b3728652) = box12112_24_gram661_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a4b432b132a132a3414310403143b2425154baa186a6b2b432425154baa2b8a8b5a3b5b873b563b263b372b832b432b263b3726532813251324298a3b653869286a285b2638163b37286327283b263b3728652 box12112_24_gram661_run0_eq (box12112_24_gram661_run32_eq)

def box12112_24_gram661 : Tree 12 := .close 42 0xb1a4b432b132a132a3414310403143b2425154baa186a6b2b432425154baa2b8a8b5a3b5b873b563b263b372b832b432b263b3726532813251324298a3b653869286a285b2638163b37286327283b263b3728652
private theorem box12112_24_gram661_checked : box12112_24_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram657_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram661_run (by decide +kernel)

def box12112_24_gram657 : Tree 12 := .split 18 0x7285b263b163b3727532b263b3727285b263b372753272857563b2635163763265326132 2 8 (-151587809946826) box12112_24_gram658 box12112_24_gram661
private theorem box12112_24_gram657_checked : box12112_24_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram656_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram657_run box12112_24_gram657_left_eq box12112_24_gram657_right_eq box12112_24_gram658_checked box12112_24_gram661_checked

private def box12112_24_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram656_right.bind (run row12112Orientation.signs 9 0x728575327285b1657563b263516365326132))).map Grid.toRows)
private def box12112_24_gram662_run0 : Option (Grid 12) := box12112_24_gram662_run0Rows.map Grid.ofRows
private theorem box12112_24_gram662_run0_eq : (box12112_24_gram656_right.bind (run row12112Orientation.signs 9 0x728575327285b1657563b263516365326132)) = box12112_24_gram662_run0 := by decide +kernel

private theorem box12112_24_gram662_run : box12112_24_gram656_right.bind (run row12112Orientation.signs 9 0x728575327285b1657563b263516365326132) = box12112_24_gram662_run0 :=
  box12112_24_gram662_run0_eq

private def box12112_24_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram662_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram662_left : Option (Grid 12) := box12112_24_gram662_leftRows.map Grid.ofRows
private theorem box12112_24_gram662_left_eq : splitChild? row12112Orientation.signs box12112_24_gram662_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram662_left := by decide +kernel

private def box12112_24_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram662_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram662_right : Option (Grid 12) := box12112_24_gram662_rightRows.map Grid.ofRows
private theorem box12112_24_gram662_right_eq : splitChild? row12112Orientation.signs box12112_24_gram662_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram662_right := by decide +kernel

private def box12112_24_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram662_left.bind (run row12112Orientation.signs 12 0xb3727285b263b3727532b263b372a2857283b2635082b372))).map Grid.toRows)
private def box12112_24_gram663_run0 : Option (Grid 12) := box12112_24_gram663_run0Rows.map Grid.ofRows
private theorem box12112_24_gram663_run0_eq : (box12112_24_gram662_left.bind (run row12112Orientation.signs 12 0xb3727285b263b3727532b263b372a2857283b2635082b372)) = box12112_24_gram663_run0 := by decide +kernel

private theorem box12112_24_gram663_run : box12112_24_gram662_left.bind (run row12112Orientation.signs 12 0xb3727285b263b3727532b263b372a2857283b2635082b372) = box12112_24_gram663_run0 :=
  box12112_24_gram663_run0_eq

private def box12112_24_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram663_run0 0 0 2 3 (32987839547187) false).map Grid.toRows)
private def box12112_24_gram663_left : Option (Grid 12) := box12112_24_gram663_leftRows.map Grid.ofRows
private theorem box12112_24_gram663_left_eq : splitChild? row12112Orientation.signs box12112_24_gram663_run0 0 0 2 3 (32987839547187) false = box12112_24_gram663_left := by decide +kernel

private def box12112_24_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram663_run0 0 0 2 3 (32987839547187) true).map Grid.toRows)
private def box12112_24_gram663_right : Option (Grid 12) := box12112_24_gram663_rightRows.map Grid.ofRows
private theorem box12112_24_gram663_right_eq : splitChild? row12112Orientation.signs box12112_24_gram663_run0 0 0 2 3 (32987839547187) true = box12112_24_gram663_right := by decide +kernel

private def box12112_24_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram663_left.bind (run row12112Orientation.signs 28 0xb1a4b432b132a132a3414310a3b5a154b56343b24251405154baa3b6b372a632b4324251421054ba7283b563b2635163b372653261322130))).map Grid.toRows)
private def box12112_24_gram664_run0 : Option (Grid 12) := box12112_24_gram664_run0Rows.map Grid.ofRows
private theorem box12112_24_gram664_run0_eq : (box12112_24_gram663_left.bind (run row12112Orientation.signs 28 0xb1a4b432b132a132a3414310a3b5a154b56343b24251405154baa3b6b372a632b4324251421054ba7283b563b2635163b372653261322130)) = box12112_24_gram664_run0 := by decide +kernel

private theorem box12112_24_gram664_run : box12112_24_gram663_left.bind (run row12112Orientation.signs 28 0xb1a4b432b132a132a3414310a3b5a154b56343b24251405154baa3b6b372a632b4324251421054ba7283b563b2635163b372653261322130) = box12112_24_gram664_run0 :=
  box12112_24_gram664_run0_eq

def box12112_24_gram664 : Tree 12 := .close 28 0xb1a4b432b132a132a3414310a3b5a154b56343b24251405154baa3b6b372a632b4324251421054ba7283b563b2635163b372653261322130
private theorem box12112_24_gram664_checked : box12112_24_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram663_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram664_run (by decide +kernel)

private def box12112_24_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram663_right.bind (run row12112Orientation.signs 26 0x51bab1a5a1949183b563b3729362b1329271a150a0b8a0b6a8b5b563b263b063806250628652b832a63281327132513260322130))).map Grid.toRows)
private def box12112_24_gram665_run0 : Option (Grid 12) := box12112_24_gram665_run0Rows.map Grid.ofRows
private theorem box12112_24_gram665_run0_eq : (box12112_24_gram663_right.bind (run row12112Orientation.signs 26 0x51bab1a5a1949183b563b3729362b1329271a150a0b8a0b6a8b5b563b263b063806250628652b832a63281327132513260322130)) = box12112_24_gram665_run0 := by decide +kernel

private theorem box12112_24_gram665_run : box12112_24_gram663_right.bind (run row12112Orientation.signs 26 0x51bab1a5a1949183b563b3729362b1329271a150a0b8a0b6a8b5b563b263b063806250628652b832a63281327132513260322130) = box12112_24_gram665_run0 :=
  box12112_24_gram665_run0_eq

def box12112_24_gram665 : Tree 12 := .close 26 0x51bab1a5a1949183b563b3729362b1329271a150a0b8a0b6a8b5b563b263b063806250628652b832a63281327132513260322130
private theorem box12112_24_gram665_checked : box12112_24_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram663_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram665_run (by decide +kernel)

def box12112_24_gram663 : Tree 12 := .split 12 0xb3727285b263b3727532b263b372a2857283b2635082b372 2 3 (32987839547187) box12112_24_gram664 box12112_24_gram665
private theorem box12112_24_gram663_checked : box12112_24_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram662_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram663_run box12112_24_gram663_left_eq box12112_24_gram663_right_eq box12112_24_gram664_checked box12112_24_gram665_checked

private def box12112_24_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram662_right.bind (run row12112Orientation.signs 32 0x43515431431054ba51bab1a543b2b432b132a1324251405154baa2b8a186a8b5a3b5b873b563a6b2b372b832b432a2b8a8b5a365b873b563b263b372b8326532813251324298a3b653869286a285b2638163b37286327283b2635082b3728652))).map Grid.toRows)
private def box12112_24_gram666_run0 : Option (Grid 12) := box12112_24_gram666_run0Rows.map Grid.ofRows
private theorem box12112_24_gram666_run0_eq : (box12112_24_gram662_right.bind (run row12112Orientation.signs 32 0x43515431431054ba51bab1a543b2b432b132a1324251405154baa2b8a186a8b5a3b5b873b563a6b2b372b832b432a2b8a8b5a365b873b563b263b372b8326532813251324298a3b653869286a285b2638163b37286327283b2635082b3728652)) = box12112_24_gram666_run0 := by decide +kernel

private def box12112_24_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram666_run0.bind (run row12112Orientation.signs 16 0x43515431431054ba51bab1a543b2b432b132a1324251405154baa2b8a186a8b5))).map Grid.toRows)
private def box12112_24_gram666_run32 : Option (Grid 12) := box12112_24_gram666_run32Rows.map Grid.ofRows
private theorem box12112_24_gram666_run32_eq : (box12112_24_gram666_run0.bind (run row12112Orientation.signs 16 0x43515431431054ba51bab1a543b2b432b132a1324251405154baa2b8a186a8b5)) = box12112_24_gram666_run32 := by decide +kernel

private theorem box12112_24_gram666_run : box12112_24_gram662_right.bind (run row12112Orientation.signs 48 0x43515431431054ba51bab1a543b2b432b132a1324251405154baa2b8a186a8b5a3b5b873b563a6b2b372b832b432a2b8a8b5a365b873b563b263b372b8326532813251324298a3b653869286a285b2638163b37286327283b2635082b3728652) = box12112_24_gram666_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x43515431431054ba51bab1a543b2b432b132a1324251405154baa2b8a186a8b5a3b5b873b563a6b2b372b832b432a2b8a8b5a365b873b563b263b372b8326532813251324298a3b653869286a285b2638163b37286327283b2635082b3728652 box12112_24_gram666_run0_eq (box12112_24_gram666_run32_eq)

def box12112_24_gram666 : Tree 12 := .close 48 0x43515431431054ba51bab1a543b2b432b132a1324251405154baa2b8a186a8b5a3b5b873b563a6b2b372b832b432a2b8a8b5a365b873b563b263b372b8326532813251324298a3b653869286a285b2638163b37286327283b2635082b3728652
private theorem box12112_24_gram666_checked : box12112_24_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram662_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram666_run (by decide +kernel)

def box12112_24_gram662 : Tree 12 := .split 9 0x728575327285b1657563b263516365326132 2 8 (-151587809946826) box12112_24_gram663 box12112_24_gram666
private theorem box12112_24_gram662_checked : box12112_24_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram656_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram662_run box12112_24_gram662_left_eq box12112_24_gram662_right_eq box12112_24_gram663_checked box12112_24_gram666_checked

def box12112_24_gram656 : Tree 12 := .split 3 0x421072832130 3 6 (31084252076401) box12112_24_gram657 box12112_24_gram662
private theorem box12112_24_gram656_checked : box12112_24_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram655_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram656_run box12112_24_gram656_left_eq box12112_24_gram656_right_eq box12112_24_gram657_checked box12112_24_gram662_checked

private def box12112_24_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram655_right.bind (run row12112Orientation.signs 13 0x753272857532728575327285752172857283b162613251322130))).map Grid.toRows)
private def box12112_24_gram667_run0 : Option (Grid 12) := box12112_24_gram667_run0Rows.map Grid.ofRows
private theorem box12112_24_gram667_run0_eq : (box12112_24_gram655_right.bind (run row12112Orientation.signs 13 0x753272857532728575327285752172857283b162613251322130)) = box12112_24_gram667_run0 := by decide +kernel

private theorem box12112_24_gram667_run : box12112_24_gram655_right.bind (run row12112Orientation.signs 13 0x753272857532728575327285752172857283b162613251322130) = box12112_24_gram667_run0 :=
  box12112_24_gram667_run0_eq

private def box12112_24_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram667_run0 0 0 3 6 (31084252076401) false).map Grid.toRows)
private def box12112_24_gram667_left : Option (Grid 12) := box12112_24_gram667_leftRows.map Grid.ofRows
private theorem box12112_24_gram667_left_eq : splitChild? row12112Orientation.signs box12112_24_gram667_run0 0 0 3 6 (31084252076401) false = box12112_24_gram667_left := by decide +kernel

private def box12112_24_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram667_run0 0 0 3 6 (31084252076401) true).map Grid.toRows)
private def box12112_24_gram667_right : Option (Grid 12) := box12112_24_gram667_rightRows.map Grid.ofRows
private theorem box12112_24_gram667_right_eq : splitChild? row12112Orientation.signs box12112_24_gram667_run0 0 0 3 6 (31084252076401) true = box12112_24_gram667_right := by decide +kernel

private def box12112_24_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram667_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b37293629271b2636532))).map Grid.toRows)
private def box12112_24_gram668_run0 : Option (Grid 12) := box12112_24_gram668_run0Rows.map Grid.ofRows
private theorem box12112_24_gram668_run0_eq : (box12112_24_gram667_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b37293629271b2636532)) = box12112_24_gram668_run0 := by decide +kernel

private theorem box12112_24_gram668_run : box12112_24_gram667_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b372b263b37293629271b2636532) = box12112_24_gram668_run0 :=
  box12112_24_gram668_run0_eq

private def box12112_24_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram668_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram668_left : Option (Grid 12) := box12112_24_gram668_leftRows.map Grid.ofRows
private theorem box12112_24_gram668_left_eq : splitChild? row12112Orientation.signs box12112_24_gram668_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram668_left := by decide +kernel

private def box12112_24_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram668_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram668_right : Option (Grid 12) := box12112_24_gram668_rightRows.map Grid.ofRows
private theorem box12112_24_gram668_right_eq : splitChild? row12112Orientation.signs box12112_24_gram668_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram668_right := by decide +kernel

private def box12112_24_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram668_left.bind (run row12112Orientation.signs 9 0x51baa152a2b1b1a5a1949183b563b1328132))).map Grid.toRows)
private def box12112_24_gram669_run0 : Option (Grid 12) := box12112_24_gram669_run0Rows.map Grid.ofRows
private theorem box12112_24_gram669_run0_eq : (box12112_24_gram668_left.bind (run row12112Orientation.signs 9 0x51baa152a2b1b1a5a1949183b563b1328132)) = box12112_24_gram669_run0 := by decide +kernel

private theorem box12112_24_gram669_run : box12112_24_gram668_left.bind (run row12112Orientation.signs 9 0x51baa152a2b1b1a5a1949183b563b1328132) = box12112_24_gram669_run0 :=
  box12112_24_gram669_run0_eq

def box12112_24_gram669 : Tree 12 := .close 9 0x51baa152a2b1b1a5a1949183b563b1328132
private theorem box12112_24_gram669_checked : box12112_24_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram668_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram669_run (by decide +kernel)

private def box12112_24_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram668_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362b1329271b263b372713272859183b263b372753272858132))).map Grid.toRows)
private def box12112_24_gram670_run0 : Option (Grid 12) := box12112_24_gram670_run0Rows.map Grid.ofRows
private theorem box12112_24_gram670_run0_eq : (box12112_24_gram668_right.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362b1329271b263b372713272859183b263b372753272858132)) = box12112_24_gram670_run0 := by decide +kernel

private def box12112_24_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram670_run0.bind (run row12112Orientation.signs 7 0x51a4a1b2a152a2b15461a25151ba))).map Grid.toRows)
private def box12112_24_gram670_run32 : Option (Grid 12) := box12112_24_gram670_run32Rows.map Grid.ofRows
private theorem box12112_24_gram670_run32_eq : (box12112_24_gram670_run0.bind (run row12112Orientation.signs 7 0x51a4a1b2a152a2b15461a25151ba)) = box12112_24_gram670_run32 := by decide +kernel

private theorem box12112_24_gram670_run : box12112_24_gram668_right.bind (run row12112Orientation.signs 39 0x51a4a1b2a152a2b15461a25151bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362b1329271b263b372713272859183b263b372753272858132) = box12112_24_gram670_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x51a4a1b2a152a2b15461a25151bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362b1329271b263b372713272859183b263b372753272858132 box12112_24_gram670_run0_eq (box12112_24_gram670_run32_eq)

def box12112_24_gram670 : Tree 12 := .close 39 0x51a4a1b2a152a2b15461a25151bab1a5a152a2b1b1a5a152a2b1b1a5b563b263b372a152b132a2b1b1a5a1949183b563b263b3729362b1329271b263b372713272859183b263b372753272858132
private theorem box12112_24_gram670_checked : box12112_24_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram668_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram670_run (by decide +kernel)

def box12112_24_gram668 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b372b263b37293629271b2636532 2 8 (-151587809946826) box12112_24_gram669 box12112_24_gram670
private theorem box12112_24_gram668_checked : box12112_24_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram667_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram668_run box12112_24_gram668_left_eq box12112_24_gram668_right_eq box12112_24_gram669_checked box12112_24_gram670_checked

private def box12112_24_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram667_right.bind (run row12112Orientation.signs 17 0xb372b263b372b263b372b263b372b263b372b263b37293629271b263506365326032))).map Grid.toRows)
private def box12112_24_gram671_run0 : Option (Grid 12) := box12112_24_gram671_run0Rows.map Grid.ofRows
private theorem box12112_24_gram671_run0_eq : (box12112_24_gram667_right.bind (run row12112Orientation.signs 17 0xb372b263b372b263b372b263b372b263b372b263b37293629271b263506365326032)) = box12112_24_gram671_run0 := by decide +kernel

private theorem box12112_24_gram671_run : box12112_24_gram667_right.bind (run row12112Orientation.signs 17 0xb372b263b372b263b372b263b372b263b372b263b37293629271b263506365326032) = box12112_24_gram671_run0 :=
  box12112_24_gram671_run0_eq

private def box12112_24_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram671_run0 0 0 2 8 (-151587809946826) false).map Grid.toRows)
private def box12112_24_gram671_left : Option (Grid 12) := box12112_24_gram671_leftRows.map Grid.ofRows
private theorem box12112_24_gram671_left_eq : splitChild? row12112Orientation.signs box12112_24_gram671_run0 0 0 2 8 (-151587809946826) false = box12112_24_gram671_left := by decide +kernel

private def box12112_24_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram671_run0 0 0 2 8 (-151587809946826) true).map Grid.toRows)
private def box12112_24_gram671_right : Option (Grid 12) := box12112_24_gram671_rightRows.map Grid.ofRows
private theorem box12112_24_gram671_right_eq : splitChild? row12112Orientation.signs box12112_24_gram671_run0 0 0 2 8 (-151587809946826) true = box12112_24_gram671_right := by decide +kernel

private def box12112_24_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram671_left.bind (run row12112Orientation.signs 9 0x805151bab1a5a1949183b5635382b1328132))).map Grid.toRows)
private def box12112_24_gram672_run0 : Option (Grid 12) := box12112_24_gram672_run0Rows.map Grid.ofRows
private theorem box12112_24_gram672_run0_eq : (box12112_24_gram671_left.bind (run row12112Orientation.signs 9 0x805151bab1a5a1949183b5635382b1328132)) = box12112_24_gram672_run0 := by decide +kernel

private theorem box12112_24_gram672_run : box12112_24_gram671_left.bind (run row12112Orientation.signs 9 0x805151bab1a5a1949183b5635382b1328132) = box12112_24_gram672_run0 :=
  box12112_24_gram672_run0_eq

def box12112_24_gram672 : Tree 12 := .close 9 0x805151bab1a5a1949183b5635382b1328132
private theorem box12112_24_gram672_checked : box12112_24_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram671_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram672_run (by decide +kernel)

private def box12112_24_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram671_right.bind (run row12112Orientation.signs 12 0xb263b3727285b263b063b372753271327285918350828132))).map Grid.toRows)
private def box12112_24_gram673_run0 : Option (Grid 12) := box12112_24_gram673_run0Rows.map Grid.ofRows
private theorem box12112_24_gram673_run0_eq : (box12112_24_gram671_right.bind (run row12112Orientation.signs 12 0xb263b3727285b263b063b372753271327285918350828132)) = box12112_24_gram673_run0 := by decide +kernel

private theorem box12112_24_gram673_run : box12112_24_gram671_right.bind (run row12112Orientation.signs 12 0xb263b3727285b263b063b372753271327285918350828132) = box12112_24_gram673_run0 :=
  box12112_24_gram673_run0_eq

private def box12112_24_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram673_run0 0 0 2 3 (45787195672647) false).map Grid.toRows)
private def box12112_24_gram673_left : Option (Grid 12) := box12112_24_gram673_leftRows.map Grid.ofRows
private theorem box12112_24_gram673_left_eq : splitChild? row12112Orientation.signs box12112_24_gram673_run0 0 0 2 3 (45787195672647) false = box12112_24_gram673_left := by decide +kernel

private def box12112_24_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram673_run0 0 0 2 3 (45787195672647) true).map Grid.toRows)
private def box12112_24_gram673_right : Option (Grid 12) := box12112_24_gram673_rightRows.map Grid.ofRows
private theorem box12112_24_gram673_right_eq : splitChild? row12112Orientation.signs box12112_24_gram673_run0 0 0 2 3 (45787195672647) true = box12112_24_gram673_right := by decide +kernel

private def box12112_24_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram673_left.bind (run row12112Orientation.signs 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362a0528052b8326532b13281325132b032503292712130))).map Grid.toRows)
private def box12112_24_gram674_run0 : Option (Grid 12) := box12112_24_gram674_run0Rows.map Grid.ofRows
private theorem box12112_24_gram674_run0_eq : (box12112_24_gram673_left.bind (run row12112Orientation.signs 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362a0528052b8326532b13281325132b032503292712130)) = box12112_24_gram674_run0 := by decide +kernel

private theorem box12112_24_gram674_run : box12112_24_gram673_left.bind (run row12112Orientation.signs 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362a0528052b8326532b13281325132b032503292712130) = box12112_24_gram674_run0 :=
  box12112_24_gram674_run0_eq

def box12112_24_gram674 : Tree 12 := .close 24 0xa2b1a251a15051baa0b8a8b5b1a5a1949183b563b263b3729362a0528052b8326532b13281325132b032503292712130
private theorem box12112_24_gram674_checked : box12112_24_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram673_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram674_run (by decide +kernel)

private def box12112_24_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram673_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130))).map Grid.toRows)
private def box12112_24_gram675_run0 : Option (Grid 12) := box12112_24_gram675_run0Rows.map Grid.ofRows
private theorem box12112_24_gram675_run0_eq : (box12112_24_gram673_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130)) = box12112_24_gram675_run0 := by decide +kernel

private theorem box12112_24_gram675_run : box12112_24_gram673_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130) = box12112_24_gram675_run0 :=
  box12112_24_gram675_run0_eq

def box12112_24_gram675 : Tree 12 := .close 8 0xb1a5a1949183b563b132813251322130
private theorem box12112_24_gram675_checked : box12112_24_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram673_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram675_run (by decide +kernel)

def box12112_24_gram673 : Tree 12 := .split 12 0xb263b3727285b263b063b372753271327285918350828132 2 3 (45787195672647) box12112_24_gram674 box12112_24_gram675
private theorem box12112_24_gram673_checked : box12112_24_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram671_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram673_run box12112_24_gram673_left_eq box12112_24_gram673_right_eq box12112_24_gram674_checked box12112_24_gram675_checked

def box12112_24_gram671 : Tree 12 := .split 17 0xb372b263b372b263b372b263b372b263b372b263b37293629271b263506365326032 2 8 (-151587809946826) box12112_24_gram672 box12112_24_gram673
private theorem box12112_24_gram671_checked : box12112_24_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram667_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram671_run box12112_24_gram671_left_eq box12112_24_gram671_right_eq box12112_24_gram672_checked box12112_24_gram673_checked

def box12112_24_gram667 : Tree 12 := .split 13 0x753272857532728575327285752172857283b162613251322130 3 6 (31084252076401) box12112_24_gram668 box12112_24_gram671
private theorem box12112_24_gram667_checked : box12112_24_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram655_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram667_run box12112_24_gram667_left_eq box12112_24_gram667_right_eq box12112_24_gram668_checked box12112_24_gram671_checked

def box12112_24_gram655 : Tree 12 := .split 0 0x0 2 3 (39387517609917) box12112_24_gram656 box12112_24_gram667
private theorem box12112_24_gram655_checked : box12112_24_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram654_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram655_run box12112_24_gram655_left_eq box12112_24_gram655_right_eq box12112_24_gram656_checked box12112_24_gram667_checked

private def box12112_24_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram654_right.bind (run row12112Orientation.signs 2 0x72858652))).map Grid.toRows)
private def box12112_24_gram676_run0 : Option (Grid 12) := box12112_24_gram676_run0Rows.map Grid.ofRows
private theorem box12112_24_gram676_run0_eq : (box12112_24_gram654_right.bind (run row12112Orientation.signs 2 0x72858652)) = box12112_24_gram676_run0 := by decide +kernel

private theorem box12112_24_gram676_run : box12112_24_gram654_right.bind (run row12112Orientation.signs 2 0x72858652) = box12112_24_gram676_run0 :=
  box12112_24_gram676_run0_eq

private def box12112_24_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram676_run0 0 0 2 3 (39387517609917) false).map Grid.toRows)
private def box12112_24_gram676_left : Option (Grid 12) := box12112_24_gram676_leftRows.map Grid.ofRows
private theorem box12112_24_gram676_left_eq : splitChild? row12112Orientation.signs box12112_24_gram676_run0 0 0 2 3 (39387517609917) false = box12112_24_gram676_left := by decide +kernel

private def box12112_24_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram676_run0 0 0 2 3 (39387517609917) true).map Grid.toRows)
private def box12112_24_gram676_right : Option (Grid 12) := box12112_24_gram676_rightRows.map Grid.ofRows
private theorem box12112_24_gram676_right_eq : splitChild? row12112Orientation.signs box12112_24_gram676_run0 0 0 2 3 (39387517609917) true = box12112_24_gram676_right := by decide +kernel

private def box12112_24_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram676_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b563b372b832b532b43242314310a186a8b5b873b863b563b26343b2b372b13242514051549695865386b263b37265328132513242105386b1657283b26381635163a63286326532613250322130))).map Grid.toRows)
private def box12112_24_gram677_run0 : Option (Grid 12) := box12112_24_gram677_run0Rows.map Grid.ofRows
private theorem box12112_24_gram677_run0_eq : (box12112_24_gram676_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4b873b563b372b832b532b43242314310a186a8b5b873b863b563b26343b2b372b13242514051549695865386b263b37265328132513242105386b1657283b26381635163a63286326532613250322130)) = box12112_24_gram677_run0 := by decide +kernel

private def box12112_24_gram677_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram677_run0.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a4b873b563b372b832b532b43242314310))).map Grid.toRows)
private def box12112_24_gram677_run32 : Option (Grid 12) := box12112_24_gram677_run32Rows.map Grid.ofRows
private theorem box12112_24_gram677_run32_eq : (box12112_24_gram677_run0.bind (run row12112Orientation.signs 12 0x51baa1b8a8b5b1a4b873b563b372b832b532b43242314310)) = box12112_24_gram677_run32 := by decide +kernel

private theorem box12112_24_gram677_run : box12112_24_gram676_left.bind (run row12112Orientation.signs 44 0x51baa1b8a8b5b1a4b873b563b372b832b532b43242314310a186a8b5b873b863b563b26343b2b372b13242514051549695865386b263b37265328132513242105386b1657283b26381635163a63286326532613250322130) = box12112_24_gram677_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x51baa1b8a8b5b1a4b873b563b372b832b532b43242314310a186a8b5b873b863b563b26343b2b372b13242514051549695865386b263b37265328132513242105386b1657283b26381635163a63286326532613250322130 box12112_24_gram677_run0_eq (box12112_24_gram677_run32_eq)

def box12112_24_gram677 : Tree 12 := .close 44 0x51baa1b8a8b5b1a4b873b563b372b832b532b43242314310a186a8b5b873b863b563b26343b2b372b13242514051549695865386b263b37265328132513242105386b1657283b26381635163a63286326532613250322130
private theorem box12112_24_gram677_checked : box12112_24_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram676_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram677_run (by decide +kernel)

private def box12112_24_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram676_right.bind (run row12112Orientation.signs 4 0x4210865265322130))).map Grid.toRows)
private def box12112_24_gram678_run0 : Option (Grid 12) := box12112_24_gram678_run0Rows.map Grid.ofRows
private theorem box12112_24_gram678_run0_eq : (box12112_24_gram676_right.bind (run row12112Orientation.signs 4 0x4210865265322130)) = box12112_24_gram678_run0 := by decide +kernel

private theorem box12112_24_gram678_run : box12112_24_gram676_right.bind (run row12112Orientation.signs 4 0x4210865265322130) = box12112_24_gram678_run0 :=
  box12112_24_gram678_run0_eq

private def box12112_24_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram678_run0 0 0 3 6 (31084252076401) false).map Grid.toRows)
private def box12112_24_gram678_left : Option (Grid 12) := box12112_24_gram678_leftRows.map Grid.ofRows
private theorem box12112_24_gram678_left_eq : splitChild? row12112Orientation.signs box12112_24_gram678_run0 0 0 3 6 (31084252076401) false = box12112_24_gram678_left := by decide +kernel

private def box12112_24_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram678_run0 0 0 3 6 (31084252076401) true).map Grid.toRows)
private def box12112_24_gram678_right : Option (Grid 12) := box12112_24_gram678_rightRows.map Grid.ofRows
private theorem box12112_24_gram678_right_eq : splitChild? row12112Orientation.signs box12112_24_gram678_run0 0 0 3 6 (31084252076401) true = box12112_24_gram678_right := by decide +kernel

private def box12112_24_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram678_left.bind (run row12112Orientation.signs 30 0xb1a57263a152a253a3b5a36576b3b563b37265325132a3b65386b263b372a63265325386b263b372b263b3726532a365728372815386b26381638632))).map Grid.toRows)
private def box12112_24_gram679_run0 : Option (Grid 12) := box12112_24_gram679_run0Rows.map Grid.ofRows
private theorem box12112_24_gram679_run0_eq : (box12112_24_gram678_left.bind (run row12112Orientation.signs 30 0xb1a57263a152a253a3b5a36576b3b563b37265325132a3b65386b263b372a63265325386b263b372b263b3726532a365728372815386b26381638632)) = box12112_24_gram679_run0 := by decide +kernel

private theorem box12112_24_gram679_run : box12112_24_gram678_left.bind (run row12112Orientation.signs 30 0xb1a57263a152a253a3b5a36576b3b563b37265325132a3b65386b263b372a63265325386b263b372b263b3726532a365728372815386b26381638632) = box12112_24_gram679_run0 :=
  box12112_24_gram679_run0_eq

private def box12112_24_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram679_run0 0 0 2 8 (-128860601135486) false).map Grid.toRows)
private def box12112_24_gram679_left : Option (Grid 12) := box12112_24_gram679_leftRows.map Grid.ofRows
private theorem box12112_24_gram679_left_eq : splitChild? row12112Orientation.signs box12112_24_gram679_run0 0 0 2 8 (-128860601135486) false = box12112_24_gram679_left := by decide +kernel

private def box12112_24_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram679_run0 0 0 2 8 (-128860601135486) true).map Grid.toRows)
private def box12112_24_gram679_right : Option (Grid 12) := box12112_24_gram679_rightRows.map Grid.ofRows
private theorem box12112_24_gram679_right_eq : splitChild? row12112Orientation.signs box12112_24_gram679_run0 0 0 2 8 (-128860601135486) true = box12112_24_gram679_right := by decide +kernel

private def box12112_24_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram679_left.bind (run row12112Orientation.signs 20 0xb1a5a1949183815251bab1a5b563b37293626532b132a13251329286a3b5a2857283b5635382b372))).map Grid.toRows)
private def box12112_24_gram680_run0 : Option (Grid 12) := box12112_24_gram680_run0Rows.map Grid.ofRows
private theorem box12112_24_gram680_run0_eq : (box12112_24_gram679_left.bind (run row12112Orientation.signs 20 0xb1a5a1949183815251bab1a5b563b37293626532b132a13251329286a3b5a2857283b5635382b372)) = box12112_24_gram680_run0 := by decide +kernel

private theorem box12112_24_gram680_run : box12112_24_gram679_left.bind (run row12112Orientation.signs 20 0xb1a5a1949183815251bab1a5b563b37293626532b132a13251329286a3b5a2857283b5635382b372) = box12112_24_gram680_run0 :=
  box12112_24_gram680_run0_eq

def box12112_24_gram680 : Tree 12 := .close 20 0xb1a5a1949183815251bab1a5b563b37293626532b132a13251329286a3b5a2857283b5635382b372
private theorem box12112_24_gram680_checked : box12112_24_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram679_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram680_run (by decide +kernel)

private def box12112_24_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram679_right.bind (run row12112Orientation.signs 14 0x51baa1b8a186a8b5b1a5b873b563a65353825182b8328632b1328132))).map Grid.toRows)
private def box12112_24_gram681_run0 : Option (Grid 12) := box12112_24_gram681_run0Rows.map Grid.ofRows
private theorem box12112_24_gram681_run0_eq : (box12112_24_gram679_right.bind (run row12112Orientation.signs 14 0x51baa1b8a186a8b5b1a5b873b563a65353825182b8328632b1328132)) = box12112_24_gram681_run0 := by decide +kernel

private theorem box12112_24_gram681_run : box12112_24_gram679_right.bind (run row12112Orientation.signs 14 0x51baa1b8a186a8b5b1a5b873b563a65353825182b8328632b1328132) = box12112_24_gram681_run0 :=
  box12112_24_gram681_run0_eq

def box12112_24_gram681 : Tree 12 := .close 14 0x51baa1b8a186a8b5b1a5b873b563a65353825182b8328632b1328132
private theorem box12112_24_gram681_checked : box12112_24_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram679_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram681_run (by decide +kernel)

def box12112_24_gram679 : Tree 12 := .split 30 0xb1a57263a152a253a3b5a36576b3b563b37265325132a3b65386b263b372a63265325386b263b372b263b3726532a365728372815386b26381638632 2 8 (-128860601135486) box12112_24_gram680 box12112_24_gram681
private theorem box12112_24_gram679_checked : box12112_24_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram678_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram679_run box12112_24_gram679_left_eq box12112_24_gram679_right_eq box12112_24_gram680_checked box12112_24_gram681_checked

private def box12112_24_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram678_right.bind (run row12112Orientation.signs 32 0xb1a4a154a152b432543242b1546142515321431051bab1a5a152b1324031a2b8a8b5b873b563b26343b2b372b83265324251b263b3725132549695865386b263b163b3727283b263726386327683865265326132))).map Grid.toRows)
private def box12112_24_gram682_run0 : Option (Grid 12) := box12112_24_gram682_run0Rows.map Grid.ofRows
private theorem box12112_24_gram682_run0_eq : (box12112_24_gram678_right.bind (run row12112Orientation.signs 32 0xb1a4a154a152b432543242b1546142515321431051bab1a5a152b1324031a2b8a8b5b873b563b26343b2b372b83265324251b263b3725132549695865386b263b163b3727283b263726386327683865265326132)) = box12112_24_gram682_run0 := by decide +kernel

private def box12112_24_gram682_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram682_run0.bind (run row12112Orientation.signs 10 0xb1a4a154a152b432543242b15461425153214310))).map Grid.toRows)
private def box12112_24_gram682_run32 : Option (Grid 12) := box12112_24_gram682_run32Rows.map Grid.ofRows
private theorem box12112_24_gram682_run32_eq : (box12112_24_gram682_run0.bind (run row12112Orientation.signs 10 0xb1a4a154a152b432543242b15461425153214310)) = box12112_24_gram682_run32 := by decide +kernel

private theorem box12112_24_gram682_run : box12112_24_gram678_right.bind (run row12112Orientation.signs 42 0xb1a4a154a152b432543242b1546142515321431051bab1a5a152b1324031a2b8a8b5b873b563b26343b2b372b83265324251b263b3725132549695865386b263b163b3727283b263726386327683865265326132) = box12112_24_gram682_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb1a4a154a152b432543242b1546142515321431051bab1a5a152b1324031a2b8a8b5b873b563b26343b2b372b83265324251b263b3725132549695865386b263b163b3727283b263726386327683865265326132 box12112_24_gram682_run0_eq (box12112_24_gram682_run32_eq)

def box12112_24_gram682 : Tree 12 := .close 42 0xb1a4a154a152b432543242b1546142515321431051bab1a5a152b1324031a2b8a8b5b873b563b26343b2b372b83265324251b263b3725132549695865386b263b163b3727283b263726386327683865265326132
private theorem box12112_24_gram682_checked : box12112_24_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram678_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram682_run (by decide +kernel)

def box12112_24_gram678 : Tree 12 := .split 4 0x4210865265322130 3 6 (31084252076401) box12112_24_gram679 box12112_24_gram682
private theorem box12112_24_gram678_checked : box12112_24_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram676_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram678_run box12112_24_gram678_left_eq box12112_24_gram678_right_eq box12112_24_gram679_checked box12112_24_gram682_checked

def box12112_24_gram676 : Tree 12 := .split 2 0x72858652 2 3 (39387517609917) box12112_24_gram677 box12112_24_gram678
private theorem box12112_24_gram676_checked : box12112_24_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram654_right = true :=
  Tree.checkToFrom_split_eq box12112_24_gram676_run box12112_24_gram676_left_eq box12112_24_gram676_right_eq box12112_24_gram677_checked box12112_24_gram678_checked

def box12112_24_gram654 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-140224205541156) box12112_24_gram655 box12112_24_gram676
theorem box12112_24_gram654_checked : box12112_24_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram653_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram654_run box12112_24_gram654_left_eq box12112_24_gram654_right_eq box12112_24_gram655_checked box12112_24_gram676_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
