module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram659_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
private def box12112_25_gram660_run0 : Option (Grid 12) := box12112_25_gram660_run0Rows.map Grid.ofRows
private theorem box12112_25_gram660_run0_eq : (box12112_25_gram659_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_25_gram660_run0 := by decide +kernel

private theorem box12112_25_gram660_run : box12112_25_gram659_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_25_gram660_run0 :=
  box12112_25_gram660_run0_eq

private def box12112_25_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram660_run0 0 0 2 8 (-140544712837055) false).map Grid.toRows)
private def box12112_25_gram660_left : Option (Grid 12) := box12112_25_gram660_leftRows.map Grid.ofRows
private theorem box12112_25_gram660_left_eq : splitChild? row12112Orientation.signs box12112_25_gram660_run0 0 0 2 8 (-140544712837055) false = box12112_25_gram660_left := by decide +kernel

private def box12112_25_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram660_run0 0 0 2 8 (-140544712837055) true).map Grid.toRows)
private def box12112_25_gram660_right : Option (Grid 12) := box12112_25_gram660_rightRows.map Grid.ofRows
private theorem box12112_25_gram660_right_eq : splitChild? row12112Orientation.signs box12112_25_gram660_run0 0 0 2 8 (-140544712837055) true = box12112_25_gram660_right := by decide +kernel

private theorem box12112_25_gram661_run : box12112_25_gram660_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram660_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram660_left

private def box12112_25_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram660_left 0 0 2 3 (39795909543796) false).map Grid.toRows)
private def box12112_25_gram661_left : Option (Grid 12) := box12112_25_gram661_leftRows.map Grid.ofRows
private theorem box12112_25_gram661_left_eq : splitChild? row12112Orientation.signs box12112_25_gram660_left 0 0 2 3 (39795909543796) false = box12112_25_gram661_left := by decide +kernel

private def box12112_25_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram660_left 0 0 2 3 (39795909543796) true).map Grid.toRows)
private def box12112_25_gram661_right : Option (Grid 12) := box12112_25_gram661_rightRows.map Grid.ofRows
private theorem box12112_25_gram661_right_eq : splitChild? row12112Orientation.signs box12112_25_gram660_left 0 0 2 3 (39795909543796) true = box12112_25_gram661_right := by decide +kernel

private def box12112_25_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram661_left.bind (run row12112Orientation.signs 2 0x42102130))).map Grid.toRows)
private def box12112_25_gram662_run0 : Option (Grid 12) := box12112_25_gram662_run0Rows.map Grid.ofRows
private theorem box12112_25_gram662_run0_eq : (box12112_25_gram661_left.bind (run row12112Orientation.signs 2 0x42102130)) = box12112_25_gram662_run0 := by decide +kernel

private theorem box12112_25_gram662_run : box12112_25_gram661_left.bind (run row12112Orientation.signs 2 0x42102130) = box12112_25_gram662_run0 :=
  box12112_25_gram662_run0_eq

private def box12112_25_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram662_run0 0 0 3 6 (31491043460220) false).map Grid.toRows)
private def box12112_25_gram662_left : Option (Grid 12) := box12112_25_gram662_leftRows.map Grid.ofRows
private theorem box12112_25_gram662_left_eq : splitChild? row12112Orientation.signs box12112_25_gram662_run0 0 0 3 6 (31491043460220) false = box12112_25_gram662_left := by decide +kernel

private def box12112_25_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram662_run0 0 0 3 6 (31491043460220) true).map Grid.toRows)
private def box12112_25_gram662_right : Option (Grid 12) := box12112_25_gram662_rightRows.map Grid.ofRows
private theorem box12112_25_gram662_right_eq : splitChild? row12112Orientation.signs box12112_25_gram662_run0 0 0 3 6 (31491043460220) true = box12112_25_gram662_right := by decide +kernel

private def box12112_25_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram662_left.bind (run row12112Orientation.signs 5 0x7285b165756351636532))).map Grid.toRows)
private def box12112_25_gram663_run0 : Option (Grid 12) := box12112_25_gram663_run0Rows.map Grid.ofRows
private theorem box12112_25_gram663_run0_eq : (box12112_25_gram662_left.bind (run row12112Orientation.signs 5 0x7285b165756351636532)) = box12112_25_gram663_run0 := by decide +kernel

private theorem box12112_25_gram663_run : box12112_25_gram662_left.bind (run row12112Orientation.signs 5 0x7285b165756351636532) = box12112_25_gram663_run0 :=
  box12112_25_gram663_run0_eq

private def box12112_25_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram663_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram663_left : Option (Grid 12) := box12112_25_gram663_leftRows.map Grid.ofRows
private theorem box12112_25_gram663_left_eq : splitChild? row12112Orientation.signs box12112_25_gram663_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram663_left := by decide +kernel

private def box12112_25_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram663_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram663_right : Option (Grid 12) := box12112_25_gram663_rightRows.map Grid.ofRows
private theorem box12112_25_gram663_right_eq : splitChild? row12112Orientation.signs box12112_25_gram663_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram663_right := by decide +kernel

private def box12112_25_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram663_left.bind (run row12112Orientation.signs 18 0xb372b263b372b263b372b263b372917271327285b263b37275327285b263753272835082))).map Grid.toRows)
private def box12112_25_gram664_run0 : Option (Grid 12) := box12112_25_gram664_run0Rows.map Grid.ofRows
private theorem box12112_25_gram664_run0_eq : (box12112_25_gram663_left.bind (run row12112Orientation.signs 18 0xb372b263b372b263b372b263b372917271327285b263b37275327285b263753272835082)) = box12112_25_gram664_run0 := by decide +kernel

private theorem box12112_25_gram664_run : box12112_25_gram663_left.bind (run row12112Orientation.signs 18 0xb372b263b372b263b372b263b372917271327285b263b37275327285b263753272835082) = box12112_25_gram664_run0 :=
  box12112_25_gram664_run0_eq

private def box12112_25_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram664_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram664_left : Option (Grid 12) := box12112_25_gram664_leftRows.map Grid.ofRows
private theorem box12112_25_gram664_left_eq : splitChild? row12112Orientation.signs box12112_25_gram664_run0 0 0 2 3 (33465446947437) false = box12112_25_gram664_left := by decide +kernel

private def box12112_25_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram664_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram664_right : Option (Grid 12) := box12112_25_gram664_rightRows.map Grid.ofRows
private theorem box12112_25_gram664_right_eq : splitChild? row12112Orientation.signs box12112_25_gram664_run0 0 0 2 3 (33465446947437) true = box12112_25_gram664_right := by decide +kernel

private def box12112_25_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram664_left.bind (run row12112Orientation.signs 30 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab43242514051421054bab563b2635163b37250626532613251322130))).map Grid.toRows)
private def box12112_25_gram665_run0 : Option (Grid 12) := box12112_25_gram665_run0Rows.map Grid.ofRows
private theorem box12112_25_gram665_run0_eq : (box12112_25_gram664_left.bind (run row12112Orientation.signs 30 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab43242514051421054bab563b2635163b37250626532613251322130)) = box12112_25_gram665_run0 := by decide +kernel

private theorem box12112_25_gram665_run : box12112_25_gram664_left.bind (run row12112Orientation.signs 30 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab43242514051421054bab563b2635163b37250626532613251322130) = box12112_25_gram665_run0 :=
  box12112_25_gram665_run0_eq

def box12112_25_gram665 : Tree 12 := .close 30 0xb1a4a154b432b1324231431054bab563b26343b2b372b43242514051431054bab43242514051421054bab563b2635163b37250626532613251322130
private theorem box12112_25_gram665_checked : box12112_25_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram664_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram665_run (by decide +kernel)

private def box12112_25_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram664_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram666_run0 : Option (Grid 12) := box12112_25_gram666_run0Rows.map Grid.ofRows
private theorem box12112_25_gram666_run0_eq : (box12112_25_gram664_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b56393626532b1328132513292712130)) = box12112_25_gram666_run0 := by decide +kernel

private theorem box12112_25_gram666_run : box12112_25_gram664_right.bind (run row12112Orientation.signs 13 0x805151bab1a5a1949183b56393626532b1328132513292712130) = box12112_25_gram666_run0 :=
  box12112_25_gram666_run0_eq

def box12112_25_gram666 : Tree 12 := .close 13 0x805151bab1a5a1949183b56393626532b1328132513292712130
private theorem box12112_25_gram666_checked : box12112_25_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram664_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram666_run (by decide +kernel)

def box12112_25_gram664 : Tree 12 := .split 18 0xb372b263b372b263b372b263b372917271327285b263b37275327285b263753272835082 2 3 (33465446947437) box12112_25_gram665 box12112_25_gram666
private theorem box12112_25_gram664_checked : box12112_25_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram663_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram664_run box12112_25_gram664_left_eq box12112_25_gram664_right_eq box12112_25_gram665_checked box12112_25_gram666_checked

private def box12112_25_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram663_right.bind (run row12112Orientation.signs 15 0xa6b2a2b8a8b5b873b832b563b263b372b263b372b263b3727283b2638652))).map Grid.toRows)
private def box12112_25_gram667_run0 : Option (Grid 12) := box12112_25_gram667_run0Rows.map Grid.ofRows
private theorem box12112_25_gram667_run0_eq : (box12112_25_gram663_right.bind (run row12112Orientation.signs 15 0xa6b2a2b8a8b5b873b832b563b263b372b263b372b263b3727283b2638652)) = box12112_25_gram667_run0 := by decide +kernel

private theorem box12112_25_gram667_run : box12112_25_gram663_right.bind (run row12112Orientation.signs 15 0xa6b2a2b8a8b5b873b832b563b263b372b263b372b263b3727283b2638652) = box12112_25_gram667_run0 :=
  box12112_25_gram667_run0_eq

private def box12112_25_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram667_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram667_left : Option (Grid 12) := box12112_25_gram667_leftRows.map Grid.ofRows
private theorem box12112_25_gram667_left_eq : splitChild? row12112Orientation.signs box12112_25_gram667_run0 0 0 2 3 (33465446947437) false = box12112_25_gram667_left := by decide +kernel

private def box12112_25_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram667_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram667_right : Option (Grid 12) := box12112_25_gram667_rightRows.map Grid.ofRows
private theorem box12112_25_gram667_right_eq : splitChild? row12112Orientation.signs box12112_25_gram667_run0 0 0 2 3 (33465446947437) true = box12112_25_gram667_right := by decide +kernel

private def box12112_25_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram667_left.bind (run row12112Orientation.signs 16 0x51baa1b8a186a8b5b873b563816351635382b372b83286326532b13261322130))).map Grid.toRows)
private def box12112_25_gram668_run0 : Option (Grid 12) := box12112_25_gram668_run0Rows.map Grid.ofRows
private theorem box12112_25_gram668_run0_eq : (box12112_25_gram667_left.bind (run row12112Orientation.signs 16 0x51baa1b8a186a8b5b873b563816351635382b372b83286326532b13261322130)) = box12112_25_gram668_run0 := by decide +kernel

private theorem box12112_25_gram668_run : box12112_25_gram667_left.bind (run row12112Orientation.signs 16 0x51baa1b8a186a8b5b873b563816351635382b372b83286326532b13261322130) = box12112_25_gram668_run0 :=
  box12112_25_gram668_run0_eq

def box12112_25_gram668 : Tree 12 := .close 16 0x51baa1b8a186a8b5b873b563816351635382b372b83286326532b13261322130
private theorem box12112_25_gram668_checked : box12112_25_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram667_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram668_run (by decide +kernel)

private def box12112_25_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram667_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130))).map Grid.toRows)
private def box12112_25_gram669_run0 : Option (Grid 12) := box12112_25_gram669_run0Rows.map Grid.ofRows
private theorem box12112_25_gram669_run0_eq : (box12112_25_gram667_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130)) = box12112_25_gram669_run0 := by decide +kernel

private theorem box12112_25_gram669_run : box12112_25_gram667_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130) = box12112_25_gram669_run0 :=
  box12112_25_gram669_run0_eq

def box12112_25_gram669 : Tree 12 := .close 6 0x51bab1a5a152b13251322130
private theorem box12112_25_gram669_checked : box12112_25_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram667_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram669_run (by decide +kernel)

def box12112_25_gram667 : Tree 12 := .split 15 0xa6b2a2b8a8b5b873b832b563b263b372b263b372b263b3727283b2638652 2 3 (33465446947437) box12112_25_gram668 box12112_25_gram669
private theorem box12112_25_gram667_checked : box12112_25_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram663_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram667_run box12112_25_gram667_left_eq box12112_25_gram667_right_eq box12112_25_gram668_checked box12112_25_gram669_checked

def box12112_25_gram663 : Tree 12 := .split 5 0x7285b165756351636532 2 8 (-151885685685653) box12112_25_gram664 box12112_25_gram667
private theorem box12112_25_gram663_checked : box12112_25_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram662_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram663_run box12112_25_gram663_left_eq box12112_25_gram663_right_eq box12112_25_gram664_checked box12112_25_gram667_checked

private def box12112_25_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram662_right.bind (run row12112Orientation.signs 14 0xb263b37272857563b263b3727285b16576837563b263516365326132))).map Grid.toRows)
private def box12112_25_gram670_run0 : Option (Grid 12) := box12112_25_gram670_run0Rows.map Grid.ofRows
private theorem box12112_25_gram670_run0_eq : (box12112_25_gram662_right.bind (run row12112Orientation.signs 14 0xb263b37272857563b263b3727285b16576837563b263516365326132)) = box12112_25_gram670_run0 := by decide +kernel

private theorem box12112_25_gram670_run : box12112_25_gram662_right.bind (run row12112Orientation.signs 14 0xb263b37272857563b263b3727285b16576837563b263516365326132) = box12112_25_gram670_run0 :=
  box12112_25_gram670_run0_eq

private def box12112_25_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram670_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram670_left : Option (Grid 12) := box12112_25_gram670_leftRows.map Grid.ofRows
private theorem box12112_25_gram670_left_eq : splitChild? row12112Orientation.signs box12112_25_gram670_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram670_left := by decide +kernel

private def box12112_25_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram670_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram670_right : Option (Grid 12) := box12112_25_gram670_rightRows.map Grid.ofRows
private theorem box12112_25_gram670_right_eq : splitChild? row12112Orientation.signs box12112_25_gram670_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram670_right := by decide +kernel

private def box12112_25_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram670_left.bind (run row12112Orientation.signs 9 0xb3727285b263b37275327283b2635082b372))).map Grid.toRows)
private def box12112_25_gram671_run0 : Option (Grid 12) := box12112_25_gram671_run0Rows.map Grid.ofRows
private theorem box12112_25_gram671_run0_eq : (box12112_25_gram670_left.bind (run row12112Orientation.signs 9 0xb3727285b263b37275327283b2635082b372)) = box12112_25_gram671_run0 := by decide +kernel

private theorem box12112_25_gram671_run : box12112_25_gram670_left.bind (run row12112Orientation.signs 9 0xb3727285b263b37275327283b2635082b372) = box12112_25_gram671_run0 :=
  box12112_25_gram671_run0_eq

private def box12112_25_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram671_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram671_left : Option (Grid 12) := box12112_25_gram671_leftRows.map Grid.ofRows
private theorem box12112_25_gram671_left_eq : splitChild? row12112Orientation.signs box12112_25_gram671_run0 0 0 2 3 (33465446947437) false = box12112_25_gram671_left := by decide +kernel

private def box12112_25_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram671_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram671_right : Option (Grid 12) := box12112_25_gram671_rightRows.map Grid.ofRows
private theorem box12112_25_gram671_right_eq : splitChild? row12112Orientation.signs box12112_25_gram671_run0 0 0 2 3 (33465446947437) true = box12112_25_gram671_right := by decide +kernel

private def box12112_25_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram671_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054bab26343b2b372b43242514051431054ba7285b3727532b43242514051421054bab563b2635163b37250626132513260322130))).map Grid.toRows)
private def box12112_25_gram672_run0 : Option (Grid 12) := box12112_25_gram672_run0Rows.map Grid.ofRows
private theorem box12112_25_gram672_run0_eq : (box12112_25_gram671_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054bab26343b2b372b43242514051431054ba7285b3727532b43242514051421054bab563b2635163b37250626132513260322130)) = box12112_25_gram672_run0 := by decide +kernel

private theorem box12112_25_gram672_run : box12112_25_gram671_left.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324231431054bab26343b2b372b43242514051431054ba7285b3727532b43242514051421054bab563b2635163b37250626132513260322130) = box12112_25_gram672_run0 :=
  box12112_25_gram672_run0_eq

def box12112_25_gram672 : Tree 12 := .close 32 0xb1a4a154b432b1324231431054bab26343b2b372b43242514051431054ba7285b3727532b43242514051421054bab563b2635163b37250626132513260322130
private theorem box12112_25_gram672_checked : box12112_25_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram671_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram672_run (by decide +kernel)

private def box12112_25_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram671_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b37293626532b1329271a150a0b8a0b6a8b5b563b263b0639172806250628652b832a63281327132513260322130))).map Grid.toRows)
private def box12112_25_gram673_run0 : Option (Grid 12) := box12112_25_gram673_run0Rows.map Grid.ofRows
private theorem box12112_25_gram673_run0_eq : (box12112_25_gram671_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b37293626532b1329271a150a0b8a0b6a8b5b563b263b0639172806250628652b832a63281327132513260322130)) = box12112_25_gram673_run0 := by decide +kernel

private theorem box12112_25_gram673_run : box12112_25_gram671_right.bind (run row12112Orientation.signs 28 0x51bab1a5a1949183b563b37293626532b1329271a150a0b8a0b6a8b5b563b263b0639172806250628652b832a63281327132513260322130) = box12112_25_gram673_run0 :=
  box12112_25_gram673_run0_eq

def box12112_25_gram673 : Tree 12 := .close 28 0x51bab1a5a1949183b563b37293626532b1329271a150a0b8a0b6a8b5b563b263b0639172806250628652b832a63281327132513260322130
private theorem box12112_25_gram673_checked : box12112_25_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram671_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram673_run (by decide +kernel)

def box12112_25_gram671 : Tree 12 := .split 9 0xb3727285b263b37275327283b2635082b372 2 3 (33465446947437) box12112_25_gram672 box12112_25_gram673
private theorem box12112_25_gram671_checked : box12112_25_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram670_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram671_run box12112_25_gram671_left_eq box12112_25_gram671_right_eq box12112_25_gram672_checked box12112_25_gram673_checked

private def box12112_25_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram670_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a186a6b243b24251403154baa2b8a8b5a3b5b87343b2b832b432425154bab432425154bab563b372b432b263b372b263b372653251324298a3b653869286a285b2638163b37286327283b263b3728652))).map Grid.toRows)
private def box12112_25_gram674_run0 : Option (Grid 12) := box12112_25_gram674_run0Rows.map Grid.ofRows
private theorem box12112_25_gram674_run0_eq : (box12112_25_gram670_right.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a186a6b243b24251403154baa2b8a8b5a3b5b87343b2b832b432425154bab432425154bab563b372b432b263b372b263b372653251324298a3b653869286a285b2638163b37286327283b263b3728652)) = box12112_25_gram674_run0 := by decide +kernel

private def box12112_25_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram674_run0.bind (run row12112Orientation.signs 15 0xb1a4b432b132a132a34142314310a186a6b243b24251403154baa2b8a8b5))).map Grid.toRows)
private def box12112_25_gram674_run32 : Option (Grid 12) := box12112_25_gram674_run32Rows.map Grid.ofRows
private theorem box12112_25_gram674_run32_eq : (box12112_25_gram674_run0.bind (run row12112Orientation.signs 15 0xb1a4b432b132a132a34142314310a186a6b243b24251403154baa2b8a8b5)) = box12112_25_gram674_run32 := by decide +kernel

private theorem box12112_25_gram674_run : box12112_25_gram670_right.bind (run row12112Orientation.signs 47 0xb1a4b432b132a132a34142314310a186a6b243b24251403154baa2b8a8b5a3b5b87343b2b832b432425154bab432425154bab563b372b432b263b372b263b372653251324298a3b653869286a285b2638163b37286327283b263b3728652) = box12112_25_gram674_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a4b432b132a132a34142314310a186a6b243b24251403154baa2b8a8b5a3b5b87343b2b832b432425154bab432425154bab563b372b432b263b372b263b372653251324298a3b653869286a285b2638163b37286327283b263b3728652 box12112_25_gram674_run0_eq (box12112_25_gram674_run32_eq)

def box12112_25_gram674 : Tree 12 := .close 47 0xb1a4b432b132a132a34142314310a186a6b243b24251403154baa2b8a8b5a3b5b87343b2b832b432425154bab432425154bab563b372b432b263b372b263b372653251324298a3b653869286a285b2638163b37286327283b263b3728652
private theorem box12112_25_gram674_checked : box12112_25_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram670_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram674_run (by decide +kernel)

def box12112_25_gram670 : Tree 12 := .split 14 0xb263b37272857563b263b3727285b16576837563b263516365326132 2 8 (-151885685685653) box12112_25_gram671 box12112_25_gram674
private theorem box12112_25_gram670_checked : box12112_25_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram662_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram670_run box12112_25_gram670_left_eq box12112_25_gram670_right_eq box12112_25_gram671_checked box12112_25_gram674_checked

def box12112_25_gram662 : Tree 12 := .split 2 0x42102130 3 6 (31491043460220) box12112_25_gram663 box12112_25_gram670
private theorem box12112_25_gram662_checked : box12112_25_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram661_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram662_run box12112_25_gram662_left_eq box12112_25_gram662_right_eq box12112_25_gram663_checked box12112_25_gram670_checked

private def box12112_25_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram661_right.bind (run row12112Orientation.signs 14 0x7285753272857532728575327285756376327283b162613251322130))).map Grid.toRows)
private def box12112_25_gram675_run0 : Option (Grid 12) := box12112_25_gram675_run0Rows.map Grid.ofRows
private theorem box12112_25_gram675_run0_eq : (box12112_25_gram661_right.bind (run row12112Orientation.signs 14 0x7285753272857532728575327285756376327283b162613251322130)) = box12112_25_gram675_run0 := by decide +kernel

private theorem box12112_25_gram675_run : box12112_25_gram661_right.bind (run row12112Orientation.signs 14 0x7285753272857532728575327285756376327283b162613251322130) = box12112_25_gram675_run0 :=
  box12112_25_gram675_run0_eq

private def box12112_25_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram675_run0 0 0 3 6 (31491043460220) false).map Grid.toRows)
private def box12112_25_gram675_left : Option (Grid 12) := box12112_25_gram675_leftRows.map Grid.ofRows
private theorem box12112_25_gram675_left_eq : splitChild? row12112Orientation.signs box12112_25_gram675_run0 0 0 3 6 (31491043460220) false = box12112_25_gram675_left := by decide +kernel

private def box12112_25_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram675_run0 0 0 3 6 (31491043460220) true).map Grid.toRows)
private def box12112_25_gram675_right : Option (Grid 12) := box12112_25_gram675_rightRows.map Grid.ofRows
private theorem box12112_25_gram675_right_eq : splitChild? row12112Orientation.signs box12112_25_gram675_run0 0 0 3 6 (31491043460220) true = box12112_25_gram675_right := by decide +kernel

private def box12112_25_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram675_left.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b37293629271b2636532))).map Grid.toRows)
private def box12112_25_gram676_run0 : Option (Grid 12) := box12112_25_gram676_run0Rows.map Grid.ofRows
private theorem box12112_25_gram676_run0_eq : (box12112_25_gram675_left.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b37293629271b2636532)) = box12112_25_gram676_run0 := by decide +kernel

private theorem box12112_25_gram676_run : box12112_25_gram675_left.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b263b37293629271b2636532) = box12112_25_gram676_run0 :=
  box12112_25_gram676_run0_eq

private def box12112_25_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram676_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram676_left : Option (Grid 12) := box12112_25_gram676_leftRows.map Grid.ofRows
private theorem box12112_25_gram676_left_eq : splitChild? row12112Orientation.signs box12112_25_gram676_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram676_left := by decide +kernel

private def box12112_25_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram676_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram676_right : Option (Grid 12) := box12112_25_gram676_rightRows.map Grid.ofRows
private theorem box12112_25_gram676_right_eq : splitChild? row12112Orientation.signs box12112_25_gram676_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram676_right := by decide +kernel

private def box12112_25_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram676_left.bind (run row12112Orientation.signs 17 0x51bab1a5b563b372a1526532b132a2b1b321b1a5a1949183b563b2635382b1328132))).map Grid.toRows)
private def box12112_25_gram677_run0 : Option (Grid 12) := box12112_25_gram677_run0Rows.map Grid.ofRows
private theorem box12112_25_gram677_run0_eq : (box12112_25_gram676_left.bind (run row12112Orientation.signs 17 0x51bab1a5b563b372a1526532b132a2b1b321b1a5a1949183b563b2635382b1328132)) = box12112_25_gram677_run0 := by decide +kernel

private theorem box12112_25_gram677_run : box12112_25_gram676_left.bind (run row12112Orientation.signs 17 0x51bab1a5b563b372a1526532b132a2b1b321b1a5a1949183b563b2635382b1328132) = box12112_25_gram677_run0 :=
  box12112_25_gram677_run0_eq

def box12112_25_gram677 : Tree 12 := .close 17 0x51bab1a5b563b372a1526532b132a2b1b321b1a5a1949183b563b2635382b1328132
private theorem box12112_25_gram677_checked : box12112_25_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram676_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram677_run (by decide +kernel)

private def box12112_25_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram676_right.bind (run row12112Orientation.signs 20 0xb1a5b563b263b372b132b263b372a1949183b263b37293629271b263b372713272859183b2638132))).map Grid.toRows)
private def box12112_25_gram678_run0 : Option (Grid 12) := box12112_25_gram678_run0Rows.map Grid.ofRows
private theorem box12112_25_gram678_run0_eq : (box12112_25_gram676_right.bind (run row12112Orientation.signs 20 0xb1a5b563b263b372b132b263b372a1949183b263b37293629271b263b372713272859183b2638132)) = box12112_25_gram678_run0 := by decide +kernel

private theorem box12112_25_gram678_run : box12112_25_gram676_right.bind (run row12112Orientation.signs 20 0xb1a5b563b263b372b132b263b372a1949183b263b37293629271b263b372713272859183b2638132) = box12112_25_gram678_run0 :=
  box12112_25_gram678_run0_eq

private def box12112_25_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram678_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram678_left : Option (Grid 12) := box12112_25_gram678_leftRows.map Grid.ofRows
private theorem box12112_25_gram678_left_eq : splitChild? row12112Orientation.signs box12112_25_gram678_run0 0 0 2 3 (46126372140155) false = box12112_25_gram678_left := by decide +kernel

private def box12112_25_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram678_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram678_right : Option (Grid 12) := box12112_25_gram678_rightRows.map Grid.ofRows
private theorem box12112_25_gram678_right_eq : splitChild? row12112Orientation.signs box12112_25_gram678_run0 0 0 2 3 (46126372140155) true = box12112_25_gram678_right := by decide +kernel

private def box12112_25_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram678_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b563b3729362a1526532b13281325132a2b12130))).map Grid.toRows)
private def box12112_25_gram679_run0 : Option (Grid 12) := box12112_25_gram679_run0Rows.map Grid.ofRows
private theorem box12112_25_gram679_run0_eq : (box12112_25_gram678_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b563b3729362a1526532b13281325132a2b12130)) = box12112_25_gram679_run0 := by decide +kernel

private theorem box12112_25_gram679_run : box12112_25_gram678_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b563b3729362a1526532b13281325132a2b12130) = box12112_25_gram679_run0 :=
  box12112_25_gram679_run0_eq

def box12112_25_gram679 : Tree 12 := .close 13 0xb1a5a1949183b563b3729362a1526532b13281325132a2b12130
private theorem box12112_25_gram679_checked : box12112_25_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram678_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram679_run (by decide +kernel)

private def box12112_25_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram678_right.bind (run row12112Orientation.signs 6 0xb1a5a1949183813251322130))).map Grid.toRows)
private def box12112_25_gram680_run0 : Option (Grid 12) := box12112_25_gram680_run0Rows.map Grid.ofRows
private theorem box12112_25_gram680_run0_eq : (box12112_25_gram678_right.bind (run row12112Orientation.signs 6 0xb1a5a1949183813251322130)) = box12112_25_gram680_run0 := by decide +kernel

private theorem box12112_25_gram680_run : box12112_25_gram678_right.bind (run row12112Orientation.signs 6 0xb1a5a1949183813251322130) = box12112_25_gram680_run0 :=
  box12112_25_gram680_run0_eq

def box12112_25_gram680 : Tree 12 := .close 6 0xb1a5a1949183813251322130
private theorem box12112_25_gram680_checked : box12112_25_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram678_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram680_run (by decide +kernel)

def box12112_25_gram678 : Tree 12 := .split 20 0xb1a5b563b263b372b132b263b372a1949183b263b37293629271b263b372713272859183b2638132 2 3 (46126372140155) box12112_25_gram679 box12112_25_gram680
private theorem box12112_25_gram678_checked : box12112_25_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram676_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram678_run box12112_25_gram678_left_eq box12112_25_gram678_right_eq box12112_25_gram679_checked box12112_25_gram680_checked

def box12112_25_gram676 : Tree 12 := .split 11 0xb372b263b372b263b372b263b37293629271b2636532 2 8 (-151885685685653) box12112_25_gram677 box12112_25_gram678
private theorem box12112_25_gram676_checked : box12112_25_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram675_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram676_run box12112_25_gram676_left_eq box12112_25_gram676_right_eq box12112_25_gram677_checked box12112_25_gram678_checked

private def box12112_25_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram675_right.bind (run row12112Orientation.signs 17 0xb372b263b372b263b372b263b372b263b372b263b37293629271b263506365326032))).map Grid.toRows)
private def box12112_25_gram681_run0 : Option (Grid 12) := box12112_25_gram681_run0Rows.map Grid.ofRows
private theorem box12112_25_gram681_run0_eq : (box12112_25_gram675_right.bind (run row12112Orientation.signs 17 0xb372b263b372b263b372b263b372b263b372b263b37293629271b263506365326032)) = box12112_25_gram681_run0 := by decide +kernel

private theorem box12112_25_gram681_run : box12112_25_gram675_right.bind (run row12112Orientation.signs 17 0xb372b263b372b263b372b263b372b263b372b263b37293629271b263506365326032) = box12112_25_gram681_run0 :=
  box12112_25_gram681_run0_eq

private def box12112_25_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram681_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram681_left : Option (Grid 12) := box12112_25_gram681_leftRows.map Grid.ofRows
private theorem box12112_25_gram681_left_eq : splitChild? row12112Orientation.signs box12112_25_gram681_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram681_left := by decide +kernel

private def box12112_25_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram681_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram681_right : Option (Grid 12) := box12112_25_gram681_rightRows.map Grid.ofRows
private theorem box12112_25_gram681_right_eq : splitChild? row12112Orientation.signs box12112_25_gram681_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram681_right := by decide +kernel

private def box12112_25_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram681_left.bind (run row12112Orientation.signs 9 0x805151bab1a5a1949183b5635382b1328132))).map Grid.toRows)
private def box12112_25_gram682_run0 : Option (Grid 12) := box12112_25_gram682_run0Rows.map Grid.ofRows
private theorem box12112_25_gram682_run0_eq : (box12112_25_gram681_left.bind (run row12112Orientation.signs 9 0x805151bab1a5a1949183b5635382b1328132)) = box12112_25_gram682_run0 := by decide +kernel

private theorem box12112_25_gram682_run : box12112_25_gram681_left.bind (run row12112Orientation.signs 9 0x805151bab1a5a1949183b5635382b1328132) = box12112_25_gram682_run0 :=
  box12112_25_gram682_run0_eq

def box12112_25_gram682 : Tree 12 := .close 9 0x805151bab1a5a1949183b5635382b1328132
private theorem box12112_25_gram682_checked : box12112_25_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram681_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram682_run (by decide +kernel)

private def box12112_25_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram681_right.bind (run row12112Orientation.signs 7 0xb263b372b263b37271327285b063))).map Grid.toRows)
private def box12112_25_gram683_run0 : Option (Grid 12) := box12112_25_gram683_run0Rows.map Grid.ofRows
private theorem box12112_25_gram683_run0_eq : (box12112_25_gram681_right.bind (run row12112Orientation.signs 7 0xb263b372b263b37271327285b063)) = box12112_25_gram683_run0 := by decide +kernel

private theorem box12112_25_gram683_run : box12112_25_gram681_right.bind (run row12112Orientation.signs 7 0xb263b372b263b37271327285b063) = box12112_25_gram683_run0 :=
  box12112_25_gram683_run0_eq

private def box12112_25_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram683_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram683_left : Option (Grid 12) := box12112_25_gram683_leftRows.map Grid.ofRows
private theorem box12112_25_gram683_left_eq : splitChild? row12112Orientation.signs box12112_25_gram683_run0 0 0 2 3 (46126372140155) false = box12112_25_gram683_left := by decide +kernel

private def box12112_25_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram683_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram683_right : Option (Grid 12) := box12112_25_gram683_rightRows.map Grid.ofRows
private theorem box12112_25_gram683_right_eq : splitChild? row12112Orientation.signs box12112_25_gram683_run0 0 0 2 3 (46126372140155) true = box12112_25_gram683_right := by decide +kernel

private def box12112_25_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram683_left.bind (run row12112Orientation.signs 25 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563b3729362a052b8326532b13281325132b032503292712130))).map Grid.toRows)
private def box12112_25_gram684_run0 : Option (Grid 12) := box12112_25_gram684_run0Rows.map Grid.ofRows
private theorem box12112_25_gram684_run0_eq : (box12112_25_gram683_left.bind (run row12112Orientation.signs 25 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563b3729362a052b8326532b13281325132b032503292712130)) = box12112_25_gram684_run0 := by decide +kernel

private theorem box12112_25_gram684_run : box12112_25_gram683_left.bind (run row12112Orientation.signs 25 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563b3729362a052b8326532b13281325132b032503292712130) = box12112_25_gram684_run0 :=
  box12112_25_gram684_run0_eq

def box12112_25_gram684 : Tree 12 := .close 25 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5a1949183b563b3729362a052b8326532b13281325132b032503292712130
private theorem box12112_25_gram684_checked : box12112_25_gram684.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram683_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram684_run (by decide +kernel)

private def box12112_25_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram683_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130))).map Grid.toRows)
private def box12112_25_gram685_run0 : Option (Grid 12) := box12112_25_gram685_run0Rows.map Grid.ofRows
private theorem box12112_25_gram685_run0_eq : (box12112_25_gram683_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130)) = box12112_25_gram685_run0 := by decide +kernel

private theorem box12112_25_gram685_run : box12112_25_gram683_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130) = box12112_25_gram685_run0 :=
  box12112_25_gram685_run0_eq

def box12112_25_gram685 : Tree 12 := .close 8 0xb1a5a1949183b563b132813251322130
private theorem box12112_25_gram685_checked : box12112_25_gram685.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram683_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram685_run (by decide +kernel)

def box12112_25_gram683 : Tree 12 := .split 7 0xb263b372b263b37271327285b063 2 3 (46126372140155) box12112_25_gram684 box12112_25_gram685
private theorem box12112_25_gram683_checked : box12112_25_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram681_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram683_run box12112_25_gram683_left_eq box12112_25_gram683_right_eq box12112_25_gram684_checked box12112_25_gram685_checked

def box12112_25_gram681 : Tree 12 := .split 17 0xb372b263b372b263b372b263b372b263b372b263b37293629271b263506365326032 2 8 (-151885685685653) box12112_25_gram682 box12112_25_gram683
private theorem box12112_25_gram681_checked : box12112_25_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram675_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram681_run box12112_25_gram681_left_eq box12112_25_gram681_right_eq box12112_25_gram682_checked box12112_25_gram683_checked

def box12112_25_gram675 : Tree 12 := .split 14 0x7285753272857532728575327285756376327283b162613251322130 3 6 (31491043460220) box12112_25_gram676 box12112_25_gram681
private theorem box12112_25_gram675_checked : box12112_25_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram661_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram675_run box12112_25_gram675_left_eq box12112_25_gram675_right_eq box12112_25_gram676_checked box12112_25_gram681_checked

def box12112_25_gram661 : Tree 12 := .split 0 0x0 2 3 (39795909543796) box12112_25_gram662 box12112_25_gram675
private theorem box12112_25_gram661_checked : box12112_25_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram660_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram661_run box12112_25_gram661_left_eq box12112_25_gram661_right_eq box12112_25_gram662_checked box12112_25_gram675_checked

private def box12112_25_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram660_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_25_gram686_run0 : Option (Grid 12) := box12112_25_gram686_run0Rows.map Grid.ofRows
private theorem box12112_25_gram686_run0_eq : (box12112_25_gram660_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_25_gram686_run0 := by decide +kernel

private theorem box12112_25_gram686_run : box12112_25_gram660_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_25_gram686_run0 :=
  box12112_25_gram686_run0_eq

private def box12112_25_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram686_run0 0 0 2 3 (39795909543796) false).map Grid.toRows)
private def box12112_25_gram686_left : Option (Grid 12) := box12112_25_gram686_leftRows.map Grid.ofRows
private theorem box12112_25_gram686_left_eq : splitChild? row12112Orientation.signs box12112_25_gram686_run0 0 0 2 3 (39795909543796) false = box12112_25_gram686_left := by decide +kernel

private def box12112_25_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram686_run0 0 0 2 3 (39795909543796) true).map Grid.toRows)
private def box12112_25_gram686_right : Option (Grid 12) := box12112_25_gram686_rightRows.map Grid.ofRows
private theorem box12112_25_gram686_right_eq : splitChild? row12112Orientation.signs box12112_25_gram686_run0 0 0 2 3 (39795909543796) true = box12112_25_gram686_right := by decide +kernel

private def box12112_25_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram686_left.bind (run row12112Orientation.signs 32 0x325151baa186a8b5b1a5b873b563b372a152b832a632b5326532b1325132a3b8a2b8a3875386a8b5a7b5a365b873b563b263b372b832753265328132b3875386b873b173b863b2638163b37286327283b26351638652653261322130))).map Grid.toRows)
private def box12112_25_gram687_run0 : Option (Grid 12) := box12112_25_gram687_run0Rows.map Grid.ofRows
private theorem box12112_25_gram687_run0_eq : (box12112_25_gram686_left.bind (run row12112Orientation.signs 32 0x325151baa186a8b5b1a5b873b563b372a152b832a632b5326532b1325132a3b8a2b8a3875386a8b5a7b5a365b873b563b263b372b832753265328132b3875386b873b173b863b2638163b37286327283b26351638652653261322130)) = box12112_25_gram687_run0 := by decide +kernel

private def box12112_25_gram687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram687_run0.bind (run row12112Orientation.signs 14 0x325151baa186a8b5b1a5b873b563b372a152b832a632b5326532b132))).map Grid.toRows)
private def box12112_25_gram687_run32 : Option (Grid 12) := box12112_25_gram687_run32Rows.map Grid.ofRows
private theorem box12112_25_gram687_run32_eq : (box12112_25_gram687_run0.bind (run row12112Orientation.signs 14 0x325151baa186a8b5b1a5b873b563b372a152b832a632b5326532b132)) = box12112_25_gram687_run32 := by decide +kernel

private theorem box12112_25_gram687_run : box12112_25_gram686_left.bind (run row12112Orientation.signs 46 0x325151baa186a8b5b1a5b873b563b372a152b832a632b5326532b1325132a3b8a2b8a3875386a8b5a7b5a365b873b563b263b372b832753265328132b3875386b873b173b863b2638163b37286327283b26351638652653261322130) = box12112_25_gram687_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x325151baa186a8b5b1a5b873b563b372a152b832a632b5326532b1325132a3b8a2b8a3875386a8b5a7b5a365b873b563b263b372b832753265328132b3875386b873b173b863b2638163b37286327283b26351638652653261322130 box12112_25_gram687_run0_eq (box12112_25_gram687_run32_eq)

def box12112_25_gram687 : Tree 12 := .close 46 0x325151baa186a8b5b1a5b873b563b372a152b832a632b5326532b1325132a3b8a2b8a3875386a8b5a7b5a365b873b563b263b372b832753265328132b3875386b873b173b863b2638163b37286327283b26351638652653261322130
private theorem box12112_25_gram687_checked : box12112_25_gram687.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram686_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram687_run (by decide +kernel)

private def box12112_25_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram686_right.bind (run row12112Orientation.signs 4 0x7283865265322130))).map Grid.toRows)
private def box12112_25_gram688_run0 : Option (Grid 12) := box12112_25_gram688_run0Rows.map Grid.ofRows
private theorem box12112_25_gram688_run0_eq : (box12112_25_gram686_right.bind (run row12112Orientation.signs 4 0x7283865265322130)) = box12112_25_gram688_run0 := by decide +kernel

private theorem box12112_25_gram688_run : box12112_25_gram686_right.bind (run row12112Orientation.signs 4 0x7283865265322130) = box12112_25_gram688_run0 :=
  box12112_25_gram688_run0_eq

private def box12112_25_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram688_run0 0 0 3 6 (31491043460220) false).map Grid.toRows)
private def box12112_25_gram688_left : Option (Grid 12) := box12112_25_gram688_leftRows.map Grid.ofRows
private theorem box12112_25_gram688_left_eq : splitChild? row12112Orientation.signs box12112_25_gram688_run0 0 0 3 6 (31491043460220) false = box12112_25_gram688_left := by decide +kernel

private def box12112_25_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram688_run0 0 0 3 6 (31491043460220) true).map Grid.toRows)
private def box12112_25_gram688_right : Option (Grid 12) := box12112_25_gram688_rightRows.map Grid.ofRows
private theorem box12112_25_gram688_right_eq : splitChild? row12112Orientation.signs box12112_25_gram688_run0 0 0 3 6 (31491043460220) true = box12112_25_gram688_right := by decide +kernel

private def box12112_25_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram688_left.bind (run row12112Orientation.signs 29 0xa8b5a285b563b263b372653251325386a8b5a365b873b563b263b372b2638163b37286328673b263b163b3727632728372637683b26365326132))).map Grid.toRows)
private def box12112_25_gram689_run0 : Option (Grid 12) := box12112_25_gram689_run0Rows.map Grid.ofRows
private theorem box12112_25_gram689_run0_eq : (box12112_25_gram688_left.bind (run row12112Orientation.signs 29 0xa8b5a285b563b263b372653251325386a8b5a365b873b563b263b372b2638163b37286328673b263b163b3727632728372637683b26365326132)) = box12112_25_gram689_run0 := by decide +kernel

private theorem box12112_25_gram689_run : box12112_25_gram688_left.bind (run row12112Orientation.signs 29 0xa8b5a285b563b263b372653251325386a8b5a365b873b563b263b372b2638163b37286328673b263b163b3727632728372637683b26365326132) = box12112_25_gram689_run0 :=
  box12112_25_gram689_run0_eq

private def box12112_25_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram689_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram689_left : Option (Grid 12) := box12112_25_gram689_leftRows.map Grid.ofRows
private theorem box12112_25_gram689_left_eq : splitChild? row12112Orientation.signs box12112_25_gram689_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram689_left := by decide +kernel

private def box12112_25_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram689_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram689_right : Option (Grid 12) := box12112_25_gram689_rightRows.map Grid.ofRows
private theorem box12112_25_gram689_right_eq : splitChild? row12112Orientation.signs box12112_25_gram689_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram689_right := by decide +kernel

private def box12112_25_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram689_left.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_25_gram690_run0 : Option (Grid 12) := box12112_25_gram690_run0Rows.map Grid.ofRows
private theorem box12112_25_gram690_run0_eq : (box12112_25_gram689_left.bind (run row12112Orientation.signs 1 0x9286)) = box12112_25_gram690_run0 := by decide +kernel

private theorem box12112_25_gram690_run : box12112_25_gram689_left.bind (run row12112Orientation.signs 1 0x9286) = box12112_25_gram690_run0 :=
  box12112_25_gram690_run0_eq

private def box12112_25_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram690_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram690_left : Option (Grid 12) := box12112_25_gram690_leftRows.map Grid.ofRows
private theorem box12112_25_gram690_left_eq : splitChild? row12112Orientation.signs box12112_25_gram690_run0 0 0 2 3 (46126372140155) false = box12112_25_gram690_left := by decide +kernel

private def box12112_25_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram690_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram690_right : Option (Grid 12) := box12112_25_gram690_rightRows.map Grid.ofRows
private theorem box12112_25_gram690_right_eq : splitChild? row12112Orientation.signs box12112_25_gram690_run0 0 0 2 3 (46126372140155) true = box12112_25_gram690_right := by decide +kernel

private def box12112_25_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram690_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b3729362a1526532b132813251322130))).map Grid.toRows)
private def box12112_25_gram691_run0 : Option (Grid 12) := box12112_25_gram691_run0Rows.map Grid.ofRows
private theorem box12112_25_gram691_run0_eq : (box12112_25_gram690_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b3729362a1526532b132813251322130)) = box12112_25_gram691_run0 := by decide +kernel

private theorem box12112_25_gram691_run : box12112_25_gram690_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b3729362a1526532b132813251322130) = box12112_25_gram691_run0 :=
  box12112_25_gram691_run0_eq

def box12112_25_gram691 : Tree 12 := .close 14 0xb1a5a1949183b56353825182b3729362a1526532b132813251322130
private theorem box12112_25_gram691_checked : box12112_25_gram691.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram690_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram691_run (by decide +kernel)

private def box12112_25_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram690_right.bind (run row12112Orientation.signs 8 0xb1a5a194918351829362b13281322130))).map Grid.toRows)
private def box12112_25_gram692_run0 : Option (Grid 12) := box12112_25_gram692_run0Rows.map Grid.ofRows
private theorem box12112_25_gram692_run0_eq : (box12112_25_gram690_right.bind (run row12112Orientation.signs 8 0xb1a5a194918351829362b13281322130)) = box12112_25_gram692_run0 := by decide +kernel

private theorem box12112_25_gram692_run : box12112_25_gram690_right.bind (run row12112Orientation.signs 8 0xb1a5a194918351829362b13281322130) = box12112_25_gram692_run0 :=
  box12112_25_gram692_run0_eq

def box12112_25_gram692 : Tree 12 := .close 8 0xb1a5a194918351829362b13281322130
private theorem box12112_25_gram692_checked : box12112_25_gram692.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram690_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram692_run (by decide +kernel)

def box12112_25_gram690 : Tree 12 := .split 1 0x9286 2 3 (46126372140155) box12112_25_gram691 box12112_25_gram692
private theorem box12112_25_gram690_checked : box12112_25_gram690.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram689_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram690_run box12112_25_gram690_left_eq box12112_25_gram690_right_eq box12112_25_gram691_checked box12112_25_gram692_checked

private def box12112_25_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram689_right.bind (run row12112Orientation.signs 15 0x325151ba5386a186a8b5b1a5b5635382a1825182b832a6328632b1328132))).map Grid.toRows)
private def box12112_25_gram693_run0 : Option (Grid 12) := box12112_25_gram693_run0Rows.map Grid.ofRows
private theorem box12112_25_gram693_run0_eq : (box12112_25_gram689_right.bind (run row12112Orientation.signs 15 0x325151ba5386a186a8b5b1a5b5635382a1825182b832a6328632b1328132)) = box12112_25_gram693_run0 := by decide +kernel

private theorem box12112_25_gram693_run : box12112_25_gram689_right.bind (run row12112Orientation.signs 15 0x325151ba5386a186a8b5b1a5b5635382a1825182b832a6328632b1328132) = box12112_25_gram693_run0 :=
  box12112_25_gram693_run0_eq

def box12112_25_gram693 : Tree 12 := .close 15 0x325151ba5386a186a8b5b1a5b5635382a1825182b832a6328632b1328132
private theorem box12112_25_gram693_checked : box12112_25_gram693.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram689_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram693_run (by decide +kernel)

def box12112_25_gram689 : Tree 12 := .split 29 0xa8b5a285b563b263b372653251325386a8b5a365b873b563b263b372b2638163b37286328673b263b163b3727632728372637683b26365326132 2 8 (-129203739988457) box12112_25_gram690 box12112_25_gram693
private theorem box12112_25_gram689_checked : box12112_25_gram689.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram688_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram689_run box12112_25_gram689_left_eq box12112_25_gram689_right_eq box12112_25_gram690_checked box12112_25_gram693_checked

private def box12112_25_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram688_right.bind (run row12112Orientation.signs 32 0x54b15461b451b52154ba51bab1a4b432b132a13242b14251a341431054ba43b2b372b432b132a1324031431042104031431042a5a25343b2425140315496a3b542a5a365a265b563b263a25343b2b372a152653251324251549695865386a3b542a5b563b263a253b372653251325386a3b5b563b263b3726532a3b65386b263b372a63286328673b263b163b37276327283b2637263b372728576837563b26365326132))).map Grid.toRows)
private def box12112_25_gram694_run0 : Option (Grid 12) := box12112_25_gram694_run0Rows.map Grid.ofRows
private theorem box12112_25_gram694_run0_eq : (box12112_25_gram688_right.bind (run row12112Orientation.signs 32 0x54b15461b451b52154ba51bab1a4b432b132a13242b14251a341431054ba43b2b372b432b132a1324031431042104031431042a5a25343b2425140315496a3b542a5a365a265b563b263a25343b2b372a152653251324251549695865386a3b542a5b563b263a253b372653251325386a3b5b563b263b3726532a3b65386b263b372a63286328673b263b163b37276327283b2637263b372728576837563b26365326132)) = box12112_25_gram694_run0 := by decide +kernel

private def box12112_25_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram694_run0.bind (run row12112Orientation.signs 32 0x54b15461b451b52154ba51bab1a4b432b132a13242b14251a341431054ba43b2b372b432b132a1324031431042104031431042a5a25343b2425140315496a3b542a5a365a265b563b263a25343b2b372a152653251324251549695865386a3b542a5b563))).map Grid.toRows)
private def box12112_25_gram694_run32 : Option (Grid 12) := box12112_25_gram694_run32Rows.map Grid.ofRows
private theorem box12112_25_gram694_run32_eq : (box12112_25_gram694_run0.bind (run row12112Orientation.signs 32 0x54b15461b451b52154ba51bab1a4b432b132a13242b14251a341431054ba43b2b372b432b132a1324031431042104031431042a5a25343b2425140315496a3b542a5a365a265b563b263a25343b2b372a152653251324251549695865386a3b542a5b563)) = box12112_25_gram694_run32 := by decide +kernel

private def box12112_25_gram694_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram694_run32.bind (run row12112Orientation.signs 18 0x54b15461b451b52154ba51bab1a4b432b132a13242b14251a341431054ba43b2b372b432))).map Grid.toRows)
private def box12112_25_gram694_run64 : Option (Grid 12) := box12112_25_gram694_run64Rows.map Grid.ofRows
private theorem box12112_25_gram694_run64_eq : (box12112_25_gram694_run32.bind (run row12112Orientation.signs 18 0x54b15461b451b52154ba51bab1a4b432b132a13242b14251a341431054ba43b2b372b432)) = box12112_25_gram694_run64 := by decide +kernel

private theorem box12112_25_gram694_run : box12112_25_gram688_right.bind (run row12112Orientation.signs 82 0x54b15461b451b52154ba51bab1a4b432b132a13242b14251a341431054ba43b2b372b432b132a1324031431042104031431042a5a25343b2425140315496a3b542a5a365a265b563b263a25343b2b372a152653251324251549695865386a3b542a5b563b263a253b372653251325386a3b5b563b263b3726532a3b65386b263b372a63286328673b263b163b37276327283b2637263b372728576837563b26365326132) = box12112_25_gram694_run64 :=
  run_from_eq row12112Orientation.signs 32 50 0x54b15461b451b52154ba51bab1a4b432b132a13242b14251a341431054ba43b2b372b432b132a1324031431042104031431042a5a25343b2425140315496a3b542a5a365a265b563b263a25343b2b372a152653251324251549695865386a3b542a5b563b263a253b372653251325386a3b5b563b263b3726532a3b65386b263b372a63286328673b263b163b37276327283b2637263b372728576837563b26365326132 box12112_25_gram694_run0_eq (run_from_eq row12112Orientation.signs 32 18 0x54b15461b451b52154ba51bab1a4b432b132a13242b14251a341431054ba43b2b372b432b132a1324031431042104031431042a5a25343b2425140315496a3b542a5a365a265b563b263a25343b2b372a152653251324251549695865386a3b542a5b563 box12112_25_gram694_run32_eq (box12112_25_gram694_run64_eq))

def box12112_25_gram694 : Tree 12 := .close 82 0x54b15461b451b52154ba51bab1a4b432b132a13242b14251a341431054ba43b2b372b432b132a1324031431042104031431042a5a25343b2425140315496a3b542a5a365a265b563b263a25343b2b372a152653251324251549695865386a3b542a5b563b263a253b372653251325386a3b5b563b263b3726532a3b65386b263b372a63286328673b263b163b37276327283b2637263b372728576837563b26365326132
private theorem box12112_25_gram694_checked : box12112_25_gram694.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram688_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram694_run (by decide +kernel)

def box12112_25_gram688 : Tree 12 := .split 4 0x7283865265322130 3 6 (31491043460220) box12112_25_gram689 box12112_25_gram694
private theorem box12112_25_gram688_checked : box12112_25_gram688.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram686_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram688_run box12112_25_gram688_left_eq box12112_25_gram688_right_eq box12112_25_gram689_checked box12112_25_gram694_checked

def box12112_25_gram686 : Tree 12 := .split 1 0x7285 2 3 (39795909543796) box12112_25_gram687 box12112_25_gram688
private theorem box12112_25_gram686_checked : box12112_25_gram686.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram660_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram686_run box12112_25_gram686_left_eq box12112_25_gram686_right_eq box12112_25_gram687_checked box12112_25_gram688_checked

def box12112_25_gram660 : Tree 12 := .split 5 0x75637683516265326132 2 8 (-140544712837055) box12112_25_gram661 box12112_25_gram686
theorem box12112_25_gram660_checked : box12112_25_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram659_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram660_run box12112_25_gram660_left_eq box12112_25_gram660_right_eq box12112_25_gram661_checked box12112_25_gram686_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
