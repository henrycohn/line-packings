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
private def box12112_15_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram576_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_15_gram577_run0 : Option (Grid 12) := box12112_15_gram577_run0Rows.map Grid.ofRows
private theorem box12112_15_gram577_run0_eq : (box12112_15_gram576_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_15_gram577_run0 := by decide +kernel

private theorem box12112_15_gram577_run : box12112_15_gram576_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_15_gram577_run0 :=
  box12112_15_gram577_run0_eq

private def box12112_15_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram577_run0 0 0 2 8 (-67952274218334) false).map Grid.toRows)
private def box12112_15_gram577_left : Option (Grid 12) := box12112_15_gram577_leftRows.map Grid.ofRows
private theorem box12112_15_gram577_left_eq : splitChild? row12112Orientation.signs box12112_15_gram577_run0 0 0 2 8 (-67952274218334) false = box12112_15_gram577_left := by decide +kernel

private def box12112_15_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram577_run0 0 0 2 8 (-67952274218334) true).map Grid.toRows)
private def box12112_15_gram577_right : Option (Grid 12) := box12112_15_gram577_rightRows.map Grid.ofRows
private theorem box12112_15_gram577_right_eq : splitChild? row12112Orientation.signs box12112_15_gram577_run0 0 0 2 8 (-67952274218334) true = box12112_15_gram577_right := by decide +kernel

private theorem box12112_15_gram578_run : box12112_15_gram577_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram577_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram577_left

private def box12112_15_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram577_left 0 0 2 3 (54279916150565) false).map Grid.toRows)
private def box12112_15_gram578_left : Option (Grid 12) := box12112_15_gram578_leftRows.map Grid.ofRows
private theorem box12112_15_gram578_left_eq : splitChild? row12112Orientation.signs box12112_15_gram577_left 0 0 2 3 (54279916150565) false = box12112_15_gram578_left := by decide +kernel

private def box12112_15_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram577_left 0 0 2 3 (54279916150565) true).map Grid.toRows)
private def box12112_15_gram578_right : Option (Grid 12) := box12112_15_gram578_rightRows.map Grid.ofRows
private theorem box12112_15_gram578_right_eq : splitChild? row12112Orientation.signs box12112_15_gram577_left 0 0 2 3 (54279916150565) true = box12112_15_gram578_right := by decide +kernel

private def box12112_15_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram578_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_15_gram579_run0 : Option (Grid 12) := box12112_15_gram579_run0Rows.map Grid.ofRows
private theorem box12112_15_gram579_run0_eq : (box12112_15_gram578_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_15_gram579_run0 := by decide +kernel

private theorem box12112_15_gram579_run : box12112_15_gram578_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_15_gram579_run0 :=
  box12112_15_gram579_run0_eq

private def box12112_15_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram579_run0 0 0 3 6 (39420056558376) false).map Grid.toRows)
private def box12112_15_gram579_left : Option (Grid 12) := box12112_15_gram579_leftRows.map Grid.ofRows
private theorem box12112_15_gram579_left_eq : splitChild? row12112Orientation.signs box12112_15_gram579_run0 0 0 3 6 (39420056558376) false = box12112_15_gram579_left := by decide +kernel

private def box12112_15_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram579_run0 0 0 3 6 (39420056558376) true).map Grid.toRows)
private def box12112_15_gram579_right : Option (Grid 12) := box12112_15_gram579_rightRows.map Grid.ofRows
private theorem box12112_15_gram579_right_eq : splitChild? row12112Orientation.signs box12112_15_gram579_run0 0 0 3 6 (39420056558376) true = box12112_15_gram579_right := by decide +kernel

private def box12112_15_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram579_left.bind (run row12112Orientation.signs 21 0xb1a5a194b5639182b13281325132b130213053863286b3767683b2638263b06363826082516286326132))).map Grid.toRows)
private def box12112_15_gram580_run0 : Option (Grid 12) := box12112_15_gram580_run0Rows.map Grid.ofRows
private theorem box12112_15_gram580_run0_eq : (box12112_15_gram579_left.bind (run row12112Orientation.signs 21 0xb1a5a194b5639182b13281325132b130213053863286b3767683b2638263b06363826082516286326132)) = box12112_15_gram580_run0 := by decide +kernel

private theorem box12112_15_gram580_run : box12112_15_gram579_left.bind (run row12112Orientation.signs 21 0xb1a5a194b5639182b13281325132b130213053863286b3767683b2638263b06363826082516286326132) = box12112_15_gram580_run0 :=
  box12112_15_gram580_run0_eq

def box12112_15_gram580 : Tree 12 := .close 21 0xb1a5a194b5639182b13281325132b130213053863286b3767683b2638263b06363826082516286326132
private theorem box12112_15_gram580_checked : box12112_15_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram579_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram580_run (by decide +kernel)

private def box12112_15_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram579_right.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_15_gram581_run0 : Option (Grid 12) := box12112_15_gram581_run0Rows.map Grid.ofRows
private theorem box12112_15_gram581_run0_eq : (box12112_15_gram579_right.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_15_gram581_run0 := by decide +kernel

private theorem box12112_15_gram581_run : box12112_15_gram579_right.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_15_gram581_run0 :=
  box12112_15_gram581_run0_eq

def box12112_15_gram581 : Tree 12 := .close 3 0x865286326532
private theorem box12112_15_gram581_checked : box12112_15_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram579_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram581_run (by decide +kernel)

def box12112_15_gram579 : Tree 12 := .split 3 0x865265322130 3 6 (39420056558376) box12112_15_gram580 box12112_15_gram581
private theorem box12112_15_gram579_checked : box12112_15_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram578_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram579_run box12112_15_gram579_left_eq box12112_15_gram579_right_eq box12112_15_gram580_checked box12112_15_gram581_checked

private def box12112_15_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram578_right.bind (run row12112Orientation.signs 2 0x65322130))).map Grid.toRows)
private def box12112_15_gram582_run0 : Option (Grid 12) := box12112_15_gram582_run0Rows.map Grid.ofRows
private theorem box12112_15_gram582_run0_eq : (box12112_15_gram578_right.bind (run row12112Orientation.signs 2 0x65322130)) = box12112_15_gram582_run0 := by decide +kernel

private theorem box12112_15_gram582_run : box12112_15_gram578_right.bind (run row12112Orientation.signs 2 0x65322130) = box12112_15_gram582_run0 :=
  box12112_15_gram582_run0_eq

private def box12112_15_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram582_run0 0 0 3 6 (39420056558376) false).map Grid.toRows)
private def box12112_15_gram582_left : Option (Grid 12) := box12112_15_gram582_leftRows.map Grid.ofRows
private theorem box12112_15_gram582_left_eq : splitChild? row12112Orientation.signs box12112_15_gram582_run0 0 0 3 6 (39420056558376) false = box12112_15_gram582_left := by decide +kernel

private def box12112_15_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram582_run0 0 0 3 6 (39420056558376) true).map Grid.toRows)
private def box12112_15_gram582_right : Option (Grid 12) := box12112_15_gram582_rightRows.map Grid.ofRows
private theorem box12112_15_gram582_right_eq : splitChild? row12112Orientation.signs box12112_15_gram582_run0 0 0 3 6 (39420056558376) true = box12112_15_gram582_right := by decide +kernel

private def box12112_15_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram582_left.bind (run row12112Orientation.signs 2 0x51626132))).map Grid.toRows)
private def box12112_15_gram583_run0 : Option (Grid 12) := box12112_15_gram583_run0Rows.map Grid.ofRows
private theorem box12112_15_gram583_run0_eq : (box12112_15_gram582_left.bind (run row12112Orientation.signs 2 0x51626132)) = box12112_15_gram583_run0 := by decide +kernel

private theorem box12112_15_gram583_run : box12112_15_gram582_left.bind (run row12112Orientation.signs 2 0x51626132) = box12112_15_gram583_run0 :=
  box12112_15_gram583_run0_eq

private def box12112_15_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram583_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram583_left : Option (Grid 12) := box12112_15_gram583_leftRows.map Grid.ofRows
private theorem box12112_15_gram583_left_eq : splitChild? row12112Orientation.signs box12112_15_gram583_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram583_left := by decide +kernel

private def box12112_15_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram583_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram583_right : Option (Grid 12) := box12112_15_gram583_rightRows.map Grid.ofRows
private theorem box12112_15_gram583_right_eq : splitChild? row12112Orientation.signs box12112_15_gram583_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram583_right := by decide +kernel

private theorem box12112_15_gram584_run : box12112_15_gram583_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram583_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram583_left

private def box12112_15_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram583_left 0 0 2 3 (70575586479287) false).map Grid.toRows)
private def box12112_15_gram584_left : Option (Grid 12) := box12112_15_gram584_leftRows.map Grid.ofRows
private theorem box12112_15_gram584_left_eq : splitChild? row12112Orientation.signs box12112_15_gram583_left 0 0 2 3 (70575586479287) false = box12112_15_gram584_left := by decide +kernel

private def box12112_15_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram583_left 0 0 2 3 (70575586479287) true).map Grid.toRows)
private def box12112_15_gram584_right : Option (Grid 12) := box12112_15_gram584_rightRows.map Grid.ofRows
private theorem box12112_15_gram584_right_eq : splitChild? row12112Orientation.signs box12112_15_gram583_left 0 0 2 3 (70575586479287) true = box12112_15_gram584_right := by decide +kernel

private def box12112_15_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram584_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a1525461a25151baa2b8a8b5b1a5b873b563b263a152b832b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b863b263b3726532b2635386b37676837283726386327683b1628652653261322130))).map Grid.toRows)
private def box12112_15_gram585_run0 : Option (Grid 12) := box12112_15_gram585_run0Rows.map Grid.ofRows
private theorem box12112_15_gram585_run0_eq : (box12112_15_gram584_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a1525461a25151baa2b8a8b5b1a5b873b563b263a152b832b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b863b263b3726532b2635386b37676837283726386327683b1628652653261322130)) = box12112_15_gram585_run0 := by decide +kernel

private def box12112_15_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram585_run0.bind (run row12112Orientation.signs 13 0x51a4a1b2a1525461a25151baa2b8a8b5b1a5b873b563b263a152))).map Grid.toRows)
private def box12112_15_gram585_run32 : Option (Grid 12) := box12112_15_gram585_run32Rows.map Grid.ofRows
private theorem box12112_15_gram585_run32_eq : (box12112_15_gram585_run0.bind (run row12112Orientation.signs 13 0x51a4a1b2a1525461a25151baa2b8a8b5b1a5b873b563b263a152)) = box12112_15_gram585_run32 := by decide +kernel

private theorem box12112_15_gram585_run : box12112_15_gram584_left.bind (run row12112Orientation.signs 45 0x51a4a1b2a1525461a25151baa2b8a8b5b1a5b873b563b263a152b832b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b863b263b3726532b2635386b37676837283726386327683b1628652653261322130) = box12112_15_gram585_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x51a4a1b2a1525461a25151baa2b8a8b5b1a5b873b563b263a152b832b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b863b263b3726532b2635386b37676837283726386327683b1628652653261322130 box12112_15_gram585_run0_eq (box12112_15_gram585_run32_eq)

def box12112_15_gram585 : Tree 12 := .close 45 0x51a4a1b2a1525461a25151baa2b8a8b5b1a5b873b563b263a152b832b1325132a2b8b3875386a8b5b873b563b263b8326532b3875386b873b863b263b3726532b2635386b37676837283726386327683b1628652653261322130
private theorem box12112_15_gram585_checked : box12112_15_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram584_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram585_run (by decide +kernel)

private def box12112_15_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram584_right.bind (run row12112Orientation.signs 10 0x9183936292717283b16286528132513272302130))).map Grid.toRows)
private def box12112_15_gram586_run0 : Option (Grid 12) := box12112_15_gram586_run0Rows.map Grid.ofRows
private theorem box12112_15_gram586_run0_eq : (box12112_15_gram584_right.bind (run row12112Orientation.signs 10 0x9183936292717283b16286528132513272302130)) = box12112_15_gram586_run0 := by decide +kernel

private theorem box12112_15_gram586_run : box12112_15_gram584_right.bind (run row12112Orientation.signs 10 0x9183936292717283b16286528132513272302130) = box12112_15_gram586_run0 :=
  box12112_15_gram586_run0_eq

private def box12112_15_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram586_run0 0 0 3 6 (27468391284405) false).map Grid.toRows)
private def box12112_15_gram586_left : Option (Grid 12) := box12112_15_gram586_leftRows.map Grid.ofRows
private theorem box12112_15_gram586_left_eq : splitChild? row12112Orientation.signs box12112_15_gram586_run0 0 0 3 6 (27468391284405) false = box12112_15_gram586_left := by decide +kernel

private def box12112_15_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram586_run0 0 0 3 6 (27468391284405) true).map Grid.toRows)
private def box12112_15_gram586_right : Option (Grid 12) := box12112_15_gram586_rightRows.map Grid.ofRows
private theorem box12112_15_gram586_right_eq : splitChild? row12112Orientation.signs box12112_15_gram586_run0 0 0 3 6 (27468391284405) true = box12112_15_gram586_right := by decide +kernel

private def box12112_15_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram586_left.bind (run row12112Orientation.signs 11 0x72637683869090719183706393627683906265326032))).map Grid.toRows)
private def box12112_15_gram587_run0 : Option (Grid 12) := box12112_15_gram587_run0Rows.map Grid.ofRows
private theorem box12112_15_gram587_run0_eq : (box12112_15_gram586_left.bind (run row12112Orientation.signs 11 0x72637683869090719183706393627683906265326032)) = box12112_15_gram587_run0 := by decide +kernel

private theorem box12112_15_gram587_run : box12112_15_gram586_left.bind (run row12112Orientation.signs 11 0x72637683869090719183706393627683906265326032) = box12112_15_gram587_run0 :=
  box12112_15_gram587_run0_eq

private def box12112_15_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram587_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram587_left : Option (Grid 12) := box12112_15_gram587_leftRows.map Grid.ofRows
private theorem box12112_15_gram587_left_eq : splitChild? row12112Orientation.signs box12112_15_gram587_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram587_left := by decide +kernel

private def box12112_15_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram587_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram587_right : Option (Grid 12) := box12112_15_gram587_rightRows.map Grid.ofRows
private theorem box12112_15_gram587_right_eq : splitChild? row12112Orientation.signs box12112_15_gram587_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram587_right := by decide +kernel

private def box12112_15_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram587_left.bind (run row12112Orientation.signs 3 0x728353828152))).map Grid.toRows)
private def box12112_15_gram588_run0 : Option (Grid 12) := box12112_15_gram588_run0Rows.map Grid.ofRows
private theorem box12112_15_gram588_run0_eq : (box12112_15_gram587_left.bind (run row12112Orientation.signs 3 0x728353828152)) = box12112_15_gram588_run0 := by decide +kernel

private theorem box12112_15_gram588_run : box12112_15_gram587_left.bind (run row12112Orientation.signs 3 0x728353828152) = box12112_15_gram588_run0 :=
  box12112_15_gram588_run0_eq

private def box12112_15_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram588_run0 0 0 2 3 (78723421643648) false).map Grid.toRows)
private def box12112_15_gram588_left : Option (Grid 12) := box12112_15_gram588_leftRows.map Grid.ofRows
private theorem box12112_15_gram588_left_eq : splitChild? row12112Orientation.signs box12112_15_gram588_run0 0 0 2 3 (78723421643648) false = box12112_15_gram588_left := by decide +kernel

private def box12112_15_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram588_run0 0 0 2 3 (78723421643648) true).map Grid.toRows)
private def box12112_15_gram588_right : Option (Grid 12) := box12112_15_gram588_rightRows.map Grid.ofRows
private theorem box12112_15_gram588_right_eq : splitChild? row12112Orientation.signs box12112_15_gram588_run0 0 0 2 3 (78723421643648) true = box12112_15_gram588_right := by decide +kernel

private def box12112_15_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram588_left.bind (run row12112Orientation.signs 19 0x6154648354836532849143914381846154619183658253829362863281326132513292712130))).map Grid.toRows)
private def box12112_15_gram589_run0 : Option (Grid 12) := box12112_15_gram589_run0Rows.map Grid.ofRows
private theorem box12112_15_gram589_run0_eq : (box12112_15_gram588_left.bind (run row12112Orientation.signs 19 0x6154648354836532849143914381846154619183658253829362863281326132513292712130)) = box12112_15_gram589_run0 := by decide +kernel

private theorem box12112_15_gram589_run : box12112_15_gram588_left.bind (run row12112Orientation.signs 19 0x6154648354836532849143914381846154619183658253829362863281326132513292712130) = box12112_15_gram589_run0 :=
  box12112_15_gram589_run0_eq

def box12112_15_gram589 : Tree 12 := .close 19 0x6154648354836532849143914381846154619183658253829362863281326132513292712130
private theorem box12112_15_gram589_checked : box12112_15_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram588_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram589_run (by decide +kernel)

private def box12112_15_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram588_right.bind (run row12112Orientation.signs 31 0x6321619464838453546143218690806342538632653251324391907154618690421091837183706353829362906281526532813261325132603292712130))).map Grid.toRows)
private def box12112_15_gram590_run0 : Option (Grid 12) := box12112_15_gram590_run0Rows.map Grid.ofRows
private theorem box12112_15_gram590_run0_eq : (box12112_15_gram588_right.bind (run row12112Orientation.signs 31 0x6321619464838453546143218690806342538632653251324391907154618690421091837183706353829362906281526532813261325132603292712130)) = box12112_15_gram590_run0 := by decide +kernel

private theorem box12112_15_gram590_run : box12112_15_gram588_right.bind (run row12112Orientation.signs 31 0x6321619464838453546143218690806342538632653251324391907154618690421091837183706353829362906281526532813261325132603292712130) = box12112_15_gram590_run0 :=
  box12112_15_gram590_run0_eq

def box12112_15_gram590 : Tree 12 := .close 31 0x6321619464838453546143218690806342538632653251324391907154618690421091837183706353829362906281526532813261325132603292712130
private theorem box12112_15_gram590_checked : box12112_15_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram588_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram590_run (by decide +kernel)

def box12112_15_gram588 : Tree 12 := .split 3 0x728353828152 2 3 (78723421643648) box12112_15_gram589 box12112_15_gram590
private theorem box12112_15_gram588_checked : box12112_15_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram587_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram588_run box12112_15_gram588_left_eq box12112_15_gram588_right_eq box12112_15_gram589_checked box12112_15_gram590_checked

private def box12112_15_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram587_right.bind (run row12112Orientation.signs 19 0xb273b263b372b321b1a5b563b263b372b172b276a19476837283658253829182518286328132))).map Grid.toRows)
private def box12112_15_gram591_run0 : Option (Grid 12) := box12112_15_gram591_run0Rows.map Grid.ofRows
private theorem box12112_15_gram591_run0_eq : (box12112_15_gram587_right.bind (run row12112Orientation.signs 19 0xb273b263b372b321b1a5b563b263b372b172b276a19476837283658253829182518286328132)) = box12112_15_gram591_run0 := by decide +kernel

private theorem box12112_15_gram591_run : box12112_15_gram587_right.bind (run row12112Orientation.signs 19 0xb273b263b372b321b1a5b563b263b372b172b276a19476837283658253829182518286328132) = box12112_15_gram591_run0 :=
  box12112_15_gram591_run0_eq

def box12112_15_gram591 : Tree 12 := .close 19 0xb273b263b372b321b1a5b563b263b372b172b276a19476837283658253829182518286328132
private theorem box12112_15_gram591_checked : box12112_15_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram587_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram591_run (by decide +kernel)

def box12112_15_gram587 : Tree 12 := .split 11 0x72637683869090719183706393627683906265326032 2 8 (-102650048262245) box12112_15_gram588 box12112_15_gram591
private theorem box12112_15_gram587_checked : box12112_15_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram586_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram587_run box12112_15_gram587_left_eq box12112_15_gram587_right_eq box12112_15_gram588_checked box12112_15_gram591_checked

private def box12112_15_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram586_right.bind (run row12112Orientation.signs 8 0x72637683869090717063768390626032))).map Grid.toRows)
private def box12112_15_gram592_run0 : Option (Grid 12) := box12112_15_gram592_run0Rows.map Grid.ofRows
private theorem box12112_15_gram592_run0_eq : (box12112_15_gram586_right.bind (run row12112Orientation.signs 8 0x72637683869090717063768390626032)) = box12112_15_gram592_run0 := by decide +kernel

private theorem box12112_15_gram592_run : box12112_15_gram586_right.bind (run row12112Orientation.signs 8 0x72637683869090717063768390626032) = box12112_15_gram592_run0 :=
  box12112_15_gram592_run0_eq

private def box12112_15_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram592_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram592_left : Option (Grid 12) := box12112_15_gram592_leftRows.map Grid.ofRows
private theorem box12112_15_gram592_left_eq : splitChild? row12112Orientation.signs box12112_15_gram592_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram592_left := by decide +kernel

private def box12112_15_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram592_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram592_right : Option (Grid 12) := box12112_15_gram592_rightRows.map Grid.ofRows
private theorem box12112_15_gram592_right_eq : splitChild? row12112Orientation.signs box12112_15_gram592_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram592_right := by decide +kernel

private def box12112_15_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram592_left.bind (run row12112Orientation.signs 2 0x53828152))).map Grid.toRows)
private def box12112_15_gram593_run0 : Option (Grid 12) := box12112_15_gram593_run0Rows.map Grid.ofRows
private theorem box12112_15_gram593_run0_eq : (box12112_15_gram592_left.bind (run row12112Orientation.signs 2 0x53828152)) = box12112_15_gram593_run0 := by decide +kernel

private theorem box12112_15_gram593_run : box12112_15_gram592_left.bind (run row12112Orientation.signs 2 0x53828152) = box12112_15_gram593_run0 :=
  box12112_15_gram593_run0_eq

private def box12112_15_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram593_run0 0 0 2 3 (78723421643648) false).map Grid.toRows)
private def box12112_15_gram593_left : Option (Grid 12) := box12112_15_gram593_leftRows.map Grid.ofRows
private theorem box12112_15_gram593_left_eq : splitChild? row12112Orientation.signs box12112_15_gram593_run0 0 0 2 3 (78723421643648) false = box12112_15_gram593_left := by decide +kernel

private def box12112_15_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram593_run0 0 0 2 3 (78723421643648) true).map Grid.toRows)
private def box12112_15_gram593_right : Option (Grid 12) := box12112_15_gram593_rightRows.map Grid.ofRows
private theorem box12112_15_gram593_right_eq : splitChild? row12112Orientation.signs box12112_15_gram593_run0 0 0 2 3 (78723421643648) true = box12112_15_gram593_right := by decide +kernel

private def box12112_15_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram593_left.bind (run row12112Orientation.signs 17 0x61546483548365328491439143818461918353829362863281326132513292712130))).map Grid.toRows)
private def box12112_15_gram594_run0 : Option (Grid 12) := box12112_15_gram594_run0Rows.map Grid.ofRows
private theorem box12112_15_gram594_run0_eq : (box12112_15_gram593_left.bind (run row12112Orientation.signs 17 0x61546483548365328491439143818461918353829362863281326132513292712130)) = box12112_15_gram594_run0 := by decide +kernel

private theorem box12112_15_gram594_run : box12112_15_gram593_left.bind (run row12112Orientation.signs 17 0x61546483548365328491439143818461918353829362863281326132513292712130) = box12112_15_gram594_run0 :=
  box12112_15_gram594_run0_eq

def box12112_15_gram594 : Tree 12 := .close 17 0x61546483548365328491439143818461918353829362863281326132513292712130
private theorem box12112_15_gram594_checked : box12112_15_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram593_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram594_run (by decide +kernel)

private def box12112_15_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram593_right.bind (run row12112Orientation.signs 25 0x6031632161946483845354614321425386326532513243915461869042109183538293629062653281326132513260322130))).map Grid.toRows)
private def box12112_15_gram595_run0 : Option (Grid 12) := box12112_15_gram595_run0Rows.map Grid.ofRows
private theorem box12112_15_gram595_run0_eq : (box12112_15_gram593_right.bind (run row12112Orientation.signs 25 0x6031632161946483845354614321425386326532513243915461869042109183538293629062653281326132513260322130)) = box12112_15_gram595_run0 := by decide +kernel

private theorem box12112_15_gram595_run : box12112_15_gram593_right.bind (run row12112Orientation.signs 25 0x6031632161946483845354614321425386326532513243915461869042109183538293629062653281326132513260322130) = box12112_15_gram595_run0 :=
  box12112_15_gram595_run0_eq

def box12112_15_gram595 : Tree 12 := .close 25 0x6031632161946483845354614321425386326532513243915461869042109183538293629062653281326132513260322130
private theorem box12112_15_gram595_checked : box12112_15_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram593_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram595_run (by decide +kernel)

def box12112_15_gram593 : Tree 12 := .split 2 0x53828152 2 3 (78723421643648) box12112_15_gram594 box12112_15_gram595
private theorem box12112_15_gram593_checked : box12112_15_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram592_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram593_run box12112_15_gram593_left_eq box12112_15_gram593_right_eq box12112_15_gram594_checked box12112_15_gram595_checked

private def box12112_15_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram592_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b3726532b276a19476837283718353829182518286328132))).map Grid.toRows)
private def box12112_15_gram596_run0 : Option (Grid 12) := box12112_15_gram596_run0Rows.map Grid.ofRows
private theorem box12112_15_gram596_run0_eq : (box12112_15_gram592_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b3726532b276a19476837283718353829182518286328132)) = box12112_15_gram596_run0 := by decide +kernel

private theorem box12112_15_gram596_run : box12112_15_gram592_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b3726532b276a19476837283718353829182518286328132) = box12112_15_gram596_run0 :=
  box12112_15_gram596_run0_eq

def box12112_15_gram596 : Tree 12 := .close 16 0x21b7b1a5b563b263b3726532b276a19476837283718353829182518286328132
private theorem box12112_15_gram596_checked : box12112_15_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram592_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram596_run (by decide +kernel)

def box12112_15_gram592 : Tree 12 := .split 8 0x72637683869090717063768390626032 2 8 (-102650048262245) box12112_15_gram593 box12112_15_gram596
private theorem box12112_15_gram592_checked : box12112_15_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram586_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram592_run box12112_15_gram592_left_eq box12112_15_gram592_right_eq box12112_15_gram593_checked box12112_15_gram596_checked

def box12112_15_gram586 : Tree 12 := .split 10 0x9183936292717283b16286528132513272302130 3 6 (27468391284405) box12112_15_gram587 box12112_15_gram592
private theorem box12112_15_gram586_checked : box12112_15_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram584_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram586_run box12112_15_gram586_left_eq box12112_15_gram586_right_eq box12112_15_gram587_checked box12112_15_gram592_checked

def box12112_15_gram584 : Tree 12 := .split 0 0x0 2 3 (70575586479287) box12112_15_gram585 box12112_15_gram586
private theorem box12112_15_gram584_checked : box12112_15_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram583_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram584_run box12112_15_gram584_left_eq box12112_15_gram584_right_eq box12112_15_gram585_checked box12112_15_gram586_checked

private def box12112_15_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram583_right.bind (run row12112Orientation.signs 32 0x84318421432184604310421042a560824031a2b8a8b5b873b863b563b2638163806343b260824251b38754969586b873b863b263806365328132613251322130b38753863286b873b8638632653253863286b376768365826082863242858652))).map Grid.toRows)
private def box12112_15_gram597_run0 : Option (Grid 12) := box12112_15_gram597_run0Rows.map Grid.ofRows
private theorem box12112_15_gram597_run0_eq : (box12112_15_gram583_right.bind (run row12112Orientation.signs 32 0x84318421432184604310421042a560824031a2b8a8b5b873b863b563b2638163806343b260824251b38754969586b873b863b263806365328132613251322130b38753863286b873b8638632653253863286b376768365826082863242858652)) = box12112_15_gram597_run0 := by decide +kernel

private def box12112_15_gram597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram597_run0.bind (run row12112Orientation.signs 16 0x84318421432184604310421042a560824031a2b8a8b5b873b863b563b2638163))).map Grid.toRows)
private def box12112_15_gram597_run32 : Option (Grid 12) := box12112_15_gram597_run32Rows.map Grid.ofRows
private theorem box12112_15_gram597_run32_eq : (box12112_15_gram597_run0.bind (run row12112Orientation.signs 16 0x84318421432184604310421042a560824031a2b8a8b5b873b863b563b2638163)) = box12112_15_gram597_run32 := by decide +kernel

private theorem box12112_15_gram597_run : box12112_15_gram583_right.bind (run row12112Orientation.signs 48 0x84318421432184604310421042a560824031a2b8a8b5b873b863b563b2638163806343b260824251b38754969586b873b863b263806365328132613251322130b38753863286b873b8638632653253863286b376768365826082863242858652) = box12112_15_gram597_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x84318421432184604310421042a560824031a2b8a8b5b873b863b563b2638163806343b260824251b38754969586b873b863b263806365328132613251322130b38753863286b873b8638632653253863286b376768365826082863242858652 box12112_15_gram597_run0_eq (box12112_15_gram597_run32_eq)

def box12112_15_gram597 : Tree 12 := .close 48 0x84318421432184604310421042a560824031a2b8a8b5b873b863b563b2638163806343b260824251b38754969586b873b863b263806365328132613251322130b38753863286b873b8638632653253863286b376768365826082863242858652
private theorem box12112_15_gram597_checked : box12112_15_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram583_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram597_run (by decide +kernel)

def box12112_15_gram583 : Tree 12 := .split 2 0x51626132 2 8 (-91084123580941) box12112_15_gram584 box12112_15_gram597
private theorem box12112_15_gram583_checked : box12112_15_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram582_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram583_run box12112_15_gram583_left_eq box12112_15_gram583_right_eq box12112_15_gram584_checked box12112_15_gram597_checked

private def box12112_15_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram582_right.bind (run row12112Orientation.signs 6 0x756376835162653261326032))).map Grid.toRows)
private def box12112_15_gram598_run0 : Option (Grid 12) := box12112_15_gram598_run0Rows.map Grid.ofRows
private theorem box12112_15_gram598_run0_eq : (box12112_15_gram582_right.bind (run row12112Orientation.signs 6 0x756376835162653261326032)) = box12112_15_gram598_run0 := by decide +kernel

private theorem box12112_15_gram598_run : box12112_15_gram582_right.bind (run row12112Orientation.signs 6 0x756376835162653261326032) = box12112_15_gram598_run0 :=
  box12112_15_gram598_run0_eq

private def box12112_15_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram598_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram598_left : Option (Grid 12) := box12112_15_gram598_leftRows.map Grid.ofRows
private theorem box12112_15_gram598_left_eq : splitChild? row12112Orientation.signs box12112_15_gram598_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram598_left := by decide +kernel

private def box12112_15_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram598_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram598_right : Option (Grid 12) := box12112_15_gram598_rightRows.map Grid.ofRows
private theorem box12112_15_gram598_right_eq : splitChild? row12112Orientation.signs box12112_15_gram598_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram598_right := by decide +kernel

private def box12112_15_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram598_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_15_gram599_run0 : Option (Grid 12) := box12112_15_gram599_run0Rows.map Grid.ofRows
private theorem box12112_15_gram599_run0_eq : (box12112_15_gram598_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_15_gram599_run0 := by decide +kernel

private theorem box12112_15_gram599_run : box12112_15_gram598_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_15_gram599_run0 :=
  box12112_15_gram599_run0_eq

private def box12112_15_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram599_run0 0 0 2 3 (70575586479287) false).map Grid.toRows)
private def box12112_15_gram599_left : Option (Grid 12) := box12112_15_gram599_leftRows.map Grid.ofRows
private theorem box12112_15_gram599_left_eq : splitChild? row12112Orientation.signs box12112_15_gram599_run0 0 0 2 3 (70575586479287) false = box12112_15_gram599_left := by decide +kernel

private def box12112_15_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram599_run0 0 0 2 3 (70575586479287) true).map Grid.toRows)
private def box12112_15_gram599_right : Option (Grid 12) := box12112_15_gram599_rightRows.map Grid.ofRows
private theorem box12112_15_gram599_right_eq : splitChild? row12112Orientation.signs box12112_15_gram599_run0 0 0 2 3 (70575586479287) true = box12112_15_gram599_right := by decide +kernel

private def box12112_15_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram599_left.bind (run row12112Orientation.signs 23 0xb1a5a194b56391626532b1325132b38753869286b873b863b263b37286327283b2636382b1628652653261322130))).map Grid.toRows)
private def box12112_15_gram600_run0 : Option (Grid 12) := box12112_15_gram600_run0Rows.map Grid.ofRows
private theorem box12112_15_gram600_run0_eq : (box12112_15_gram599_left.bind (run row12112Orientation.signs 23 0xb1a5a194b56391626532b1325132b38753869286b873b863b263b37286327283b2636382b1628652653261322130)) = box12112_15_gram600_run0 := by decide +kernel

private theorem box12112_15_gram600_run : box12112_15_gram599_left.bind (run row12112Orientation.signs 23 0xb1a5a194b56391626532b1325132b38753869286b873b863b263b37286327283b2636382b1628652653261322130) = box12112_15_gram600_run0 :=
  box12112_15_gram600_run0_eq

def box12112_15_gram600 : Tree 12 := .close 23 0xb1a5a194b56391626532b1325132b38753869286b873b863b263b37286327283b2636382b1628652653261322130
private theorem box12112_15_gram600_checked : box12112_15_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram599_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram600_run (by decide +kernel)

private def box12112_15_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram599_right.bind (run row12112Orientation.signs 6 0x91639362b162613292712130))).map Grid.toRows)
private def box12112_15_gram601_run0 : Option (Grid 12) := box12112_15_gram601_run0Rows.map Grid.ofRows
private theorem box12112_15_gram601_run0_eq : (box12112_15_gram599_right.bind (run row12112Orientation.signs 6 0x91639362b162613292712130)) = box12112_15_gram601_run0 := by decide +kernel

private theorem box12112_15_gram601_run : box12112_15_gram599_right.bind (run row12112Orientation.signs 6 0x91639362b162613292712130) = box12112_15_gram601_run0 :=
  box12112_15_gram601_run0_eq

private def box12112_15_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram601_run0 0 0 3 6 (51371721832347) false).map Grid.toRows)
private def box12112_15_gram601_left : Option (Grid 12) := box12112_15_gram601_leftRows.map Grid.ofRows
private theorem box12112_15_gram601_left_eq : splitChild? row12112Orientation.signs box12112_15_gram601_run0 0 0 3 6 (51371721832347) false = box12112_15_gram601_left := by decide +kernel

private def box12112_15_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram601_run0 0 0 3 6 (51371721832347) true).map Grid.toRows)
private def box12112_15_gram601_right : Option (Grid 12) := box12112_15_gram601_rightRows.map Grid.ofRows
private theorem box12112_15_gram601_right_eq : splitChild? row12112Orientation.signs box12112_15_gram601_run0 0 0 3 6 (51371721832347) true = box12112_15_gram601_right := by decide +kernel

private def box12112_15_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram601_left.bind (run row12112Orientation.signs 6 0x728575637683b26381636132))).map Grid.toRows)
private def box12112_15_gram602_run0 : Option (Grid 12) := box12112_15_gram602_run0Rows.map Grid.ofRows
private theorem box12112_15_gram602_run0_eq : (box12112_15_gram601_left.bind (run row12112Orientation.signs 6 0x728575637683b26381636132)) = box12112_15_gram602_run0 := by decide +kernel

private theorem box12112_15_gram602_run : box12112_15_gram601_left.bind (run row12112Orientation.signs 6 0x728575637683b26381636132) = box12112_15_gram602_run0 :=
  box12112_15_gram602_run0_eq

private def box12112_15_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram602_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram602_left : Option (Grid 12) := box12112_15_gram602_leftRows.map Grid.ofRows
private theorem box12112_15_gram602_left_eq : splitChild? row12112Orientation.signs box12112_15_gram602_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram602_left := by decide +kernel

private def box12112_15_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram602_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram602_right : Option (Grid 12) := box12112_15_gram602_rightRows.map Grid.ofRows
private theorem box12112_15_gram602_right_eq : splitChild? row12112Orientation.signs box12112_15_gram602_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram602_right := by decide +kernel

private def box12112_15_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram602_left.bind (run row12112Orientation.signs 6 0x728586528152653251325382))).map Grid.toRows)
private def box12112_15_gram603_run0 : Option (Grid 12) := box12112_15_gram603_run0Rows.map Grid.ofRows
private theorem box12112_15_gram603_run0_eq : (box12112_15_gram602_left.bind (run row12112Orientation.signs 6 0x728586528152653251325382)) = box12112_15_gram603_run0 := by decide +kernel

private theorem box12112_15_gram603_run : box12112_15_gram602_left.bind (run row12112Orientation.signs 6 0x728586528152653251325382) = box12112_15_gram603_run0 :=
  box12112_15_gram603_run0_eq

private def box12112_15_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram603_run0 0 0 2 3 (78723421643648) false).map Grid.toRows)
private def box12112_15_gram603_left : Option (Grid 12) := box12112_15_gram603_leftRows.map Grid.ofRows
private theorem box12112_15_gram603_left_eq : splitChild? row12112Orientation.signs box12112_15_gram603_run0 0 0 2 3 (78723421643648) false = box12112_15_gram603_left := by decide +kernel

private def box12112_15_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram603_run0 0 0 2 3 (78723421643648) true).map Grid.toRows)
private def box12112_15_gram603_right : Option (Grid 12) := box12112_15_gram603_rightRows.map Grid.ofRows
private theorem box12112_15_gram603_right_eq : splitChild? row12112Orientation.signs box12112_15_gram603_run0 0 0 2 3 (78723421643648) true = box12112_15_gram603_right := by decide +kernel

private def box12112_15_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram603_left.bind (run row12112Orientation.signs 10 0x8054846154615182863265328132613251322130))).map Grid.toRows)
private def box12112_15_gram604_run0 : Option (Grid 12) := box12112_15_gram604_run0Rows.map Grid.ofRows
private theorem box12112_15_gram604_run0_eq : (box12112_15_gram603_left.bind (run row12112Orientation.signs 10 0x8054846154615182863265328132613251322130)) = box12112_15_gram604_run0 := by decide +kernel

private theorem box12112_15_gram604_run : box12112_15_gram603_left.bind (run row12112Orientation.signs 10 0x8054846154615182863265328132613251322130) = box12112_15_gram604_run0 :=
  box12112_15_gram604_run0_eq

def box12112_15_gram604 : Tree 12 := .close 10 0x8054846154615182863265328132613251322130
private theorem box12112_15_gram604_checked : box12112_15_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram603_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram604_run (by decide +kernel)

private def box12112_15_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram603_right.bind (run row12112Orientation.signs 24 0x306161946483845386325461432142538652653251324391546142109183538293626532813261325132603292712130))).map Grid.toRows)
private def box12112_15_gram605_run0 : Option (Grid 12) := box12112_15_gram605_run0Rows.map Grid.ofRows
private theorem box12112_15_gram605_run0_eq : (box12112_15_gram603_right.bind (run row12112Orientation.signs 24 0x306161946483845386325461432142538652653251324391546142109183538293626532813261325132603292712130)) = box12112_15_gram605_run0 := by decide +kernel

private theorem box12112_15_gram605_run : box12112_15_gram603_right.bind (run row12112Orientation.signs 24 0x306161946483845386325461432142538652653251324391546142109183538293626532813261325132603292712130) = box12112_15_gram605_run0 :=
  box12112_15_gram605_run0_eq

def box12112_15_gram605 : Tree 12 := .close 24 0x306161946483845386325461432142538652653251324391546142109183538293626532813261325132603292712130
private theorem box12112_15_gram605_checked : box12112_15_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram603_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram605_run (by decide +kernel)

def box12112_15_gram603 : Tree 12 := .split 6 0x728586528152653251325382 2 3 (78723421643648) box12112_15_gram604 box12112_15_gram605
private theorem box12112_15_gram603_checked : box12112_15_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram602_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram603_run box12112_15_gram603_left_eq box12112_15_gram603_right_eq box12112_15_gram604_checked box12112_15_gram605_checked

private def box12112_15_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram602_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372b1726532a194728371835382918251828132))).map Grid.toRows)
private def box12112_15_gram606_run0 : Option (Grid 12) := box12112_15_gram606_run0Rows.map Grid.ofRows
private theorem box12112_15_gram606_run0_eq : (box12112_15_gram602_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372b1726532a194728371835382918251828132)) = box12112_15_gram606_run0 := by decide +kernel

private theorem box12112_15_gram606_run : box12112_15_gram602_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b372b1726532a194728371835382918251828132) = box12112_15_gram606_run0 :=
  box12112_15_gram606_run0_eq

def box12112_15_gram606 : Tree 12 := .close 14 0x21b7b1a5b563b263b372b1726532a194728371835382918251828132
private theorem box12112_15_gram606_checked : box12112_15_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram602_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram606_run (by decide +kernel)

def box12112_15_gram602 : Tree 12 := .split 6 0x728575637683b26381636132 2 8 (-102650048262245) box12112_15_gram603 box12112_15_gram606
private theorem box12112_15_gram602_checked : box12112_15_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram601_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram602_run box12112_15_gram602_left_eq box12112_15_gram602_right_eq box12112_15_gram603_checked box12112_15_gram606_checked

private def box12112_15_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram601_right.bind (run row12112Orientation.signs 6 0x728575637263768381636132))).map Grid.toRows)
private def box12112_15_gram607_run0 : Option (Grid 12) := box12112_15_gram607_run0Rows.map Grid.ofRows
private theorem box12112_15_gram607_run0_eq : (box12112_15_gram601_right.bind (run row12112Orientation.signs 6 0x728575637263768381636132)) = box12112_15_gram607_run0 := by decide +kernel

private theorem box12112_15_gram607_run : box12112_15_gram601_right.bind (run row12112Orientation.signs 6 0x728575637263768381636132) = box12112_15_gram607_run0 :=
  box12112_15_gram607_run0_eq

private def box12112_15_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram607_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram607_left : Option (Grid 12) := box12112_15_gram607_leftRows.map Grid.ofRows
private theorem box12112_15_gram607_left_eq : splitChild? row12112Orientation.signs box12112_15_gram607_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram607_left := by decide +kernel

private def box12112_15_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram607_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram607_right : Option (Grid 12) := box12112_15_gram607_rightRows.map Grid.ofRows
private theorem box12112_15_gram607_right_eq : splitChild? row12112Orientation.signs box12112_15_gram607_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram607_right := by decide +kernel

private def box12112_15_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram607_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26372857563865281526532513272835382))).map Grid.toRows)
private def box12112_15_gram608_run0 : Option (Grid 12) := box12112_15_gram608_run0Rows.map Grid.ofRows
private theorem box12112_15_gram608_run0_eq : (box12112_15_gram607_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26372857563865281526532513272835382)) = box12112_15_gram608_run0 := by decide +kernel

private theorem box12112_15_gram608_run : box12112_15_gram607_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26372857563865281526532513272835382) = box12112_15_gram608_run0 :=
  box12112_15_gram608_run0_eq

private def box12112_15_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram608_run0 0 0 2 3 (78723421643648) false).map Grid.toRows)
private def box12112_15_gram608_left : Option (Grid 12) := box12112_15_gram608_leftRows.map Grid.ofRows
private theorem box12112_15_gram608_left_eq : splitChild? row12112Orientation.signs box12112_15_gram608_run0 0 0 2 3 (78723421643648) false = box12112_15_gram608_left := by decide +kernel

private def box12112_15_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram608_run0 0 0 2 3 (78723421643648) true).map Grid.toRows)
private def box12112_15_gram608_right : Option (Grid 12) := box12112_15_gram608_rightRows.map Grid.ofRows
private theorem box12112_15_gram608_right_eq : splitChild? row12112Orientation.signs box12112_15_gram608_run0 0 0 2 3 (78723421643648) true = box12112_15_gram608_right := by decide +kernel

private def box12112_15_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram608_left.bind (run row12112Orientation.signs 17 0x71b6b176b1a5a19476837183b563658253825182b37291628632b132813292712130))).map Grid.toRows)
private def box12112_15_gram609_run0 : Option (Grid 12) := box12112_15_gram609_run0Rows.map Grid.ofRows
private theorem box12112_15_gram609_run0_eq : (box12112_15_gram608_left.bind (run row12112Orientation.signs 17 0x71b6b176b1a5a19476837183b563658253825182b37291628632b132813292712130)) = box12112_15_gram609_run0 := by decide +kernel

private theorem box12112_15_gram609_run : box12112_15_gram608_left.bind (run row12112Orientation.signs 17 0x71b6b176b1a5a19476837183b563658253825182b37291628632b132813292712130) = box12112_15_gram609_run0 :=
  box12112_15_gram609_run0_eq

def box12112_15_gram609 : Tree 12 := .close 17 0x71b6b176b1a5a19476837183b563658253825182b37291628632b132813292712130
private theorem box12112_15_gram609_checked : box12112_15_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram608_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram609_run (by decide +kernel)

private def box12112_15_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram608_right.bind (run row12112Orientation.signs 31 0xb372b362b271b1a5a19472837183b563b263a982b372b1728152653251329261a2517285a19472837563b2635382b3729162653281326132513292712130))).map Grid.toRows)
private def box12112_15_gram610_run0 : Option (Grid 12) := box12112_15_gram610_run0Rows.map Grid.ofRows
private theorem box12112_15_gram610_run0_eq : (box12112_15_gram608_right.bind (run row12112Orientation.signs 31 0xb372b362b271b1a5a19472837183b563b263a982b372b1728152653251329261a2517285a19472837563b2635382b3729162653281326132513292712130)) = box12112_15_gram610_run0 := by decide +kernel

private theorem box12112_15_gram610_run : box12112_15_gram608_right.bind (run row12112Orientation.signs 31 0xb372b362b271b1a5a19472837183b563b263a982b372b1728152653251329261a2517285a19472837563b2635382b3729162653281326132513292712130) = box12112_15_gram610_run0 :=
  box12112_15_gram610_run0_eq

def box12112_15_gram610 : Tree 12 := .close 31 0xb372b362b271b1a5a19472837183b563b263a982b372b1728152653251329261a2517285a19472837563b2635382b3729162653281326132513292712130
private theorem box12112_15_gram610_checked : box12112_15_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram608_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram610_run (by decide +kernel)

def box12112_15_gram608 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26372857563865281526532513272835382 2 3 (78723421643648) box12112_15_gram609 box12112_15_gram610
private theorem box12112_15_gram608_checked : box12112_15_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram607_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram608_run box12112_15_gram608_left_eq box12112_15_gram608_right_eq box12112_15_gram609_checked box12112_15_gram610_checked

private def box12112_15_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram607_right.bind (run row12112Orientation.signs 18 0xb1a5a194b5636582b372b172916286326532927172837183b26353826182518286528132))).map Grid.toRows)
private def box12112_15_gram611_run0 : Option (Grid 12) := box12112_15_gram611_run0Rows.map Grid.ofRows
private theorem box12112_15_gram611_run0_eq : (box12112_15_gram607_right.bind (run row12112Orientation.signs 18 0xb1a5a194b5636582b372b172916286326532927172837183b26353826182518286528132)) = box12112_15_gram611_run0 := by decide +kernel

private theorem box12112_15_gram611_run : box12112_15_gram607_right.bind (run row12112Orientation.signs 18 0xb1a5a194b5636582b372b172916286326532927172837183b26353826182518286528132) = box12112_15_gram611_run0 :=
  box12112_15_gram611_run0_eq

def box12112_15_gram611 : Tree 12 := .close 18 0xb1a5a194b5636582b372b172916286326532927172837183b26353826182518286528132
private theorem box12112_15_gram611_checked : box12112_15_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram607_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram611_run (by decide +kernel)

def box12112_15_gram607 : Tree 12 := .split 6 0x728575637263768381636132 2 8 (-102650048262245) box12112_15_gram608 box12112_15_gram611
private theorem box12112_15_gram607_checked : box12112_15_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram601_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram607_run box12112_15_gram607_left_eq box12112_15_gram607_right_eq box12112_15_gram608_checked box12112_15_gram611_checked

def box12112_15_gram601 : Tree 12 := .split 6 0x91639362b162613292712130 3 6 (51371721832347) box12112_15_gram602 box12112_15_gram607
private theorem box12112_15_gram601_checked : box12112_15_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram599_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram601_run box12112_15_gram601_left_eq box12112_15_gram601_right_eq box12112_15_gram602_checked box12112_15_gram607_checked

def box12112_15_gram599 : Tree 12 := .split 1 0x7285 2 3 (70575586479287) box12112_15_gram600 box12112_15_gram601
private theorem box12112_15_gram599_checked : box12112_15_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram598_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram599_run box12112_15_gram599_left_eq box12112_15_gram599_right_eq box12112_15_gram600_checked box12112_15_gram601_checked

private def box12112_15_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram598_right.bind (run row12112Orientation.signs 26 0x54324381428184218170213042988496928632868465708382638063706360828632813242857683816380636582638260828652))).map Grid.toRows)
private def box12112_15_gram612_run0 : Option (Grid 12) := box12112_15_gram612_run0Rows.map Grid.ofRows
private theorem box12112_15_gram612_run0_eq : (box12112_15_gram598_right.bind (run row12112Orientation.signs 26 0x54324381428184218170213042988496928632868465708382638063706360828632813242857683816380636582638260828652)) = box12112_15_gram612_run0 := by decide +kernel

private theorem box12112_15_gram612_run : box12112_15_gram598_right.bind (run row12112Orientation.signs 26 0x54324381428184218170213042988496928632868465708382638063706360828632813242857683816380636582638260828652) = box12112_15_gram612_run0 :=
  box12112_15_gram612_run0_eq

def box12112_15_gram612 : Tree 12 := .close 26 0x54324381428184218170213042988496928632868465708382638063706360828632813242857683816380636582638260828652
private theorem box12112_15_gram612_checked : box12112_15_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram598_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram612_run (by decide +kernel)

def box12112_15_gram598 : Tree 12 := .split 6 0x756376835162653261326032 2 8 (-91084123580941) box12112_15_gram599 box12112_15_gram612
private theorem box12112_15_gram598_checked : box12112_15_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram582_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram598_run box12112_15_gram598_left_eq box12112_15_gram598_right_eq box12112_15_gram599_checked box12112_15_gram612_checked

def box12112_15_gram582 : Tree 12 := .split 2 0x65322130 3 6 (39420056558376) box12112_15_gram583 box12112_15_gram598
private theorem box12112_15_gram582_checked : box12112_15_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram578_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram582_run box12112_15_gram582_left_eq box12112_15_gram582_right_eq box12112_15_gram583_checked box12112_15_gram598_checked

def box12112_15_gram578 : Tree 12 := .split 0 0x0 2 3 (54279916150565) box12112_15_gram579 box12112_15_gram582
private theorem box12112_15_gram578_checked : box12112_15_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram577_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram578_run box12112_15_gram578_left_eq box12112_15_gram578_right_eq box12112_15_gram579_checked box12112_15_gram582_checked

private def box12112_15_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram577_right.bind (run row12112Orientation.signs 4 0x8263638286528632))).map Grid.toRows)
private def box12112_15_gram613_run0 : Option (Grid 12) := box12112_15_gram613_run0Rows.map Grid.ofRows
private theorem box12112_15_gram613_run0_eq : (box12112_15_gram577_right.bind (run row12112Orientation.signs 4 0x8263638286528632)) = box12112_15_gram613_run0 := by decide +kernel

private theorem box12112_15_gram613_run : box12112_15_gram577_right.bind (run row12112Orientation.signs 4 0x8263638286528632) = box12112_15_gram613_run0 :=
  box12112_15_gram613_run0_eq

def box12112_15_gram613 : Tree 12 := .close 4 0x8263638286528632
private theorem box12112_15_gram613_checked : box12112_15_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram577_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram613_run (by decide +kernel)

def box12112_15_gram577 : Tree 12 := .split 3 0x613065326032 2 8 (-67952274218334) box12112_15_gram578 box12112_15_gram613
theorem box12112_15_gram577_checked : box12112_15_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram576_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram577_run box12112_15_gram577_left_eq box12112_15_gram577_right_eq box12112_15_gram578_checked box12112_15_gram613_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
