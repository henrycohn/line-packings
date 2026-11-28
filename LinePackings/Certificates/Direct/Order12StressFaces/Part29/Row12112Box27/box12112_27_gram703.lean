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
private def box12112_27_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram661_right.bind (run row12112Orientation.signs 8 0x756372637683b2635163516265326132))).map Grid.toRows)
private def box12112_27_gram703_run0 : Option (Grid 12) := box12112_27_gram703_run0Rows.map Grid.ofRows
private theorem box12112_27_gram703_run0_eq : (box12112_27_gram661_right.bind (run row12112Orientation.signs 8 0x756372637683b2635163516265326132)) = box12112_27_gram703_run0 := by decide +kernel

private theorem box12112_27_gram703_run : box12112_27_gram661_right.bind (run row12112Orientation.signs 8 0x756372637683b2635163516265326132) = box12112_27_gram703_run0 :=
  box12112_27_gram703_run0_eq

private def box12112_27_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram703_run0 0 0 2 8 (-141186272924060) false).map Grid.toRows)
private def box12112_27_gram703_left : Option (Grid 12) := box12112_27_gram703_leftRows.map Grid.ofRows
private theorem box12112_27_gram703_left_eq : splitChild? row12112Orientation.signs box12112_27_gram703_run0 0 0 2 8 (-141186272924060) false = box12112_27_gram703_left := by decide +kernel

private def box12112_27_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram703_run0 0 0 2 8 (-141186272924060) true).map Grid.toRows)
private def box12112_27_gram703_right : Option (Grid 12) := box12112_27_gram703_rightRows.map Grid.ofRows
private theorem box12112_27_gram703_right_eq : splitChild? row12112Orientation.signs box12112_27_gram703_run0 0 0 2 8 (-141186272924060) true = box12112_27_gram703_right := by decide +kernel

private theorem box12112_27_gram704_run : box12112_27_gram703_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram703_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram703_left

private def box12112_27_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram703_left 0 0 2 3 (40611498548930) false).map Grid.toRows)
private def box12112_27_gram704_left : Option (Grid 12) := box12112_27_gram704_leftRows.map Grid.ofRows
private theorem box12112_27_gram704_left_eq : splitChild? row12112Orientation.signs box12112_27_gram703_left 0 0 2 3 (40611498548930) false = box12112_27_gram704_left := by decide +kernel

private def box12112_27_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram703_left 0 0 2 3 (40611498548930) true).map Grid.toRows)
private def box12112_27_gram704_right : Option (Grid 12) := box12112_27_gram704_rightRows.map Grid.ofRows
private theorem box12112_27_gram704_right_eq : splitChild? row12112Orientation.signs box12112_27_gram703_left 0 0 2 3 (40611498548930) true = box12112_27_gram704_right := by decide +kernel

private def box12112_27_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram704_left.bind (run row12112Orientation.signs 2 0xb1737283))).map Grid.toRows)
private def box12112_27_gram705_run0 : Option (Grid 12) := box12112_27_gram705_run0Rows.map Grid.ofRows
private theorem box12112_27_gram705_run0_eq : (box12112_27_gram704_left.bind (run row12112Orientation.signs 2 0xb1737283)) = box12112_27_gram705_run0 := by decide +kernel

private theorem box12112_27_gram705_run : box12112_27_gram704_left.bind (run row12112Orientation.signs 2 0xb1737283) = box12112_27_gram705_run0 :=
  box12112_27_gram705_run0_eq

private def box12112_27_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram705_run0 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram705_left : Option (Grid 12) := box12112_27_gram705_leftRows.map Grid.ofRows
private theorem box12112_27_gram705_left_eq : splitChild? row12112Orientation.signs box12112_27_gram705_run0 0 0 3 6 (55861298599161) false = box12112_27_gram705_left := by decide +kernel

private def box12112_27_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram705_run0 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram705_right : Option (Grid 12) := box12112_27_gram705_rightRows.map Grid.ofRows
private theorem box12112_27_gram705_right_eq : splitChild? row12112Orientation.signs box12112_27_gram705_run0 0 0 3 6 (55861298599161) true = box12112_27_gram705_right := by decide +kernel

private def box12112_27_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram705_left.bind (run row12112Orientation.signs 7 0xb263b372b263b37272857563b263))).map Grid.toRows)
private def box12112_27_gram706_run0 : Option (Grid 12) := box12112_27_gram706_run0Rows.map Grid.ofRows
private theorem box12112_27_gram706_run0_eq : (box12112_27_gram705_left.bind (run row12112Orientation.signs 7 0xb263b372b263b37272857563b263)) = box12112_27_gram706_run0 := by decide +kernel

private theorem box12112_27_gram706_run : box12112_27_gram705_left.bind (run row12112Orientation.signs 7 0xb263b372b263b37272857563b263) = box12112_27_gram706_run0 :=
  box12112_27_gram706_run0_eq

private def box12112_27_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram706_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram706_left : Option (Grid 12) := box12112_27_gram706_leftRows.map Grid.ofRows
private theorem box12112_27_gram706_left_eq : splitChild? row12112Orientation.signs box12112_27_gram706_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram706_left := by decide +kernel

private def box12112_27_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram706_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram706_right : Option (Grid 12) := box12112_27_gram706_rightRows.map Grid.ofRows
private theorem box12112_27_gram706_right_eq : splitChild? row12112Orientation.signs box12112_27_gram706_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram706_right := by decide +kernel

private def box12112_27_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram706_left.bind (run row12112Orientation.signs 9 0xb3727285b263b37275327285753272835082))).map Grid.toRows)
private def box12112_27_gram707_run0 : Option (Grid 12) := box12112_27_gram707_run0Rows.map Grid.ofRows
private theorem box12112_27_gram707_run0_eq : (box12112_27_gram706_left.bind (run row12112Orientation.signs 9 0xb3727285b263b37275327285753272835082)) = box12112_27_gram707_run0 := by decide +kernel

private theorem box12112_27_gram707_run : box12112_27_gram706_left.bind (run row12112Orientation.signs 9 0xb3727285b263b37275327285753272835082) = box12112_27_gram707_run0 :=
  box12112_27_gram707_run0_eq

private def box12112_27_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram707_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram707_left : Option (Grid 12) := box12112_27_gram707_leftRows.map Grid.ofRows
private theorem box12112_27_gram707_left_eq : splitChild? row12112Orientation.signs box12112_27_gram707_run0 0 0 2 3 (34420791643567) false = box12112_27_gram707_left := by decide +kernel

private def box12112_27_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram707_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram707_right : Option (Grid 12) := box12112_27_gram707_rightRows.map Grid.ofRows
private theorem box12112_27_gram707_right_eq : splitChild? row12112Orientation.signs box12112_27_gram707_run0 0 0 2 3 (34420791643567) true = box12112_27_gram707_right := by decide +kernel

private def box12112_27_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram707_left.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054bab43242514051421054bab563b2635163b3726532613251322130))).map Grid.toRows)
private def box12112_27_gram708_run0 : Option (Grid 12) := box12112_27_gram708_run0Rows.map Grid.ofRows
private theorem box12112_27_gram708_run0_eq : (box12112_27_gram707_left.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054bab43242514051421054bab563b2635163b3726532613251322130)) = box12112_27_gram708_run0 := by decide +kernel

private theorem box12112_27_gram708_run : box12112_27_gram707_left.bind (run row12112Orientation.signs 32 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054bab43242514051421054bab563b2635163b3726532613251322130) = box12112_27_gram708_run0 :=
  box12112_27_gram708_run0_eq

def box12112_27_gram708 : Tree 12 := .close 32 0x541054ba51bab1a4a154b432b13242314031431054bab56343b2b372b43242514051431054bab43242514051421054bab563b2635163b3726532613251322130
private theorem box12112_27_gram708_checked : box12112_27_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram707_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram708_run (by decide +kernel)

private def box12112_27_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram707_right.bind (run row12112Orientation.signs 32 0x6541543154ba51bab1a443b2a152b432b132a2b142b14251a150431054baa0b8a8b5b1a5b563b263b3728062b832b432b132b0324031a1504310a0b8a8b572858673b563b263506343b2b3728062b83276327532b032425140515120421054baa0b6728572838673b563b263b0635382753265326132513260322130))).map Grid.toRows)
private def box12112_27_gram709_run0 : Option (Grid 12) := box12112_27_gram709_run0Rows.map Grid.ofRows
private theorem box12112_27_gram709_run0_eq : (box12112_27_gram707_right.bind (run row12112Orientation.signs 32 0x6541543154ba51bab1a443b2a152b432b132a2b142b14251a150431054baa0b8a8b5b1a5b563b263b3728062b832b432b132b0324031a1504310a0b8a8b572858673b563b263506343b2b3728062b83276327532b032425140515120421054baa0b6728572838673b563b263b0635382753265326132513260322130)) = box12112_27_gram709_run0 := by decide +kernel

private def box12112_27_gram709_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram709_run0.bind (run row12112Orientation.signs 30 0x6541543154ba51bab1a443b2a152b432b132a2b142b14251a150431054baa0b8a8b5b1a5b563b263b3728062b832b432b132b0324031a1504310a0b8))).map Grid.toRows)
private def box12112_27_gram709_run32 : Option (Grid 12) := box12112_27_gram709_run32Rows.map Grid.ofRows
private theorem box12112_27_gram709_run32_eq : (box12112_27_gram709_run0.bind (run row12112Orientation.signs 30 0x6541543154ba51bab1a443b2a152b432b132a2b142b14251a150431054baa0b8a8b5b1a5b563b263b3728062b832b432b132b0324031a1504310a0b8)) = box12112_27_gram709_run32 := by decide +kernel

private theorem box12112_27_gram709_run : box12112_27_gram707_right.bind (run row12112Orientation.signs 62 0x6541543154ba51bab1a443b2a152b432b132a2b142b14251a150431054baa0b8a8b5b1a5b563b263b3728062b832b432b132b0324031a1504310a0b8a8b572858673b563b263506343b2b3728062b83276327532b032425140515120421054baa0b6728572838673b563b263b0635382753265326132513260322130) = box12112_27_gram709_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x6541543154ba51bab1a443b2a152b432b132a2b142b14251a150431054baa0b8a8b5b1a5b563b263b3728062b832b432b132b0324031a1504310a0b8a8b572858673b563b263506343b2b3728062b83276327532b032425140515120421054baa0b6728572838673b563b263b0635382753265326132513260322130 box12112_27_gram709_run0_eq (box12112_27_gram709_run32_eq)

def box12112_27_gram709 : Tree 12 := .close 62 0x6541543154ba51bab1a443b2a152b432b132a2b142b14251a150431054baa0b8a8b5b1a5b563b263b3728062b832b432b132b0324031a1504310a0b8a8b572858673b563b263506343b2b3728062b83276327532b032425140515120421054baa0b6728572838673b563b263b0635382753265326132513260322130
private theorem box12112_27_gram709_checked : box12112_27_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram707_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram709_run (by decide +kernel)

def box12112_27_gram707 : Tree 12 := .split 9 0xb3727285b263b37275327285753272835082 2 3 (34420791643567) box12112_27_gram708 box12112_27_gram709
private theorem box12112_27_gram707_checked : box12112_27_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram706_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram707_run box12112_27_gram707_left_eq box12112_27_gram707_right_eq box12112_27_gram708_checked box12112_27_gram709_checked

private def box12112_27_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram706_right.bind (run row12112Orientation.signs 13 0xa253a3b5b532a285b563b263b372a3b68673b263b37276327283))).map Grid.toRows)
private def box12112_27_gram710_run0 : Option (Grid 12) := box12112_27_gram710_run0Rows.map Grid.ofRows
private theorem box12112_27_gram710_run0_eq : (box12112_27_gram706_right.bind (run row12112Orientation.signs 13 0xa253a3b5b532a285b563b263b372a3b68673b263b37276327283)) = box12112_27_gram710_run0 := by decide +kernel

private theorem box12112_27_gram710_run : box12112_27_gram706_right.bind (run row12112Orientation.signs 13 0xa253a3b5b532a285b563b263b372a3b68673b263b37276327283) = box12112_27_gram710_run0 :=
  box12112_27_gram710_run0_eq

private def box12112_27_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram710_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram710_left : Option (Grid 12) := box12112_27_gram710_leftRows.map Grid.ofRows
private theorem box12112_27_gram710_left_eq : splitChild? row12112Orientation.signs box12112_27_gram710_run0 0 0 2 3 (34420791643567) false = box12112_27_gram710_left := by decide +kernel

private def box12112_27_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram710_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram710_right : Option (Grid 12) := box12112_27_gram710_rightRows.map Grid.ofRows
private theorem box12112_27_gram710_right_eq : splitChild? row12112Orientation.signs box12112_27_gram710_run0 0 0 2 3 (34420791643567) true = box12112_27_gram710_right := by decide +kernel

private def box12112_27_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram710_left.bind (run row12112Orientation.signs 18 0x51baa1b8a186a8b5b873b863b563816351635382b372b362a63286326532b13261322130))).map Grid.toRows)
private def box12112_27_gram711_run0 : Option (Grid 12) := box12112_27_gram711_run0Rows.map Grid.ofRows
private theorem box12112_27_gram711_run0_eq : (box12112_27_gram710_left.bind (run row12112Orientation.signs 18 0x51baa1b8a186a8b5b873b863b563816351635382b372b362a63286326532b13261322130)) = box12112_27_gram711_run0 := by decide +kernel

private theorem box12112_27_gram711_run : box12112_27_gram710_left.bind (run row12112Orientation.signs 18 0x51baa1b8a186a8b5b873b863b563816351635382b372b362a63286326532b13261322130) = box12112_27_gram711_run0 :=
  box12112_27_gram711_run0_eq

def box12112_27_gram711 : Tree 12 := .close 18 0x51baa1b8a186a8b5b873b863b563816351635382b372b362a63286326532b13261322130
private theorem box12112_27_gram711_checked : box12112_27_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram710_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram711_run (by decide +kernel)

private def box12112_27_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram710_right.bind (run row12112Orientation.signs 10 0x51bab1a5b5635382a152b5326532b13251322130))).map Grid.toRows)
private def box12112_27_gram712_run0 : Option (Grid 12) := box12112_27_gram712_run0Rows.map Grid.ofRows
private theorem box12112_27_gram712_run0_eq : (box12112_27_gram710_right.bind (run row12112Orientation.signs 10 0x51bab1a5b5635382a152b5326532b13251322130)) = box12112_27_gram712_run0 := by decide +kernel

private theorem box12112_27_gram712_run : box12112_27_gram710_right.bind (run row12112Orientation.signs 10 0x51bab1a5b5635382a152b5326532b13251322130) = box12112_27_gram712_run0 :=
  box12112_27_gram712_run0_eq

def box12112_27_gram712 : Tree 12 := .close 10 0x51bab1a5b5635382a152b5326532b13251322130
private theorem box12112_27_gram712_checked : box12112_27_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram710_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram712_run (by decide +kernel)

def box12112_27_gram710 : Tree 12 := .split 13 0xa253a3b5b532a285b563b263b372a3b68673b263b37276327283 2 3 (34420791643567) box12112_27_gram711 box12112_27_gram712
private theorem box12112_27_gram710_checked : box12112_27_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram706_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram710_run box12112_27_gram710_left_eq box12112_27_gram710_right_eq box12112_27_gram711_checked box12112_27_gram712_checked

def box12112_27_gram706 : Tree 12 := .split 7 0xb263b372b263b37272857563b263 2 8 (-152481891742646) box12112_27_gram707 box12112_27_gram710
private theorem box12112_27_gram706_checked : box12112_27_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram705_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram706_run box12112_27_gram706_left_eq box12112_27_gram706_right_eq box12112_27_gram707_checked box12112_27_gram710_checked

private def box12112_27_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram705_right.bind (run row12112Orientation.signs 16 0xb263b372a3b6b263b372a632a3b672857563b263b372728576837563b2636532))).map Grid.toRows)
private def box12112_27_gram713_run0 : Option (Grid 12) := box12112_27_gram713_run0Rows.map Grid.ofRows
private theorem box12112_27_gram713_run0_eq : (box12112_27_gram705_right.bind (run row12112Orientation.signs 16 0xb263b372a3b6b263b372a632a3b672857563b263b372728576837563b2636532)) = box12112_27_gram713_run0 := by decide +kernel

private theorem box12112_27_gram713_run : box12112_27_gram705_right.bind (run row12112Orientation.signs 16 0xb263b372a3b6b263b372a632a3b672857563b263b372728576837563b2636532) = box12112_27_gram713_run0 :=
  box12112_27_gram713_run0_eq

private def box12112_27_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram713_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram713_left : Option (Grid 12) := box12112_27_gram713_leftRows.map Grid.ofRows
private theorem box12112_27_gram713_left_eq : splitChild? row12112Orientation.signs box12112_27_gram713_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram713_left := by decide +kernel

private def box12112_27_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram713_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram713_right : Option (Grid 12) := box12112_27_gram713_rightRows.map Grid.ofRows
private theorem box12112_27_gram713_right_eq : splitChild? row12112Orientation.signs box12112_27_gram713_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram713_right := by decide +kernel

private def box12112_27_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram713_left.bind (run row12112Orientation.signs 20 0xb263b372b362a2b8a8b5b873b563b263b37272857563b26376b2b372b362a2857283b263b372b362))).map Grid.toRows)
private def box12112_27_gram714_run0 : Option (Grid 12) := box12112_27_gram714_run0Rows.map Grid.ofRows
private theorem box12112_27_gram714_run0_eq : (box12112_27_gram713_left.bind (run row12112Orientation.signs 20 0xb263b372b362a2b8a8b5b873b563b263b37272857563b26376b2b372b362a2857283b263b372b362)) = box12112_27_gram714_run0 := by decide +kernel

private theorem box12112_27_gram714_run : box12112_27_gram713_left.bind (run row12112Orientation.signs 20 0xb263b372b362a2b8a8b5b873b563b263b37272857563b26376b2b372b362a2857283b263b372b362) = box12112_27_gram714_run0 :=
  box12112_27_gram714_run0_eq

private def box12112_27_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram714_run0 0 0 2 3 (34420791643567) false).map Grid.toRows)
private def box12112_27_gram714_left : Option (Grid 12) := box12112_27_gram714_leftRows.map Grid.ofRows
private theorem box12112_27_gram714_left_eq : splitChild? row12112Orientation.signs box12112_27_gram714_run0 0 0 2 3 (34420791643567) false = box12112_27_gram714_left := by decide +kernel

private def box12112_27_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram714_run0 0 0 2 3 (34420791643567) true).map Grid.toRows)
private def box12112_27_gram714_right : Option (Grid 12) := box12112_27_gram714_rightRows.map Grid.ofRows
private theorem box12112_27_gram714_right_eq : splitChild? row12112Orientation.signs box12112_27_gram714_run0 0 0 2 3 (34420791643567) true = box12112_27_gram714_right := by decide +kernel

private def box12112_27_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram714_left.bind (run row12112Orientation.signs 12 0x51bab132a132a3b8a8b5b873b563b372b362653251322130))).map Grid.toRows)
private def box12112_27_gram715_run0 : Option (Grid 12) := box12112_27_gram715_run0Rows.map Grid.ofRows
private theorem box12112_27_gram715_run0_eq : (box12112_27_gram714_left.bind (run row12112Orientation.signs 12 0x51bab132a132a3b8a8b5b873b563b372b362653251322130)) = box12112_27_gram715_run0 := by decide +kernel

private theorem box12112_27_gram715_run : box12112_27_gram714_left.bind (run row12112Orientation.signs 12 0x51bab132a132a3b8a8b5b873b563b372b362653251322130) = box12112_27_gram715_run0 :=
  box12112_27_gram715_run0_eq

def box12112_27_gram715 : Tree 12 := .close 12 0x51bab132a132a3b8a8b5b873b563b372b362653251322130
private theorem box12112_27_gram715_checked : box12112_27_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram714_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram715_run (by decide +kernel)

private def box12112_27_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram714_right.bind (run row12112Orientation.signs 29 0xb1a4a19491838153a1b293628152b432b13242b19271a2514251532154ba51bab1a591a47283b563b2635382b362a1526532b132713251322130))).map Grid.toRows)
private def box12112_27_gram716_run0 : Option (Grid 12) := box12112_27_gram716_run0Rows.map Grid.ofRows
private theorem box12112_27_gram716_run0_eq : (box12112_27_gram714_right.bind (run row12112Orientation.signs 29 0xb1a4a19491838153a1b293628152b432b13242b19271a2514251532154ba51bab1a591a47283b563b2635382b362a1526532b132713251322130)) = box12112_27_gram716_run0 := by decide +kernel

private theorem box12112_27_gram716_run : box12112_27_gram714_right.bind (run row12112Orientation.signs 29 0xb1a4a19491838153a1b293628152b432b13242b19271a2514251532154ba51bab1a591a47283b563b2635382b362a1526532b132713251322130) = box12112_27_gram716_run0 :=
  box12112_27_gram716_run0_eq

def box12112_27_gram716 : Tree 12 := .close 29 0xb1a4a19491838153a1b293628152b432b13242b19271a2514251532154ba51bab1a591a47283b563b2635382b362a1526532b132713251322130
private theorem box12112_27_gram716_checked : box12112_27_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram714_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram716_run (by decide +kernel)

def box12112_27_gram714 : Tree 12 := .split 20 0xb263b372b362a2b8a8b5b873b563b263b37272857563b26376b2b372b362a2857283b263b372b362 2 3 (34420791643567) box12112_27_gram715 box12112_27_gram716
private theorem box12112_27_gram714_checked : box12112_27_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram713_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram714_run box12112_27_gram714_left_eq box12112_27_gram714_right_eq box12112_27_gram715_checked box12112_27_gram716_checked

private def box12112_27_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram713_right.bind (run row12112Orientation.signs 32 0x51baa186a86586b3b873b5638163b372b3628632b532b132613251322130a6b8a8b586b372b3b8738673b563b263b372b362b832a6327632a2b8a8b572b37283b873b563b263b372b362))).map Grid.toRows)
private def box12112_27_gram717_run0 : Option (Grid 12) := box12112_27_gram717_run0Rows.map Grid.ofRows
private theorem box12112_27_gram717_run0_eq : (box12112_27_gram713_right.bind (run row12112Orientation.signs 32 0x51baa186a86586b3b873b5638163b372b3628632b532b132613251322130a6b8a8b586b372b3b8738673b563b263b372b362b832a6327632a2b8a8b572b37283b873b563b263b372b362)) = box12112_27_gram717_run0 := by decide +kernel

private def box12112_27_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram717_run0.bind (run row12112Orientation.signs 5 0x51baa186a86586b3b873))).map Grid.toRows)
private def box12112_27_gram717_run32 : Option (Grid 12) := box12112_27_gram717_run32Rows.map Grid.ofRows
private theorem box12112_27_gram717_run32_eq : (box12112_27_gram717_run0.bind (run row12112Orientation.signs 5 0x51baa186a86586b3b873)) = box12112_27_gram717_run32 := by decide +kernel

private theorem box12112_27_gram717_run : box12112_27_gram713_right.bind (run row12112Orientation.signs 37 0x51baa186a86586b3b873b5638163b372b3628632b532b132613251322130a6b8a8b586b372b3b8738673b563b263b372b362b832a6327632a2b8a8b572b37283b873b563b263b372b362) = box12112_27_gram717_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa186a86586b3b873b5638163b372b3628632b532b132613251322130a6b8a8b586b372b3b8738673b563b263b372b362b832a6327632a2b8a8b572b37283b873b563b263b372b362 box12112_27_gram717_run0_eq (box12112_27_gram717_run32_eq)

def box12112_27_gram717 : Tree 12 := .close 37 0x51baa186a86586b3b873b5638163b372b3628632b532b132613251322130a6b8a8b586b372b3b8738673b563b263b372b362b832a6327632a2b8a8b572b37283b873b563b263b372b362
private theorem box12112_27_gram717_checked : box12112_27_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram713_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram717_run (by decide +kernel)

def box12112_27_gram713 : Tree 12 := .split 16 0xb263b372a3b6b263b372a632a3b672857563b263b372728576837563b2636532 2 8 (-152481891742646) box12112_27_gram714 box12112_27_gram717
private theorem box12112_27_gram713_checked : box12112_27_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram705_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram713_run box12112_27_gram713_left_eq box12112_27_gram713_right_eq box12112_27_gram714_checked box12112_27_gram717_checked

def box12112_27_gram705 : Tree 12 := .split 2 0xb1737283 3 6 (55861298599161) box12112_27_gram706 box12112_27_gram713
private theorem box12112_27_gram705_checked : box12112_27_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram704_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram705_run box12112_27_gram705_left_eq box12112_27_gram705_right_eq box12112_27_gram706_checked box12112_27_gram713_checked

private def box12112_27_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram704_right.bind (run row12112Orientation.signs 11 0x92717285917275327285753272857283b16251322130))).map Grid.toRows)
private def box12112_27_gram718_run0 : Option (Grid 12) := box12112_27_gram718_run0Rows.map Grid.ofRows
private theorem box12112_27_gram718_run0_eq : (box12112_27_gram704_right.bind (run row12112Orientation.signs 11 0x92717285917275327285753272857283b16251322130)) = box12112_27_gram718_run0 := by decide +kernel

private theorem box12112_27_gram718_run : box12112_27_gram704_right.bind (run row12112Orientation.signs 11 0x92717285917275327285753272857283b16251322130) = box12112_27_gram718_run0 :=
  box12112_27_gram718_run0_eq

private def box12112_27_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram718_run0 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram718_left : Option (Grid 12) := box12112_27_gram718_leftRows.map Grid.ofRows
private theorem box12112_27_gram718_left_eq : splitChild? row12112Orientation.signs box12112_27_gram718_run0 0 0 3 6 (55861298599161) false = box12112_27_gram718_left := by decide +kernel

private def box12112_27_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram718_run0 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram718_right : Option (Grid 12) := box12112_27_gram718_rightRows.map Grid.ofRows
private theorem box12112_27_gram718_right_eq : splitChild? row12112Orientation.signs box12112_27_gram718_run0 0 0 3 6 (55861298599161) true = box12112_27_gram718_right := by decide +kernel

private def box12112_27_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram718_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372a0528673b2635063b372936276326032))).map Grid.toRows)
private def box12112_27_gram719_run0 : Option (Grid 12) := box12112_27_gram719_run0Rows.map Grid.ofRows
private theorem box12112_27_gram719_run0_eq : (box12112_27_gram718_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372a0528673b2635063b372936276326032)) = box12112_27_gram719_run0 := by decide +kernel

private theorem box12112_27_gram719_run : box12112_27_gram718_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372a0528673b2635063b372936276326032) = box12112_27_gram719_run0 :=
  box12112_27_gram719_run0_eq

private def box12112_27_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram719_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram719_left : Option (Grid 12) := box12112_27_gram719_leftRows.map Grid.ofRows
private theorem box12112_27_gram719_left_eq : splitChild? row12112Orientation.signs box12112_27_gram719_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram719_left := by decide +kernel

private def box12112_27_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram719_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram719_right : Option (Grid 12) := box12112_27_gram719_rightRows.map Grid.ofRows
private theorem box12112_27_gram719_right_eq : splitChild? row12112Orientation.signs box12112_27_gram719_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram719_right := by decide +kernel

private def box12112_27_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram719_left.bind (run row12112Orientation.signs 32 0x325151bab1a5a1949183b563b3729362a152a2b19271b321a150a0b89286a8b5b1a57285a19491838673b563b263b0637582b872b37293627632653271325032927151209286728575837283918371835382b082508280628152b8328632b1328132))).map Grid.toRows)
private def box12112_27_gram720_run0 : Option (Grid 12) := box12112_27_gram720_run0Rows.map Grid.ofRows
private theorem box12112_27_gram720_run0_eq : (box12112_27_gram719_left.bind (run row12112Orientation.signs 32 0x325151bab1a5a1949183b563b3729362a152a2b19271b321a150a0b89286a8b5b1a57285a19491838673b563b263b0637582b872b37293627632653271325032927151209286728575837283918371835382b082508280628152b8328632b1328132)) = box12112_27_gram720_run0 := by decide +kernel

private def box12112_27_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram720_run0.bind (run row12112Orientation.signs 17 0x325151bab1a5a1949183b563b3729362a152a2b19271b321a150a0b89286a8b5b1a5))).map Grid.toRows)
private def box12112_27_gram720_run32 : Option (Grid 12) := box12112_27_gram720_run32Rows.map Grid.ofRows
private theorem box12112_27_gram720_run32_eq : (box12112_27_gram720_run0.bind (run row12112Orientation.signs 17 0x325151bab1a5a1949183b563b3729362a152a2b19271b321a150a0b89286a8b5b1a5)) = box12112_27_gram720_run32 := by decide +kernel

private theorem box12112_27_gram720_run : box12112_27_gram719_left.bind (run row12112Orientation.signs 49 0x325151bab1a5a1949183b563b3729362a152a2b19271b321a150a0b89286a8b5b1a57285a19491838673b563b263b0637582b872b37293627632653271325032927151209286728575837283918371835382b082508280628152b8328632b1328132) = box12112_27_gram720_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0x325151bab1a5a1949183b563b3729362a152a2b19271b321a150a0b89286a8b5b1a57285a19491838673b563b263b0637582b872b37293627632653271325032927151209286728575837283918371835382b082508280628152b8328632b1328132 box12112_27_gram720_run0_eq (box12112_27_gram720_run32_eq)

def box12112_27_gram720 : Tree 12 := .close 49 0x325151bab1a5a1949183b563b3729362a152a2b19271b321a150a0b89286a8b5b1a57285a19491838673b563b263b0637582b872b37293627632653271325032927151209286728575837283918371835382b082508280628152b8328632b1328132
private theorem box12112_27_gram720_checked : box12112_27_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram719_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram720_run (by decide +kernel)

private def box12112_27_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram719_right.bind (run row12112Orientation.signs 6 0xb372b263b063b37272855082))).map Grid.toRows)
private def box12112_27_gram721_run0 : Option (Grid 12) := box12112_27_gram721_run0Rows.map Grid.ofRows
private theorem box12112_27_gram721_run0_eq : (box12112_27_gram719_right.bind (run row12112Orientation.signs 6 0xb372b263b063b37272855082)) = box12112_27_gram721_run0 := by decide +kernel

private theorem box12112_27_gram721_run : box12112_27_gram719_right.bind (run row12112Orientation.signs 6 0xb372b263b063b37272855082) = box12112_27_gram721_run0 :=
  box12112_27_gram721_run0_eq

private def box12112_27_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram721_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram721_left : Option (Grid 12) := box12112_27_gram721_leftRows.map Grid.ofRows
private theorem box12112_27_gram721_left_eq : splitChild? row12112Orientation.signs box12112_27_gram721_run0 0 0 2 3 (46802205454293) false = box12112_27_gram721_left := by decide +kernel

private def box12112_27_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram721_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram721_right : Option (Grid 12) := box12112_27_gram721_rightRows.map Grid.ofRows
private theorem box12112_27_gram721_right_eq : splitChild? row12112Orientation.signs box12112_27_gram721_run0 0 0 2 3 (46802205454293) true = box12112_27_gram721_right := by decide +kernel

private def box12112_27_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram721_left.bind (run row12112Orientation.signs 28 0x51bab1a5b563b372a152b132a2b1b321a150a0b8a8b5b1a5a194b563b263b3729162a0528052b8326532b13261325132b032503292712130))).map Grid.toRows)
private def box12112_27_gram722_run0 : Option (Grid 12) := box12112_27_gram722_run0Rows.map Grid.ofRows
private theorem box12112_27_gram722_run0_eq : (box12112_27_gram721_left.bind (run row12112Orientation.signs 28 0x51bab1a5b563b372a152b132a2b1b321a150a0b8a8b5b1a5a194b563b263b3729162a0528052b8326532b13261325132b032503292712130)) = box12112_27_gram722_run0 := by decide +kernel

private theorem box12112_27_gram722_run : box12112_27_gram721_left.bind (run row12112Orientation.signs 28 0x51bab1a5b563b372a152b132a2b1b321a150a0b8a8b5b1a5a194b563b263b3729162a0528052b8326532b13261325132b032503292712130) = box12112_27_gram722_run0 :=
  box12112_27_gram722_run0_eq

def box12112_27_gram722 : Tree 12 := .close 28 0x51bab1a5b563b372a152b132a2b1b321a150a0b8a8b5b1a5a194b563b263b3729162a0528052b8326532b13261325132b032503292712130
private theorem box12112_27_gram722_checked : box12112_27_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram721_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram722_run (by decide +kernel)

private def box12112_27_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram721_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b56393626532b132813251322130))).map Grid.toRows)
private def box12112_27_gram723_run0 : Option (Grid 12) := box12112_27_gram723_run0Rows.map Grid.ofRows
private theorem box12112_27_gram723_run0_eq : (box12112_27_gram721_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b56393626532b132813251322130)) = box12112_27_gram723_run0 := by decide +kernel

private theorem box12112_27_gram723_run : box12112_27_gram721_right.bind (run row12112Orientation.signs 11 0x51bab1a5a1949183b56393626532b132813251322130) = box12112_27_gram723_run0 :=
  box12112_27_gram723_run0_eq

def box12112_27_gram723 : Tree 12 := .close 11 0x51bab1a5a1949183b56393626532b132813251322130
private theorem box12112_27_gram723_checked : box12112_27_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram721_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram723_run (by decide +kernel)

def box12112_27_gram721 : Tree 12 := .split 6 0xb372b263b063b37272855082 2 3 (46802205454293) box12112_27_gram722 box12112_27_gram723
private theorem box12112_27_gram721_checked : box12112_27_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram719_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram721_run box12112_27_gram721_left_eq box12112_27_gram721_right_eq box12112_27_gram722_checked box12112_27_gram723_checked

def box12112_27_gram719 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b372a0528673b2635063b372936276326032 2 8 (-152481891742646) box12112_27_gram720 box12112_27_gram721
private theorem box12112_27_gram719_checked : box12112_27_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram718_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram719_run box12112_27_gram719_left_eq box12112_27_gram719_right_eq box12112_27_gram720_checked box12112_27_gram721_checked

private def box12112_27_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram718_right.bind (run row12112Orientation.signs 6 0xb063b372a052b26350636032))).map Grid.toRows)
private def box12112_27_gram724_run0 : Option (Grid 12) := box12112_27_gram724_run0Rows.map Grid.ofRows
private theorem box12112_27_gram724_run0_eq : (box12112_27_gram718_right.bind (run row12112Orientation.signs 6 0xb063b372a052b26350636032)) = box12112_27_gram724_run0 := by decide +kernel

private theorem box12112_27_gram724_run : box12112_27_gram718_right.bind (run row12112Orientation.signs 6 0xb063b372a052b26350636032) = box12112_27_gram724_run0 :=
  box12112_27_gram724_run0_eq

private def box12112_27_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram724_run0 0 0 2 8 (-152481891742646) false).map Grid.toRows)
private def box12112_27_gram724_left : Option (Grid 12) := box12112_27_gram724_leftRows.map Grid.ofRows
private theorem box12112_27_gram724_left_eq : splitChild? row12112Orientation.signs box12112_27_gram724_run0 0 0 2 8 (-152481891742646) false = box12112_27_gram724_left := by decide +kernel

private def box12112_27_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram724_run0 0 0 2 8 (-152481891742646) true).map Grid.toRows)
private def box12112_27_gram724_right : Option (Grid 12) := box12112_27_gram724_rightRows.map Grid.ofRows
private theorem box12112_27_gram724_right_eq : splitChild? row12112Orientation.signs box12112_27_gram724_run0 0 0 2 8 (-152481891742646) true = box12112_27_gram724_right := by decide +kernel

private def box12112_27_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram724_left.bind (run row12112Orientation.signs 23 0xa0b8a8b5b832b372b563b263b372b263b37280627132b03272858673b26391727632753265325032728353825082))).map Grid.toRows)
private def box12112_27_gram725_run0 : Option (Grid 12) := box12112_27_gram725_run0Rows.map Grid.ofRows
private theorem box12112_27_gram725_run0_eq : (box12112_27_gram724_left.bind (run row12112Orientation.signs 23 0xa0b8a8b5b832b372b563b263b372b263b37280627132b03272858673b26391727632753265325032728353825082)) = box12112_27_gram725_run0 := by decide +kernel

private theorem box12112_27_gram725_run : box12112_27_gram724_left.bind (run row12112Orientation.signs 23 0xa0b8a8b5b832b372b563b263b372b263b37280627132b03272858673b26391727632753265325032728353825082) = box12112_27_gram725_run0 :=
  box12112_27_gram725_run0_eq

private def box12112_27_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram725_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram725_left : Option (Grid 12) := box12112_27_gram725_leftRows.map Grid.ofRows
private theorem box12112_27_gram725_left_eq : splitChild? row12112Orientation.signs box12112_27_gram725_run0 0 0 2 3 (46802205454293) false = box12112_27_gram725_left := by decide +kernel

private def box12112_27_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram725_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram725_right : Option (Grid 12) := box12112_27_gram725_rightRows.map Grid.ofRows
private theorem box12112_27_gram725_right_eq : splitChild? row12112Orientation.signs box12112_27_gram725_run0 0 0 2 3 (46802205454293) true = box12112_27_gram725_right := by decide +kernel

private def box12112_27_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram725_left.bind (run row12112Orientation.signs 15 0x51bab1a5a1949183b5635382b37293626532b132813251329271a1502130))).map Grid.toRows)
private def box12112_27_gram726_run0 : Option (Grid 12) := box12112_27_gram726_run0Rows.map Grid.ofRows
private theorem box12112_27_gram726_run0_eq : (box12112_27_gram725_left.bind (run row12112Orientation.signs 15 0x51bab1a5a1949183b5635382b37293626532b132813251329271a1502130)) = box12112_27_gram726_run0 := by decide +kernel

private theorem box12112_27_gram726_run : box12112_27_gram725_left.bind (run row12112Orientation.signs 15 0x51bab1a5a1949183b5635382b37293626532b132813251329271a1502130) = box12112_27_gram726_run0 :=
  box12112_27_gram726_run0_eq

def box12112_27_gram726 : Tree 12 := .close 15 0x51bab1a5a1949183b5635382b37293626532b132813251329271a1502130
private theorem box12112_27_gram726_checked : box12112_27_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram725_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram726_run (by decide +kernel)

private def box12112_27_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram725_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_27_gram727_run0 : Option (Grid 12) := box12112_27_gram727_run0Rows.map Grid.ofRows
private theorem box12112_27_gram727_run0_eq : (box12112_27_gram725_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_27_gram727_run0 := by decide +kernel

private theorem box12112_27_gram727_run : box12112_27_gram725_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_27_gram727_run0 :=
  box12112_27_gram727_run0_eq

def box12112_27_gram727 : Tree 12 := .close 1 0x8032
private theorem box12112_27_gram727_checked : box12112_27_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram725_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram727_run (by decide +kernel)

def box12112_27_gram725 : Tree 12 := .split 23 0xa0b8a8b5b832b372b563b263b372b263b37280627132b03272858673b26391727632753265325032728353825082 2 3 (46802205454293) box12112_27_gram726 box12112_27_gram727
private theorem box12112_27_gram725_checked : box12112_27_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram724_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram725_run box12112_27_gram725_left_eq box12112_27_gram725_right_eq box12112_27_gram726_checked box12112_27_gram727_checked

private def box12112_27_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram724_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3727285))).map Grid.toRows)
private def box12112_27_gram728_run0 : Option (Grid 12) := box12112_27_gram728_run0Rows.map Grid.ofRows
private theorem box12112_27_gram728_run0_eq : (box12112_27_gram724_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3727285)) = box12112_27_gram728_run0 := by decide +kernel

private theorem box12112_27_gram728_run : box12112_27_gram724_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b263b3727285) = box12112_27_gram728_run0 :=
  box12112_27_gram728_run0_eq

private def box12112_27_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram728_run0 0 0 2 3 (46802205454293) false).map Grid.toRows)
private def box12112_27_gram728_left : Option (Grid 12) := box12112_27_gram728_leftRows.map Grid.ofRows
private theorem box12112_27_gram728_left_eq : splitChild? row12112Orientation.signs box12112_27_gram728_run0 0 0 2 3 (46802205454293) false = box12112_27_gram728_left := by decide +kernel

private def box12112_27_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram728_run0 0 0 2 3 (46802205454293) true).map Grid.toRows)
private def box12112_27_gram728_right : Option (Grid 12) := box12112_27_gram728_rightRows.map Grid.ofRows
private theorem box12112_27_gram728_right_eq : splitChild? row12112Orientation.signs box12112_27_gram728_run0 0 0 2 3 (46802205454293) true = box12112_27_gram728_right := by decide +kernel

private def box12112_27_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram728_left.bind (run row12112Orientation.signs 15 0x51bab1a5a152b532b132a2b1b1a5a194b563b3729162b132613251322130))).map Grid.toRows)
private def box12112_27_gram729_run0 : Option (Grid 12) := box12112_27_gram729_run0Rows.map Grid.ofRows
private theorem box12112_27_gram729_run0_eq : (box12112_27_gram728_left.bind (run row12112Orientation.signs 15 0x51bab1a5a152b532b132a2b1b1a5a194b563b3729162b132613251322130)) = box12112_27_gram729_run0 := by decide +kernel

private theorem box12112_27_gram729_run : box12112_27_gram728_left.bind (run row12112Orientation.signs 15 0x51bab1a5a152b532b132a2b1b1a5a194b563b3729162b132613251322130) = box12112_27_gram729_run0 :=
  box12112_27_gram729_run0_eq

def box12112_27_gram729 : Tree 12 := .close 15 0x51bab1a5a152b532b132a2b1b1a5a194b563b3729162b132613251322130
private theorem box12112_27_gram729_checked : box12112_27_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram728_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram729_run (by decide +kernel)

private def box12112_27_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram728_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b56391626532b1326132513292712130))).map Grid.toRows)
private def box12112_27_gram730_run0 : Option (Grid 12) := box12112_27_gram730_run0Rows.map Grid.ofRows
private theorem box12112_27_gram730_run0_eq : (box12112_27_gram728_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b56391626532b1326132513292712130)) = box12112_27_gram730_run0 := by decide +kernel

private theorem box12112_27_gram730_run : box12112_27_gram728_right.bind (run row12112Orientation.signs 11 0x51bab1a5a194b56391626532b1326132513292712130) = box12112_27_gram730_run0 :=
  box12112_27_gram730_run0_eq

def box12112_27_gram730 : Tree 12 := .close 11 0x51bab1a5a194b56391626532b1326132513292712130
private theorem box12112_27_gram730_checked : box12112_27_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram728_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram730_run (by decide +kernel)

def box12112_27_gram728 : Tree 12 := .split 7 0xb263b372b263b372b263b3727285 2 3 (46802205454293) box12112_27_gram729 box12112_27_gram730
private theorem box12112_27_gram728_checked : box12112_27_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram724_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram728_run box12112_27_gram728_left_eq box12112_27_gram728_right_eq box12112_27_gram729_checked box12112_27_gram730_checked

def box12112_27_gram724 : Tree 12 := .split 6 0xb063b372a052b26350636032 2 8 (-152481891742646) box12112_27_gram725 box12112_27_gram728
private theorem box12112_27_gram724_checked : box12112_27_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram718_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram724_run box12112_27_gram724_left_eq box12112_27_gram724_right_eq box12112_27_gram725_checked box12112_27_gram728_checked

def box12112_27_gram718 : Tree 12 := .split 11 0x92717285917275327285753272857283b16251322130 3 6 (55861298599161) box12112_27_gram719 box12112_27_gram724
private theorem box12112_27_gram718_checked : box12112_27_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram704_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram718_run box12112_27_gram718_left_eq box12112_27_gram718_right_eq box12112_27_gram719_checked box12112_27_gram724_checked

def box12112_27_gram704 : Tree 12 := .split 0 0x0 2 3 (40611498548930) box12112_27_gram705 box12112_27_gram718
private theorem box12112_27_gram704_checked : box12112_27_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram703_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram704_run box12112_27_gram704_left_eq box12112_27_gram704_right_eq box12112_27_gram705_checked box12112_27_gram718_checked

private def box12112_27_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram703_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b1737285))).map Grid.toRows)
private def box12112_27_gram731_run0 : Option (Grid 12) := box12112_27_gram731_run0Rows.map Grid.ofRows
private theorem box12112_27_gram731_run0_eq : (box12112_27_gram703_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b1737285)) = box12112_27_gram731_run0 := by decide +kernel

private theorem box12112_27_gram731_run : box12112_27_gram703_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b1737285) = box12112_27_gram731_run0 :=
  box12112_27_gram731_run0_eq

private def box12112_27_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram731_run0 0 0 2 3 (40611498548930) false).map Grid.toRows)
private def box12112_27_gram731_left : Option (Grid 12) := box12112_27_gram731_leftRows.map Grid.ofRows
private theorem box12112_27_gram731_left_eq : splitChild? row12112Orientation.signs box12112_27_gram731_run0 0 0 2 3 (40611498548930) false = box12112_27_gram731_left := by decide +kernel

private def box12112_27_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram731_run0 0 0 2 3 (40611498548930) true).map Grid.toRows)
private def box12112_27_gram731_right : Option (Grid 12) := box12112_27_gram731_rightRows.map Grid.ofRows
private theorem box12112_27_gram731_right_eq : splitChild? row12112Orientation.signs box12112_27_gram731_run0 0 0 2 3 (40611498548930) true = box12112_27_gram731_right := by decide +kernel

private def box12112_27_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram731_left.bind (run row12112Orientation.signs 32 0x51baa186a8b5b863b563a6b2b372b8326532b132813261325132a2b85386a8b5b863b563b263826381636382b3728632a2657283b2637263b372865265322130))).map Grid.toRows)
private def box12112_27_gram732_run0 : Option (Grid 12) := box12112_27_gram732_run0Rows.map Grid.ofRows
private theorem box12112_27_gram732_run0_eq : (box12112_27_gram731_left.bind (run row12112Orientation.signs 32 0x51baa186a8b5b863b563a6b2b372b8326532b132813261325132a2b85386a8b5b863b563b263826381636382b3728632a2657283b2637263b372865265322130)) = box12112_27_gram732_run0 := by decide +kernel

private theorem box12112_27_gram732_run : box12112_27_gram731_left.bind (run row12112Orientation.signs 32 0x51baa186a8b5b863b563a6b2b372b8326532b132813261325132a2b85386a8b5b863b563b263826381636382b3728632a2657283b2637263b372865265322130) = box12112_27_gram732_run0 :=
  box12112_27_gram732_run0_eq

def box12112_27_gram732 : Tree 12 := .close 32 0x51baa186a8b5b863b563a6b2b372b8326532b132813261325132a2b85386a8b5b863b563b263826381636382b3728632a2657283b2637263b372865265322130
private theorem box12112_27_gram732_checked : box12112_27_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram731_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram732_run (by decide +kernel)

private def box12112_27_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram731_right.bind (run row12112Orientation.signs 9 0xb372b263b372b263b3724210728351322130))).map Grid.toRows)
private def box12112_27_gram733_run0 : Option (Grid 12) := box12112_27_gram733_run0Rows.map Grid.ofRows
private theorem box12112_27_gram733_run0_eq : (box12112_27_gram731_right.bind (run row12112Orientation.signs 9 0xb372b263b372b263b3724210728351322130)) = box12112_27_gram733_run0 := by decide +kernel

private theorem box12112_27_gram733_run : box12112_27_gram731_right.bind (run row12112Orientation.signs 9 0xb372b263b372b263b3724210728351322130) = box12112_27_gram733_run0 :=
  box12112_27_gram733_run0_eq

private def box12112_27_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram733_run0 0 0 3 6 (55861298599161) false).map Grid.toRows)
private def box12112_27_gram733_left : Option (Grid 12) := box12112_27_gram733_leftRows.map Grid.ofRows
private theorem box12112_27_gram733_left_eq : splitChild? row12112Orientation.signs box12112_27_gram733_run0 0 0 3 6 (55861298599161) false = box12112_27_gram733_left := by decide +kernel

private def box12112_27_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram733_run0 0 0 3 6 (55861298599161) true).map Grid.toRows)
private def box12112_27_gram733_right : Option (Grid 12) := box12112_27_gram733_rightRows.map Grid.ofRows
private theorem box12112_27_gram733_right_eq : splitChild? row12112Orientation.signs box12112_27_gram733_run0 0 0 3 6 (55861298599161) true = box12112_27_gram733_right := by decide +kernel

private def box12112_27_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram733_left.bind (run row12112Orientation.signs 32 0x654154315321432151ba4296b1a443b2b432b132a13242b164514251431054ba4296a3b5b372b432b132645142514031431054bab563b26343b2b4324031431042104031431043b2b3724031431042a5a365a265b263a25343b2b372a152425140315496a3b542a5b563b263a25343b2b372653251324251549695865386a3b5b563b263b37265325132a3b653869286b2637263a6b2b372863276838673b263763265326132))).map Grid.toRows)
private def box12112_27_gram734_run0 : Option (Grid 12) := box12112_27_gram734_run0Rows.map Grid.ofRows
private theorem box12112_27_gram734_run0_eq : (box12112_27_gram733_left.bind (run row12112Orientation.signs 32 0x654154315321432151ba4296b1a443b2b432b132a13242b164514251431054ba4296a3b5b372b432b132645142514031431054bab563b26343b2b4324031431042104031431043b2b3724031431042a5a365a265b263a25343b2b372a152425140315496a3b542a5b563b263a25343b2b372653251324251549695865386a3b5b563b263b37265325132a3b653869286b2637263a6b2b372863276838673b263763265326132)) = box12112_27_gram734_run0 := by decide +kernel

private def box12112_27_gram734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram734_run0.bind (run row12112Orientation.signs 32 0x654154315321432151ba4296b1a443b2b432b132a13242b164514251431054ba4296a3b5b372b432b132645142514031431054bab563b26343b2b4324031431042104031431043b2b3724031431042a5a365a265b263a25343b2b372a152425140315496a3b5))).map Grid.toRows)
private def box12112_27_gram734_run32 : Option (Grid 12) := box12112_27_gram734_run32Rows.map Grid.ofRows
private theorem box12112_27_gram734_run32_eq : (box12112_27_gram734_run0.bind (run row12112Orientation.signs 32 0x654154315321432151ba4296b1a443b2b432b132a13242b164514251431054ba4296a3b5b372b432b132645142514031431054bab563b26343b2b4324031431042104031431043b2b3724031431042a5a365a265b263a25343b2b372a152425140315496a3b5)) = box12112_27_gram734_run32 := by decide +kernel

private def box12112_27_gram734_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram734_run32.bind (run row12112Orientation.signs 19 0x654154315321432151ba4296b1a443b2b432b132a13242b164514251431054ba4296a3b5b372))).map Grid.toRows)
private def box12112_27_gram734_run64 : Option (Grid 12) := box12112_27_gram734_run64Rows.map Grid.ofRows
private theorem box12112_27_gram734_run64_eq : (box12112_27_gram734_run32.bind (run row12112Orientation.signs 19 0x654154315321432151ba4296b1a443b2b432b132a13242b164514251431054ba4296a3b5b372)) = box12112_27_gram734_run64 := by decide +kernel

private theorem box12112_27_gram734_run : box12112_27_gram733_left.bind (run row12112Orientation.signs 83 0x654154315321432151ba4296b1a443b2b432b132a13242b164514251431054ba4296a3b5b372b432b132645142514031431054bab563b26343b2b4324031431042104031431043b2b3724031431042a5a365a265b263a25343b2b372a152425140315496a3b542a5b563b263a25343b2b372653251324251549695865386a3b5b563b263b37265325132a3b653869286b2637263a6b2b372863276838673b263763265326132) = box12112_27_gram734_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0x654154315321432151ba4296b1a443b2b432b132a13242b164514251431054ba4296a3b5b372b432b132645142514031431054bab563b26343b2b4324031431042104031431043b2b3724031431042a5a365a265b263a25343b2b372a152425140315496a3b542a5b563b263a25343b2b372653251324251549695865386a3b5b563b263b37265325132a3b653869286b2637263a6b2b372863276838673b263763265326132 box12112_27_gram734_run0_eq (run_from_eq row12112Orientation.signs 32 19 0x654154315321432151ba4296b1a443b2b432b132a13242b164514251431054ba4296a3b5b372b432b132645142514031431054bab563b26343b2b4324031431042104031431043b2b3724031431042a5a365a265b263a25343b2b372a152425140315496a3b5 box12112_27_gram734_run32_eq (box12112_27_gram734_run64_eq))

def box12112_27_gram734 : Tree 12 := .close 83 0x654154315321432151ba4296b1a443b2b432b132a13242b164514251431054ba4296a3b5b372b432b132645142514031431054bab563b26343b2b4324031431042104031431043b2b3724031431042a5a365a265b263a25343b2b372a152425140315496a3b542a5b563b263a25343b2b372653251324251549695865386a3b5b563b263b37265325132a3b653869286b2637263a6b2b372863276838673b263763265326132
private theorem box12112_27_gram734_checked : box12112_27_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram733_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram734_run (by decide +kernel)

private def box12112_27_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram733_right.bind (run row12112Orientation.signs 32 0xb1a4b432a13242b1a2514251431051bab132a13240814031a2b8a8b5a3b5a265b563b26343b2b372a152b8326532813251324251a2b8a3b654969586a3865386a8b5b863b563b26372638163b372863276838673b2637263763265326132))).map Grid.toRows)
private def box12112_27_gram735_run0 : Option (Grid 12) := box12112_27_gram735_run0Rows.map Grid.ofRows
private theorem box12112_27_gram735_run0_eq : (box12112_27_gram733_right.bind (run row12112Orientation.signs 32 0xb1a4b432a13242b1a2514251431051bab132a13240814031a2b8a8b5a3b5a265b563b26343b2b372a152b8326532813251324251a2b8a3b654969586a3865386a8b5b863b563b26372638163b372863276838673b2637263763265326132)) = box12112_27_gram735_run0 := by decide +kernel

private def box12112_27_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram735_run0.bind (run row12112Orientation.signs 15 0xb1a4b432a13242b1a2514251431051bab132a13240814031a2b8a8b5a3b5))).map Grid.toRows)
private def box12112_27_gram735_run32 : Option (Grid 12) := box12112_27_gram735_run32Rows.map Grid.ofRows
private theorem box12112_27_gram735_run32_eq : (box12112_27_gram735_run0.bind (run row12112Orientation.signs 15 0xb1a4b432a13242b1a2514251431051bab132a13240814031a2b8a8b5a3b5)) = box12112_27_gram735_run32 := by decide +kernel

private theorem box12112_27_gram735_run : box12112_27_gram733_right.bind (run row12112Orientation.signs 47 0xb1a4b432a13242b1a2514251431051bab132a13240814031a2b8a8b5a3b5a265b563b26343b2b372a152b8326532813251324251a2b8a3b654969586a3865386a8b5b863b563b26372638163b372863276838673b2637263763265326132) = box12112_27_gram735_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a4b432a13242b1a2514251431051bab132a13240814031a2b8a8b5a3b5a265b563b26343b2b372a152b8326532813251324251a2b8a3b654969586a3865386a8b5b863b563b26372638163b372863276838673b2637263763265326132 box12112_27_gram735_run0_eq (box12112_27_gram735_run32_eq)

def box12112_27_gram735 : Tree 12 := .close 47 0xb1a4b432a13242b1a2514251431051bab132a13240814031a2b8a8b5a3b5a265b563b26343b2b372a152b8326532813251324251a2b8a3b654969586a3865386a8b5b863b563b26372638163b372863276838673b2637263763265326132
private theorem box12112_27_gram735_checked : box12112_27_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram733_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram735_run (by decide +kernel)

def box12112_27_gram733 : Tree 12 := .split 9 0xb372b263b372b263b3724210728351322130 3 6 (55861298599161) box12112_27_gram734 box12112_27_gram735
private theorem box12112_27_gram733_checked : box12112_27_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram731_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram733_run box12112_27_gram733_left_eq box12112_27_gram733_right_eq box12112_27_gram734_checked box12112_27_gram735_checked

def box12112_27_gram731 : Tree 12 := .split 8 0xb263b372b263b372b263b372b1737285 2 3 (40611498548930) box12112_27_gram732 box12112_27_gram733
private theorem box12112_27_gram731_checked : box12112_27_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram703_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram731_run box12112_27_gram731_left_eq box12112_27_gram731_right_eq box12112_27_gram732_checked box12112_27_gram733_checked

def box12112_27_gram703 : Tree 12 := .split 8 0x756372637683b2635163516265326132 2 8 (-141186272924060) box12112_27_gram704 box12112_27_gram731
theorem box12112_27_gram703_checked : box12112_27_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram661_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram703_run box12112_27_gram703_left_eq box12112_27_gram703_right_eq box12112_27_gram704_checked box12112_27_gram731_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
