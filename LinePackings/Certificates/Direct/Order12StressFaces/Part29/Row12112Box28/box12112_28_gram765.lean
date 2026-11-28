module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram764_left.bind (run row12112Orientation.signs 3 0x516265326132))).map Grid.toRows)
private def box12112_28_gram765_run0 : Option (Grid 12) := box12112_28_gram765_run0Rows.map Grid.ofRows
private theorem box12112_28_gram765_run0_eq : (box12112_28_gram764_left.bind (run row12112Orientation.signs 3 0x516265326132)) = box12112_28_gram765_run0 := by decide +kernel

private theorem box12112_28_gram765_run : box12112_28_gram764_left.bind (run row12112Orientation.signs 3 0x516265326132) = box12112_28_gram765_run0 :=
  box12112_28_gram765_run0_eq

private def box12112_28_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram765_run0 0 0 2 8 (-141507325715166) false).map Grid.toRows)
private def box12112_28_gram765_left : Option (Grid 12) := box12112_28_gram765_leftRows.map Grid.ofRows
private theorem box12112_28_gram765_left_eq : splitChild? row12112Orientation.signs box12112_28_gram765_run0 0 0 2 8 (-141507325715166) false = box12112_28_gram765_left := by decide +kernel

private def box12112_28_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram765_run0 0 0 2 8 (-141507325715166) true).map Grid.toRows)
private def box12112_28_gram765_right : Option (Grid 12) := box12112_28_gram765_rightRows.map Grid.ofRows
private theorem box12112_28_gram765_right_eq : splitChild? row12112Orientation.signs box12112_28_gram765_run0 0 0 2 8 (-141507325715166) true = box12112_28_gram765_right := by decide +kernel

private theorem box12112_28_gram766_run : box12112_28_gram765_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram765_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram765_left

private def box12112_28_gram766_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram765_left 0 0 2 3 (65499201282187) false).map Grid.toRows)
private def box12112_28_gram766_left : Option (Grid 12) := box12112_28_gram766_leftRows.map Grid.ofRows
private theorem box12112_28_gram766_left_eq : splitChild? row12112Orientation.signs box12112_28_gram765_left 0 0 2 3 (65499201282187) false = box12112_28_gram766_left := by decide +kernel

private def box12112_28_gram766_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram765_left 0 0 2 3 (65499201282187) true).map Grid.toRows)
private def box12112_28_gram766_right : Option (Grid 12) := box12112_28_gram766_rightRows.map Grid.ofRows
private theorem box12112_28_gram766_right_eq : splitChild? row12112Orientation.signs box12112_28_gram765_left 0 0 2 3 (65499201282187) true = box12112_28_gram766_right := by decide +kernel

private def box12112_28_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram766_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143917285b263b372b263936292717521b38772859183b873b372936292717521b38772837183b2638152b8328632813251322130))).map Grid.toRows)
private def box12112_28_gram767_run0 : Option (Grid 12) := box12112_28_gram767_run0Rows.map Grid.ofRows
private theorem box12112_28_gram767_run0_eq : (box12112_28_gram766_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143917285b263b372b263936292717521b38772859183b873b372936292717521b38772837183b2638152b8328632813251322130)) = box12112_28_gram767_run0 := by decide +kernel

private def box12112_28_gram767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram767_run0.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_28_gram767_run32 : Option (Grid 12) := box12112_28_gram767_run32Rows.map Grid.ofRows
private theorem box12112_28_gram767_run32_eq : (box12112_28_gram767_run0.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b263b372)) = box12112_28_gram767_run32 := by decide +kernel

private theorem box12112_28_gram767_run : box12112_28_gram766_left.bind (run row12112Orientation.signs 42 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143917285b263b372b263936292717521b38772859183b873b372936292717521b38772837183b2638152b8328632813251322130) = box12112_28_gram767_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143917285b263b372b263936292717521b38772859183b873b372936292717521b38772837183b2638152b8328632813251322130 box12112_28_gram767_run0_eq (box12112_28_gram767_run32_eq)

private def box12112_28_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram767_run32 0 0 3 6 (32717475763326) false).map Grid.toRows)
private def box12112_28_gram767_left : Option (Grid 12) := box12112_28_gram767_leftRows.map Grid.ofRows
private theorem box12112_28_gram767_left_eq : splitChild? row12112Orientation.signs box12112_28_gram767_run32 0 0 3 6 (32717475763326) false = box12112_28_gram767_left := by decide +kernel

private def box12112_28_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram767_run32 0 0 3 6 (32717475763326) true).map Grid.toRows)
private def box12112_28_gram767_right : Option (Grid 12) := box12112_28_gram767_rightRows.map Grid.ofRows
private theorem box12112_28_gram767_right_eq : splitChild? row12112Orientation.signs box12112_28_gram767_run32 0 0 3 6 (32717475763326) true = box12112_28_gram767_right := by decide +kernel

private def box12112_28_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram767_left.bind (run row12112Orientation.signs 15 0x619464916481819681939183936284919286918386739362863276326132))).map Grid.toRows)
private def box12112_28_gram768_run0 : Option (Grid 12) := box12112_28_gram768_run0Rows.map Grid.ofRows
private theorem box12112_28_gram768_run0_eq : (box12112_28_gram767_left.bind (run row12112Orientation.signs 15 0x619464916481819681939183936284919286918386739362863276326132)) = box12112_28_gram768_run0 := by decide +kernel

private theorem box12112_28_gram768_run : box12112_28_gram767_left.bind (run row12112Orientation.signs 15 0x619464916481819681939183936284919286918386739362863276326132) = box12112_28_gram768_run0 :=
  box12112_28_gram768_run0_eq

def box12112_28_gram768 : Tree 12 := .close 15 0x619464916481819681939183936284919286918386739362863276326132
private theorem box12112_28_gram768_checked : box12112_28_gram768.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram767_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram768_run (by decide +kernel)

private def box12112_28_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram767_right.bind (run row12112Orientation.signs 32 0x6194917474b2b43242517421432154ba4296b563b263b372b4326451425154ba7483b563b263b372b432849143919183b263b3729362927192868673b263b372763265326132))).map Grid.toRows)
private def box12112_28_gram769_run0 : Option (Grid 12) := box12112_28_gram769_run0Rows.map Grid.ofRows
private theorem box12112_28_gram769_run0_eq : (box12112_28_gram767_right.bind (run row12112Orientation.signs 32 0x6194917474b2b43242517421432154ba4296b563b263b372b4326451425154ba7483b563b263b372b432849143919183b263b3729362927192868673b263b372763265326132)) = box12112_28_gram769_run0 := by decide +kernel

private def box12112_28_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram769_run0.bind (run row12112Orientation.signs 3 0x6194917474b2))).map Grid.toRows)
private def box12112_28_gram769_run32 : Option (Grid 12) := box12112_28_gram769_run32Rows.map Grid.ofRows
private theorem box12112_28_gram769_run32_eq : (box12112_28_gram769_run0.bind (run row12112Orientation.signs 3 0x6194917474b2)) = box12112_28_gram769_run32 := by decide +kernel

private theorem box12112_28_gram769_run : box12112_28_gram767_right.bind (run row12112Orientation.signs 35 0x6194917474b2b43242517421432154ba4296b563b263b372b4326451425154ba7483b563b263b372b432849143919183b263b3729362927192868673b263b372763265326132) = box12112_28_gram769_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x6194917474b2b43242517421432154ba4296b563b263b372b4326451425154ba7483b563b263b372b432849143919183b263b3729362927192868673b263b372763265326132 box12112_28_gram769_run0_eq (box12112_28_gram769_run32_eq)

def box12112_28_gram769 : Tree 12 := .close 35 0x6194917474b2b43242517421432154ba4296b563b263b372b4326451425154ba7483b563b263b372b432849143919183b263b3729362927192868673b263b372763265326132
private theorem box12112_28_gram769_checked : box12112_28_gram769.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram767_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram769_run (by decide +kernel)

def box12112_28_gram767 : Tree 12 := .split 42 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b372403143917285b263b372b263936292717521b38772859183b873b372936292717521b38772837183b2638152b8328632813251322130 3 6 (32717475763326) box12112_28_gram768 box12112_28_gram769
private theorem box12112_28_gram767_checked : box12112_28_gram767.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram766_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram767_run box12112_28_gram767_left_eq box12112_28_gram767_right_eq box12112_28_gram768_checked box12112_28_gram769_checked

private def box12112_28_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram766_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram770_run0 : Option (Grid 12) := box12112_28_gram770_run0Rows.map Grid.ofRows
private theorem box12112_28_gram770_run0_eq : (box12112_28_gram766_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram770_run0 := by decide +kernel

private theorem box12112_28_gram770_run : box12112_28_gram766_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram770_run0 :=
  box12112_28_gram770_run0_eq

def box12112_28_gram770 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram770_checked : box12112_28_gram770.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram766_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram770_run (by decide +kernel)

def box12112_28_gram766 : Tree 12 := .split 0 0x0 2 3 (65499201282187) box12112_28_gram767 box12112_28_gram770
private theorem box12112_28_gram766_checked : box12112_28_gram766.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram765_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram766_run box12112_28_gram766_left_eq box12112_28_gram766_right_eq box12112_28_gram767_checked box12112_28_gram770_checked

private theorem box12112_28_gram771_run : box12112_28_gram765_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram765_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram765_right

private def box12112_28_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram765_right 0 0 2 3 (65499201282187) false).map Grid.toRows)
private def box12112_28_gram771_left : Option (Grid 12) := box12112_28_gram771_leftRows.map Grid.ofRows
private theorem box12112_28_gram771_left_eq : splitChild? row12112Orientation.signs box12112_28_gram765_right 0 0 2 3 (65499201282187) false = box12112_28_gram771_left := by decide +kernel

private def box12112_28_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram765_right 0 0 2 3 (65499201282187) true).map Grid.toRows)
private def box12112_28_gram771_right : Option (Grid 12) := box12112_28_gram771_rightRows.map Grid.ofRows
private theorem box12112_28_gram771_right_eq : splitChild? row12112Orientation.signs box12112_28_gram765_right 0 0 2 3 (65499201282187) true = box12112_28_gram771_right := by decide +kernel

private def box12112_28_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram771_left.bind (run row12112Orientation.signs 8 0x75217285752172857283b16251322130))).map Grid.toRows)
private def box12112_28_gram772_run0 : Option (Grid 12) := box12112_28_gram772_run0Rows.map Grid.ofRows
private theorem box12112_28_gram772_run0_eq : (box12112_28_gram771_left.bind (run row12112Orientation.signs 8 0x75217285752172857283b16251322130)) = box12112_28_gram772_run0 := by decide +kernel

private theorem box12112_28_gram772_run : box12112_28_gram771_left.bind (run row12112Orientation.signs 8 0x75217285752172857283b16251322130) = box12112_28_gram772_run0 :=
  box12112_28_gram772_run0_eq

private def box12112_28_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram772_run0 0 0 3 6 (32717475763326) false).map Grid.toRows)
private def box12112_28_gram772_left : Option (Grid 12) := box12112_28_gram772_leftRows.map Grid.ofRows
private theorem box12112_28_gram772_left_eq : splitChild? row12112Orientation.signs box12112_28_gram772_run0 0 0 3 6 (32717475763326) false = box12112_28_gram772_left := by decide +kernel

private def box12112_28_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram772_run0 0 0 3 6 (32717475763326) true).map Grid.toRows)
private def box12112_28_gram772_right : Option (Grid 12) := box12112_28_gram772_rightRows.map Grid.ofRows
private theorem box12112_28_gram772_right_eq : splitChild? row12112Orientation.signs box12112_28_gram772_run0 0 0 3 6 (32717475763326) true = box12112_28_gram772_right := by decide +kernel

private theorem box12112_28_gram773_run : box12112_28_gram772_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram772_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram772_left

private def box12112_28_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram772_left 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram773_left : Option (Grid 12) := box12112_28_gram773_leftRows.map Grid.ofRows
private theorem box12112_28_gram773_left_eq : splitChild? row12112Orientation.signs box12112_28_gram772_left 0 0 2 8 (-130234429369521) false = box12112_28_gram773_left := by decide +kernel

private def box12112_28_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram772_left 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram773_right : Option (Grid 12) := box12112_28_gram773_rightRows.map Grid.ofRows
private theorem box12112_28_gram773_right_eq : splitChild? row12112Orientation.signs box12112_28_gram772_left 0 0 2 8 (-130234429369521) true = box12112_28_gram773_right := by decide +kernel

private def box12112_28_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram773_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372713240317285b263b372439175217285b263936271329271752172859183936292717521728572838132))).map Grid.toRows)
private def box12112_28_gram774_run0 : Option (Grid 12) := box12112_28_gram774_run0Rows.map Grid.ofRows
private theorem box12112_28_gram774_run0_eq : (box12112_28_gram773_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372713240317285b263b372439175217285b263936271329271752172859183936292717521728572838132)) = box12112_28_gram774_run0 := by decide +kernel

private theorem box12112_28_gram774_run : box12112_28_gram773_left.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372713240317285b263b372439175217285b263936271329271752172859183936292717521728572838132) = box12112_28_gram774_run0 :=
  box12112_28_gram774_run0_eq

private def box12112_28_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram774_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram774_left : Option (Grid 12) := box12112_28_gram774_leftRows.map Grid.ofRows
private theorem box12112_28_gram774_left_eq : splitChild? row12112Orientation.signs box12112_28_gram774_run0 0 0 2 3 (59379061444941) false = box12112_28_gram774_left := by decide +kernel

private def box12112_28_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram774_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram774_right : Option (Grid 12) := box12112_28_gram774_rightRows.map Grid.ofRows
private theorem box12112_28_gram774_right_eq : splitChild? row12112Orientation.signs box12112_28_gram774_run0 0 0 2 3 (59379061444941) true = box12112_28_gram774_right := by decide +kernel

private def box12112_28_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram774_left.bind (run row12112Orientation.signs 16 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3726532b13251322130))).map Grid.toRows)
private def box12112_28_gram775_run0 : Option (Grid 12) := box12112_28_gram775_run0Rows.map Grid.ofRows
private theorem box12112_28_gram775_run0_eq : (box12112_28_gram774_left.bind (run row12112Orientation.signs 16 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3726532b13251322130)) = box12112_28_gram775_run0 := by decide +kernel

private theorem box12112_28_gram775_run : box12112_28_gram774_left.bind (run row12112Orientation.signs 16 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3726532b13251322130) = box12112_28_gram775_run0 :=
  box12112_28_gram775_run0_eq

def box12112_28_gram775 : Tree 12 := .close 16 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3726532b13251322130
private theorem box12112_28_gram775_checked : box12112_28_gram775.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram774_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram775_run (by decide +kernel)

private def box12112_28_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram774_right.bind (run row12112Orientation.signs 32 0x326442b3b463b2634263b372b43264914361645143514251b32154bab1a59183b563b263b3729362b432b132439142109286a194728391838673b2634253b3729362815286327632653281326132513292712130))).map Grid.toRows)
private def box12112_28_gram776_run0 : Option (Grid 12) := box12112_28_gram776_run0Rows.map Grid.ofRows
private theorem box12112_28_gram776_run0_eq : (box12112_28_gram774_right.bind (run row12112Orientation.signs 32 0x326442b3b463b2634263b372b43264914361645143514251b32154bab1a59183b563b263b3729362b432b132439142109286a194728391838673b2634253b3729362815286327632653281326132513292712130)) = box12112_28_gram776_run0 := by decide +kernel

private def box12112_28_gram776_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram776_run0.bind (run row12112Orientation.signs 10 0x326442b3b463b2634263b372b432649143616451))).map Grid.toRows)
private def box12112_28_gram776_run32 : Option (Grid 12) := box12112_28_gram776_run32Rows.map Grid.ofRows
private theorem box12112_28_gram776_run32_eq : (box12112_28_gram776_run0.bind (run row12112Orientation.signs 10 0x326442b3b463b2634263b372b432649143616451)) = box12112_28_gram776_run32 := by decide +kernel

private theorem box12112_28_gram776_run : box12112_28_gram774_right.bind (run row12112Orientation.signs 42 0x326442b3b463b2634263b372b43264914361645143514251b32154bab1a59183b563b263b3729362b432b132439142109286a194728391838673b2634253b3729362815286327632653281326132513292712130) = box12112_28_gram776_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x326442b3b463b2634263b372b43264914361645143514251b32154bab1a59183b563b263b3729362b432b132439142109286a194728391838673b2634253b3729362815286327632653281326132513292712130 box12112_28_gram776_run0_eq (box12112_28_gram776_run32_eq)

def box12112_28_gram776 : Tree 12 := .close 42 0x326442b3b463b2634263b372b43264914361645143514251b32154bab1a59183b563b263b3729362b432b132439142109286a194728391838673b2634253b3729362815286327632653281326132513292712130
private theorem box12112_28_gram776_checked : box12112_28_gram776.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram774_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram776_run (by decide +kernel)

def box12112_28_gram774 : Tree 12 := .split 27 0xb263b372b263b372b263b372713240317285b263b372439175217285b263936271329271752172859183936292717521728572838132 2 3 (59379061444941) box12112_28_gram775 box12112_28_gram776
private theorem box12112_28_gram774_checked : box12112_28_gram774.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram773_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram774_run box12112_28_gram774_left_eq box12112_28_gram774_right_eq box12112_28_gram775_checked box12112_28_gram776_checked

private def box12112_28_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram773_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b26372838152513272855382))).map Grid.toRows)
private def box12112_28_gram777_run0 : Option (Grid 12) := box12112_28_gram777_run0Rows.map Grid.ofRows
private theorem box12112_28_gram777_run0_eq : (box12112_28_gram773_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b26372838152513272855382)) = box12112_28_gram777_run0 := by decide +kernel

private theorem box12112_28_gram777_run : box12112_28_gram773_right.bind (run row12112Orientation.signs 11 0xb372b263b372b263b372b26372838152513272855382) = box12112_28_gram777_run0 :=
  box12112_28_gram777_run0_eq

private def box12112_28_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram777_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram777_left : Option (Grid 12) := box12112_28_gram777_leftRows.map Grid.ofRows
private theorem box12112_28_gram777_left_eq : splitChild? row12112Orientation.signs box12112_28_gram777_run0 0 0 2 3 (59379061444941) false = box12112_28_gram777_left := by decide +kernel

private def box12112_28_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram777_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram777_right : Option (Grid 12) := box12112_28_gram777_rightRows.map Grid.ofRows
private theorem box12112_28_gram777_right_eq : splitChild? row12112Orientation.signs box12112_28_gram777_run0 0 0 2 3 (59379061444941) true = box12112_28_gram777_right := by decide +kernel

private def box12112_28_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram777_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130))).map Grid.toRows)
private def box12112_28_gram778_run0 : Option (Grid 12) := box12112_28_gram778_run0Rows.map Grid.ofRows
private theorem box12112_28_gram778_run0_eq : (box12112_28_gram777_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130)) = box12112_28_gram778_run0 := by decide +kernel

private theorem box12112_28_gram778_run : box12112_28_gram777_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130) = box12112_28_gram778_run0 :=
  box12112_28_gram778_run0_eq

def box12112_28_gram778 : Tree 12 := .close 11 0xb1a5a1949183b563518293626532b132813292712130
private theorem box12112_28_gram778_checked : box12112_28_gram778.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram777_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram778_run (by decide +kernel)

private def box12112_28_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram777_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram779_run0 : Option (Grid 12) := box12112_28_gram779_run0Rows.map Grid.ofRows
private theorem box12112_28_gram779_run0_eq : (box12112_28_gram777_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130)) = box12112_28_gram779_run0 := by decide +kernel

private theorem box12112_28_gram779_run : box12112_28_gram777_right.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563538293626532b1328132513292712130) = box12112_28_gram779_run0 :=
  box12112_28_gram779_run0_eq

def box12112_28_gram779 : Tree 12 := .close 12 0xb1a5a1949183b563538293626532b1328132513292712130
private theorem box12112_28_gram779_checked : box12112_28_gram779.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram777_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram779_run (by decide +kernel)

def box12112_28_gram777 : Tree 12 := .split 11 0xb372b263b372b263b372b26372838152513272855382 2 3 (59379061444941) box12112_28_gram778 box12112_28_gram779
private theorem box12112_28_gram777_checked : box12112_28_gram777.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram773_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram777_run box12112_28_gram777_left_eq box12112_28_gram777_right_eq box12112_28_gram778_checked box12112_28_gram779_checked

def box12112_28_gram773 : Tree 12 := .split 0 0x0 2 8 (-130234429369521) box12112_28_gram774 box12112_28_gram777
private theorem box12112_28_gram773_checked : box12112_28_gram773.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram772_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram773_run box12112_28_gram773_left_eq box12112_28_gram773_right_eq box12112_28_gram774_checked box12112_28_gram777_checked

private theorem box12112_28_gram780_run : box12112_28_gram772_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram772_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram772_right

private def box12112_28_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram772_right 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram780_left : Option (Grid 12) := box12112_28_gram780_leftRows.map Grid.ofRows
private theorem box12112_28_gram780_left_eq : splitChild? row12112Orientation.signs box12112_28_gram772_right 0 0 2 8 (-130234429369521) false = box12112_28_gram780_left := by decide +kernel

private def box12112_28_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram772_right 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram780_right : Option (Grid 12) := box12112_28_gram780_rightRows.map Grid.ofRows
private theorem box12112_28_gram780_right_eq : splitChild? row12112Orientation.signs box12112_28_gram772_right 0 0 2 8 (-130234429369521) true = box12112_28_gram780_right := by decide +kernel

private def box12112_28_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram780_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b3727285b263b37275217285b263b372713275217285b26375217283))).map Grid.toRows)
private def box12112_28_gram781_run0 : Option (Grid 12) := box12112_28_gram781_run0Rows.map Grid.ofRows
private theorem box12112_28_gram781_run0_eq : (box12112_28_gram780_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b3727285b263b37275217285b263b372713275217285b26375217283)) = box12112_28_gram781_run0 := by decide +kernel

private theorem box12112_28_gram781_run : box12112_28_gram780_left.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b3727285b263b37275217285b263b372713275217285b26375217283) = box12112_28_gram781_run0 :=
  box12112_28_gram781_run0_eq

private def box12112_28_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram781_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram781_left : Option (Grid 12) := box12112_28_gram781_leftRows.map Grid.ofRows
private theorem box12112_28_gram781_left_eq : splitChild? row12112Orientation.signs box12112_28_gram781_run0 0 0 2 3 (59379061444941) false = box12112_28_gram781_left := by decide +kernel

private def box12112_28_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram781_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram781_right : Option (Grid 12) := box12112_28_gram781_rightRows.map Grid.ofRows
private theorem box12112_28_gram781_right_eq : splitChild? row12112Orientation.signs box12112_28_gram781_run0 0 0 2 3 (59379061444941) true = box12112_28_gram781_right := by decide +kernel

private def box12112_28_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram781_left.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram782_run0 : Option (Grid 12) := box12112_28_gram782_run0Rows.map Grid.ofRows
private theorem box12112_28_gram782_run0_eq : (box12112_28_gram781_left.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130)) = box12112_28_gram782_run0 := by decide +kernel

private theorem box12112_28_gram782_run : box12112_28_gram781_left.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130) = box12112_28_gram782_run0 :=
  box12112_28_gram782_run0_eq

def box12112_28_gram782 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a1949183b563b37293626532b1328132513292712130
private theorem box12112_28_gram782_checked : box12112_28_gram782.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram781_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram782_run (by decide +kernel)

private def box12112_28_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram781_right.bind (run row12112Orientation.signs 29 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b2634253b372936281526532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram783_run0 : Option (Grid 12) := box12112_28_gram783_run0Rows.map Grid.ofRows
private theorem box12112_28_gram783_run0_eq : (box12112_28_gram781_right.bind (run row12112Orientation.signs 29 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b2634253b372936281526532b1328132513292712130)) = box12112_28_gram783_run0 := by decide +kernel

private theorem box12112_28_gram783_run : box12112_28_gram781_right.bind (run row12112Orientation.signs 29 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b2634253b372936281526532b1328132513292712130) = box12112_28_gram783_run0 :=
  box12112_28_gram783_run0_eq

def box12112_28_gram783 : Tree 12 := .close 29 0xb1a4a194a982a152b432b132a2b143919271a251b3214210b1a5a194728391837183b563b2634253b372936281526532b1328132513292712130
private theorem box12112_28_gram783_checked : box12112_28_gram783.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram781_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram783_run (by decide +kernel)

def box12112_28_gram781 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b3727285b263b37275217285b263b372713275217285b26375217283 2 3 (59379061444941) box12112_28_gram782 box12112_28_gram783
private theorem box12112_28_gram781_checked : box12112_28_gram781.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram780_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram781_run box12112_28_gram781_left_eq box12112_28_gram781_right_eq box12112_28_gram782_checked box12112_28_gram783_checked

private def box12112_28_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram780_right.bind (run row12112Orientation.signs 10 0xb263b3728173b263b372713272837285b2635382))).map Grid.toRows)
private def box12112_28_gram784_run0 : Option (Grid 12) := box12112_28_gram784_run0Rows.map Grid.ofRows
private theorem box12112_28_gram784_run0_eq : (box12112_28_gram780_right.bind (run row12112Orientation.signs 10 0xb263b3728173b263b372713272837285b2635382)) = box12112_28_gram784_run0 := by decide +kernel

private theorem box12112_28_gram784_run : box12112_28_gram780_right.bind (run row12112Orientation.signs 10 0xb263b3728173b263b372713272837285b2635382) = box12112_28_gram784_run0 :=
  box12112_28_gram784_run0_eq

private def box12112_28_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram784_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram784_left : Option (Grid 12) := box12112_28_gram784_leftRows.map Grid.ofRows
private theorem box12112_28_gram784_left_eq : splitChild? row12112Orientation.signs box12112_28_gram784_run0 0 0 2 3 (59379061444941) false = box12112_28_gram784_left := by decide +kernel

private def box12112_28_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram784_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram784_right : Option (Grid 12) := box12112_28_gram784_rightRows.map Grid.ofRows
private theorem box12112_28_gram784_right_eq : splitChild? row12112Orientation.signs box12112_28_gram784_run0 0 0 2 3 (59379061444941) true = box12112_28_gram784_right := by decide +kernel

private def box12112_28_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram784_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b37291626532b1328132613292712130))).map Grid.toRows)
private def box12112_28_gram785_run0 : Option (Grid 12) := box12112_28_gram785_run0Rows.map Grid.ofRows
private theorem box12112_28_gram785_run0_eq : (box12112_28_gram784_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b37291626532b1328132613292712130)) = box12112_28_gram785_run0 := by decide +kernel

private theorem box12112_28_gram785_run : box12112_28_gram784_left.bind (run row12112Orientation.signs 13 0xb1a5a194b56353825182b37291626532b1328132613292712130) = box12112_28_gram785_run0 :=
  box12112_28_gram785_run0_eq

def box12112_28_gram785 : Tree 12 := .close 13 0xb1a5a194b56353825182b37291626532b1328132613292712130
private theorem box12112_28_gram785_checked : box12112_28_gram785.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram784_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram785_run (by decide +kernel)

private def box12112_28_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram784_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382518293626532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram786_run0 : Option (Grid 12) := box12112_28_gram786_run0Rows.map Grid.ofRows
private theorem box12112_28_gram786_run0_eq : (box12112_28_gram784_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382518293626532b1328132513292712130)) = box12112_28_gram786_run0 := by decide +kernel

private theorem box12112_28_gram786_run : box12112_28_gram784_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382518293626532b1328132513292712130) = box12112_28_gram786_run0 :=
  box12112_28_gram786_run0_eq

def box12112_28_gram786 : Tree 12 := .close 13 0xb1a5a1949183b5635382518293626532b1328132513292712130
private theorem box12112_28_gram786_checked : box12112_28_gram786.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram784_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram786_run (by decide +kernel)

def box12112_28_gram784 : Tree 12 := .split 10 0xb263b3728173b263b372713272837285b2635382 2 3 (59379061444941) box12112_28_gram785 box12112_28_gram786
private theorem box12112_28_gram784_checked : box12112_28_gram784.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram780_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram784_run box12112_28_gram784_left_eq box12112_28_gram784_right_eq box12112_28_gram785_checked box12112_28_gram786_checked

def box12112_28_gram780 : Tree 12 := .split 0 0x0 2 8 (-130234429369521) box12112_28_gram781 box12112_28_gram784
private theorem box12112_28_gram780_checked : box12112_28_gram780.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram772_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram780_run box12112_28_gram780_left_eq box12112_28_gram780_right_eq box12112_28_gram781_checked box12112_28_gram784_checked

def box12112_28_gram772 : Tree 12 := .split 8 0x75217285752172857283b16251322130 3 6 (32717475763326) box12112_28_gram773 box12112_28_gram780
private theorem box12112_28_gram772_checked : box12112_28_gram772.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram771_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram772_run box12112_28_gram772_left_eq box12112_28_gram772_right_eq box12112_28_gram773_checked box12112_28_gram780_checked

private def box12112_28_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram771_right.bind (run row12112Orientation.signs 14 0x752172859271752172857521728371834253b1628152813251322130))).map Grid.toRows)
private def box12112_28_gram787_run0 : Option (Grid 12) := box12112_28_gram787_run0Rows.map Grid.ofRows
private theorem box12112_28_gram787_run0_eq : (box12112_28_gram771_right.bind (run row12112Orientation.signs 14 0x752172859271752172857521728371834253b1628152813251322130)) = box12112_28_gram787_run0 := by decide +kernel

private theorem box12112_28_gram787_run : box12112_28_gram771_right.bind (run row12112Orientation.signs 14 0x752172859271752172857521728371834253b1628152813251322130) = box12112_28_gram787_run0 :=
  box12112_28_gram787_run0_eq

private def box12112_28_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram787_run0 0 0 3 6 (32717475763326) false).map Grid.toRows)
private def box12112_28_gram787_left : Option (Grid 12) := box12112_28_gram787_leftRows.map Grid.ofRows
private theorem box12112_28_gram787_left_eq : splitChild? row12112Orientation.signs box12112_28_gram787_run0 0 0 3 6 (32717475763326) false = box12112_28_gram787_left := by decide +kernel

private def box12112_28_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram787_run0 0 0 3 6 (32717475763326) true).map Grid.toRows)
private def box12112_28_gram787_right : Option (Grid 12) := box12112_28_gram787_rightRows.map Grid.ofRows
private theorem box12112_28_gram787_right_eq : splitChild? row12112Orientation.signs box12112_28_gram787_run0 0 0 3 6 (32717475763326) true = box12112_28_gram787_right := by decide +kernel

private def box12112_28_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram787_left.bind (run row12112Orientation.signs 11 0xb387b8608673b0637063936290628632763261326032))).map Grid.toRows)
private def box12112_28_gram788_run0 : Option (Grid 12) := box12112_28_gram788_run0Rows.map Grid.ofRows
private theorem box12112_28_gram788_run0_eq : (box12112_28_gram787_left.bind (run row12112Orientation.signs 11 0xb387b8608673b0637063936290628632763261326032)) = box12112_28_gram788_run0 := by decide +kernel

private theorem box12112_28_gram788_run : box12112_28_gram787_left.bind (run row12112Orientation.signs 11 0xb387b8608673b0637063936290628632763261326032) = box12112_28_gram788_run0 :=
  box12112_28_gram788_run0_eq

private def box12112_28_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram788_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram788_left : Option (Grid 12) := box12112_28_gram788_leftRows.map Grid.ofRows
private theorem box12112_28_gram788_left_eq : splitChild? row12112Orientation.signs box12112_28_gram788_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram788_left := by decide +kernel

private def box12112_28_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram788_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram788_right : Option (Grid 12) := box12112_28_gram788_rightRows.map Grid.ofRows
private theorem box12112_28_gram788_right_eq : splitChild? row12112Orientation.signs box12112_28_gram788_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram788_right := by decide +kernel

private def box12112_28_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram788_left.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672857283918386328132))).map Grid.toRows)
private def box12112_28_gram789_run0 : Option (Grid 12) := box12112_28_gram789_run0Rows.map Grid.ofRows
private theorem box12112_28_gram789_run0_eq : (box12112_28_gram788_left.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672857283918386328132)) = box12112_28_gram789_run0 := by decide +kernel

private theorem box12112_28_gram789_run : box12112_28_gram788_left.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672857283918386328132) = box12112_28_gram789_run0 :=
  box12112_28_gram789_run0_eq

def box12112_28_gram789 : Tree 12 := .close 12 0x819681939183869293629271928672857283918386328132
private theorem box12112_28_gram789_checked : box12112_28_gram789.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram788_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram789_run (by decide +kernel)

private def box12112_28_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram788_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372936292719071728591837183b26381528132))).map Grid.toRows)
private def box12112_28_gram790_run0 : Option (Grid 12) := box12112_28_gram790_run0Rows.map Grid.ofRows
private theorem box12112_28_gram790_run0_eq : (box12112_28_gram788_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372936292719071728591837183b26381528132)) = box12112_28_gram790_run0 := by decide +kernel

private def box12112_28_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram790_run0.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_28_gram790_run32 : Option (Grid 12) := box12112_28_gram790_run32Rows.map Grid.ofRows
private theorem box12112_28_gram790_run32_eq : (box12112_28_gram790_run0.bind (run row12112Orientation.signs 1 0xb263)) = box12112_28_gram790_run32 := by decide +kernel

private theorem box12112_28_gram790_run : box12112_28_gram788_right.bind (run row12112Orientation.signs 33 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372936292719071728591837183b26381528132) = box12112_28_gram790_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372936292719071728591837183b26381528132 box12112_28_gram790_run0_eq (box12112_28_gram790_run32_eq)

private def box12112_28_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram790_run32 0 0 2 3 (71619341119433) false).map Grid.toRows)
private def box12112_28_gram790_left : Option (Grid 12) := box12112_28_gram790_leftRows.map Grid.ofRows
private theorem box12112_28_gram790_left_eq : splitChild? row12112Orientation.signs box12112_28_gram790_run32 0 0 2 3 (71619341119433) false = box12112_28_gram790_left := by decide +kernel

private def box12112_28_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram790_run32 0 0 2 3 (71619341119433) true).map Grid.toRows)
private def box12112_28_gram790_right : Option (Grid 12) := box12112_28_gram790_rightRows.map Grid.ofRows
private theorem box12112_28_gram790_right_eq : splitChild? row12112Orientation.signs box12112_28_gram790_run32 0 0 2 3 (71619341119433) true = box12112_28_gram790_right := by decide +kernel

private def box12112_28_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram790_left.bind (run row12112Orientation.signs 28 0xb241b421b263426343616451425154bab563b372b172b4324321b263b37243914210728391837183b263b372936281526532613251322130))).map Grid.toRows)
private def box12112_28_gram791_run0 : Option (Grid 12) := box12112_28_gram791_run0Rows.map Grid.ofRows
private theorem box12112_28_gram791_run0_eq : (box12112_28_gram790_left.bind (run row12112Orientation.signs 28 0xb241b421b263426343616451425154bab563b372b172b4324321b263b37243914210728391837183b263b372936281526532613251322130)) = box12112_28_gram791_run0 := by decide +kernel

private theorem box12112_28_gram791_run : box12112_28_gram790_left.bind (run row12112Orientation.signs 28 0xb241b421b263426343616451425154bab563b372b172b4324321b263b37243914210728391837183b263b372936281526532613251322130) = box12112_28_gram791_run0 :=
  box12112_28_gram791_run0_eq

def box12112_28_gram791 : Tree 12 := .close 28 0xb241b421b263426343616451425154bab563b372b172b4324321b263b37243914210728391837183b263b372936281526532613251322130
private theorem box12112_28_gram791_checked : box12112_28_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram790_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram791_run (by decide +kernel)

private def box12112_28_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram790_right.bind (run row12112Orientation.signs 32 0x8641869084906430819690868193918393629062403143218690928684914391927190719031869042107283918371837063936290628152863276328132613260322130))).map Grid.toRows)
private def box12112_28_gram792_run0 : Option (Grid 12) := box12112_28_gram792_run0Rows.map Grid.ofRows
private theorem box12112_28_gram792_run0_eq : (box12112_28_gram790_right.bind (run row12112Orientation.signs 32 0x8641869084906430819690868193918393629062403143218690928684914391927190719031869042107283918371837063936290628152863276328132613260322130)) = box12112_28_gram792_run0 := by decide +kernel

private def box12112_28_gram792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram792_run0.bind (run row12112Orientation.signs 2 0x86418690))).map Grid.toRows)
private def box12112_28_gram792_run32 : Option (Grid 12) := box12112_28_gram792_run32Rows.map Grid.ofRows
private theorem box12112_28_gram792_run32_eq : (box12112_28_gram792_run0.bind (run row12112Orientation.signs 2 0x86418690)) = box12112_28_gram792_run32 := by decide +kernel

private theorem box12112_28_gram792_run : box12112_28_gram790_right.bind (run row12112Orientation.signs 34 0x8641869084906430819690868193918393629062403143218690928684914391927190719031869042107283918371837063936290628152863276328132613260322130) = box12112_28_gram792_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x8641869084906430819690868193918393629062403143218690928684914391927190719031869042107283918371837063936290628152863276328132613260322130 box12112_28_gram792_run0_eq (box12112_28_gram792_run32_eq)

def box12112_28_gram792 : Tree 12 := .close 34 0x8641869084906430819690868193918393629062403143218690928684914391927190719031869042107283918371837063936290628152863276328132613260322130
private theorem box12112_28_gram792_checked : box12112_28_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram790_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram792_run (by decide +kernel)

def box12112_28_gram790 : Tree 12 := .split 33 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372936292719071728591837183b26381528132 2 3 (71619341119433) box12112_28_gram791 box12112_28_gram792
private theorem box12112_28_gram790_checked : box12112_28_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram788_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram790_run box12112_28_gram790_left_eq box12112_28_gram790_right_eq box12112_28_gram791_checked box12112_28_gram792_checked

def box12112_28_gram788 : Tree 12 := .split 11 0xb387b8608673b0637063936290628632763261326032 2 8 (-130234429369521) box12112_28_gram789 box12112_28_gram790
private theorem box12112_28_gram788_checked : box12112_28_gram788.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram787_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram788_run box12112_28_gram788_left_eq box12112_28_gram788_right_eq box12112_28_gram789_checked box12112_28_gram790_checked

private def box12112_28_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram787_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b3728673b26370639362763261326032))).map Grid.toRows)
private def box12112_28_gram793_run0 : Option (Grid 12) := box12112_28_gram793_run0Rows.map Grid.ofRows
private theorem box12112_28_gram793_run0_eq : (box12112_28_gram787_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b3728673b26370639362763261326032)) = box12112_28_gram793_run0 := by decide +kernel

private theorem box12112_28_gram793_run : box12112_28_gram787_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b3728673b26370639362763261326032) = box12112_28_gram793_run0 :=
  box12112_28_gram793_run0_eq

private def box12112_28_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram793_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram793_left : Option (Grid 12) := box12112_28_gram793_leftRows.map Grid.ofRows
private theorem box12112_28_gram793_left_eq : splitChild? row12112Orientation.signs box12112_28_gram793_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram793_left := by decide +kernel

private def box12112_28_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram793_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram793_right : Option (Grid 12) := box12112_28_gram793_rightRows.map Grid.ofRows
private theorem box12112_28_gram793_right_eq : splitChild? row12112Orientation.signs box12112_28_gram793_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram793_right := by decide +kernel

private def box12112_28_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram793_left.bind (run row12112Orientation.signs 32 0xb164b463b372b172b432649164814381846186906198429681968096819391837183b263b3729362849190719031869092868193978391838673b2637063b37293629062763292719071903192867285728391837183b263b3728152863281328032))).map Grid.toRows)
private def box12112_28_gram794_run0 : Option (Grid 12) := box12112_28_gram794_run0Rows.map Grid.ofRows
private theorem box12112_28_gram794_run0_eq : (box12112_28_gram793_left.bind (run row12112Orientation.signs 32 0xb164b463b372b172b432649164814381846186906198429681968096819391837183b263b3729362849190719031869092868193978391838673b2637063b37293629062763292719071903192867285728391837183b263b3728152863281328032)) = box12112_28_gram794_run0 := by decide +kernel

private def box12112_28_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram794_run0.bind (run row12112Orientation.signs 17 0xb164b463b372b172b432649164814381846186906198429681968096819391837183))).map Grid.toRows)
private def box12112_28_gram794_run32 : Option (Grid 12) := box12112_28_gram794_run32Rows.map Grid.ofRows
private theorem box12112_28_gram794_run32_eq : (box12112_28_gram794_run0.bind (run row12112Orientation.signs 17 0xb164b463b372b172b432649164814381846186906198429681968096819391837183)) = box12112_28_gram794_run32 := by decide +kernel

private theorem box12112_28_gram794_run : box12112_28_gram793_left.bind (run row12112Orientation.signs 49 0xb164b463b372b172b432649164814381846186906198429681968096819391837183b263b3729362849190719031869092868193978391838673b2637063b37293629062763292719071903192867285728391837183b263b3728152863281328032) = box12112_28_gram794_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xb164b463b372b172b432649164814381846186906198429681968096819391837183b263b3729362849190719031869092868193978391838673b2637063b37293629062763292719071903192867285728391837183b263b3728152863281328032 box12112_28_gram794_run0_eq (box12112_28_gram794_run32_eq)

def box12112_28_gram794 : Tree 12 := .close 49 0xb164b463b372b172b432649164814381846186906198429681968096819391837183b263b3729362849190719031869092868193978391838673b2637063b37293629062763292719071903192867285728391837183b263b3728152863281328032
private theorem box12112_28_gram794_checked : box12112_28_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram793_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram794_run (by decide +kernel)

private def box12112_28_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram793_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243919362927172859183718381528132))).map Grid.toRows)
private def box12112_28_gram795_run0 : Option (Grid 12) := box12112_28_gram795_run0Rows.map Grid.ofRows
private theorem box12112_28_gram795_run0_eq : (box12112_28_gram793_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243919362927172859183718381528132)) = box12112_28_gram795_run0 := by decide +kernel

private theorem box12112_28_gram795_run : box12112_28_gram793_right.bind (run row12112Orientation.signs 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243919362927172859183718381528132) = box12112_28_gram795_run0 :=
  box12112_28_gram795_run0_eq

private def box12112_28_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram795_run0 0 0 2 3 (71619341119433) false).map Grid.toRows)
private def box12112_28_gram795_left : Option (Grid 12) := box12112_28_gram795_leftRows.map Grid.ofRows
private theorem box12112_28_gram795_left_eq : splitChild? row12112Orientation.signs box12112_28_gram795_run0 0 0 2 3 (71619341119433) false = box12112_28_gram795_left := by decide +kernel

private def box12112_28_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram795_run0 0 0 2 3 (71619341119433) true).map Grid.toRows)
private def box12112_28_gram795_right : Option (Grid 12) := box12112_28_gram795_rightRows.map Grid.ofRows
private theorem box12112_28_gram795_right_eq : splitChild? row12112Orientation.signs box12112_28_gram795_run0 0 0 2 3 (71619341119433) true = box12112_28_gram795_right := by decide +kernel

private def box12112_28_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram795_left.bind (run row12112Orientation.signs 20 0x6194645154bab563b372b4324321b2634253b3724391546142107283918393626532613251322130))).map Grid.toRows)
private def box12112_28_gram796_run0 : Option (Grid 12) := box12112_28_gram796_run0Rows.map Grid.ofRows
private theorem box12112_28_gram796_run0_eq : (box12112_28_gram795_left.bind (run row12112Orientation.signs 20 0x6194645154bab563b372b4324321b2634253b3724391546142107283918393626532613251322130)) = box12112_28_gram796_run0 := by decide +kernel

private theorem box12112_28_gram796_run : box12112_28_gram795_left.bind (run row12112Orientation.signs 20 0x6194645154bab563b372b4324321b2634253b3724391546142107283918393626532613251322130) = box12112_28_gram796_run0 :=
  box12112_28_gram796_run0_eq

def box12112_28_gram796 : Tree 12 := .close 20 0x6194645154bab563b372b4324321b2634253b3724391546142107283918393626532613251322130
private theorem box12112_28_gram796_checked : box12112_28_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram795_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram796_run (by decide +kernel)

private def box12112_28_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram795_right.bind (run row12112Orientation.signs 28 0x6194645154bab563b372b4324251432154bab563b263b372b4324391421072839183b2634253b37293628152653281326132513292712130))).map Grid.toRows)
private def box12112_28_gram797_run0 : Option (Grid 12) := box12112_28_gram797_run0Rows.map Grid.ofRows
private theorem box12112_28_gram797_run0_eq : (box12112_28_gram795_right.bind (run row12112Orientation.signs 28 0x6194645154bab563b372b4324251432154bab563b263b372b4324391421072839183b2634253b37293628152653281326132513292712130)) = box12112_28_gram797_run0 := by decide +kernel

private theorem box12112_28_gram797_run : box12112_28_gram795_right.bind (run row12112Orientation.signs 28 0x6194645154bab563b372b4324251432154bab563b263b372b4324391421072839183b2634253b37293628152653281326132513292712130) = box12112_28_gram797_run0 :=
  box12112_28_gram797_run0_eq

def box12112_28_gram797 : Tree 12 := .close 28 0x6194645154bab563b372b4324251432154bab563b263b372b4324391421072839183b2634253b37293628152653281326132513292712130
private theorem box12112_28_gram797_checked : box12112_28_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram795_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram797_run (by decide +kernel)

def box12112_28_gram795 : Tree 12 := .split 25 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b37243919362927172859183718381528132 2 3 (71619341119433) box12112_28_gram796 box12112_28_gram797
private theorem box12112_28_gram795_checked : box12112_28_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram793_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram795_run box12112_28_gram795_left_eq box12112_28_gram795_right_eq box12112_28_gram796_checked box12112_28_gram797_checked

def box12112_28_gram793 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b3728673b26370639362763261326032 2 8 (-130234429369521) box12112_28_gram794 box12112_28_gram795
private theorem box12112_28_gram793_checked : box12112_28_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram787_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram793_run box12112_28_gram793_left_eq box12112_28_gram793_right_eq box12112_28_gram794_checked box12112_28_gram795_checked

def box12112_28_gram787 : Tree 12 := .split 14 0x752172859271752172857521728371834253b1628152813251322130 3 6 (32717475763326) box12112_28_gram788 box12112_28_gram793
private theorem box12112_28_gram787_checked : box12112_28_gram787.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram771_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram787_run box12112_28_gram787_left_eq box12112_28_gram787_right_eq box12112_28_gram788_checked box12112_28_gram793_checked

def box12112_28_gram771 : Tree 12 := .split 0 0x0 2 3 (65499201282187) box12112_28_gram772 box12112_28_gram787
private theorem box12112_28_gram771_checked : box12112_28_gram771.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram765_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram771_run box12112_28_gram771_left_eq box12112_28_gram771_right_eq box12112_28_gram772_checked box12112_28_gram787_checked

def box12112_28_gram765 : Tree 12 := .split 3 0x516265326132 2 8 (-141507325715166) box12112_28_gram766 box12112_28_gram771
theorem box12112_28_gram765_checked : box12112_28_gram765.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram764_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram765_run box12112_28_gram765_left_eq box12112_28_gram765_right_eq box12112_28_gram766_checked box12112_28_gram771_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
