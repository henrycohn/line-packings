module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_0_gram256_run : box12112_0_gram240_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram240_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram240_right

private def box12112_0_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram240_right 0 0 2 3 (45428816781313) false).map Grid.toRows)
private def box12112_0_gram256_left : Option (Grid 12) := box12112_0_gram256_leftRows.map Grid.ofRows
private theorem box12112_0_gram256_left_eq : splitChild? row12112Orientation.signs box12112_0_gram240_right 0 0 2 3 (45428816781313) false = box12112_0_gram256_left := by decide +kernel

private def box12112_0_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram240_right 0 0 2 3 (45428816781313) true).map Grid.toRows)
private def box12112_0_gram256_right : Option (Grid 12) := box12112_0_gram256_rightRows.map Grid.ofRows
private theorem box12112_0_gram256_right_eq : splitChild? row12112Orientation.signs box12112_0_gram240_right 0 0 2 3 (45428816781313) true = box12112_0_gram256_right := by decide +kernel

private def box12112_0_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram256_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_0_gram257_run0 : Option (Grid 12) := box12112_0_gram257_run0Rows.map Grid.ofRows
private theorem box12112_0_gram257_run0_eq : (box12112_0_gram256_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_0_gram257_run0 := by decide +kernel

private theorem box12112_0_gram257_run : box12112_0_gram256_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_0_gram257_run0 :=
  box12112_0_gram257_run0_eq

private def box12112_0_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram257_run0 0 0 3 6 (33778390474814) false).map Grid.toRows)
private def box12112_0_gram257_left : Option (Grid 12) := box12112_0_gram257_leftRows.map Grid.ofRows
private theorem box12112_0_gram257_left_eq : splitChild? row12112Orientation.signs box12112_0_gram257_run0 0 0 3 6 (33778390474814) false = box12112_0_gram257_left := by decide +kernel

private def box12112_0_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram257_run0 0 0 3 6 (33778390474814) true).map Grid.toRows)
private def box12112_0_gram257_right : Option (Grid 12) := box12112_0_gram257_rightRows.map Grid.ofRows
private theorem box12112_0_gram257_right_eq : splitChild? row12112Orientation.signs box12112_0_gram257_run0 0 0 3 6 (33778390474814) true = box12112_0_gram257_right := by decide +kernel

private def box12112_0_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram257_left.bind (run row12112Orientation.signs 9 0x728575637683b26351635162865265326132))).map Grid.toRows)
private def box12112_0_gram258_run0 : Option (Grid 12) := box12112_0_gram258_run0Rows.map Grid.ofRows
private theorem box12112_0_gram258_run0_eq : (box12112_0_gram257_left.bind (run row12112Orientation.signs 9 0x728575637683b26351635162865265326132)) = box12112_0_gram258_run0 := by decide +kernel

private theorem box12112_0_gram258_run : box12112_0_gram257_left.bind (run row12112Orientation.signs 9 0x728575637683b26351635162865265326132) = box12112_0_gram258_run0 :=
  box12112_0_gram258_run0_eq

private def box12112_0_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram258_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram258_left : Option (Grid 12) := box12112_0_gram258_leftRows.map Grid.ofRows
private theorem box12112_0_gram258_left_eq : splitChild? row12112Orientation.signs box12112_0_gram258_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram258_left := by decide +kernel

private def box12112_0_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram258_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram258_right : Option (Grid 12) := box12112_0_gram258_rightRows.map Grid.ofRows
private theorem box12112_0_gram258_right_eq : splitChild? row12112Orientation.signs box12112_0_gram258_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram258_right := by decide +kernel

private theorem box12112_0_gram259_run : box12112_0_gram258_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram258_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram258_left

private def box12112_0_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram258_left 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram259_left : Option (Grid 12) := box12112_0_gram259_leftRows.map Grid.ofRows
private theorem box12112_0_gram259_left_eq : splitChild? row12112Orientation.signs box12112_0_gram258_left 0 0 2 3 (29519347427611) false = box12112_0_gram259_left := by decide +kernel

private def box12112_0_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram258_left 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram259_right : Option (Grid 12) := box12112_0_gram259_rightRows.map Grid.ofRows
private theorem box12112_0_gram259_right_eq : splitChild? row12112Orientation.signs box12112_0_gram258_left 0 0 2 3 (29519347427611) true = box12112_0_gram259_right := by decide +kernel

private def box12112_0_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram259_left.bind (run row12112Orientation.signs 29 0x51baa1b8a8b5b1a5b873b563b372b132a187a8b5a7b5b873b863b563b263b163b372753265328132513253867283b26381635163863261322130))).map Grid.toRows)
private def box12112_0_gram260_run0 : Option (Grid 12) := box12112_0_gram260_run0Rows.map Grid.ofRows
private theorem box12112_0_gram260_run0_eq : (box12112_0_gram259_left.bind (run row12112Orientation.signs 29 0x51baa1b8a8b5b1a5b873b563b372b132a187a8b5a7b5b873b863b563b263b163b372753265328132513253867283b26381635163863261322130)) = box12112_0_gram260_run0 := by decide +kernel

private theorem box12112_0_gram260_run : box12112_0_gram259_left.bind (run row12112Orientation.signs 29 0x51baa1b8a8b5b1a5b873b563b372b132a187a8b5a7b5b873b863b563b263b163b372753265328132513253867283b26381635163863261322130) = box12112_0_gram260_run0 :=
  box12112_0_gram260_run0_eq

def box12112_0_gram260 : Tree 12 := .close 29 0x51baa1b8a8b5b1a5b873b563b372b132a187a8b5a7b5b873b863b563b263b163b372753265328132513253867283b26381635163863261322130
private theorem box12112_0_gram260_checked : box12112_0_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram259_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram260_run (by decide +kernel)

private def box12112_0_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram259_right.bind (run row12112Orientation.signs 25 0xb1a5a152b132a2b1b1a5a194b563b263b372b172917271327283b263b372728575327285752172837263b162613251322130))).map Grid.toRows)
private def box12112_0_gram261_run0 : Option (Grid 12) := box12112_0_gram261_run0Rows.map Grid.ofRows
private theorem box12112_0_gram261_run0_eq : (box12112_0_gram259_right.bind (run row12112Orientation.signs 25 0xb1a5a152b132a2b1b1a5a194b563b263b372b172917271327283b263b372728575327285752172837263b162613251322130)) = box12112_0_gram261_run0 := by decide +kernel

private theorem box12112_0_gram261_run : box12112_0_gram259_right.bind (run row12112Orientation.signs 25 0xb1a5a152b132a2b1b1a5a194b563b263b372b172917271327283b263b372728575327285752172837263b162613251322130) = box12112_0_gram261_run0 :=
  box12112_0_gram261_run0_eq

def box12112_0_gram261 : Tree 12 := .close 25 0xb1a5a152b132a2b1b1a5a194b563b263b372b172917271327283b263b372728575327285752172837263b162613251322130
private theorem box12112_0_gram261_checked : box12112_0_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram259_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram261_run (by decide +kernel)

def box12112_0_gram259 : Tree 12 := .split 0 0x0 2 3 (29519347427611) box12112_0_gram260 box12112_0_gram261
private theorem box12112_0_gram259_checked : box12112_0_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram258_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram259_run box12112_0_gram259_left_eq box12112_0_gram259_right_eq box12112_0_gram260_checked box12112_0_gram261_checked

private def box12112_0_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram258_right.bind (run row12112Orientation.signs 30 0x51baa1b8b1a5b873b563b387a187a8b5a7b5b873b863b56375636532b13281325132b387538676b37683b873b173b863b2638163b372863272838652))).map Grid.toRows)
private def box12112_0_gram262_run0 : Option (Grid 12) := box12112_0_gram262_run0Rows.map Grid.ofRows
private theorem box12112_0_gram262_run0_eq : (box12112_0_gram258_right.bind (run row12112Orientation.signs 30 0x51baa1b8b1a5b873b563b387a187a8b5a7b5b873b863b56375636532b13281325132b387538676b37683b873b173b863b2638163b372863272838652)) = box12112_0_gram262_run0 := by decide +kernel

private theorem box12112_0_gram262_run : box12112_0_gram258_right.bind (run row12112Orientation.signs 30 0x51baa1b8b1a5b873b563b387a187a8b5a7b5b873b863b56375636532b13281325132b387538676b37683b873b173b863b2638163b372863272838652) = box12112_0_gram262_run0 :=
  box12112_0_gram262_run0_eq

def box12112_0_gram262 : Tree 12 := .close 30 0x51baa1b8b1a5b873b563b387a187a8b5a7b5b873b863b56375636532b13281325132b387538676b37683b873b173b863b2638163b372863272838652
private theorem box12112_0_gram262_checked : box12112_0_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram258_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram262_run (by decide +kernel)

def box12112_0_gram258 : Tree 12 := .split 9 0x728575637683b26351635162865265326132 2 8 (-132586579960204) box12112_0_gram259 box12112_0_gram262
private theorem box12112_0_gram258_checked : box12112_0_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram257_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram258_run box12112_0_gram258_left_eq box12112_0_gram258_right_eq box12112_0_gram259_checked box12112_0_gram262_checked

private def box12112_0_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram257_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b173b263b3727285756372637683b263516265326132))).map Grid.toRows)
private def box12112_0_gram263_run0 : Option (Grid 12) := box12112_0_gram263_run0Rows.map Grid.ofRows
private theorem box12112_0_gram263_run0_eq : (box12112_0_gram257_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b173b263b3727285756372637683b263516265326132)) = box12112_0_gram263_run0 := by decide +kernel

private theorem box12112_0_gram263_run : box12112_0_gram257_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b173b263b3727285756372637683b263516265326132) = box12112_0_gram263_run0 :=
  box12112_0_gram263_run0_eq

private def box12112_0_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram263_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram263_left : Option (Grid 12) := box12112_0_gram263_leftRows.map Grid.ofRows
private theorem box12112_0_gram263_left_eq : splitChild? row12112Orientation.signs box12112_0_gram263_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram263_left := by decide +kernel

private def box12112_0_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram263_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram263_right : Option (Grid 12) := box12112_0_gram263_rightRows.map Grid.ofRows
private theorem box12112_0_gram263_right_eq : splitChild? row12112Orientation.signs box12112_0_gram263_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram263_right := by decide +kernel

private def box12112_0_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram263_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372a28572857283))).map Grid.toRows)
private def box12112_0_gram264_run0 : Option (Grid 12) := box12112_0_gram264_run0Rows.map Grid.ofRows
private theorem box12112_0_gram264_run0_eq : (box12112_0_gram263_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372a28572857283)) = box12112_0_gram264_run0 := by decide +kernel

private theorem box12112_0_gram264_run : box12112_0_gram263_left.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372a28572857283) = box12112_0_gram264_run0 :=
  box12112_0_gram264_run0_eq

private def box12112_0_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram264_run0 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram264_left : Option (Grid 12) := box12112_0_gram264_leftRows.map Grid.ofRows
private theorem box12112_0_gram264_left_eq : splitChild? row12112Orientation.signs box12112_0_gram264_run0 0 0 2 3 (29519347427611) false = box12112_0_gram264_left := by decide +kernel

private def box12112_0_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram264_run0 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram264_right : Option (Grid 12) := box12112_0_gram264_rightRows.map Grid.ofRows
private theorem box12112_0_gram264_right_eq : splitChild? row12112Orientation.signs box12112_0_gram264_run0 0 0 2 3 (29519347427611) true = box12112_0_gram264_right := by decide +kernel

private def box12112_0_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram264_left.bind (run row12112Orientation.signs 32 0xa321a1302130a3b832b8a0b8b387a386a186a8b580b3b873b563b2638163b063a6b2b372b362a052b8328632a2b8a3b7b387a8b57283b873b563b2635063b372b362b0628652b8326532613260322130))).map Grid.toRows)
private def box12112_0_gram265_run0 : Option (Grid 12) := box12112_0_gram265_run0Rows.map Grid.ofRows
private theorem box12112_0_gram265_run0_eq : (box12112_0_gram264_left.bind (run row12112Orientation.signs 32 0xa321a1302130a3b832b8a0b8b387a386a186a8b580b3b873b563b2638163b063a6b2b372b362a052b8328632a2b8a3b7b387a8b57283b873b563b2635063b372b362b0628652b8326532613260322130)) = box12112_0_gram265_run0 := by decide +kernel

private def box12112_0_gram265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram265_run0.bind (run row12112Orientation.signs 8 0xa321a1302130a3b832b8a0b8b387a386))).map Grid.toRows)
private def box12112_0_gram265_run32 : Option (Grid 12) := box12112_0_gram265_run32Rows.map Grid.ofRows
private theorem box12112_0_gram265_run32_eq : (box12112_0_gram265_run0.bind (run row12112Orientation.signs 8 0xa321a1302130a3b832b8a0b8b387a386)) = box12112_0_gram265_run32 := by decide +kernel

private theorem box12112_0_gram265_run : box12112_0_gram264_left.bind (run row12112Orientation.signs 40 0xa321a1302130a3b832b8a0b8b387a386a186a8b580b3b873b563b2638163b063a6b2b372b362a052b8328632a2b8a3b7b387a8b57283b873b563b2635063b372b362b0628652b8326532613260322130) = box12112_0_gram265_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xa321a1302130a3b832b8a0b8b387a386a186a8b580b3b873b563b2638163b063a6b2b372b362a052b8328632a2b8a3b7b387a8b57283b873b563b2635063b372b362b0628652b8326532613260322130 box12112_0_gram265_run0_eq (box12112_0_gram265_run32_eq)

def box12112_0_gram265 : Tree 12 := .close 40 0xa321a1302130a3b832b8a0b8b387a386a186a8b580b3b873b563b2638163b063a6b2b372b362a052b8328632a2b8a3b7b387a8b57283b873b563b2635063b372b362b0628652b8326532613260322130
private theorem box12112_0_gram265_checked : box12112_0_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram264_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram265_run (by decide +kernel)

private def box12112_0_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram264_right.bind (run row12112Orientation.signs 32 0xb172713272b1b1a57283b563b263b372a1527132a2b1b1a57285a194b563b263b37291627532b13272857283b263b3729172a152753265326132513292712130))).map Grid.toRows)
private def box12112_0_gram266_run0 : Option (Grid 12) := box12112_0_gram266_run0Rows.map Grid.ofRows
private theorem box12112_0_gram266_run0_eq : (box12112_0_gram264_right.bind (run row12112Orientation.signs 32 0xb172713272b1b1a57283b563b263b372a1527132a2b1b1a57285a194b563b263b37291627532b13272857283b263b3729172a152753265326132513292712130)) = box12112_0_gram266_run0 := by decide +kernel

private theorem box12112_0_gram266_run : box12112_0_gram264_right.bind (run row12112Orientation.signs 32 0xb172713272b1b1a57283b563b263b372a1527132a2b1b1a57285a194b563b263b37291627532b13272857283b263b3729172a152753265326132513292712130) = box12112_0_gram266_run0 :=
  box12112_0_gram266_run0_eq

def box12112_0_gram266 : Tree 12 := .close 32 0xb172713272b1b1a57283b563b263b372a1527132a2b1b1a57285a194b563b263b37291627532b13272857283b263b3729172a152753265326132513292712130
private theorem box12112_0_gram266_checked : box12112_0_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram264_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram266_run (by decide +kernel)

def box12112_0_gram264 : Tree 12 := .split 9 0xb263b372b263b372b263b372a28572857283 2 3 (29519347427611) box12112_0_gram265 box12112_0_gram266
private theorem box12112_0_gram264_checked : box12112_0_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram263_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram264_run box12112_0_gram264_left_eq box12112_0_gram264_right_eq box12112_0_gram265_checked box12112_0_gram266_checked

private def box12112_0_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram263_right.bind (run row12112Orientation.signs 23 0xb194b983b87391829362b13281322130b387b98692863286b873b863b263826381638632b387b87363828652b832))).map Grid.toRows)
private def box12112_0_gram267_run0 : Option (Grid 12) := box12112_0_gram267_run0Rows.map Grid.ofRows
private theorem box12112_0_gram267_run0_eq : (box12112_0_gram263_right.bind (run row12112Orientation.signs 23 0xb194b983b87391829362b13281322130b387b98692863286b873b863b263826381638632b387b87363828652b832)) = box12112_0_gram267_run0 := by decide +kernel

private theorem box12112_0_gram267_run : box12112_0_gram263_right.bind (run row12112Orientation.signs 23 0xb194b983b87391829362b13281322130b387b98692863286b873b863b263826381638632b387b87363828652b832) = box12112_0_gram267_run0 :=
  box12112_0_gram267_run0_eq

def box12112_0_gram267 : Tree 12 := .close 23 0xb194b983b87391829362b13281322130b387b98692863286b873b863b263826381638632b387b87363828652b832
private theorem box12112_0_gram267_checked : box12112_0_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram263_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram267_run (by decide +kernel)

def box12112_0_gram263 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b173b263b3727285756372637683b263516265326132 2 8 (-132586579960204) box12112_0_gram264 box12112_0_gram267
private theorem box12112_0_gram263_checked : box12112_0_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram257_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram263_run box12112_0_gram263_left_eq box12112_0_gram263_right_eq box12112_0_gram264_checked box12112_0_gram267_checked

def box12112_0_gram257 : Tree 12 := .split 1 0x2130 3 6 (33778390474814) box12112_0_gram258 box12112_0_gram263
private theorem box12112_0_gram257_checked : box12112_0_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram256_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram257_run box12112_0_gram257_left_eq box12112_0_gram257_right_eq box12112_0_gram258_checked box12112_0_gram263_checked

private def box12112_0_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram256_right.bind (run row12112Orientation.signs 7 0x5132512072835063653260322130))).map Grid.toRows)
private def box12112_0_gram268_run0 : Option (Grid 12) := box12112_0_gram268_run0Rows.map Grid.ofRows
private theorem box12112_0_gram268_run0_eq : (box12112_0_gram256_right.bind (run row12112Orientation.signs 7 0x5132512072835063653260322130)) = box12112_0_gram268_run0 := by decide +kernel

private theorem box12112_0_gram268_run : box12112_0_gram256_right.bind (run row12112Orientation.signs 7 0x5132512072835063653260322130) = box12112_0_gram268_run0 :=
  box12112_0_gram268_run0_eq

private def box12112_0_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram268_run0 0 0 3 6 (33778390474814) false).map Grid.toRows)
private def box12112_0_gram268_left : Option (Grid 12) := box12112_0_gram268_leftRows.map Grid.ofRows
private theorem box12112_0_gram268_left_eq : splitChild? row12112Orientation.signs box12112_0_gram268_run0 0 0 3 6 (33778390474814) false = box12112_0_gram268_left := by decide +kernel

private def box12112_0_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram268_run0 0 0 3 6 (33778390474814) true).map Grid.toRows)
private def box12112_0_gram268_right : Option (Grid 12) := box12112_0_gram268_rightRows.map Grid.ofRows
private theorem box12112_0_gram268_right_eq : splitChild? row12112Orientation.signs box12112_0_gram268_run0 0 0 3 6 (33778390474814) true = box12112_0_gram268_right := by decide +kernel

private def box12112_0_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram268_left.bind (run row12112Orientation.signs 3 0xb162b2636132))).map Grid.toRows)
private def box12112_0_gram269_run0 : Option (Grid 12) := box12112_0_gram269_run0Rows.map Grid.ofRows
private theorem box12112_0_gram269_run0_eq : (box12112_0_gram268_left.bind (run row12112Orientation.signs 3 0xb162b2636132)) = box12112_0_gram269_run0 := by decide +kernel

private theorem box12112_0_gram269_run : box12112_0_gram268_left.bind (run row12112Orientation.signs 3 0xb162b2636132) = box12112_0_gram269_run0 :=
  box12112_0_gram269_run0_eq

private def box12112_0_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram269_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram269_left : Option (Grid 12) := box12112_0_gram269_leftRows.map Grid.ofRows
private theorem box12112_0_gram269_left_eq : splitChild? row12112Orientation.signs box12112_0_gram269_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram269_left := by decide +kernel

private def box12112_0_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram269_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram269_right : Option (Grid 12) := box12112_0_gram269_rightRows.map Grid.ofRows
private theorem box12112_0_gram269_right_eq : splitChild? row12112Orientation.signs box12112_0_gram269_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram269_right := by decide +kernel

private def box12112_0_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram269_left.bind (run row12112Orientation.signs 6 0x728575217285752172857283))).map Grid.toRows)
private def box12112_0_gram270_run0 : Option (Grid 12) := box12112_0_gram270_run0Rows.map Grid.ofRows
private theorem box12112_0_gram270_run0_eq : (box12112_0_gram269_left.bind (run row12112Orientation.signs 6 0x728575217285752172857283)) = box12112_0_gram270_run0 := by decide +kernel

private theorem box12112_0_gram270_run : box12112_0_gram269_left.bind (run row12112Orientation.signs 6 0x728575217285752172857283) = box12112_0_gram270_run0 :=
  box12112_0_gram270_run0_eq

private def box12112_0_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram270_run0 0 0 2 3 (61338286135015) false).map Grid.toRows)
private def box12112_0_gram270_left : Option (Grid 12) := box12112_0_gram270_leftRows.map Grid.ofRows
private theorem box12112_0_gram270_left_eq : splitChild? row12112Orientation.signs box12112_0_gram270_run0 0 0 2 3 (61338286135015) false = box12112_0_gram270_left := by decide +kernel

private def box12112_0_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram270_run0 0 0 2 3 (61338286135015) true).map Grid.toRows)
private def box12112_0_gram270_right : Option (Grid 12) := box12112_0_gram270_rightRows.map Grid.ofRows
private theorem box12112_0_gram270_right_eq : splitChild? row12112Orientation.signs box12112_0_gram270_run0 0 0 2 3 (61338286135015) true = box12112_0_gram270_right := by decide +kernel

private def box12112_0_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram270_left.bind (run row12112Orientation.signs 32 0xb1a2b172a1527132a2b172b1b271b1a57285b563b263b372b172a17275327132b321b1a57285b563b263b3727532a2517285a19472839183b2639362753265328132513292712130))).map Grid.toRows)
private def box12112_0_gram271_run0 : Option (Grid 12) := box12112_0_gram271_run0Rows.map Grid.ofRows
private theorem box12112_0_gram271_run0_eq : (box12112_0_gram270_left.bind (run row12112Orientation.signs 32 0xb1a2b172a1527132a2b172b1b271b1a57285b563b263b372b172a17275327132b321b1a57285b563b263b3727532a2517285a19472839183b2639362753265328132513292712130)) = box12112_0_gram271_run0 := by decide +kernel

private def box12112_0_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram271_run0.bind (run row12112Orientation.signs 4 0xb1a2b172a1527132))).map Grid.toRows)
private def box12112_0_gram271_run32 : Option (Grid 12) := box12112_0_gram271_run32Rows.map Grid.ofRows
private theorem box12112_0_gram271_run32_eq : (box12112_0_gram271_run0.bind (run row12112Orientation.signs 4 0xb1a2b172a1527132)) = box12112_0_gram271_run32 := by decide +kernel

private theorem box12112_0_gram271_run : box12112_0_gram270_left.bind (run row12112Orientation.signs 36 0xb1a2b172a1527132a2b172b1b271b1a57285b563b263b372b172a17275327132b321b1a57285b563b263b3727532a2517285a19472839183b2639362753265328132513292712130) = box12112_0_gram271_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a2b172a1527132a2b172b1b271b1a57285b563b263b372b172a17275327132b321b1a57285b563b263b3727532a2517285a19472839183b2639362753265328132513292712130 box12112_0_gram271_run0_eq (box12112_0_gram271_run32_eq)

def box12112_0_gram271 : Tree 12 := .close 36 0xb1a2b172a1527132a2b172b1b271b1a57285b563b263b372b172a17275327132b321b1a57285b563b263b3727532a2517285a19472839183b2639362753265328132513292712130
private theorem box12112_0_gram271_checked : box12112_0_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram270_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram271_run (by decide +kernel)

private def box12112_0_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram270_right.bind (run row12112Orientation.signs 26 0x91646491648186906480619891838692936284919271903172839183718393628152805286328132613251326032503292712130))).map Grid.toRows)
private def box12112_0_gram272_run0 : Option (Grid 12) := box12112_0_gram272_run0Rows.map Grid.ofRows
private theorem box12112_0_gram272_run0_eq : (box12112_0_gram270_right.bind (run row12112Orientation.signs 26 0x91646491648186906480619891838692936284919271903172839183718393628152805286328132613251326032503292712130)) = box12112_0_gram272_run0 := by decide +kernel

private theorem box12112_0_gram272_run : box12112_0_gram270_right.bind (run row12112Orientation.signs 26 0x91646491648186906480619891838692936284919271903172839183718393628152805286328132613251326032503292712130) = box12112_0_gram272_run0 :=
  box12112_0_gram272_run0_eq

def box12112_0_gram272 : Tree 12 := .close 26 0x91646491648186906480619891838692936284919271903172839183718393628152805286328132613251326032503292712130
private theorem box12112_0_gram272_checked : box12112_0_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram272_run (by decide +kernel)

def box12112_0_gram270 : Tree 12 := .split 6 0x728575217285752172857283 2 3 (61338286135015) box12112_0_gram271 box12112_0_gram272
private theorem box12112_0_gram270_checked : box12112_0_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram269_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram270_run box12112_0_gram270_left_eq box12112_0_gram270_right_eq box12112_0_gram271_checked box12112_0_gram272_checked

private theorem box12112_0_gram273_run : box12112_0_gram269_right.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram269_right :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram269_right

private def box12112_0_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram269_right 0 0 2 3 (61338286135015) false).map Grid.toRows)
private def box12112_0_gram273_left : Option (Grid 12) := box12112_0_gram273_leftRows.map Grid.ofRows
private theorem box12112_0_gram273_left_eq : splitChild? row12112Orientation.signs box12112_0_gram269_right 0 0 2 3 (61338286135015) false = box12112_0_gram273_left := by decide +kernel

private def box12112_0_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram269_right 0 0 2 3 (61338286135015) true).map Grid.toRows)
private def box12112_0_gram273_right : Option (Grid 12) := box12112_0_gram273_rightRows.map Grid.ofRows
private theorem box12112_0_gram273_right_eq : splitChild? row12112Orientation.signs box12112_0_gram269_right 0 0 2 3 (61338286135015) true = box12112_0_gram273_right := by decide +kernel

private def box12112_0_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram273_left.bind (run row12112Orientation.signs 29 0xb073b063b372703272b1b321b1a5b563b263b372b1726532713251325386a1947283726391828632813292717683b26386528152653251322130))).map Grid.toRows)
private def box12112_0_gram274_run0 : Option (Grid 12) := box12112_0_gram274_run0Rows.map Grid.ofRows
private theorem box12112_0_gram274_run0_eq : (box12112_0_gram273_left.bind (run row12112Orientation.signs 29 0xb073b063b372703272b1b321b1a5b563b263b372b1726532713251325386a1947283726391828632813292717683b26386528152653251322130)) = box12112_0_gram274_run0 := by decide +kernel

private theorem box12112_0_gram274_run : box12112_0_gram273_left.bind (run row12112Orientation.signs 29 0xb073b063b372703272b1b321b1a5b563b263b372b1726532713251325386a1947283726391828632813292717683b26386528152653251322130) = box12112_0_gram274_run0 :=
  box12112_0_gram274_run0_eq

def box12112_0_gram274 : Tree 12 := .close 29 0xb073b063b372703272b1b321b1a5b563b263b372b1726532713251325386a1947283726391828632813292717683b26386528152653251322130
private theorem box12112_0_gram274_checked : box12112_0_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram273_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram274_run (by decide +kernel)

private def box12112_0_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram273_right.bind (run row12112Orientation.signs 22 0xa2518690a1949183936292719071918393627032728575217283906286528152813251326032927172302130))).map Grid.toRows)
private def box12112_0_gram275_run0 : Option (Grid 12) := box12112_0_gram275_run0Rows.map Grid.ofRows
private theorem box12112_0_gram275_run0_eq : (box12112_0_gram273_right.bind (run row12112Orientation.signs 22 0xa2518690a1949183936292719071918393627032728575217283906286528152813251326032927172302130)) = box12112_0_gram275_run0 := by decide +kernel

private theorem box12112_0_gram275_run : box12112_0_gram273_right.bind (run row12112Orientation.signs 22 0xa2518690a1949183936292719071918393627032728575217283906286528152813251326032927172302130) = box12112_0_gram275_run0 :=
  box12112_0_gram275_run0_eq

private def box12112_0_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram275_run0 0 0 3 6 (21621661145016) false).map Grid.toRows)
private def box12112_0_gram275_left : Option (Grid 12) := box12112_0_gram275_leftRows.map Grid.ofRows
private theorem box12112_0_gram275_left_eq : splitChild? row12112Orientation.signs box12112_0_gram275_run0 0 0 3 6 (21621661145016) false = box12112_0_gram275_left := by decide +kernel

private def box12112_0_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram275_run0 0 0 3 6 (21621661145016) true).map Grid.toRows)
private def box12112_0_gram275_right : Option (Grid 12) := box12112_0_gram275_rightRows.map Grid.ofRows
private theorem box12112_0_gram275_right_eq : splitChild? row12112Orientation.signs box12112_0_gram275_run0 0 0 3 6 (21621661145016) true = box12112_0_gram275_right := by decide +kernel

private def box12112_0_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram275_left.bind (run row12112Orientation.signs 32 0x72b67296928686b376b37683b873b2737263b3729271b3218690b1a57683b563b2638063b372b17271328690b26372639071b3767683806370638690a19476839183806393629062863265326032))).map Grid.toRows)
private def box12112_0_gram276_run0 : Option (Grid 12) := box12112_0_gram276_run0Rows.map Grid.ofRows
private theorem box12112_0_gram276_run0_eq : (box12112_0_gram275_left.bind (run row12112Orientation.signs 32 0x72b67296928686b376b37683b873b2737263b3729271b3218690b1a57683b563b2638063b372b17271328690b26372639071b3767683806370638690a19476839183806393629062863265326032)) = box12112_0_gram276_run0 := by decide +kernel

private def box12112_0_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram276_run0.bind (run row12112Orientation.signs 7 0x72b67296928686b376b37683b873))).map Grid.toRows)
private def box12112_0_gram276_run32 : Option (Grid 12) := box12112_0_gram276_run32Rows.map Grid.ofRows
private theorem box12112_0_gram276_run32_eq : (box12112_0_gram276_run0.bind (run row12112Orientation.signs 7 0x72b67296928686b376b37683b873)) = box12112_0_gram276_run32 := by decide +kernel

private theorem box12112_0_gram276_run : box12112_0_gram275_left.bind (run row12112Orientation.signs 39 0x72b67296928686b376b37683b873b2737263b3729271b3218690b1a57683b563b2638063b372b17271328690b26372639071b3767683806370638690a19476839183806393629062863265326032) = box12112_0_gram276_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x72b67296928686b376b37683b873b2737263b3729271b3218690b1a57683b563b2638063b372b17271328690b26372639071b3767683806370638690a19476839183806393629062863265326032 box12112_0_gram276_run0_eq (box12112_0_gram276_run32_eq)

def box12112_0_gram276 : Tree 12 := .close 39 0x72b67296928686b376b37683b873b2737263b3729271b3218690b1a57683b563b2638063b372b17271328690b26372639071b3767683806370638690a19476839183806393629062863265326032
private theorem box12112_0_gram276_checked : box12112_0_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram275_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram276_run (by decide +kernel)

private def box12112_0_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram275_right.bind (run row12112Orientation.signs 32 0xb176b1a576b376837183618351838173b563816371b2b372b3218690b1a57285b563b2638063b372b172b321869075bab1a57285b563b263b3729071a72175bab563b2637063b372a251a721a19476839183b26393629062653261326032))).map Grid.toRows)
private def box12112_0_gram277_run0 : Option (Grid 12) := box12112_0_gram277_run0Rows.map Grid.ofRows
private theorem box12112_0_gram277_run0_eq : (box12112_0_gram275_right.bind (run row12112Orientation.signs 32 0xb176b1a576b376837183618351838173b563816371b2b372b3218690b1a57285b563b2638063b372b172b321869075bab1a57285b563b263b3729071a72175bab563b2637063b372a251a721a19476839183b26393629062653261326032)) = box12112_0_gram277_run0 := by decide +kernel

private def box12112_0_gram277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram277_run0.bind (run row12112Orientation.signs 15 0xb176b1a576b376837183618351838173b563816371b2b372b3218690b1a5))).map Grid.toRows)
private def box12112_0_gram277_run32 : Option (Grid 12) := box12112_0_gram277_run32Rows.map Grid.ofRows
private theorem box12112_0_gram277_run32_eq : (box12112_0_gram277_run0.bind (run row12112Orientation.signs 15 0xb176b1a576b376837183618351838173b563816371b2b372b3218690b1a5)) = box12112_0_gram277_run32 := by decide +kernel

private theorem box12112_0_gram277_run : box12112_0_gram275_right.bind (run row12112Orientation.signs 47 0xb176b1a576b376837183618351838173b563816371b2b372b3218690b1a57285b563b2638063b372b172b321869075bab1a57285b563b263b3729071a72175bab563b2637063b372a251a721a19476839183b26393629062653261326032) = box12112_0_gram277_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb176b1a576b376837183618351838173b563816371b2b372b3218690b1a57285b563b2638063b372b172b321869075bab1a57285b563b263b3729071a72175bab563b2637063b372a251a721a19476839183b26393629062653261326032 box12112_0_gram277_run0_eq (box12112_0_gram277_run32_eq)

def box12112_0_gram277 : Tree 12 := .close 47 0xb176b1a576b376837183618351838173b563816371b2b372b3218690b1a57285b563b2638063b372b172b321869075bab1a57285b563b263b3729071a72175bab563b2637063b372a251a721a19476839183b26393629062653261326032
private theorem box12112_0_gram277_checked : box12112_0_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram275_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram277_run (by decide +kernel)

def box12112_0_gram275 : Tree 12 := .split 22 0xa2518690a1949183936292719071918393627032728575217283906286528152813251326032927172302130 3 6 (21621661145016) box12112_0_gram276 box12112_0_gram277
private theorem box12112_0_gram275_checked : box12112_0_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram273_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram275_run box12112_0_gram275_left_eq box12112_0_gram275_right_eq box12112_0_gram276_checked box12112_0_gram277_checked

def box12112_0_gram273 : Tree 12 := .split 0 0x0 2 3 (61338286135015) box12112_0_gram274 box12112_0_gram275
private theorem box12112_0_gram273_checked : box12112_0_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram269_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram273_run box12112_0_gram273_left_eq box12112_0_gram273_right_eq box12112_0_gram274_checked box12112_0_gram275_checked

def box12112_0_gram269 : Tree 12 := .split 3 0xb162b2636132 2 8 (-132586579960204) box12112_0_gram270 box12112_0_gram273
private theorem box12112_0_gram269_checked : box12112_0_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram268_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram269_run box12112_0_gram269_left_eq box12112_0_gram269_right_eq box12112_0_gram270_checked box12112_0_gram273_checked

private def box12112_0_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram268_right.bind (run row12112Orientation.signs 6 0x7563b1627683b26365326132))).map Grid.toRows)
private def box12112_0_gram278_run0 : Option (Grid 12) := box12112_0_gram278_run0Rows.map Grid.ofRows
private theorem box12112_0_gram278_run0_eq : (box12112_0_gram268_right.bind (run row12112Orientation.signs 6 0x7563b1627683b26365326132)) = box12112_0_gram278_run0 := by decide +kernel

private theorem box12112_0_gram278_run : box12112_0_gram268_right.bind (run row12112Orientation.signs 6 0x7563b1627683b26365326132) = box12112_0_gram278_run0 :=
  box12112_0_gram278_run0_eq

private def box12112_0_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram278_run0 0 0 2 8 (-132586579960204) false).map Grid.toRows)
private def box12112_0_gram278_left : Option (Grid 12) := box12112_0_gram278_leftRows.map Grid.ofRows
private theorem box12112_0_gram278_left_eq : splitChild? row12112Orientation.signs box12112_0_gram278_run0 0 0 2 8 (-132586579960204) false = box12112_0_gram278_left := by decide +kernel

private def box12112_0_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram278_run0 0 0 2 8 (-132586579960204) true).map Grid.toRows)
private def box12112_0_gram278_right : Option (Grid 12) := box12112_0_gram278_rightRows.map Grid.ofRows
private theorem box12112_0_gram278_right_eq : splitChild? row12112Orientation.signs box12112_0_gram278_run0 0 0 2 8 (-132586579960204) true = box12112_0_gram278_right := by decide +kernel

private def box12112_0_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram278_left.bind (run row12112Orientation.signs 6 0x728575217285752172857283))).map Grid.toRows)
private def box12112_0_gram279_run0 : Option (Grid 12) := box12112_0_gram279_run0Rows.map Grid.ofRows
private theorem box12112_0_gram279_run0_eq : (box12112_0_gram278_left.bind (run row12112Orientation.signs 6 0x728575217285752172857283)) = box12112_0_gram279_run0 := by decide +kernel

private theorem box12112_0_gram279_run : box12112_0_gram278_left.bind (run row12112Orientation.signs 6 0x728575217285752172857283) = box12112_0_gram279_run0 :=
  box12112_0_gram279_run0_eq

private def box12112_0_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram279_run0 0 0 2 3 (61338286135015) false).map Grid.toRows)
private def box12112_0_gram279_left : Option (Grid 12) := box12112_0_gram279_leftRows.map Grid.ofRows
private theorem box12112_0_gram279_left_eq : splitChild? row12112Orientation.signs box12112_0_gram279_run0 0 0 2 3 (61338286135015) false = box12112_0_gram279_left := by decide +kernel

private def box12112_0_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram279_run0 0 0 2 3 (61338286135015) true).map Grid.toRows)
private def box12112_0_gram279_right : Option (Grid 12) := box12112_0_gram279_rightRows.map Grid.ofRows
private theorem box12112_0_gram279_right_eq : splitChild? row12112Orientation.signs box12112_0_gram279_run0 0 0 2 3 (61338286135015) true = box12112_0_gram279_right := by decide +kernel

private def box12112_0_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram279_left.bind (run row12112Orientation.signs 29 0x91a49183817371b29362a1527132a2b19271a251b1a57285a194b563b263b372b17291727532713272857283b263b37275326532813251322130))).map Grid.toRows)
private def box12112_0_gram280_run0 : Option (Grid 12) := box12112_0_gram280_run0Rows.map Grid.ofRows
private theorem box12112_0_gram280_run0_eq : (box12112_0_gram279_left.bind (run row12112Orientation.signs 29 0x91a49183817371b29362a1527132a2b19271a251b1a57285a194b563b263b372b17291727532713272857283b263b37275326532813251322130)) = box12112_0_gram280_run0 := by decide +kernel

private theorem box12112_0_gram280_run : box12112_0_gram279_left.bind (run row12112Orientation.signs 29 0x91a49183817371b29362a1527132a2b19271a251b1a57285a194b563b263b372b17291727532713272857283b263b37275326532813251322130) = box12112_0_gram280_run0 :=
  box12112_0_gram280_run0_eq

def box12112_0_gram280 : Tree 12 := .close 29 0x91a49183817371b29362a1527132a2b19271a251b1a57285a194b563b263b372b17291727532713272857283b263b37275326532813251322130
private theorem box12112_0_gram280_checked : box12112_0_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram279_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram280_run (by decide +kernel)

private def box12112_0_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram279_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563b372b172a94172859183b263b372a17293629271a2517521a194728391837183936281528132513292712130))).map Grid.toRows)
private def box12112_0_gram281_run0 : Option (Grid 12) := box12112_0_gram281_run0Rows.map Grid.ofRows
private theorem box12112_0_gram281_run0_eq : (box12112_0_gram279_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563b372b172a94172859183b263b372a17293629271a2517521a194728391837183936281528132513292712130)) = box12112_0_gram281_run0 := by decide +kernel

private theorem box12112_0_gram281_run : box12112_0_gram279_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563b372b172a94172859183b263b372a17293629271a2517521a194728391837183936281528132513292712130) = box12112_0_gram281_run0 :=
  box12112_0_gram281_run0_eq

def box12112_0_gram281 : Tree 12 := .close 25 0xb1a5a194b563b372b172a94172859183b263b372a17293629271a2517521a194728391837183936281528132513292712130
private theorem box12112_0_gram281_checked : box12112_0_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram279_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram281_run (by decide +kernel)

def box12112_0_gram279 : Tree 12 := .split 6 0x728575217285752172857283 2 3 (61338286135015) box12112_0_gram280 box12112_0_gram281
private theorem box12112_0_gram279_checked : box12112_0_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram278_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram279_run box12112_0_gram279_left_eq box12112_0_gram279_right_eq box12112_0_gram280_checked box12112_0_gram281_checked

private def box12112_0_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram278_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_0_gram282_run0 : Option (Grid 12) := box12112_0_gram282_run0Rows.map Grid.ofRows
private theorem box12112_0_gram282_run0_eq : (box12112_0_gram278_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_0_gram282_run0 := by decide +kernel

private theorem box12112_0_gram282_run : box12112_0_gram278_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_0_gram282_run0 :=
  box12112_0_gram282_run0_eq

private def box12112_0_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram282_run0 0 0 2 3 (61338286135015) false).map Grid.toRows)
private def box12112_0_gram282_left : Option (Grid 12) := box12112_0_gram282_leftRows.map Grid.ofRows
private theorem box12112_0_gram282_left_eq : splitChild? row12112Orientation.signs box12112_0_gram282_run0 0 0 2 3 (61338286135015) false = box12112_0_gram282_left := by decide +kernel

private def box12112_0_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram282_run0 0 0 2 3 (61338286135015) true).map Grid.toRows)
private def box12112_0_gram282_right : Option (Grid 12) := box12112_0_gram282_rightRows.map Grid.ofRows
private theorem box12112_0_gram282_right_eq : splitChild? row12112Orientation.signs box12112_0_gram282_run0 0 0 2 3 (61338286135015) true = box12112_0_gram282_right := by decide +kernel

private def box12112_0_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram282_left.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3727132a194728391626132513292712130))).map Grid.toRows)
private def box12112_0_gram283_run0 : Option (Grid 12) := box12112_0_gram283_run0Rows.map Grid.ofRows
private theorem box12112_0_gram283_run0_eq : (box12112_0_gram282_left.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3727132a194728391626132513292712130)) = box12112_0_gram283_run0 := by decide +kernel

private theorem box12112_0_gram283_run : box12112_0_gram282_left.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3727132a194728391626132513292712130) = box12112_0_gram283_run0 :=
  box12112_0_gram283_run0_eq

def box12112_0_gram283 : Tree 12 := .close 13 0x21b7b1a5b563b263b3727132a194728391626132513292712130
private theorem box12112_0_gram283_checked : box12112_0_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram282_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram283_run (by decide +kernel)

private def box12112_0_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram282_right.bind (run row12112Orientation.signs 32 0x91a491838173a1b281b271b2b172a1527132a2b1b1a57285b873b563b263b372b172b32175bab1a57285b563b263b37275bab563b263b372a7217285a2517521a1947283b2639362916265326132513292712130))).map Grid.toRows)
private def box12112_0_gram284_run0 : Option (Grid 12) := box12112_0_gram284_run0Rows.map Grid.ofRows
private theorem box12112_0_gram284_run0_eq : (box12112_0_gram282_right.bind (run row12112Orientation.signs 32 0x91a491838173a1b281b271b2b172a1527132a2b1b1a57285b873b563b263b372b172b32175bab1a57285b563b263b37275bab563b263b372a7217285a2517521a1947283b2639362916265326132513292712130)) = box12112_0_gram284_run0 := by decide +kernel

private def box12112_0_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram284_run0.bind (run row12112Orientation.signs 10 0x91a491838173a1b281b271b2b172a1527132a2b1))).map Grid.toRows)
private def box12112_0_gram284_run32 : Option (Grid 12) := box12112_0_gram284_run32Rows.map Grid.ofRows
private theorem box12112_0_gram284_run32_eq : (box12112_0_gram284_run0.bind (run row12112Orientation.signs 10 0x91a491838173a1b281b271b2b172a1527132a2b1)) = box12112_0_gram284_run32 := by decide +kernel

private theorem box12112_0_gram284_run : box12112_0_gram282_right.bind (run row12112Orientation.signs 42 0x91a491838173a1b281b271b2b172a1527132a2b1b1a57285b873b563b263b372b172b32175bab1a57285b563b263b37275bab563b263b372a7217285a2517521a1947283b2639362916265326132513292712130) = box12112_0_gram284_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x91a491838173a1b281b271b2b172a1527132a2b1b1a57285b873b563b263b372b172b32175bab1a57285b563b263b37275bab563b263b372a7217285a2517521a1947283b2639362916265326132513292712130 box12112_0_gram284_run0_eq (box12112_0_gram284_run32_eq)

def box12112_0_gram284 : Tree 12 := .close 42 0x91a491838173a1b281b271b2b172a1527132a2b1b1a57285b873b563b263b372b172b32175bab1a57285b563b263b37275bab563b263b372a7217285a2517521a1947283b2639362916265326132513292712130
private theorem box12112_0_gram284_checked : box12112_0_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram284_run (by decide +kernel)

def box12112_0_gram282 : Tree 12 := .split 2 0x91727285 2 3 (61338286135015) box12112_0_gram283 box12112_0_gram284
private theorem box12112_0_gram282_checked : box12112_0_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram278_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram282_run box12112_0_gram282_left_eq box12112_0_gram282_right_eq box12112_0_gram283_checked box12112_0_gram284_checked

def box12112_0_gram278 : Tree 12 := .split 6 0x7563b1627683b26365326132 2 8 (-132586579960204) box12112_0_gram279 box12112_0_gram282
private theorem box12112_0_gram278_checked : box12112_0_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram268_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram278_run box12112_0_gram278_left_eq box12112_0_gram278_right_eq box12112_0_gram279_checked box12112_0_gram282_checked

def box12112_0_gram268 : Tree 12 := .split 7 0x5132512072835063653260322130 3 6 (33778390474814) box12112_0_gram269 box12112_0_gram278
private theorem box12112_0_gram268_checked : box12112_0_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram256_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram268_run box12112_0_gram268_left_eq box12112_0_gram268_right_eq box12112_0_gram269_checked box12112_0_gram278_checked

def box12112_0_gram256 : Tree 12 := .split 0 0x0 2 3 (45428816781313) box12112_0_gram257 box12112_0_gram268
theorem box12112_0_gram256_checked : box12112_0_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram240_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram256_run box12112_0_gram256_left_eq box12112_0_gram256_right_eq box12112_0_gram257_checked box12112_0_gram268_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
