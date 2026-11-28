module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_19_gram591_run : box12112_19_gram590_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram590_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram590_left

private def box12112_19_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram590_left 0 0 2 8 (-138624396537689) false).map Grid.toRows)
private def box12112_19_gram591_left : Option (Grid 12) := box12112_19_gram591_leftRows.map Grid.ofRows
private theorem box12112_19_gram591_left_eq : splitChild? row12112Orientation.signs box12112_19_gram590_left 0 0 2 8 (-138624396537689) false = box12112_19_gram591_left := by decide +kernel

private def box12112_19_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram590_left 0 0 2 8 (-138624396537689) true).map Grid.toRows)
private def box12112_19_gram591_right : Option (Grid 12) := box12112_19_gram591_rightRows.map Grid.ofRows
private theorem box12112_19_gram591_right_eq : splitChild? row12112Orientation.signs box12112_19_gram590_left 0 0 2 8 (-138624396537689) true = box12112_19_gram591_right := by decide +kernel

private def box12112_19_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram591_left.bind (run row12112Orientation.signs 5 0x72857521728575217283))).map Grid.toRows)
private def box12112_19_gram592_run0 : Option (Grid 12) := box12112_19_gram592_run0Rows.map Grid.ofRows
private theorem box12112_19_gram592_run0_eq : (box12112_19_gram591_left.bind (run row12112Orientation.signs 5 0x72857521728575217283)) = box12112_19_gram592_run0 := by decide +kernel

private theorem box12112_19_gram592_run : box12112_19_gram591_left.bind (run row12112Orientation.signs 5 0x72857521728575217283) = box12112_19_gram592_run0 :=
  box12112_19_gram592_run0_eq

private def box12112_19_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram592_run0 0 0 2 3 (64298977038506) false).map Grid.toRows)
private def box12112_19_gram592_left : Option (Grid 12) := box12112_19_gram592_leftRows.map Grid.ofRows
private theorem box12112_19_gram592_left_eq : splitChild? row12112Orientation.signs box12112_19_gram592_run0 0 0 2 3 (64298977038506) false = box12112_19_gram592_left := by decide +kernel

private def box12112_19_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram592_run0 0 0 2 3 (64298977038506) true).map Grid.toRows)
private def box12112_19_gram592_right : Option (Grid 12) := box12112_19_gram592_rightRows.map Grid.ofRows
private theorem box12112_19_gram592_right_eq : splitChild? row12112Orientation.signs box12112_19_gram592_run0 0 0 2 3 (64298977038506) true = box12112_19_gram592_right := by decide +kernel

private def box12112_19_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram592_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b372a152b132a2b1a941b321b263b372a152b132a2b1b1a5b563b263b372b132b321b1a5b563b263b372b172b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130))).map Grid.toRows)
private def box12112_19_gram593_run0 : Option (Grid 12) := box12112_19_gram593_run0Rows.map Grid.ofRows
private theorem box12112_19_gram593_run0_eq : (box12112_19_gram592_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b372a152b132a2b1a941b321b263b372a152b132a2b1b1a5b563b263b372b132b321b1a5b563b263b372b172b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130)) = box12112_19_gram593_run0 := by decide +kernel

private def box12112_19_gram593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram593_run0.bind (run row12112Orientation.signs 25 0xb1a2a152a2b1a25151bab1a5a194b563b263b372a152b132a2b1a941b321b263b372a152b132a2b1b1a5b563b263b372b132))).map Grid.toRows)
private def box12112_19_gram593_run32 : Option (Grid 12) := box12112_19_gram593_run32Rows.map Grid.ofRows
private theorem box12112_19_gram593_run32_eq : (box12112_19_gram593_run0.bind (run row12112Orientation.signs 25 0xb1a2a152a2b1a25151bab1a5a194b563b263b372a152b132a2b1a941b321b263b372a152b132a2b1b1a5b563b263b372b132)) = box12112_19_gram593_run32 := by decide +kernel

private theorem box12112_19_gram593_run : box12112_19_gram592_left.bind (run row12112Orientation.signs 57 0xb1a2a152a2b1a25151bab1a5a194b563b263b372a152b132a2b1a941b321b263b372a152b132a2b1b1a5b563b263b372b132b321b1a5b563b263b372b172b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130) = box12112_19_gram593_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb1a2a152a2b1a25151bab1a5a194b563b263b372a152b132a2b1a941b321b263b372a152b132a2b1b1a5b563b263b372b132b321b1a5b563b263b372b172b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130 box12112_19_gram593_run0_eq (box12112_19_gram593_run32_eq)

def box12112_19_gram593 : Tree 12 := .close 57 0xb1a2a152a2b1a25151bab1a5a194b563b263b372a152b132a2b1a941b321b263b372a152b132a2b1b1a5b563b263b372b132b321b1a5b563b263b372b172b263b372b263b372b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130
private theorem box12112_19_gram593_checked : box12112_19_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram592_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram593_run (by decide +kernel)

private def box12112_19_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram592_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_19_gram594_run0 : Option (Grid 12) := box12112_19_gram594_run0Rows.map Grid.ofRows
private theorem box12112_19_gram594_run0_eq : (box12112_19_gram592_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_19_gram594_run0 := by decide +kernel

private theorem box12112_19_gram594_run : box12112_19_gram592_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_19_gram594_run0 :=
  box12112_19_gram594_run0_eq

def box12112_19_gram594 : Tree 12 := .close 1 0x8032
private theorem box12112_19_gram594_checked : box12112_19_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram592_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram594_run (by decide +kernel)

def box12112_19_gram592 : Tree 12 := .split 5 0x72857521728575217283 2 3 (64298977038506) box12112_19_gram593 box12112_19_gram594
private theorem box12112_19_gram592_checked : box12112_19_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram591_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram592_run box12112_19_gram592_left_eq box12112_19_gram592_right_eq box12112_19_gram593_checked box12112_19_gram594_checked

private theorem box12112_19_gram595_run : box12112_19_gram591_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram591_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram591_right

private def box12112_19_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram591_right 0 0 2 3 (64298977038506) false).map Grid.toRows)
private def box12112_19_gram595_left : Option (Grid 12) := box12112_19_gram595_leftRows.map Grid.ofRows
private theorem box12112_19_gram595_left_eq : splitChild? row12112Orientation.signs box12112_19_gram591_right 0 0 2 3 (64298977038506) false = box12112_19_gram595_left := by decide +kernel

private def box12112_19_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram591_right 0 0 2 3 (64298977038506) true).map Grid.toRows)
private def box12112_19_gram595_right : Option (Grid 12) := box12112_19_gram595_rightRows.map Grid.ofRows
private theorem box12112_19_gram595_right_eq : splitChild? row12112Orientation.signs box12112_19_gram591_right 0 0 2 3 (64298977038506) true = box12112_19_gram595_right := by decide +kernel

private def box12112_19_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram595_left.bind (run row12112Orientation.signs 10 0x7285752172857283b16286528152653251322130))).map Grid.toRows)
private def box12112_19_gram596_run0 : Option (Grid 12) := box12112_19_gram596_run0Rows.map Grid.ofRows
private theorem box12112_19_gram596_run0_eq : (box12112_19_gram595_left.bind (run row12112Orientation.signs 10 0x7285752172857283b16286528152653251322130)) = box12112_19_gram596_run0 := by decide +kernel

private theorem box12112_19_gram596_run : box12112_19_gram595_left.bind (run row12112Orientation.signs 10 0x7285752172857283b16286528152653251322130) = box12112_19_gram596_run0 :=
  box12112_19_gram596_run0_eq

private def box12112_19_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram596_run0 0 0 3 6 (29065400273049) false).map Grid.toRows)
private def box12112_19_gram596_left : Option (Grid 12) := box12112_19_gram596_leftRows.map Grid.ofRows
private theorem box12112_19_gram596_left_eq : splitChild? row12112Orientation.signs box12112_19_gram596_run0 0 0 3 6 (29065400273049) false = box12112_19_gram596_left := by decide +kernel

private def box12112_19_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram596_run0 0 0 3 6 (29065400273049) true).map Grid.toRows)
private def box12112_19_gram596_right : Option (Grid 12) := box12112_19_gram596_rightRows.map Grid.ofRows
private theorem box12112_19_gram596_right_eq : splitChild? row12112Orientation.signs box12112_19_gram596_run0 0 0 3 6 (29065400273049) true = box12112_19_gram596_right := by decide +kernel

private def box12112_19_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram596_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_19_gram597_run0 : Option (Grid 12) := box12112_19_gram597_run0Rows.map Grid.ofRows
private theorem box12112_19_gram597_run0_eq : (box12112_19_gram596_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_19_gram597_run0 := by decide +kernel

private theorem box12112_19_gram597_run : box12112_19_gram596_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_19_gram597_run0 :=
  box12112_19_gram597_run0_eq

private def box12112_19_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram597_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram597_left : Option (Grid 12) := box12112_19_gram597_leftRows.map Grid.ofRows
private theorem box12112_19_gram597_left_eq : splitChild? row12112Orientation.signs box12112_19_gram597_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram597_left := by decide +kernel

private def box12112_19_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram597_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram597_right : Option (Grid 12) := box12112_19_gram597_rightRows.map Grid.ofRows
private theorem box12112_19_gram597_right_eq : splitChild? row12112Orientation.signs box12112_19_gram597_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram597_right := by decide +kernel

private def box12112_19_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram597_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285b563b263b372b1327521b321b1a57285a1949183b563b263b372936271329271752172859183b263b37293627132b263b37275217285b263b3727532713292717285752172857283718381528132))).map Grid.toRows)
private def box12112_19_gram598_run0 : Option (Grid 12) := box12112_19_gram598_run0Rows.map Grid.ofRows
private theorem box12112_19_gram598_run0_eq : (box12112_19_gram597_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285b563b263b372b1327521b321b1a57285a1949183b563b263b372936271329271752172859183b263b37293627132b263b37275217285b263b3727532713292717285752172857283718381528132)) = box12112_19_gram598_run0 := by decide +kernel

private def box12112_19_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram598_run0.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285b563b263b372b1327521b321b1a5))).map Grid.toRows)
private def box12112_19_gram598_run32 : Option (Grid 12) := box12112_19_gram598_run32Rows.map Grid.ofRows
private theorem box12112_19_gram598_run32_eq : (box12112_19_gram598_run0.bind (run row12112Orientation.signs 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285b563b263b372b1327521b321b1a5)) = box12112_19_gram598_run32 := by decide +kernel

private theorem box12112_19_gram598_run : box12112_19_gram597_left.bind (run row12112Orientation.signs 54 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285b563b263b372b1327521b321b1a57285a1949183b563b263b372936271329271752172859183b263b37293627132b263b37275217285b263b3727532713292717285752172857283718381528132) = box12112_19_gram598_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285b563b263b372b1327521b321b1a57285a1949183b563b263b372936271329271752172859183b263b37293627132b263b37275217285b263b3727532713292717285752172857283718381528132 box12112_19_gram598_run0_eq (box12112_19_gram598_run32_eq)

def box12112_19_gram598 : Tree 12 := .close 54 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285b563b263b372b1327521b321b1a57285a1949183b563b263b372936271329271752172859183b263b37293627132b263b37275217285b263b3727532713292717285752172857283718381528132
private theorem box12112_19_gram598_checked : box12112_19_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram597_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram598_run (by decide +kernel)

private def box12112_19_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram597_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a1949183b563b263b372b17293625132927153869183b263b3729362653271329271b27676837283538286328132))).map Grid.toRows)
private def box12112_19_gram599_run0 : Option (Grid 12) := box12112_19_gram599_run0Rows.map Grid.ofRows
private theorem box12112_19_gram599_run0_eq : (box12112_19_gram597_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a1949183b563b263b372b17293625132927153869183b263b3729362653271329271b27676837283538286328132)) = box12112_19_gram599_run0 := by decide +kernel

private theorem box12112_19_gram599_run : box12112_19_gram597_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a1949183b563b263b372b17293625132927153869183b263b3729362653271329271b27676837283538286328132) = box12112_19_gram599_run0 :=
  box12112_19_gram599_run0_eq

def box12112_19_gram599 : Tree 12 := .close 25 0x21b7b1a5a1949183b563b263b372b17293625132927153869183b263b3729362653271329271b27676837283538286328132
private theorem box12112_19_gram599_checked : box12112_19_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram597_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram599_run (by decide +kernel)

def box12112_19_gram597 : Tree 12 := .split 1 0xb263 2 8 (-127148088925997) box12112_19_gram598 box12112_19_gram599
private theorem box12112_19_gram597_checked : box12112_19_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram596_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram597_run box12112_19_gram597_left_eq box12112_19_gram597_right_eq box12112_19_gram598_checked box12112_19_gram599_checked

private def box12112_19_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram596_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b3727285756392717683b26386526532))).map Grid.toRows)
private def box12112_19_gram600_run0 : Option (Grid 12) := box12112_19_gram600_run0Rows.map Grid.ofRows
private theorem box12112_19_gram600_run0_eq : (box12112_19_gram596_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b3727285756392717683b26386526532)) = box12112_19_gram600_run0 := by decide +kernel

private theorem box12112_19_gram600_run : box12112_19_gram596_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b3727285756392717683b26386526532) = box12112_19_gram600_run0 :=
  box12112_19_gram600_run0_eq

private def box12112_19_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram600_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram600_left : Option (Grid 12) := box12112_19_gram600_leftRows.map Grid.ofRows
private theorem box12112_19_gram600_left_eq : splitChild? row12112Orientation.signs box12112_19_gram600_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram600_left := by decide +kernel

private def box12112_19_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram600_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram600_right : Option (Grid 12) := box12112_19_gram600_rightRows.map Grid.ofRows
private theorem box12112_19_gram600_right_eq : splitChild? row12112Orientation.signs box12112_19_gram600_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram600_right := by decide +kernel

private def box12112_19_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram600_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152b132a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a57285a1949183b563b263b37293627532b1327132927172859183b263b37293627521728572837183b263b37281528132))).map Grid.toRows)
private def box12112_19_gram601_run0 : Option (Grid 12) := box12112_19_gram601_run0Rows.map Grid.ofRows
private theorem box12112_19_gram601_run0_eq : (box12112_19_gram600_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152b132a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a57285a1949183b563b263b37293627532b1327132927172859183b263b37293627521728572837183b263b37281528132)) = box12112_19_gram601_run0 := by decide +kernel

private def box12112_19_gram601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram601_run0.bind (run row12112Orientation.signs 20 0xa1b2b1a2a152b132a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285a1949183b563))).map Grid.toRows)
private def box12112_19_gram601_run32 : Option (Grid 12) := box12112_19_gram601_run32Rows.map Grid.ofRows
private theorem box12112_19_gram601_run32_eq : (box12112_19_gram601_run0.bind (run row12112Orientation.signs 20 0xa1b2b1a2a152b132a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285a1949183b563)) = box12112_19_gram601_run32 := by decide +kernel

private theorem box12112_19_gram601_run : box12112_19_gram600_left.bind (run row12112Orientation.signs 52 0xa1b2b1a2a152b132a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a57285a1949183b563b263b37293627532b1327132927172859183b263b37293627521728572837183b263b37281528132) = box12112_19_gram601_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xa1b2b1a2a152b132a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a57285a1949183b563b263b37293627532b1327132927172859183b263b37293627521728572837183b263b37281528132 box12112_19_gram601_run0_eq (box12112_19_gram601_run32_eq)

def box12112_19_gram601 : Tree 12 := .close 52 0xa1b2b1a2a152b132a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a57285a1949183b563b263b3729362b13292717521b321b1a57285a1949183b563b263b37293627532b1327132927172859183b263b37293627521728572837183b263b37281528132
private theorem box12112_19_gram601_checked : box12112_19_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram600_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram601_run (by decide +kernel)

private def box12112_19_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram600_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3726532713251325386a1947283918286328132))).map Grid.toRows)
private def box12112_19_gram602_run0 : Option (Grid 12) := box12112_19_gram602_run0Rows.map Grid.ofRows
private theorem box12112_19_gram602_run0_eq : (box12112_19_gram600_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3726532713251325386a1947283918286328132)) = box12112_19_gram602_run0 := by decide +kernel

private theorem box12112_19_gram602_run : box12112_19_gram600_right.bind (run row12112Orientation.signs 14 0x21b7b1a5b563b263b3726532713251325386a1947283918286328132) = box12112_19_gram602_run0 :=
  box12112_19_gram602_run0_eq

def box12112_19_gram602 : Tree 12 := .close 14 0x21b7b1a5b563b263b3726532713251325386a1947283918286328132
private theorem box12112_19_gram602_checked : box12112_19_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram600_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram602_run (by decide +kernel)

def box12112_19_gram600 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b3727285756392717683b26386526532 2 8 (-127148088925997) box12112_19_gram601 box12112_19_gram602
private theorem box12112_19_gram600_checked : box12112_19_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram596_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram600_run box12112_19_gram600_left_eq box12112_19_gram600_right_eq box12112_19_gram601_checked box12112_19_gram602_checked

def box12112_19_gram596 : Tree 12 := .split 10 0x7285752172857283b16286528152653251322130 3 6 (29065400273049) box12112_19_gram597 box12112_19_gram600
private theorem box12112_19_gram596_checked : box12112_19_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram595_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram596_run box12112_19_gram596_left_eq box12112_19_gram596_right_eq box12112_19_gram597_checked box12112_19_gram600_checked

private def box12112_19_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram595_right.bind (run row12112Orientation.signs 12 0x7285927175217285752172834253b1628132613251322130))).map Grid.toRows)
private def box12112_19_gram603_run0 : Option (Grid 12) := box12112_19_gram603_run0Rows.map Grid.ofRows
private theorem box12112_19_gram603_run0_eq : (box12112_19_gram595_right.bind (run row12112Orientation.signs 12 0x7285927175217285752172834253b1628132613251322130)) = box12112_19_gram603_run0 := by decide +kernel

private theorem box12112_19_gram603_run : box12112_19_gram595_right.bind (run row12112Orientation.signs 12 0x7285927175217285752172834253b1628132613251322130) = box12112_19_gram603_run0 :=
  box12112_19_gram603_run0_eq

private def box12112_19_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram603_run0 0 0 3 6 (29065400273049) false).map Grid.toRows)
private def box12112_19_gram603_left : Option (Grid 12) := box12112_19_gram603_leftRows.map Grid.ofRows
private theorem box12112_19_gram603_left_eq : splitChild? row12112Orientation.signs box12112_19_gram603_run0 0 0 3 6 (29065400273049) false = box12112_19_gram603_left := by decide +kernel

private def box12112_19_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram603_run0 0 0 3 6 (29065400273049) true).map Grid.toRows)
private def box12112_19_gram603_right : Option (Grid 12) := box12112_19_gram603_rightRows.map Grid.ofRows
private theorem box12112_19_gram603_right_eq : splitChild? row12112Orientation.signs box12112_19_gram603_run0 0 0 3 6 (29065400273049) true = box12112_19_gram603_right := by decide +kernel

private def box12112_19_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram603_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032))).map Grid.toRows)
private def box12112_19_gram604_run0 : Option (Grid 12) := box12112_19_gram604_run0Rows.map Grid.ofRows
private theorem box12112_19_gram604_run0_eq : (box12112_19_gram603_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032)) = box12112_19_gram604_run0 := by decide +kernel

private theorem box12112_19_gram604_run : box12112_19_gram603_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032) = box12112_19_gram604_run0 :=
  box12112_19_gram604_run0_eq

private def box12112_19_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram604_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram604_left : Option (Grid 12) := box12112_19_gram604_leftRows.map Grid.ofRows
private theorem box12112_19_gram604_left_eq : splitChild? row12112Orientation.signs box12112_19_gram604_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram604_left := by decide +kernel

private def box12112_19_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram604_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram604_right : Option (Grid 12) := box12112_19_gram604_rightRows.map Grid.ofRows
private theorem box12112_19_gram604_right_eq : splitChild? row12112Orientation.signs box12112_19_gram604_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram604_right := by decide +kernel

private def box12112_19_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram604_left.bind (run row12112Orientation.signs 17 0x86918641619881968193918386929362849192719286728391837183815286328132))).map Grid.toRows)
private def box12112_19_gram605_run0 : Option (Grid 12) := box12112_19_gram605_run0Rows.map Grid.ofRows
private theorem box12112_19_gram605_run0_eq : (box12112_19_gram604_left.bind (run row12112Orientation.signs 17 0x86918641619881968193918386929362849192719286728391837183815286328132)) = box12112_19_gram605_run0 := by decide +kernel

private theorem box12112_19_gram605_run : box12112_19_gram604_left.bind (run row12112Orientation.signs 17 0x86918641619881968193918386929362849192719286728391837183815286328132) = box12112_19_gram605_run0 :=
  box12112_19_gram605_run0_eq

def box12112_19_gram605 : Tree 12 := .close 17 0x86918641619881968193918386929362849192719286728391837183815286328132
private theorem box12112_19_gram605_checked : box12112_19_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram604_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram605_run (by decide +kernel)

private def box12112_19_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram604_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b26390717521718381528132))).map Grid.toRows)
private def box12112_19_gram606_run0 : Option (Grid 12) := box12112_19_gram606_run0Rows.map Grid.ofRows
private theorem box12112_19_gram606_run0_eq : (box12112_19_gram604_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b26390717521718381528132)) = box12112_19_gram606_run0 := by decide +kernel

private theorem box12112_19_gram606_run : box12112_19_gram604_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b26390717521718381528132) = box12112_19_gram606_run0 :=
  box12112_19_gram606_run0_eq

private def box12112_19_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram606_run0 0 0 2 3 (71038586474796) false).map Grid.toRows)
private def box12112_19_gram606_left : Option (Grid 12) := box12112_19_gram606_leftRows.map Grid.ofRows
private theorem box12112_19_gram606_left_eq : splitChild? row12112Orientation.signs box12112_19_gram606_run0 0 0 2 3 (71038586474796) false = box12112_19_gram606_left := by decide +kernel

private def box12112_19_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram606_run0 0 0 2 3 (71038586474796) true).map Grid.toRows)
private def box12112_19_gram606_right : Option (Grid 12) := box12112_19_gram606_rightRows.map Grid.ofRows
private theorem box12112_19_gram606_right_eq : splitChild? row12112Orientation.signs box12112_19_gram606_run0 0 0 2 3 (71038586474796) true = box12112_19_gram606_right := by decide +kernel

private def box12112_19_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram606_left.bind (run row12112Orientation.signs 9 0xb1a5b563b372b17265327132513272835382))).map Grid.toRows)
private def box12112_19_gram607_run0 : Option (Grid 12) := box12112_19_gram607_run0Rows.map Grid.ofRows
private theorem box12112_19_gram607_run0_eq : (box12112_19_gram606_left.bind (run row12112Orientation.signs 9 0xb1a5b563b372b17265327132513272835382)) = box12112_19_gram607_run0 := by decide +kernel

private theorem box12112_19_gram607_run : box12112_19_gram606_left.bind (run row12112Orientation.signs 9 0xb1a5b563b372b17265327132513272835382) = box12112_19_gram607_run0 :=
  box12112_19_gram607_run0_eq

def box12112_19_gram607 : Tree 12 := .close 9 0xb1a5b563b372b17265327132513272835382
private theorem box12112_19_gram607_checked : box12112_19_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram606_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram607_run (by decide +kernel)

private def box12112_19_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram606_right.bind (run row12112Orientation.signs 32 0xb241b421423042969286b1a5b563b26340636582b372b172b432927140314321869064807285b26380634253b37284914391907154619031752186904210728391837183b2637063b37293629062815286327632653281326132513260322130))).map Grid.toRows)
private def box12112_19_gram608_run0 : Option (Grid 12) := box12112_19_gram608_run0Rows.map Grid.ofRows
private theorem box12112_19_gram608_run0_eq : (box12112_19_gram606_right.bind (run row12112Orientation.signs 32 0xb241b421423042969286b1a5b563b26340636582b372b172b432927140314321869064807285b26380634253b37284914391907154619031752186904210728391837183b2637063b37293629062815286327632653281326132513260322130)) = box12112_19_gram608_run0 := by decide +kernel

private def box12112_19_gram608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram608_run0.bind (run row12112Orientation.signs 16 0xb241b421423042969286b1a5b563b26340636582b372b172b432927140314321))).map Grid.toRows)
private def box12112_19_gram608_run32 : Option (Grid 12) := box12112_19_gram608_run32Rows.map Grid.ofRows
private theorem box12112_19_gram608_run32_eq : (box12112_19_gram608_run0.bind (run row12112Orientation.signs 16 0xb241b421423042969286b1a5b563b26340636582b372b172b432927140314321)) = box12112_19_gram608_run32 := by decide +kernel

private theorem box12112_19_gram608_run : box12112_19_gram606_right.bind (run row12112Orientation.signs 48 0xb241b421423042969286b1a5b563b26340636582b372b172b432927140314321869064807285b26380634253b37284914391907154619031752186904210728391837183b2637063b37293629062815286327632653281326132513260322130) = box12112_19_gram608_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb241b421423042969286b1a5b563b26340636582b372b172b432927140314321869064807285b26380634253b37284914391907154619031752186904210728391837183b2637063b37293629062815286327632653281326132513260322130 box12112_19_gram608_run0_eq (box12112_19_gram608_run32_eq)

def box12112_19_gram608 : Tree 12 := .close 48 0xb241b421423042969286b1a5b563b26340636582b372b172b432927140314321869064807285b26380634253b37284914391907154619031752186904210728391837183b2637063b37293629062815286327632653281326132513260322130
private theorem box12112_19_gram608_checked : box12112_19_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram606_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram608_run (by decide +kernel)

def box12112_19_gram606 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b26390717521718381528132 2 3 (71038586474796) box12112_19_gram607 box12112_19_gram608
private theorem box12112_19_gram606_checked : box12112_19_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram604_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram606_run box12112_19_gram606_left_eq box12112_19_gram606_right_eq box12112_19_gram607_checked box12112_19_gram608_checked

def box12112_19_gram604 : Tree 12 := .split 12 0x869090717063a19476839183867393629062863261326032 2 8 (-127148088925997) box12112_19_gram605 box12112_19_gram606
private theorem box12112_19_gram604_checked : box12112_19_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram603_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram604_run box12112_19_gram604_left_eq box12112_19_gram604_right_eq box12112_19_gram605_checked box12112_19_gram606_checked

private def box12112_19_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram603_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b2639362865265326032))).map Grid.toRows)
private def box12112_19_gram609_run0 : Option (Grid 12) := box12112_19_gram609_run0Rows.map Grid.ofRows
private theorem box12112_19_gram609_run0_eq : (box12112_19_gram603_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b2639362865265326032)) = box12112_19_gram609_run0 := by decide +kernel

private theorem box12112_19_gram609_run : box12112_19_gram603_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b372b2639362865265326032) = box12112_19_gram609_run0 :=
  box12112_19_gram609_run0_eq

private def box12112_19_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram609_run0 0 0 2 8 (-127148088925997) false).map Grid.toRows)
private def box12112_19_gram609_left : Option (Grid 12) := box12112_19_gram609_leftRows.map Grid.ofRows
private theorem box12112_19_gram609_left_eq : splitChild? row12112Orientation.signs box12112_19_gram609_run0 0 0 2 8 (-127148088925997) false = box12112_19_gram609_left := by decide +kernel

private def box12112_19_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram609_run0 0 0 2 8 (-127148088925997) true).map Grid.toRows)
private def box12112_19_gram609_right : Option (Grid 12) := box12112_19_gram609_rightRows.map Grid.ofRows
private theorem box12112_19_gram609_right_eq : splitChild? row12112Orientation.signs box12112_19_gram609_run0 0 0 2 8 (-127148088925997) true = box12112_19_gram609_right := by decide +kernel

private def box12112_19_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram609_left.bind (run row12112Orientation.signs 32 0xb142b43242b14251432154ba42969286b1a5b563b263b372b172b4324321869064304210b263b3724391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132))).map Grid.toRows)
private def box12112_19_gram610_run0 : Option (Grid 12) := box12112_19_gram610_run0Rows.map Grid.ofRows
private theorem box12112_19_gram610_run0_eq : (box12112_19_gram609_left.bind (run row12112Orientation.signs 32 0xb142b43242b14251432154ba42969286b1a5b563b263b372b172b4324321869064304210b263b3724391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132)) = box12112_19_gram610_run0 := by decide +kernel

private def box12112_19_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram610_run0.bind (run row12112Orientation.signs 10 0xb142b43242b14251432154ba42969286b1a5b563))).map Grid.toRows)
private def box12112_19_gram610_run32 : Option (Grid 12) := box12112_19_gram610_run32Rows.map Grid.ofRows
private theorem box12112_19_gram610_run32_eq : (box12112_19_gram610_run0.bind (run row12112Orientation.signs 10 0xb142b43242b14251432154ba42969286b1a5b563)) = box12112_19_gram610_run32 := by decide +kernel

private theorem box12112_19_gram610_run : box12112_19_gram609_left.bind (run row12112Orientation.signs 42 0xb142b43242b14251432154ba42969286b1a5b563b263b372b172b4324321869064304210b263b3724391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132) = box12112_19_gram610_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb142b43242b14251432154ba42969286b1a5b563b263b372b172b4324321869064304210b263b3724391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132 box12112_19_gram610_run0_eq (box12112_19_gram610_run32_eq)

def box12112_19_gram610 : Tree 12 := .close 42 0xb142b43242b14251432154ba42969286b1a5b563b263b372b172b4324321869064304210b263b3724391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132
private theorem box12112_19_gram610_checked : box12112_19_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram609_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram610_run (by decide +kernel)

private def box12112_19_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram609_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285))).map Grid.toRows)
private def box12112_19_gram611_run0 : Option (Grid 12) := box12112_19_gram611_run0Rows.map Grid.ofRows
private theorem box12112_19_gram611_run0_eq : (box12112_19_gram609_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285)) = box12112_19_gram611_run0 := by decide +kernel

private theorem box12112_19_gram611_run : box12112_19_gram609_right.bind (run row12112Orientation.signs 5 0xb263b372b263b3727285) = box12112_19_gram611_run0 :=
  box12112_19_gram611_run0_eq

private def box12112_19_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram611_run0 0 0 2 3 (71038586474796) false).map Grid.toRows)
private def box12112_19_gram611_left : Option (Grid 12) := box12112_19_gram611_leftRows.map Grid.ofRows
private theorem box12112_19_gram611_left_eq : splitChild? row12112Orientation.signs box12112_19_gram611_run0 0 0 2 3 (71038586474796) false = box12112_19_gram611_left := by decide +kernel

private def box12112_19_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram611_run0 0 0 2 3 (71038586474796) true).map Grid.toRows)
private def box12112_19_gram611_right : Option (Grid 12) := box12112_19_gram611_rightRows.map Grid.ofRows
private theorem box12112_19_gram611_right_eq : splitChild? row12112Orientation.signs box12112_19_gram611_run0 0 0 2 3 (71038586474796) true = box12112_19_gram611_right := by decide +kernel

private def box12112_19_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram611_left.bind (run row12112Orientation.signs 14 0x217371b2b1a5a19472839183b563b2635382b3729362653251322130))).map Grid.toRows)
private def box12112_19_gram612_run0 : Option (Grid 12) := box12112_19_gram612_run0Rows.map Grid.ofRows
private theorem box12112_19_gram612_run0_eq : (box12112_19_gram611_left.bind (run row12112Orientation.signs 14 0x217371b2b1a5a19472839183b563b2635382b3729362653251322130)) = box12112_19_gram612_run0 := by decide +kernel

private theorem box12112_19_gram612_run : box12112_19_gram611_left.bind (run row12112Orientation.signs 14 0x217371b2b1a5a19472839183b563b2635382b3729362653251322130) = box12112_19_gram612_run0 :=
  box12112_19_gram612_run0_eq

def box12112_19_gram612 : Tree 12 := .close 14 0x217371b2b1a5a19472839183b563b2635382b3729362653251322130
private theorem box12112_19_gram612_checked : box12112_19_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram611_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram612_run (by decide +kernel)

private def box12112_19_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram611_right.bind (run row12112Orientation.signs 24 0x61946451643054bab563b372b43243914210728572839183b2634253b372936281526532813261325132927175212130))).map Grid.toRows)
private def box12112_19_gram613_run0 : Option (Grid 12) := box12112_19_gram613_run0Rows.map Grid.ofRows
private theorem box12112_19_gram613_run0_eq : (box12112_19_gram611_right.bind (run row12112Orientation.signs 24 0x61946451643054bab563b372b43243914210728572839183b2634253b372936281526532813261325132927175212130)) = box12112_19_gram613_run0 := by decide +kernel

private theorem box12112_19_gram613_run : box12112_19_gram611_right.bind (run row12112Orientation.signs 24 0x61946451643054bab563b372b43243914210728572839183b2634253b372936281526532813261325132927175212130) = box12112_19_gram613_run0 :=
  box12112_19_gram613_run0_eq

def box12112_19_gram613 : Tree 12 := .close 24 0x61946451643054bab563b372b43243914210728572839183b2634253b372936281526532813261325132927175212130
private theorem box12112_19_gram613_checked : box12112_19_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram611_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram613_run (by decide +kernel)

def box12112_19_gram611 : Tree 12 := .split 5 0xb263b372b263b3727285 2 3 (71038586474796) box12112_19_gram612 box12112_19_gram613
private theorem box12112_19_gram611_checked : box12112_19_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram609_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram611_run box12112_19_gram611_left_eq box12112_19_gram611_right_eq box12112_19_gram612_checked box12112_19_gram613_checked

def box12112_19_gram609 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b372b2639362865265326032 2 8 (-127148088925997) box12112_19_gram610 box12112_19_gram611
private theorem box12112_19_gram609_checked : box12112_19_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram603_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram609_run box12112_19_gram609_left_eq box12112_19_gram609_right_eq box12112_19_gram610_checked box12112_19_gram611_checked

def box12112_19_gram603 : Tree 12 := .split 12 0x7285927175217285752172834253b1628132613251322130 3 6 (29065400273049) box12112_19_gram604 box12112_19_gram609
private theorem box12112_19_gram603_checked : box12112_19_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram595_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram603_run box12112_19_gram603_left_eq box12112_19_gram603_right_eq box12112_19_gram604_checked box12112_19_gram609_checked

def box12112_19_gram595 : Tree 12 := .split 0 0x0 2 3 (64298977038506) box12112_19_gram596 box12112_19_gram603
private theorem box12112_19_gram595_checked : box12112_19_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram591_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram595_run box12112_19_gram595_left_eq box12112_19_gram595_right_eq box12112_19_gram596_checked box12112_19_gram603_checked

def box12112_19_gram591 : Tree 12 := .split 0 0x0 2 8 (-138624396537689) box12112_19_gram592 box12112_19_gram595
theorem box12112_19_gram591_checked : box12112_19_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram590_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram591_run box12112_19_gram591_left_eq box12112_19_gram591_right_eq box12112_19_gram592_checked box12112_19_gram595_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
