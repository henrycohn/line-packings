module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_17_gram529_run : box12112_17_gram528_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram528_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram528_left

private def box12112_17_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram528_left 0 0 2 8 (-137985745758452) false).map Grid.toRows)
private def box12112_17_gram529_left : Option (Grid 12) := box12112_17_gram529_leftRows.map Grid.ofRows
private theorem box12112_17_gram529_left_eq : splitChild? row12112Orientation.signs box12112_17_gram528_left 0 0 2 8 (-137985745758452) false = box12112_17_gram529_left := by decide +kernel

private def box12112_17_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram528_left 0 0 2 8 (-137985745758452) true).map Grid.toRows)
private def box12112_17_gram529_right : Option (Grid 12) := box12112_17_gram529_rightRows.map Grid.ofRows
private theorem box12112_17_gram529_right_eq : splitChild? row12112Orientation.signs box12112_17_gram528_left 0 0 2 8 (-137985745758452) true = box12112_17_gram529_right := by decide +kernel

private def box12112_17_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram529_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283))).map Grid.toRows)
private def box12112_17_gram530_run0 : Option (Grid 12) := box12112_17_gram530_run0Rows.map Grid.ofRows
private theorem box12112_17_gram530_run0_eq : (box12112_17_gram529_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283)) = box12112_17_gram530_run0 := by decide +kernel

private theorem box12112_17_gram530_run : box12112_17_gram529_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283) = box12112_17_gram530_run0 :=
  box12112_17_gram530_run0_eq

private def box12112_17_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram530_run0 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram530_left : Option (Grid 12) := box12112_17_gram530_leftRows.map Grid.ofRows
private theorem box12112_17_gram530_left_eq : splitChild? row12112Orientation.signs box12112_17_gram530_run0 0 0 2 3 (64011442426672) false = box12112_17_gram530_left := by decide +kernel

private def box12112_17_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram530_run0 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram530_right : Option (Grid 12) := box12112_17_gram530_rightRows.map Grid.ofRows
private theorem box12112_17_gram530_right_eq : splitChild? row12112Orientation.signs box12112_17_gram530_run0 0 0 2 3 (64011442426672) true = box12112_17_gram530_right := by decide +kernel

private def box12112_17_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram530_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b1727132b263b372b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130))).map Grid.toRows)
private def box12112_17_gram531_run0 : Option (Grid 12) := box12112_17_gram531_run0Rows.map Grid.ofRows
private theorem box12112_17_gram531_run0_eq : (box12112_17_gram530_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b1727132b263b372b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130)) = box12112_17_gram531_run0 := by decide +kernel

private def box12112_17_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram531_run0.bind (run row12112Orientation.signs 11 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152))).map Grid.toRows)
private def box12112_17_gram531_run32 : Option (Grid 12) := box12112_17_gram531_run32Rows.map Grid.ofRows
private theorem box12112_17_gram531_run32_eq : (box12112_17_gram531_run0.bind (run row12112Orientation.signs 11 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152)) = box12112_17_gram531_run32 := by decide +kernel

private theorem box12112_17_gram531_run : box12112_17_gram530_left.bind (run row12112Orientation.signs 43 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b1727132b263b372b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130) = box12112_17_gram531_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b1727132b263b372b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130 box12112_17_gram531_run0_eq (box12112_17_gram531_run32_eq)

def box12112_17_gram531 : Tree 12 := .close 43 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a5b563b263b372b1727132b263b372b263b3727285b263b37275217285a194728391837183b2639362b16281527532653281326132513292712130
private theorem box12112_17_gram531_checked : box12112_17_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram530_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram531_run (by decide +kernel)

private def box12112_17_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram530_right.bind (run row12112Orientation.signs 14 0x21878296819692869183718393628152863281326132513292712130))).map Grid.toRows)
private def box12112_17_gram532_run0 : Option (Grid 12) := box12112_17_gram532_run0Rows.map Grid.ofRows
private theorem box12112_17_gram532_run0_eq : (box12112_17_gram530_right.bind (run row12112Orientation.signs 14 0x21878296819692869183718393628152863281326132513292712130)) = box12112_17_gram532_run0 := by decide +kernel

private theorem box12112_17_gram532_run : box12112_17_gram530_right.bind (run row12112Orientation.signs 14 0x21878296819692869183718393628152863281326132513292712130) = box12112_17_gram532_run0 :=
  box12112_17_gram532_run0_eq

def box12112_17_gram532 : Tree 12 := .close 14 0x21878296819692869183718393628152863281326132513292712130
private theorem box12112_17_gram532_checked : box12112_17_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram530_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram532_run (by decide +kernel)

def box12112_17_gram530 : Tree 12 := .split 7 0x7285752172857521728575217283 2 3 (64011442426672) box12112_17_gram531 box12112_17_gram532
private theorem box12112_17_gram530_checked : box12112_17_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram529_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram530_run box12112_17_gram530_left_eq box12112_17_gram530_right_eq box12112_17_gram531_checked box12112_17_gram532_checked

private theorem box12112_17_gram533_run : box12112_17_gram529_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram529_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram529_right

private def box12112_17_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram529_right 0 0 2 3 (64011442426672) false).map Grid.toRows)
private def box12112_17_gram533_left : Option (Grid 12) := box12112_17_gram533_leftRows.map Grid.ofRows
private theorem box12112_17_gram533_left_eq : splitChild? row12112Orientation.signs box12112_17_gram529_right 0 0 2 3 (64011442426672) false = box12112_17_gram533_left := by decide +kernel

private def box12112_17_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram529_right 0 0 2 3 (64011442426672) true).map Grid.toRows)
private def box12112_17_gram533_right : Option (Grid 12) := box12112_17_gram533_rightRows.map Grid.ofRows
private theorem box12112_17_gram533_right_eq : splitChild? row12112Orientation.signs box12112_17_gram529_right 0 0 2 3 (64011442426672) true = box12112_17_gram533_right := by decide +kernel

private def box12112_17_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram533_left.bind (run row12112Orientation.signs 10 0x7285752172857283b16286528152653251322130))).map Grid.toRows)
private def box12112_17_gram534_run0 : Option (Grid 12) := box12112_17_gram534_run0Rows.map Grid.ofRows
private theorem box12112_17_gram534_run0_eq : (box12112_17_gram533_left.bind (run row12112Orientation.signs 10 0x7285752172857283b16286528152653251322130)) = box12112_17_gram534_run0 := by decide +kernel

private theorem box12112_17_gram534_run : box12112_17_gram533_left.bind (run row12112Orientation.signs 10 0x7285752172857283b16286528152653251322130) = box12112_17_gram534_run0 :=
  box12112_17_gram534_run0_eq

private def box12112_17_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram534_run0 0 0 3 6 (28264891903790) false).map Grid.toRows)
private def box12112_17_gram534_left : Option (Grid 12) := box12112_17_gram534_leftRows.map Grid.ofRows
private theorem box12112_17_gram534_left_eq : splitChild? row12112Orientation.signs box12112_17_gram534_run0 0 0 3 6 (28264891903790) false = box12112_17_gram534_left := by decide +kernel

private def box12112_17_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram534_run0 0 0 3 6 (28264891903790) true).map Grid.toRows)
private def box12112_17_gram534_right : Option (Grid 12) := box12112_17_gram534_rightRows.map Grid.ofRows
private theorem box12112_17_gram534_right_eq : splitChild? row12112Orientation.signs box12112_17_gram534_run0 0 0 3 6 (28264891903790) true = box12112_17_gram534_right := by decide +kernel

private def box12112_17_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram534_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_17_gram535_run0 : Option (Grid 12) := box12112_17_gram535_run0Rows.map Grid.ofRows
private theorem box12112_17_gram535_run0_eq : (box12112_17_gram534_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_17_gram535_run0 := by decide +kernel

private theorem box12112_17_gram535_run : box12112_17_gram534_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_17_gram535_run0 :=
  box12112_17_gram535_run0_eq

private def box12112_17_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram535_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram535_left : Option (Grid 12) := box12112_17_gram535_leftRows.map Grid.ofRows
private theorem box12112_17_gram535_left_eq : splitChild? row12112Orientation.signs box12112_17_gram535_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram535_left := by decide +kernel

private def box12112_17_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram535_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram535_right : Option (Grid 12) := box12112_17_gram535_rightRows.map Grid.ofRows
private theorem box12112_17_gram535_right_eq : splitChild? row12112Orientation.signs box12112_17_gram535_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram535_right := by decide +kernel

private def box12112_17_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram535_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b1a5b563b263b372b172b132b321b1a5a1949183b563b263b372936292717285b263b3727532713272859183b263b3729362753272859271752172857283718381528132))).map Grid.toRows)
private def box12112_17_gram536_run0 : Option (Grid 12) := box12112_17_gram536_run0Rows.map Grid.ofRows
private theorem box12112_17_gram536_run0_eq : (box12112_17_gram535_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b1a5b563b263b372b172b132b321b1a5a1949183b563b263b372936292717285b263b3727532713272859183b263b3729362753272859271752172857283718381528132)) = box12112_17_gram536_run0 := by decide +kernel

private def box12112_17_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram536_run0.bind (run row12112Orientation.signs 12 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b1a5b563))).map Grid.toRows)
private def box12112_17_gram536_run32 : Option (Grid 12) := box12112_17_gram536_run32Rows.map Grid.ofRows
private theorem box12112_17_gram536_run32_eq : (box12112_17_gram536_run0.bind (run row12112Orientation.signs 12 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b1a5b563)) = box12112_17_gram536_run32 := by decide +kernel

private theorem box12112_17_gram536_run : box12112_17_gram535_left.bind (run row12112Orientation.signs 44 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b1a5b563b263b372b172b132b321b1a5a1949183b563b263b372936292717285b263b3727532713272859183b263b3729362753272859271752172857283718381528132) = box12112_17_gram536_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b1a5b563b263b372b172b132b321b1a5a1949183b563b263b372936292717285b263b3727532713272859183b263b3729362753272859271752172857283718381528132 box12112_17_gram536_run0_eq (box12112_17_gram536_run32_eq)

def box12112_17_gram536 : Tree 12 := .close 44 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b1a5b563b263b372b172b132b321b1a5a1949183b563b263b372936292717285b263b3727532713272859183b263b3729362753272859271752172857283718381528132
private theorem box12112_17_gram536_checked : box12112_17_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram535_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram536_run (by decide +kernel)

private def box12112_17_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram535_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b3726532713251325386b276a19476837283918286328132))).map Grid.toRows)
private def box12112_17_gram537_run0 : Option (Grid 12) := box12112_17_gram537_run0Rows.map Grid.ofRows
private theorem box12112_17_gram537_run0_eq : (box12112_17_gram535_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b3726532713251325386b276a19476837283918286328132)) = box12112_17_gram537_run0 := by decide +kernel

private theorem box12112_17_gram537_run : box12112_17_gram535_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b3726532713251325386b276a19476837283918286328132) = box12112_17_gram537_run0 :=
  box12112_17_gram537_run0_eq

def box12112_17_gram537 : Tree 12 := .close 16 0x21b7b1a5b563b263b3726532713251325386b276a19476837283918286328132
private theorem box12112_17_gram537_checked : box12112_17_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram535_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram537_run (by decide +kernel)

def box12112_17_gram535 : Tree 12 := .split 1 0xb263 2 8 (-126464569001376) box12112_17_gram536 box12112_17_gram537
private theorem box12112_17_gram535_checked : box12112_17_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram534_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram535_run box12112_17_gram535_left_eq box12112_17_gram535_right_eq box12112_17_gram536_checked box12112_17_gram537_checked

private def box12112_17_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram534_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372728575637683b26386526532))).map Grid.toRows)
private def box12112_17_gram538_run0 : Option (Grid 12) := box12112_17_gram538_run0Rows.map Grid.ofRows
private theorem box12112_17_gram538_run0_eq : (box12112_17_gram534_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372728575637683b26386526532)) = box12112_17_gram538_run0 := by decide +kernel

private theorem box12112_17_gram538_run : box12112_17_gram534_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b263b372728575637683b26386526532) = box12112_17_gram538_run0 :=
  box12112_17_gram538_run0_eq

private def box12112_17_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram538_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram538_left : Option (Grid 12) := box12112_17_gram538_leftRows.map Grid.ofRows
private theorem box12112_17_gram538_left_eq : splitChild? row12112Orientation.signs box12112_17_gram538_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram538_left := by decide +kernel

private def box12112_17_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram538_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram538_right : Option (Grid 12) := box12112_17_gram538_rightRows.map Grid.ofRows
private theorem box12112_17_gram538_right_eq : splitChild? row12112Orientation.signs box12112_17_gram538_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram538_right := by decide +kernel

private def box12112_17_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram538_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b372b17293627532b132713292717285b263b37275327283b263b3728132))).map Grid.toRows)
private def box12112_17_gram539_run0 : Option (Grid 12) := box12112_17_gram539_run0Rows.map Grid.ofRows
private theorem box12112_17_gram539_run0_eq : (box12112_17_gram538_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b372b17293627532b132713292717285b263b37275327283b263b3728132)) = box12112_17_gram539_run0 := by decide +kernel

private def box12112_17_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram539_run0.bind (run row12112Orientation.signs 5 0xb1a2a152a2b1a25151ba))).map Grid.toRows)
private def box12112_17_gram539_run32 : Option (Grid 12) := box12112_17_gram539_run32Rows.map Grid.ofRows
private theorem box12112_17_gram539_run32_eq : (box12112_17_gram539_run0.bind (run row12112Orientation.signs 5 0xb1a2a152a2b1a25151ba)) = box12112_17_gram539_run32 := by decide +kernel

private theorem box12112_17_gram539_run : box12112_17_gram538_left.bind (run row12112Orientation.signs 37 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b372b17293627532b132713292717285b263b37275327283b263b3728132) = box12112_17_gram539_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b372b17293627532b132713292717285b263b37275327283b263b3728132 box12112_17_gram539_run0_eq (box12112_17_gram539_run32_eq)

def box12112_17_gram539 : Tree 12 := .close 37 0xb1a2a152a2b1a25151bab1a5a1949183b563b263b3729362a152b132a2b19271b1a57285a1949183b563b263b372b17293627532b132713292717285b263b37275327283b263b3728132
private theorem box12112_17_gram539_checked : box12112_17_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram538_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram539_run (by decide +kernel)

private def box12112_17_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram538_right.bind (run row12112Orientation.signs 19 0xb1a5b563b372b1726532b13271325132b3875386a1947283b873b863b2639182b37286328132))).map Grid.toRows)
private def box12112_17_gram540_run0 : Option (Grid 12) := box12112_17_gram540_run0Rows.map Grid.ofRows
private theorem box12112_17_gram540_run0_eq : (box12112_17_gram538_right.bind (run row12112Orientation.signs 19 0xb1a5b563b372b1726532b13271325132b3875386a1947283b873b863b2639182b37286328132)) = box12112_17_gram540_run0 := by decide +kernel

private theorem box12112_17_gram540_run : box12112_17_gram538_right.bind (run row12112Orientation.signs 19 0xb1a5b563b372b1726532b13271325132b3875386a1947283b873b863b2639182b37286328132) = box12112_17_gram540_run0 :=
  box12112_17_gram540_run0_eq

def box12112_17_gram540 : Tree 12 := .close 19 0xb1a5b563b372b1726532b13271325132b3875386a1947283b873b863b2639182b37286328132
private theorem box12112_17_gram540_checked : box12112_17_gram540.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram538_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram540_run (by decide +kernel)

def box12112_17_gram538 : Tree 12 := .split 14 0xb263b372b263b372b263b372b263b372728575637683b26386526532 2 8 (-126464569001376) box12112_17_gram539 box12112_17_gram540
private theorem box12112_17_gram538_checked : box12112_17_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram534_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram538_run box12112_17_gram538_left_eq box12112_17_gram538_right_eq box12112_17_gram539_checked box12112_17_gram540_checked

def box12112_17_gram534 : Tree 12 := .split 10 0x7285752172857283b16286528152653251322130 3 6 (28264891903790) box12112_17_gram535 box12112_17_gram538
private theorem box12112_17_gram534_checked : box12112_17_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram533_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram534_run box12112_17_gram534_left_eq box12112_17_gram534_right_eq box12112_17_gram535_checked box12112_17_gram538_checked

private def box12112_17_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram533_right.bind (run row12112Orientation.signs 12 0x7285927175217285752172834253b1628132613251322130))).map Grid.toRows)
private def box12112_17_gram541_run0 : Option (Grid 12) := box12112_17_gram541_run0Rows.map Grid.ofRows
private theorem box12112_17_gram541_run0_eq : (box12112_17_gram533_right.bind (run row12112Orientation.signs 12 0x7285927175217285752172834253b1628132613251322130)) = box12112_17_gram541_run0 := by decide +kernel

private theorem box12112_17_gram541_run : box12112_17_gram533_right.bind (run row12112Orientation.signs 12 0x7285927175217285752172834253b1628132613251322130) = box12112_17_gram541_run0 :=
  box12112_17_gram541_run0_eq

private def box12112_17_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram541_run0 0 0 3 6 (28264891903790) false).map Grid.toRows)
private def box12112_17_gram541_left : Option (Grid 12) := box12112_17_gram541_leftRows.map Grid.ofRows
private theorem box12112_17_gram541_left_eq : splitChild? row12112Orientation.signs box12112_17_gram541_run0 0 0 3 6 (28264891903790) false = box12112_17_gram541_left := by decide +kernel

private def box12112_17_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram541_run0 0 0 3 6 (28264891903790) true).map Grid.toRows)
private def box12112_17_gram541_right : Option (Grid 12) := box12112_17_gram541_rightRows.map Grid.ofRows
private theorem box12112_17_gram541_right_eq : splitChild? row12112Orientation.signs box12112_17_gram541_run0 0 0 3 6 (28264891903790) true = box12112_17_gram541_right := by decide +kernel

private def box12112_17_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram541_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032))).map Grid.toRows)
private def box12112_17_gram542_run0 : Option (Grid 12) := box12112_17_gram542_run0Rows.map Grid.ofRows
private theorem box12112_17_gram542_run0_eq : (box12112_17_gram541_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032)) = box12112_17_gram542_run0 := by decide +kernel

private theorem box12112_17_gram542_run : box12112_17_gram541_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032) = box12112_17_gram542_run0 :=
  box12112_17_gram542_run0_eq

private def box12112_17_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram542_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram542_left : Option (Grid 12) := box12112_17_gram542_leftRows.map Grid.ofRows
private theorem box12112_17_gram542_left_eq : splitChild? row12112Orientation.signs box12112_17_gram542_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram542_left := by decide +kernel

private def box12112_17_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram542_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram542_right : Option (Grid 12) := box12112_17_gram542_rightRows.map Grid.ofRows
private theorem box12112_17_gram542_right_eq : splitChild? row12112Orientation.signs box12112_17_gram542_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram542_right := by decide +kernel

private def box12112_17_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram542_left.bind (run row12112Orientation.signs 18 0x619464838491439186909086819391838692936290629271928672837183815286328132))).map Grid.toRows)
private def box12112_17_gram543_run0 : Option (Grid 12) := box12112_17_gram543_run0Rows.map Grid.ofRows
private theorem box12112_17_gram543_run0_eq : (box12112_17_gram542_left.bind (run row12112Orientation.signs 18 0x619464838491439186909086819391838692936290629271928672837183815286328132)) = box12112_17_gram543_run0 := by decide +kernel

private theorem box12112_17_gram543_run : box12112_17_gram542_left.bind (run row12112Orientation.signs 18 0x619464838491439186909086819391838692936290629271928672837183815286328132) = box12112_17_gram543_run0 :=
  box12112_17_gram543_run0_eq

def box12112_17_gram543 : Tree 12 := .close 18 0x619464838491439186909086819391838692936290629271928672837183815286328132
private theorem box12112_17_gram543_checked : box12112_17_gram543.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram542_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram543_run (by decide +kernel)

private def box12112_17_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram542_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372b263b37272859183b26390717521718381528132))).map Grid.toRows)
private def box12112_17_gram544_run0 : Option (Grid 12) := box12112_17_gram544_run0Rows.map Grid.ofRows
private theorem box12112_17_gram544_run0_eq : (box12112_17_gram542_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372b263b37272859183b26390717521718381528132)) = box12112_17_gram544_run0 := by decide +kernel

private theorem box12112_17_gram544_run : box12112_17_gram542_right.bind (run row12112Orientation.signs 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372b263b37272859183b26390717521718381528132) = box12112_17_gram544_run0 :=
  box12112_17_gram544_run0_eq

private def box12112_17_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram544_run0 0 0 2 3 (70884353133169) false).map Grid.toRows)
private def box12112_17_gram544_left : Option (Grid 12) := box12112_17_gram544_leftRows.map Grid.ofRows
private theorem box12112_17_gram544_left_eq : splitChild? row12112Orientation.signs box12112_17_gram544_run0 0 0 2 3 (70884353133169) false = box12112_17_gram544_left := by decide +kernel

private def box12112_17_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram544_run0 0 0 2 3 (70884353133169) true).map Grid.toRows)
private def box12112_17_gram544_right : Option (Grid 12) := box12112_17_gram544_rightRows.map Grid.ofRows
private theorem box12112_17_gram544_right_eq : splitChild? row12112Orientation.signs box12112_17_gram544_run0 0 0 2 3 (70884353133169) true = box12112_17_gram544_right := by decide +kernel

private def box12112_17_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram544_left.bind (run row12112Orientation.signs 14 0xb273b263b372b321b1a57283b563b2635382b372b172653251322130))).map Grid.toRows)
private def box12112_17_gram545_run0 : Option (Grid 12) := box12112_17_gram545_run0Rows.map Grid.ofRows
private theorem box12112_17_gram545_run0_eq : (box12112_17_gram544_left.bind (run row12112Orientation.signs 14 0xb273b263b372b321b1a57283b563b2635382b372b172653251322130)) = box12112_17_gram545_run0 := by decide +kernel

private theorem box12112_17_gram545_run : box12112_17_gram544_left.bind (run row12112Orientation.signs 14 0xb273b263b372b321b1a57283b563b2635382b372b172653251322130) = box12112_17_gram545_run0 :=
  box12112_17_gram545_run0_eq

def box12112_17_gram545 : Tree 12 := .close 14 0xb273b263b372b321b1a57283b563b2635382b372b172653251322130
private theorem box12112_17_gram545_checked : box12112_17_gram545.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram544_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram545_run (by decide +kernel)

private def box12112_17_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram544_right.bind (run row12112Orientation.signs 24 0x916464916481869064808163806384919071869091837183706393629062815286327632813261325132603292712130))).map Grid.toRows)
private def box12112_17_gram546_run0 : Option (Grid 12) := box12112_17_gram546_run0Rows.map Grid.ofRows
private theorem box12112_17_gram546_run0_eq : (box12112_17_gram544_right.bind (run row12112Orientation.signs 24 0x916464916481869064808163806384919071869091837183706393629062815286327632813261325132603292712130)) = box12112_17_gram546_run0 := by decide +kernel

private theorem box12112_17_gram546_run : box12112_17_gram544_right.bind (run row12112Orientation.signs 24 0x916464916481869064808163806384919071869091837183706393629062815286327632813261325132603292712130) = box12112_17_gram546_run0 :=
  box12112_17_gram546_run0_eq

def box12112_17_gram546 : Tree 12 := .close 24 0x916464916481869064808163806384919071869091837183706393629062815286327632813261325132603292712130
private theorem box12112_17_gram546_checked : box12112_17_gram546.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram544_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram546_run (by decide +kernel)

def box12112_17_gram544 : Tree 12 := .split 30 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3724031b263b3724391b263b372b263b37272859183b26390717521718381528132 2 3 (70884353133169) box12112_17_gram545 box12112_17_gram546
private theorem box12112_17_gram544_checked : box12112_17_gram544.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram542_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram544_run box12112_17_gram544_left_eq box12112_17_gram544_right_eq box12112_17_gram545_checked box12112_17_gram546_checked

def box12112_17_gram542 : Tree 12 := .split 12 0x869090717063a19476839183867393629062863261326032 2 8 (-126464569001376) box12112_17_gram543 box12112_17_gram544
private theorem box12112_17_gram542_checked : box12112_17_gram542.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram541_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram542_run box12112_17_gram542_left_eq box12112_17_gram542_right_eq box12112_17_gram543_checked box12112_17_gram544_checked

private def box12112_17_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram541_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393629062865265326032))).map Grid.toRows)
private def box12112_17_gram547_run0 : Option (Grid 12) := box12112_17_gram547_run0Rows.map Grid.ofRows
private theorem box12112_17_gram547_run0_eq : (box12112_17_gram541_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393629062865265326032)) = box12112_17_gram547_run0 := by decide +kernel

private theorem box12112_17_gram547_run : box12112_17_gram541_right.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393629062865265326032) = box12112_17_gram547_run0 :=
  box12112_17_gram547_run0_eq

private def box12112_17_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram547_run0 0 0 2 8 (-126464569001376) false).map Grid.toRows)
private def box12112_17_gram547_left : Option (Grid 12) := box12112_17_gram547_leftRows.map Grid.ofRows
private theorem box12112_17_gram547_left_eq : splitChild? row12112Orientation.signs box12112_17_gram547_run0 0 0 2 8 (-126464569001376) false = box12112_17_gram547_left := by decide +kernel

private def box12112_17_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram547_run0 0 0 2 8 (-126464569001376) true).map Grid.toRows)
private def box12112_17_gram547_right : Option (Grid 12) := box12112_17_gram547_rightRows.map Grid.ofRows
private theorem box12112_17_gram547_right_eq : splitChild? row12112Orientation.signs box12112_17_gram547_run0 0 0 2 8 (-126464569001376) true = box12112_17_gram547_right := by decide +kernel

private def box12112_17_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram547_left.bind (run row12112Orientation.signs 32 0xb251b541b241b421421054ba51ba42969286b1a4b563b372b172a152b432a2b14031869064304210b1a5b563b263b372b1724391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132))).map Grid.toRows)
private def box12112_17_gram548_run0 : Option (Grid 12) := box12112_17_gram548_run0Rows.map Grid.ofRows
private theorem box12112_17_gram548_run0_eq : (box12112_17_gram547_left.bind (run row12112Orientation.signs 32 0xb251b541b241b421421054ba51ba42969286b1a4b563b372b172a152b432a2b14031869064304210b1a5b563b263b372b1724391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132)) = box12112_17_gram548_run0 := by decide +kernel

private def box12112_17_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram548_run0.bind (run row12112Orientation.signs 15 0xb251b541b241b421421054ba51ba42969286b1a4b563b372b172a152b432))).map Grid.toRows)
private def box12112_17_gram548_run32 : Option (Grid 12) := box12112_17_gram548_run32Rows.map Grid.ofRows
private theorem box12112_17_gram548_run32_eq : (box12112_17_gram548_run0.bind (run row12112Orientation.signs 15 0xb251b541b241b421421054ba51ba42969286b1a4b563b372b172a152b432)) = box12112_17_gram548_run32 := by decide +kernel

private theorem box12112_17_gram548_run : box12112_17_gram547_left.bind (run row12112Orientation.signs 47 0xb251b541b241b421421054ba51ba42969286b1a4b563b372b172a152b432a2b14031869064304210b1a5b563b263b372b1724391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132) = box12112_17_gram548_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb251b541b241b421421054ba51ba42969286b1a4b563b372b172a152b432a2b14031869064304210b1a5b563b263b372b1724391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132 box12112_17_gram548_run0_eq (box12112_17_gram548_run32_eq)

def box12112_17_gram548 : Tree 12 := .close 47 0xb251b541b241b421421054ba51ba42969286b1a4b563b372b172a152b432a2b14031869064304210b1a5b563b263b372b1724391907140317285b2637063b37293624391927175217285a1947683728391837183b263b372815286328132
private theorem box12112_17_gram548_checked : box12112_17_gram548.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram547_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram548_run (by decide +kernel)

private def box12112_17_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram547_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3727285b263b372752172859183718381528132))).map Grid.toRows)
private def box12112_17_gram549_run0 : Option (Grid 12) := box12112_17_gram549_run0Rows.map Grid.ofRows
private theorem box12112_17_gram549_run0_eq : (box12112_17_gram547_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3727285b263b372752172859183718381528132)) = box12112_17_gram549_run0 := by decide +kernel

private theorem box12112_17_gram549_run : box12112_17_gram547_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b3727285b263b372752172859183718381528132) = box12112_17_gram549_run0 :=
  box12112_17_gram549_run0_eq

private def box12112_17_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram549_run0 0 0 2 3 (70884353133169) false).map Grid.toRows)
private def box12112_17_gram549_left : Option (Grid 12) := box12112_17_gram549_leftRows.map Grid.ofRows
private theorem box12112_17_gram549_left_eq : splitChild? row12112Orientation.signs box12112_17_gram549_run0 0 0 2 3 (70884353133169) false = box12112_17_gram549_left := by decide +kernel

private def box12112_17_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram549_run0 0 0 2 3 (70884353133169) true).map Grid.toRows)
private def box12112_17_gram549_right : Option (Grid 12) := box12112_17_gram549_rightRows.map Grid.ofRows
private theorem box12112_17_gram549_right_eq : splitChild? row12112Orientation.signs box12112_17_gram549_run0 0 0 2 3 (70884353133169) true = box12112_17_gram549_right := by decide +kernel

private def box12112_17_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram549_left.bind (run row12112Orientation.signs 17 0x81528132513251bab1a5a1949183b5635382b372b172936281526532713251322130))).map Grid.toRows)
private def box12112_17_gram550_run0 : Option (Grid 12) := box12112_17_gram550_run0Rows.map Grid.ofRows
private theorem box12112_17_gram550_run0_eq : (box12112_17_gram549_left.bind (run row12112Orientation.signs 17 0x81528132513251bab1a5a1949183b5635382b372b172936281526532713251322130)) = box12112_17_gram550_run0 := by decide +kernel

private theorem box12112_17_gram550_run : box12112_17_gram549_left.bind (run row12112Orientation.signs 17 0x81528132513251bab1a5a1949183b5635382b372b172936281526532713251322130) = box12112_17_gram550_run0 :=
  box12112_17_gram550_run0_eq

def box12112_17_gram550 : Tree 12 := .close 17 0x81528132513251bab1a5a1949183b5635382b372b172936281526532713251322130
private theorem box12112_17_gram550_checked : box12112_17_gram550.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram549_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram550_run (by decide +kernel)

private def box12112_17_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram549_right.bind (run row12112Orientation.signs 32 0x9183817371b2b142b43242b14251b321432154ba42a5b1a5a194b563b263a982b372b172b432a2b1439192715461a251b3214210b1a57285a194728391837183b563b2634253b372b1729362815265328132713261325132927175212130))).map Grid.toRows)
private def box12112_17_gram551_run0 : Option (Grid 12) := box12112_17_gram551_run0Rows.map Grid.ofRows
private theorem box12112_17_gram551_run0_eq : (box12112_17_gram549_right.bind (run row12112Orientation.signs 32 0x9183817371b2b142b43242b14251b321432154ba42a5b1a5a194b563b263a982b372b172b432a2b1439192715461a251b3214210b1a57285a194728391837183b563b2634253b372b1729362815265328132713261325132927175212130)) = box12112_17_gram551_run0 := by decide +kernel

private def box12112_17_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram551_run0.bind (run row12112Orientation.signs 15 0x9183817371b2b142b43242b14251b321432154ba42a5b1a5a194b563b263))).map Grid.toRows)
private def box12112_17_gram551_run32 : Option (Grid 12) := box12112_17_gram551_run32Rows.map Grid.ofRows
private theorem box12112_17_gram551_run32_eq : (box12112_17_gram551_run0.bind (run row12112Orientation.signs 15 0x9183817371b2b142b43242b14251b321432154ba42a5b1a5a194b563b263)) = box12112_17_gram551_run32 := by decide +kernel

private theorem box12112_17_gram551_run : box12112_17_gram549_right.bind (run row12112Orientation.signs 47 0x9183817371b2b142b43242b14251b321432154ba42a5b1a5a194b563b263a982b372b172b432a2b1439192715461a251b3214210b1a57285a194728391837183b563b2634253b372b1729362815265328132713261325132927175212130) = box12112_17_gram551_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x9183817371b2b142b43242b14251b321432154ba42a5b1a5a194b563b263a982b372b172b432a2b1439192715461a251b3214210b1a57285a194728391837183b563b2634253b372b1729362815265328132713261325132927175212130 box12112_17_gram551_run0_eq (box12112_17_gram551_run32_eq)

def box12112_17_gram551 : Tree 12 := .close 47 0x9183817371b2b142b43242b14251b321432154ba42a5b1a5a194b563b263a982b372b172b432a2b1439192715461a251b3214210b1a57285a194728391837183b563b2634253b372b1729362815265328132713261325132927175212130
private theorem box12112_17_gram551_checked : box12112_17_gram551.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram549_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram551_run (by decide +kernel)

def box12112_17_gram549 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b3727285b263b372752172859183718381528132 2 3 (70884353133169) box12112_17_gram550 box12112_17_gram551
private theorem box12112_17_gram549_checked : box12112_17_gram549.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram547_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram549_run box12112_17_gram549_left_eq box12112_17_gram549_right_eq box12112_17_gram550_checked box12112_17_gram551_checked

def box12112_17_gram547 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393629062865265326032 2 8 (-126464569001376) box12112_17_gram548 box12112_17_gram549
private theorem box12112_17_gram547_checked : box12112_17_gram547.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram541_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram547_run box12112_17_gram547_left_eq box12112_17_gram547_right_eq box12112_17_gram548_checked box12112_17_gram549_checked

def box12112_17_gram541 : Tree 12 := .split 12 0x7285927175217285752172834253b1628132613251322130 3 6 (28264891903790) box12112_17_gram542 box12112_17_gram547
private theorem box12112_17_gram541_checked : box12112_17_gram541.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram533_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram541_run box12112_17_gram541_left_eq box12112_17_gram541_right_eq box12112_17_gram542_checked box12112_17_gram547_checked

def box12112_17_gram533 : Tree 12 := .split 0 0x0 2 3 (64011442426672) box12112_17_gram534 box12112_17_gram541
private theorem box12112_17_gram533_checked : box12112_17_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram529_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram533_run box12112_17_gram533_left_eq box12112_17_gram533_right_eq box12112_17_gram534_checked box12112_17_gram541_checked

def box12112_17_gram529 : Tree 12 := .split 0 0x0 2 8 (-137985745758452) box12112_17_gram530 box12112_17_gram533
theorem box12112_17_gram529_checked : box12112_17_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram528_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram529_run box12112_17_gram529_left_eq box12112_17_gram529_right_eq box12112_17_gram530_checked box12112_17_gram533_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
