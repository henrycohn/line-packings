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
private def box12112_15_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram472_right.bind (run row12112Orientation.signs 2 0x75637683))).map Grid.toRows)
private def box12112_15_gram496_run0 : Option (Grid 12) := box12112_15_gram496_run0Rows.map Grid.ofRows
private theorem box12112_15_gram496_run0_eq : (box12112_15_gram472_right.bind (run row12112Orientation.signs 2 0x75637683)) = box12112_15_gram496_run0 := by decide +kernel

private theorem box12112_15_gram496_run : box12112_15_gram472_right.bind (run row12112Orientation.signs 2 0x75637683) = box12112_15_gram496_run0 :=
  box12112_15_gram496_run0_eq

private def box12112_15_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram496_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram496_left : Option (Grid 12) := box12112_15_gram496_leftRows.map Grid.ofRows
private theorem box12112_15_gram496_left_eq : splitChild? row12112Orientation.signs box12112_15_gram496_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram496_left := by decide +kernel

private def box12112_15_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram496_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram496_right : Option (Grid 12) := box12112_15_gram496_rightRows.map Grid.ofRows
private theorem box12112_15_gram496_right_eq : splitChild? row12112Orientation.signs box12112_15_gram496_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram496_right := by decide +kernel

private def box12112_15_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram496_left.bind (run row12112Orientation.signs 26 0xb263b372b162b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521728575217285752172857521a2857283))).map Grid.toRows)
private def box12112_15_gram497_run0 : Option (Grid 12) := box12112_15_gram497_run0Rows.map Grid.ofRows
private theorem box12112_15_gram497_run0_eq : (box12112_15_gram496_left.bind (run row12112Orientation.signs 26 0xb263b372b162b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521728575217285752172857521a2857283)) = box12112_15_gram497_run0 := by decide +kernel

private theorem box12112_15_gram497_run : box12112_15_gram496_left.bind (run row12112Orientation.signs 26 0xb263b372b162b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521728575217285752172857521a2857283) = box12112_15_gram497_run0 :=
  box12112_15_gram497_run0_eq

private def box12112_15_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram497_run0 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram497_left : Option (Grid 12) := box12112_15_gram497_leftRows.map Grid.ofRows
private theorem box12112_15_gram497_left_eq : splitChild? row12112Orientation.signs box12112_15_gram497_run0 0 0 2 3 (63717362443012) false = box12112_15_gram497_left := by decide +kernel

private def box12112_15_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram497_run0 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram497_right : Option (Grid 12) := box12112_15_gram497_rightRows.map Grid.ofRows
private theorem box12112_15_gram497_right_eq : splitChild? row12112Orientation.signs box12112_15_gram497_run0 0 0 2 3 (63717362443012) true = box12112_15_gram497_right := by decide +kernel

private def box12112_15_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram497_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b1729172a152a2b1b321b1a57285a194b563b263b372b1729172713275217285b263b372752172857283b263b3727532653251322130))).map Grid.toRows)
private def box12112_15_gram498_run0 : Option (Grid 12) := box12112_15_gram498_run0Rows.map Grid.ofRows
private theorem box12112_15_gram498_run0_eq : (box12112_15_gram497_left.bind (run row12112Orientation.signs 32 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b1729172a152a2b1b321b1a57285a194b563b263b372b1729172713275217285b263b372752172857283b263b3727532653251322130)) = box12112_15_gram498_run0 := by decide +kernel

private def box12112_15_gram498_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram498_run0.bind (run row12112Orientation.signs 5 0xb1a2a152a2b1a25151ba))).map Grid.toRows)
private def box12112_15_gram498_run32 : Option (Grid 12) := box12112_15_gram498_run32Rows.map Grid.ofRows
private theorem box12112_15_gram498_run32_eq : (box12112_15_gram498_run0.bind (run row12112Orientation.signs 5 0xb1a2a152a2b1a25151ba)) = box12112_15_gram498_run32 := by decide +kernel

private theorem box12112_15_gram498_run : box12112_15_gram497_left.bind (run row12112Orientation.signs 37 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b1729172a152a2b1b321b1a57285a194b563b263b372b1729172713275217285b263b372752172857283b263b3727532653251322130) = box12112_15_gram498_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b1729172a152a2b1b321b1a57285a194b563b263b372b1729172713275217285b263b372752172857283b263b3727532653251322130 box12112_15_gram498_run0_eq (box12112_15_gram498_run32_eq)

def box12112_15_gram498 : Tree 12 := .close 37 0xb1a2a152a2b1a25151bab1a5a194b563b263b372b1729172a152a2b1b321b1a57285a194b563b263b372b1729172713275217285b263b372752172857283b263b3727532653251322130
private theorem box12112_15_gram498_checked : box12112_15_gram498.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram497_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram498_run (by decide +kernel)

private def box12112_15_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram497_right.bind (run row12112Orientation.signs 32 0x51baa1b6b1a5a194b563a653b372b172a172a6325132a941a321a3b7a38772859183b2635382b372a172936281329271a2518231a72175217285a194728391837183b263b372936281527532653281326132513292712130))).map Grid.toRows)
private def box12112_15_gram499_run0 : Option (Grid 12) := box12112_15_gram499_run0Rows.map Grid.ofRows
private theorem box12112_15_gram499_run0_eq : (box12112_15_gram497_right.bind (run row12112Orientation.signs 32 0x51baa1b6b1a5a194b563a653b372b172a172a6325132a941a321a3b7a38772859183b2635382b372a172936281329271a2518231a72175217285a194728391837183b263b372936281527532653281326132513292712130)) = box12112_15_gram499_run0 := by decide +kernel

private def box12112_15_gram499_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram499_run0.bind (run row12112Orientation.signs 12 0x51baa1b6b1a5a194b563a653b372b172a172a6325132a941))).map Grid.toRows)
private def box12112_15_gram499_run32 : Option (Grid 12) := box12112_15_gram499_run32Rows.map Grid.ofRows
private theorem box12112_15_gram499_run32_eq : (box12112_15_gram499_run0.bind (run row12112Orientation.signs 12 0x51baa1b6b1a5a194b563a653b372b172a172a6325132a941)) = box12112_15_gram499_run32 := by decide +kernel

private theorem box12112_15_gram499_run : box12112_15_gram497_right.bind (run row12112Orientation.signs 44 0x51baa1b6b1a5a194b563a653b372b172a172a6325132a941a321a3b7a38772859183b2635382b372a172936281329271a2518231a72175217285a194728391837183b263b372936281527532653281326132513292712130) = box12112_15_gram499_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x51baa1b6b1a5a194b563a653b372b172a172a6325132a941a321a3b7a38772859183b2635382b372a172936281329271a2518231a72175217285a194728391837183b263b372936281527532653281326132513292712130 box12112_15_gram499_run0_eq (box12112_15_gram499_run32_eq)

def box12112_15_gram499 : Tree 12 := .close 44 0x51baa1b6b1a5a194b563a653b372b172a172a6325132a941a321a3b7a38772859183b2635382b372a172936281329271a2518231a72175217285a194728391837183b263b372936281527532653281326132513292712130
private theorem box12112_15_gram499_checked : box12112_15_gram499.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram497_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram499_run (by decide +kernel)

def box12112_15_gram497 : Tree 12 := .split 26 0xb263b372b162b263b372b263b372b263b372b263b372b263b372b263b3727285b2637521728575217285752172857521a2857283 2 3 (63717362443012) box12112_15_gram498 box12112_15_gram499
private theorem box12112_15_gram497_checked : box12112_15_gram497.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram496_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram497_run box12112_15_gram497_left_eq box12112_15_gram497_right_eq box12112_15_gram498_checked box12112_15_gram499_checked

private def box12112_15_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram496_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_15_gram500_run0 : Option (Grid 12) := box12112_15_gram500_run0Rows.map Grid.ofRows
private theorem box12112_15_gram500_run0_eq : (box12112_15_gram496_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_15_gram500_run0 := by decide +kernel

private theorem box12112_15_gram500_run : box12112_15_gram496_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_15_gram500_run0 :=
  box12112_15_gram500_run0_eq

private def box12112_15_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram500_run0 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram500_left : Option (Grid 12) := box12112_15_gram500_leftRows.map Grid.ofRows
private theorem box12112_15_gram500_left_eq : splitChild? row12112Orientation.signs box12112_15_gram500_run0 0 0 2 3 (63717362443012) false = box12112_15_gram500_left := by decide +kernel

private def box12112_15_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram500_run0 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram500_right : Option (Grid 12) := box12112_15_gram500_rightRows.map Grid.ofRows
private theorem box12112_15_gram500_right_eq : splitChild? row12112Orientation.signs box12112_15_gram500_run0 0 0 2 3 (63717362443012) true = box12112_15_gram500_right := by decide +kernel

private def box12112_15_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram500_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372728572837563b263b162815265326132513292712130))).map Grid.toRows)
private def box12112_15_gram501_run0 : Option (Grid 12) := box12112_15_gram501_run0Rows.map Grid.ofRows
private theorem box12112_15_gram501_run0_eq : (box12112_15_gram500_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372728572837563b263b162815265326132513292712130)) = box12112_15_gram501_run0 := by decide +kernel

private theorem box12112_15_gram501_run : box12112_15_gram500_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372728572837563b263b162815265326132513292712130) = box12112_15_gram501_run0 :=
  box12112_15_gram501_run0_eq

private def box12112_15_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram501_run0 0 0 3 6 (51371721832347) false).map Grid.toRows)
private def box12112_15_gram501_left : Option (Grid 12) := box12112_15_gram501_leftRows.map Grid.ofRows
private theorem box12112_15_gram501_left_eq : splitChild? row12112Orientation.signs box12112_15_gram501_run0 0 0 3 6 (51371721832347) false = box12112_15_gram501_left := by decide +kernel

private def box12112_15_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram501_run0 0 0 3 6 (51371721832347) true).map Grid.toRows)
private def box12112_15_gram501_right : Option (Grid 12) := box12112_15_gram501_rightRows.map Grid.ofRows
private theorem box12112_15_gram501_right_eq : splitChild? row12112Orientation.signs box12112_15_gram501_run0 0 0 3 6 (51371721832347) true = box12112_15_gram501_right := by decide +kernel

private def box12112_15_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram501_left.bind (run row12112Orientation.signs 10 0xb263b372b263b37272857563a194768391626132))).map Grid.toRows)
private def box12112_15_gram502_run0 : Option (Grid 12) := box12112_15_gram502_run0Rows.map Grid.ofRows
private theorem box12112_15_gram502_run0_eq : (box12112_15_gram501_left.bind (run row12112Orientation.signs 10 0xb263b372b263b37272857563a194768391626132)) = box12112_15_gram502_run0 := by decide +kernel

private theorem box12112_15_gram502_run : box12112_15_gram501_left.bind (run row12112Orientation.signs 10 0xb263b372b263b37272857563a194768391626132) = box12112_15_gram502_run0 :=
  box12112_15_gram502_run0_eq

private def box12112_15_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram502_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram502_left : Option (Grid 12) := box12112_15_gram502_leftRows.map Grid.ofRows
private theorem box12112_15_gram502_left_eq : splitChild? row12112Orientation.signs box12112_15_gram502_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram502_left := by decide +kernel

private def box12112_15_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram502_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram502_right : Option (Grid 12) := box12112_15_gram502_rightRows.map Grid.ofRows
private theorem box12112_15_gram502_right_eq : splitChild? row12112Orientation.signs box12112_15_gram502_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram502_right := by decide +kernel

private def box12112_15_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram502_left.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b17271327283))).map Grid.toRows)
private def box12112_15_gram503_run0 : Option (Grid 12) := box12112_15_gram503_run0Rows.map Grid.ofRows
private theorem box12112_15_gram503_run0_eq : (box12112_15_gram502_left.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b17271327283)) = box12112_15_gram503_run0 := by decide +kernel

private theorem box12112_15_gram503_run : box12112_15_gram502_left.bind (run row12112Orientation.signs 19 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b17271327283) = box12112_15_gram503_run0 :=
  box12112_15_gram503_run0_eq

def box12112_15_gram503 : Tree 12 := .close 19 0xb1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b1a5b563b263b372b17271327283
private theorem box12112_15_gram503_checked : box12112_15_gram503.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram502_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram503_run (by decide +kernel)

private def box12112_15_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram502_right.bind (run row12112Orientation.signs 10 0x21b7b1a572837183b563b26353825182b3728132))).map Grid.toRows)
private def box12112_15_gram504_run0 : Option (Grid 12) := box12112_15_gram504_run0Rows.map Grid.ofRows
private theorem box12112_15_gram504_run0_eq : (box12112_15_gram502_right.bind (run row12112Orientation.signs 10 0x21b7b1a572837183b563b26353825182b3728132)) = box12112_15_gram504_run0 := by decide +kernel

private theorem box12112_15_gram504_run : box12112_15_gram502_right.bind (run row12112Orientation.signs 10 0x21b7b1a572837183b563b26353825182b3728132) = box12112_15_gram504_run0 :=
  box12112_15_gram504_run0_eq

def box12112_15_gram504 : Tree 12 := .close 10 0x21b7b1a572837183b563b26353825182b3728132
private theorem box12112_15_gram504_checked : box12112_15_gram504.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram502_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram504_run (by decide +kernel)

def box12112_15_gram502 : Tree 12 := .split 10 0xb263b372b263b37272857563a194768391626132 2 8 (-125781897624852) box12112_15_gram503 box12112_15_gram504
private theorem box12112_15_gram502_checked : box12112_15_gram502.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram501_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram502_run box12112_15_gram502_left_eq box12112_15_gram502_right_eq box12112_15_gram503_checked box12112_15_gram504_checked

private def box12112_15_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram501_right.bind (run row12112Orientation.signs 32 0xb142b432b13242b14391425154ba51ba91b6b1a5b983b873b563b263b372b1729362a1527132a2b19271b321b1a57283b563b263b372b172b132713272857563b2637263b3727285a19476837563b263b372916265326132))).map Grid.toRows)
private def box12112_15_gram505_run0 : Option (Grid 12) := box12112_15_gram505_run0Rows.map Grid.ofRows
private theorem box12112_15_gram505_run0_eq : (box12112_15_gram501_right.bind (run row12112Orientation.signs 32 0xb142b432b13242b14391425154ba51ba91b6b1a5b983b873b563b263b372b1729362a1527132a2b19271b321b1a57283b563b263b372b172b132713272857563b2637263b3727285a19476837563b263b372916265326132)) = box12112_15_gram505_run0 := by decide +kernel

private def box12112_15_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram505_run0.bind (run row12112Orientation.signs 12 0xb142b432b13242b14391425154ba51ba91b6b1a5b983b873))).map Grid.toRows)
private def box12112_15_gram505_run32 : Option (Grid 12) := box12112_15_gram505_run32Rows.map Grid.ofRows
private theorem box12112_15_gram505_run32_eq : (box12112_15_gram505_run0.bind (run row12112Orientation.signs 12 0xb142b432b13242b14391425154ba51ba91b6b1a5b983b873)) = box12112_15_gram505_run32 := by decide +kernel

private theorem box12112_15_gram505_run : box12112_15_gram501_right.bind (run row12112Orientation.signs 44 0xb142b432b13242b14391425154ba51ba91b6b1a5b983b873b563b263b372b1729362a1527132a2b19271b321b1a57283b563b263b372b172b132713272857563b2637263b3727285a19476837563b263b372916265326132) = box12112_15_gram505_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb142b432b13242b14391425154ba51ba91b6b1a5b983b873b563b263b372b1729362a1527132a2b19271b321b1a57283b563b263b372b172b132713272857563b2637263b3727285a19476837563b263b372916265326132 box12112_15_gram505_run0_eq (box12112_15_gram505_run32_eq)

def box12112_15_gram505 : Tree 12 := .close 44 0xb142b432b13242b14391425154ba51ba91b6b1a5b983b873b563b263b372b1729362a1527132a2b19271b321b1a57283b563b263b372b172b132713272857563b2637263b3727285a19476837563b263b372916265326132
private theorem box12112_15_gram505_checked : box12112_15_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram501_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram505_run (by decide +kernel)

def box12112_15_gram501 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372728572837563b263b162815265326132513292712130 3 6 (51371721832347) box12112_15_gram502 box12112_15_gram505
private theorem box12112_15_gram501_checked : box12112_15_gram501.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram500_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram501_run box12112_15_gram501_left_eq box12112_15_gram501_right_eq box12112_15_gram502_checked box12112_15_gram505_checked

private def box12112_15_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram500_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3727285752172859271752172837183b2634253b16281528132613251322130))).map Grid.toRows)
private def box12112_15_gram506_run0 : Option (Grid 12) := box12112_15_gram506_run0Rows.map Grid.ofRows
private theorem box12112_15_gram506_run0_eq : (box12112_15_gram500_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3727285752172859271752172837183b2634253b16281528132613251322130)) = box12112_15_gram506_run0 := by decide +kernel

private theorem box12112_15_gram506_run : box12112_15_gram500_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b3727285752172859271752172837183b2634253b16281528132613251322130) = box12112_15_gram506_run0 :=
  box12112_15_gram506_run0_eq

private def box12112_15_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram506_run0 0 0 3 6 (51371721832347) false).map Grid.toRows)
private def box12112_15_gram506_left : Option (Grid 12) := box12112_15_gram506_leftRows.map Grid.ofRows
private theorem box12112_15_gram506_left_eq : splitChild? row12112Orientation.signs box12112_15_gram506_run0 0 0 3 6 (51371721832347) false = box12112_15_gram506_left := by decide +kernel

private def box12112_15_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram506_run0 0 0 3 6 (51371721832347) true).map Grid.toRows)
private def box12112_15_gram506_right : Option (Grid 12) := box12112_15_gram506_rightRows.map Grid.ofRows
private theorem box12112_15_gram506_right_eq : splitChild? row12112Orientation.signs box12112_15_gram506_run0 0 0 3 6 (51371721832347) true = box12112_15_gram506_right := by decide +kernel

private def box12112_15_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram506_left.bind (run row12112Orientation.signs 18 0x40314210b263b372b263b372936243919271b263b372b263b37293629162653261326032))).map Grid.toRows)
private def box12112_15_gram507_run0 : Option (Grid 12) := box12112_15_gram507_run0Rows.map Grid.ofRows
private theorem box12112_15_gram507_run0_eq : (box12112_15_gram506_left.bind (run row12112Orientation.signs 18 0x40314210b263b372b263b372936243919271b263b372b263b37293629162653261326032)) = box12112_15_gram507_run0 := by decide +kernel

private theorem box12112_15_gram507_run : box12112_15_gram506_left.bind (run row12112Orientation.signs 18 0x40314210b263b372b263b372936243919271b263b372b263b37293629162653261326032) = box12112_15_gram507_run0 :=
  box12112_15_gram507_run0_eq

private def box12112_15_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram507_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram507_left : Option (Grid 12) := box12112_15_gram507_leftRows.map Grid.ofRows
private theorem box12112_15_gram507_left_eq : splitChild? row12112Orientation.signs box12112_15_gram507_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram507_left := by decide +kernel

private def box12112_15_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram507_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram507_right : Option (Grid 12) := box12112_15_gram507_rightRows.map Grid.ofRows
private theorem box12112_15_gram507_right_eq : splitChild? row12112Orientation.signs box12112_15_gram507_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram507_right := by decide +kernel

private def box12112_15_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram507_left.bind (run row12112Orientation.signs 32 0xb241b421421042a5b1a4a194b263a982b372b172a152b432a2b143915461a2514031b3216430b1a57285b563b263b372b1729362a152a2b1439192717521b321b1a57285a194728391837183b563b263b372b17281528132))).map Grid.toRows)
private def box12112_15_gram508_run0 : Option (Grid 12) := box12112_15_gram508_run0Rows.map Grid.ofRows
private theorem box12112_15_gram508_run0_eq : (box12112_15_gram507_left.bind (run row12112Orientation.signs 32 0xb241b421421042a5b1a4a194b263a982b372b172a152b432a2b143915461a2514031b3216430b1a57285b563b263b372b1729362a152a2b1439192717521b321b1a57285a194728391837183b563b263b372b17281528132)) = box12112_15_gram508_run0 := by decide +kernel

private def box12112_15_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram508_run0.bind (run row12112Orientation.signs 12 0xb241b421421042a5b1a4a194b263a982b372b172a152b432))).map Grid.toRows)
private def box12112_15_gram508_run32 : Option (Grid 12) := box12112_15_gram508_run32Rows.map Grid.ofRows
private theorem box12112_15_gram508_run32_eq : (box12112_15_gram508_run0.bind (run row12112Orientation.signs 12 0xb241b421421042a5b1a4a194b263a982b372b172a152b432)) = box12112_15_gram508_run32 := by decide +kernel

private theorem box12112_15_gram508_run : box12112_15_gram507_left.bind (run row12112Orientation.signs 44 0xb241b421421042a5b1a4a194b263a982b372b172a152b432a2b143915461a2514031b3216430b1a57285b563b263b372b1729362a152a2b1439192717521b321b1a57285a194728391837183b563b263b372b17281528132) = box12112_15_gram508_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb241b421421042a5b1a4a194b263a982b372b172a152b432a2b143915461a2514031b3216430b1a57285b563b263b372b1729362a152a2b1439192717521b321b1a57285a194728391837183b563b263b372b17281528132 box12112_15_gram508_run0_eq (box12112_15_gram508_run32_eq)

def box12112_15_gram508 : Tree 12 := .close 44 0xb241b421421042a5b1a4a194b263a982b372b172a152b432a2b143915461a2514031b3216430b1a57285b563b263b372b1729362a152a2b1439192717521b321b1a57285a194728391837183b563b263b372b17281528132
private theorem box12112_15_gram508_checked : box12112_15_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram507_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram508_run (by decide +kernel)

private def box12112_15_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram507_right.bind (run row12112Orientation.signs 8 0xb263b372b263b3727285752171838152))).map Grid.toRows)
private def box12112_15_gram509_run0 : Option (Grid 12) := box12112_15_gram509_run0Rows.map Grid.ofRows
private theorem box12112_15_gram509_run0_eq : (box12112_15_gram507_right.bind (run row12112Orientation.signs 8 0xb263b372b263b3727285752171838152)) = box12112_15_gram509_run0 := by decide +kernel

private theorem box12112_15_gram509_run : box12112_15_gram507_right.bind (run row12112Orientation.signs 8 0xb263b372b263b3727285752171838152) = box12112_15_gram509_run0 :=
  box12112_15_gram509_run0_eq

private def box12112_15_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram509_run0 0 0 2 3 (70722160267994) false).map Grid.toRows)
private def box12112_15_gram509_left : Option (Grid 12) := box12112_15_gram509_leftRows.map Grid.ofRows
private theorem box12112_15_gram509_left_eq : splitChild? row12112Orientation.signs box12112_15_gram509_run0 0 0 2 3 (70722160267994) false = box12112_15_gram509_left := by decide +kernel

private def box12112_15_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram509_run0 0 0 2 3 (70722160267994) true).map Grid.toRows)
private def box12112_15_gram509_right : Option (Grid 12) := box12112_15_gram509_rightRows.map Grid.ofRows
private theorem box12112_15_gram509_right_eq : splitChild? row12112Orientation.signs box12112_15_gram509_run0 0 0 2 3 (70722160267994) true = box12112_15_gram509_right := by decide +kernel

private def box12112_15_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram509_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b372b17293626532813271322130))).map Grid.toRows)
private def box12112_15_gram510_run0 : Option (Grid 12) := box12112_15_gram510_run0Rows.map Grid.ofRows
private theorem box12112_15_gram510_run0_eq : (box12112_15_gram509_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b372b17293626532813271322130)) = box12112_15_gram510_run0 := by decide +kernel

private theorem box12112_15_gram510_run : box12112_15_gram509_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b372b17293626532813271322130) = box12112_15_gram510_run0 :=
  box12112_15_gram510_run0_eq

def box12112_15_gram510 : Tree 12 := .close 13 0xb1a5a1949183b56353825182b372b17293626532813271322130
private theorem box12112_15_gram510_checked : box12112_15_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram509_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram510_run (by decide +kernel)

private def box12112_15_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram509_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b17265328132713251322130))).map Grid.toRows)
private def box12112_15_gram511_run0 : Option (Grid 12) := box12112_15_gram511_run0Rows.map Grid.ofRows
private theorem box12112_15_gram511_run0_eq : (box12112_15_gram509_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b17265328132713251322130)) = box12112_15_gram511_run0 := by decide +kernel

private theorem box12112_15_gram511_run : box12112_15_gram509_right.bind (run row12112Orientation.signs 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b17265328132713251322130) = box12112_15_gram511_run0 :=
  box12112_15_gram511_run0_eq

def box12112_15_gram511 : Tree 12 := .close 16 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b17265328132713251322130
private theorem box12112_15_gram511_checked : box12112_15_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram509_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram511_run (by decide +kernel)

def box12112_15_gram509 : Tree 12 := .split 8 0xb263b372b263b3727285752171838152 2 3 (70722160267994) box12112_15_gram510 box12112_15_gram511
private theorem box12112_15_gram509_checked : box12112_15_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram507_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram509_run box12112_15_gram509_left_eq box12112_15_gram509_right_eq box12112_15_gram510_checked box12112_15_gram511_checked

def box12112_15_gram507 : Tree 12 := .split 18 0x40314210b263b372b263b372936243919271b263b372b263b37293629162653261326032 2 8 (-125781897624852) box12112_15_gram508 box12112_15_gram509
private theorem box12112_15_gram507_checked : box12112_15_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram506_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram507_run box12112_15_gram507_left_eq box12112_15_gram507_right_eq box12112_15_gram508_checked box12112_15_gram509_checked

private def box12112_15_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram506_right.bind (run row12112Orientation.signs 32 0x6541643054ba51bab1a4a152b432a2b1432142a5a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b14210b1a5b563b263b372b1724031b263b3724391b263b3725461a194b263b37293629162653261326032))).map Grid.toRows)
private def box12112_15_gram512_run0 : Option (Grid 12) := box12112_15_gram512_run0Rows.map Grid.ofRows
private theorem box12112_15_gram512_run0_eq : (box12112_15_gram506_right.bind (run row12112Orientation.signs 32 0x6541643054ba51bab1a4a152b432a2b1432142a5a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b14210b1a5b563b263b372b1724031b263b3724391b263b3725461a194b263b37293629162653261326032)) = box12112_15_gram512_run0 := by decide +kernel

private def box12112_15_gram512_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram512_run0.bind (run row12112Orientation.signs 15 0x6541643054ba51bab1a4a152b432a2b1432142a5a152a2b1b1a5b563b263))).map Grid.toRows)
private def box12112_15_gram512_run32 : Option (Grid 12) := box12112_15_gram512_run32Rows.map Grid.ofRows
private theorem box12112_15_gram512_run32_eq : (box12112_15_gram512_run0.bind (run row12112Orientation.signs 15 0x6541643054ba51bab1a4a152b432a2b1432142a5a152a2b1b1a5b563b263)) = box12112_15_gram512_run32 := by decide +kernel

private theorem box12112_15_gram512_run : box12112_15_gram506_right.bind (run row12112Orientation.signs 47 0x6541643054ba51bab1a4a152b432a2b1432142a5a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b14210b1a5b563b263b372b1724031b263b3724391b263b3725461a194b263b37293629162653261326032) = box12112_15_gram512_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x6541643054ba51bab1a4a152b432a2b1432142a5a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b14210b1a5b563b263b372b1724031b263b3724391b263b3725461a194b263b37293629162653261326032 box12112_15_gram512_run0_eq (box12112_15_gram512_run32_eq)

def box12112_15_gram512 : Tree 12 := .close 47 0x6541643054ba51bab1a4a152b432a2b1432142a5a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172a152a2b14210b1a5b563b263b372b1724031b263b3724391b263b3725461a194b263b37293629162653261326032
private theorem box12112_15_gram512_checked : box12112_15_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram506_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram512_run (by decide +kernel)

def box12112_15_gram506 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b3727285752172859271752172837183b2634253b16281528132613251322130 3 6 (51371721832347) box12112_15_gram507 box12112_15_gram512
private theorem box12112_15_gram506_checked : box12112_15_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram500_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram506_run box12112_15_gram506_left_eq box12112_15_gram506_right_eq box12112_15_gram507_checked box12112_15_gram512_checked

def box12112_15_gram500 : Tree 12 := .split 2 0x91727285 2 3 (63717362443012) box12112_15_gram501 box12112_15_gram506
private theorem box12112_15_gram500_checked : box12112_15_gram500.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram496_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram500_run box12112_15_gram500_left_eq box12112_15_gram500_right_eq box12112_15_gram501_checked box12112_15_gram506_checked

def box12112_15_gram496 : Tree 12 := .split 2 0x75637683 2 8 (-137347822306155) box12112_15_gram497 box12112_15_gram500
theorem box12112_15_gram496_checked : box12112_15_gram496.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram472_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram496_run box12112_15_gram496_left_eq box12112_15_gram496_right_eq box12112_15_gram497_checked box12112_15_gram500_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
