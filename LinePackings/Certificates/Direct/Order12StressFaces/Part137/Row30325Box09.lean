module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30325_9_start : Option (Grid 12) := box30325_9_startRows.map Grid.ofRows
private theorem box30325_9_start_eq : (some (angleStart row30325Pattern row30325Cuts (207112806300908, 207482242207841))) = box30325_9_start := by decide +kernel

private def box30325_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_start.bind (run row30325Orientation.signs 5 0xb37691b4706365823260))).map Grid.toRows)
private def box30325_9_gram0_run0 : Option (Grid 12) := box30325_9_gram0_run0Rows.map Grid.ofRows
private theorem box30325_9_gram0_run0_eq : (box30325_9_start.bind (run row30325Orientation.signs 5 0xb37691b4706365823260)) = box30325_9_gram0_run0 := by decide +kernel

private theorem box30325_9_gram0_run : box30325_9_start.bind (run row30325Orientation.signs 5 0xb37691b4706365823260) = box30325_9_gram0_run0 :=
  box30325_9_gram0_run0_eq

private def box30325_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram0_run0 0 0 10 11 (117528569079968) false).map Grid.toRows)
private def box30325_9_gram0_left : Option (Grid 12) := box30325_9_gram0_leftRows.map Grid.ofRows
private theorem box30325_9_gram0_left_eq : splitChild? row30325Orientation.signs box30325_9_gram0_run0 0 0 10 11 (117528569079968) false = box30325_9_gram0_left := by decide +kernel

private def box30325_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram0_run0 0 0 10 11 (117528569079968) true).map Grid.toRows)
private def box30325_9_gram0_right : Option (Grid 12) := box30325_9_gram0_rightRows.map Grid.ofRows
private theorem box30325_9_gram0_right_eq : splitChild? row30325Orientation.signs box30325_9_gram0_run0 0 0 10 11 (117528569079968) true = box30325_9_gram0_right := by decide +kernel

private def box30325_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram0_left.bind (run row30325Orientation.signs 2 0xa1b5b2a5))).map Grid.toRows)
private def box30325_9_gram1_run0 : Option (Grid 12) := box30325_9_gram1_run0Rows.map Grid.ofRows
private theorem box30325_9_gram1_run0_eq : (box30325_9_gram0_left.bind (run row30325Orientation.signs 2 0xa1b5b2a5)) = box30325_9_gram1_run0 := by decide +kernel

private theorem box30325_9_gram1_run : box30325_9_gram0_left.bind (run row30325Orientation.signs 2 0xa1b5b2a5) = box30325_9_gram1_run0 :=
  box30325_9_gram1_run0_eq

private def box30325_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram1_run0 0 0 6 10 (-107043413018149) false).map Grid.toRows)
private def box30325_9_gram1_left : Option (Grid 12) := box30325_9_gram1_leftRows.map Grid.ofRows
private theorem box30325_9_gram1_left_eq : splitChild? row30325Orientation.signs box30325_9_gram1_run0 0 0 6 10 (-107043413018149) false = box30325_9_gram1_left := by decide +kernel

private def box30325_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram1_run0 0 0 6 10 (-107043413018149) true).map Grid.toRows)
private def box30325_9_gram1_right : Option (Grid 12) := box30325_9_gram1_rightRows.map Grid.ofRows
private theorem box30325_9_gram1_right_eq : splitChild? row30325Orientation.signs box30325_9_gram1_run0 0 0 6 10 (-107043413018149) true = box30325_9_gram1_right := by decide +kernel

private def box30325_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram1_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_9_gram2_run0 : Option (Grid 12) := box30325_9_gram2_run0Rows.map Grid.ofRows
private theorem box30325_9_gram2_run0_eq : (box30325_9_gram1_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_9_gram2_run0 := by decide +kernel

private theorem box30325_9_gram2_run : box30325_9_gram1_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_9_gram2_run0 :=
  box30325_9_gram2_run0_eq

def box30325_9_gram2 : Tree 12 := .close 1 0xa296
private theorem box30325_9_gram2_checked : box30325_9_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box30325_9_gram2_run (by decide +kernel)

private theorem box30325_9_gram3_run : box30325_9_gram1_right.bind (run row30325Orientation.signs 0 0x0) = box30325_9_gram1_right :=
  run_from_zero row30325Orientation.signs 0 box30325_9_gram1_right

private def box30325_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram1_right 0 0 10 11 (72551732516032) false).map Grid.toRows)
private def box30325_9_gram3_left : Option (Grid 12) := box30325_9_gram3_leftRows.map Grid.ofRows
private theorem box30325_9_gram3_left_eq : splitChild? row30325Orientation.signs box30325_9_gram1_right 0 0 10 11 (72551732516032) false = box30325_9_gram3_left := by decide +kernel

private def box30325_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram1_right 0 0 10 11 (72551732516032) true).map Grid.toRows)
private def box30325_9_gram3_right : Option (Grid 12) := box30325_9_gram3_rightRows.map Grid.ofRows
private theorem box30325_9_gram3_right_eq : splitChild? row30325Orientation.signs box30325_9_gram1_right 0 0 10 11 (72551732516032) true = box30325_9_gram3_right := by decide +kernel

private def box30325_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram3_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9))).map Grid.toRows)
private def box30325_9_gram4_run0 : Option (Grid 12) := box30325_9_gram4_run0Rows.map Grid.ofRows
private theorem box30325_9_gram4_run0_eq : (box30325_9_gram3_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9)) = box30325_9_gram4_run0 := by decide +kernel

private theorem box30325_9_gram4_run : box30325_9_gram3_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9) = box30325_9_gram4_run0 :=
  box30325_9_gram4_run0_eq

def box30325_9_gram4 : Tree 12 := .close 3 0xa941a4b9a1b9
private theorem box30325_9_gram4_checked : box30325_9_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box30325_9_gram4_run (by decide +kernel)

private def box30325_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram3_right.bind (run row30325Orientation.signs 4 0x61a971a575baa1b9))).map Grid.toRows)
private def box30325_9_gram5_run0 : Option (Grid 12) := box30325_9_gram5_run0Rows.map Grid.ofRows
private theorem box30325_9_gram5_run0_eq : (box30325_9_gram3_right.bind (run row30325Orientation.signs 4 0x61a971a575baa1b9)) = box30325_9_gram5_run0 := by decide +kernel

private theorem box30325_9_gram5_run : box30325_9_gram3_right.bind (run row30325Orientation.signs 4 0x61a971a575baa1b9) = box30325_9_gram5_run0 :=
  box30325_9_gram5_run0_eq

private def box30325_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram5_run0 0 0 6 10 (-65180409940032) false).map Grid.toRows)
private def box30325_9_gram5_left : Option (Grid 12) := box30325_9_gram5_leftRows.map Grid.ofRows
private theorem box30325_9_gram5_left_eq : splitChild? row30325Orientation.signs box30325_9_gram5_run0 0 0 6 10 (-65180409940032) false = box30325_9_gram5_left := by decide +kernel

private def box30325_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram5_run0 0 0 6 10 (-65180409940032) true).map Grid.toRows)
private def box30325_9_gram5_right : Option (Grid 12) := box30325_9_gram5_rightRows.map Grid.ofRows
private theorem box30325_9_gram5_right_eq : splitChild? row30325Orientation.signs box30325_9_gram5_run0 0 0 6 10 (-65180409940032) true = box30325_9_gram5_right := by decide +kernel

private def box30325_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram5_left.bind (run row30325Orientation.signs 32 0x107661736073716370636152603265b1637170613120321071b932a8a8b76197219787b697a6a37631766152603276a997b171633120321021b9a896317672b598626152b29121b9b2a692a672a665a2))).map Grid.toRows)
private def box30325_9_gram6_run0 : Option (Grid 12) := box30325_9_gram6_run0Rows.map Grid.ofRows
private theorem box30325_9_gram6_run0_eq : (box30325_9_gram5_left.bind (run row30325Orientation.signs 32 0x107661736073716370636152603265b1637170613120321071b932a8a8b76197219787b697a6a37631766152603276a997b171633120321021b9a896317672b598626152b29121b9b2a692a672a665a2)) = box30325_9_gram6_run0 := by decide +kernel

private def box30325_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram6_run0.bind (run row30325Orientation.signs 8 0x107661736073716370636152603265b1))).map Grid.toRows)
private def box30325_9_gram6_run32 : Option (Grid 12) := box30325_9_gram6_run32Rows.map Grid.ofRows
private theorem box30325_9_gram6_run32_eq : (box30325_9_gram6_run0.bind (run row30325Orientation.signs 8 0x107661736073716370636152603265b1)) = box30325_9_gram6_run32 := by decide +kernel

private theorem box30325_9_gram6_run : box30325_9_gram5_left.bind (run row30325Orientation.signs 40 0x107661736073716370636152603265b1637170613120321071b932a8a8b76197219787b697a6a37631766152603276a997b171633120321021b9a896317672b598626152b29121b9b2a692a672a665a2) = box30325_9_gram6_run32 :=
  run_from_eq row30325Orientation.signs 32 8 0x107661736073716370636152603265b1637170613120321071b932a8a8b76197219787b697a6a37631766152603276a997b171633120321021b9a896317672b598626152b29121b9b2a692a672a665a2 box30325_9_gram6_run0_eq (box30325_9_gram6_run32_eq)

def box30325_9_gram6 : Tree 12 := .close 40 0x107661736073716370636152603265b1637170613120321071b932a8a8b76197219787b697a6a37631766152603276a997b171633120321021b9a896317672b598626152b29121b9b2a692a672a665a2
private theorem box30325_9_gram6_checked : box30325_9_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box30325_9_gram6_run (by decide +kernel)

private def box30325_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram5_right.bind (run row30325Orientation.signs 3 0x97a692a6a376))).map Grid.toRows)
private def box30325_9_gram7_run0 : Option (Grid 12) := box30325_9_gram7_run0Rows.map Grid.ofRows
private theorem box30325_9_gram7_run0_eq : (box30325_9_gram5_right.bind (run row30325Orientation.signs 3 0x97a692a6a376)) = box30325_9_gram7_run0 := by decide +kernel

private theorem box30325_9_gram7_run : box30325_9_gram5_right.bind (run row30325Orientation.signs 3 0x97a692a6a376) = box30325_9_gram7_run0 :=
  box30325_9_gram7_run0_eq

private def box30325_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram7_run0 0 0 10 11 (95040150798000) false).map Grid.toRows)
private def box30325_9_gram7_left : Option (Grid 12) := box30325_9_gram7_leftRows.map Grid.ofRows
private theorem box30325_9_gram7_left_eq : splitChild? row30325Orientation.signs box30325_9_gram7_run0 0 0 10 11 (95040150798000) false = box30325_9_gram7_left := by decide +kernel

private def box30325_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram7_run0 0 0 10 11 (95040150798000) true).map Grid.toRows)
private def box30325_9_gram7_right : Option (Grid 12) := box30325_9_gram7_rightRows.map Grid.ofRows
private theorem box30325_9_gram7_right_eq : splitChild? row30325Orientation.signs box30325_9_gram7_run0 0 0 10 11 (95040150798000) true = box30325_9_gram7_right := by decide +kernel

private def box30325_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram7_left.bind (run row30325Orientation.signs 5 0x94baa4b9b4a9a491a1b9))).map Grid.toRows)
private def box30325_9_gram8_run0 : Option (Grid 12) := box30325_9_gram8_run0Rows.map Grid.ofRows
private theorem box30325_9_gram8_run0_eq : (box30325_9_gram7_left.bind (run row30325Orientation.signs 5 0x94baa4b9b4a9a491a1b9)) = box30325_9_gram8_run0 := by decide +kernel

private theorem box30325_9_gram8_run : box30325_9_gram7_left.bind (run row30325Orientation.signs 5 0x94baa4b9b4a9a491a1b9) = box30325_9_gram8_run0 :=
  box30325_9_gram8_run0_eq

def box30325_9_gram8 : Tree 12 := .close 5 0x94baa4b9b4a9a491a1b9
private theorem box30325_9_gram8_checked : box30325_9_gram8.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box30325_9_gram8_run (by decide +kernel)

private def box30325_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram7_right.bind (run row30325Orientation.signs 32 0x312031b732a62176a2b5b1a571a5a19595a37263a1637163538293726172936297b15391b2917291927121303120321021b961a9a1b731b795a793a7b2a771a572637163615297b1213031203210a1b731b732a665a371633120a3b753b7b3a632a672b571a5615275baa1b921b9a3b7b3a6b2a6))).map Grid.toRows)
private def box30325_9_gram9_run0 : Option (Grid 12) := box30325_9_gram9_run0Rows.map Grid.ofRows
private theorem box30325_9_gram9_run0_eq : (box30325_9_gram7_right.bind (run row30325Orientation.signs 32 0x312031b732a62176a2b5b1a571a5a19595a37263a1637163538293726172936297b15391b2917291927121303120321021b961a9a1b731b795a793a7b2a771a572637163615297b1213031203210a1b731b732a665a371633120a3b753b7b3a632a672b571a5615275baa1b921b9a3b7b3a6b2a6)) = box30325_9_gram9_run0 := by decide +kernel

private def box30325_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram9_run0.bind (run row30325Orientation.signs 26 0x312031b732a62176a2b5b1a571a5a19595a37263a1637163538293726172936297b15391b2917291927121303120321021b961a9))).map Grid.toRows)
private def box30325_9_gram9_run32 : Option (Grid 12) := box30325_9_gram9_run32Rows.map Grid.ofRows
private theorem box30325_9_gram9_run32_eq : (box30325_9_gram9_run0.bind (run row30325Orientation.signs 26 0x312031b732a62176a2b5b1a571a5a19595a37263a1637163538293726172936297b15391b2917291927121303120321021b961a9)) = box30325_9_gram9_run32 := by decide +kernel

private theorem box30325_9_gram9_run : box30325_9_gram7_right.bind (run row30325Orientation.signs 58 0x312031b732a62176a2b5b1a571a5a19595a37263a1637163538293726172936297b15391b2917291927121303120321021b961a9a1b731b795a793a7b2a771a572637163615297b1213031203210a1b731b732a665a371633120a3b753b7b3a632a672b571a5615275baa1b921b9a3b7b3a6b2a6) = box30325_9_gram9_run32 :=
  run_from_eq row30325Orientation.signs 32 26 0x312031b732a62176a2b5b1a571a5a19595a37263a1637163538293726172936297b15391b2917291927121303120321021b961a9a1b731b795a793a7b2a771a572637163615297b1213031203210a1b731b732a665a371633120a3b753b7b3a632a672b571a5615275baa1b921b9a3b7b3a6b2a6 box30325_9_gram9_run0_eq (box30325_9_gram9_run32_eq)

def box30325_9_gram9 : Tree 12 := .close 58 0x312031b732a62176a2b5b1a571a5a19595a37263a1637163538293726172936297b15391b2917291927121303120321021b961a9a1b731b795a793a7b2a771a572637163615297b1213031203210a1b731b732a665a371633120a3b753b7b3a632a672b571a5615275baa1b921b9a3b7b3a6b2a6
private theorem box30325_9_gram9_checked : box30325_9_gram9.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box30325_9_gram9_run (by decide +kernel)

def box30325_9_gram7 : Tree 12 := .split 3 0x97a692a6a376 10 11 (95040150798000) box30325_9_gram8 box30325_9_gram9
private theorem box30325_9_gram7_checked : box30325_9_gram7.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box30325_9_gram7_run box30325_9_gram7_left_eq box30325_9_gram7_right_eq box30325_9_gram8_checked box30325_9_gram9_checked

def box30325_9_gram5 : Tree 12 := .split 4 0x61a971a575baa1b9 6 10 (-65180409940032) box30325_9_gram6 box30325_9_gram7
private theorem box30325_9_gram5_checked : box30325_9_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box30325_9_gram5_run box30325_9_gram5_left_eq box30325_9_gram5_right_eq box30325_9_gram6_checked box30325_9_gram7_checked

def box30325_9_gram3 : Tree 12 := .split 0 0x0 10 11 (72551732516032) box30325_9_gram4 box30325_9_gram5
private theorem box30325_9_gram3_checked : box30325_9_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30325_9_gram3_run box30325_9_gram3_left_eq box30325_9_gram3_right_eq box30325_9_gram4_checked box30325_9_gram5_checked

def box30325_9_gram1 : Tree 12 := .split 2 0xa1b5b2a5 6 10 (-107043413018149) box30325_9_gram2 box30325_9_gram3
private theorem box30325_9_gram1_checked : box30325_9_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30325_9_gram1_run box30325_9_gram1_left_eq box30325_9_gram1_right_eq box30325_9_gram2_checked box30325_9_gram3_checked

private def box30325_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram0_right.bind (run row30325Orientation.signs 2 0xa6b9b3a7))).map Grid.toRows)
private def box30325_9_gram10_run0 : Option (Grid 12) := box30325_9_gram10_run0Rows.map Grid.ofRows
private theorem box30325_9_gram10_run0_eq : (box30325_9_gram0_right.bind (run row30325Orientation.signs 2 0xa6b9b3a7)) = box30325_9_gram10_run0 := by decide +kernel

private theorem box30325_9_gram10_run : box30325_9_gram0_right.bind (run row30325Orientation.signs 2 0xa6b9b3a7) = box30325_9_gram10_run0 :=
  box30325_9_gram10_run0_eq

private def box30325_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram10_run0 0 0 6 10 (-77096513922737) false).map Grid.toRows)
private def box30325_9_gram10_left : Option (Grid 12) := box30325_9_gram10_leftRows.map Grid.ofRows
private theorem box30325_9_gram10_left_eq : splitChild? row30325Orientation.signs box30325_9_gram10_run0 0 0 6 10 (-77096513922737) false = box30325_9_gram10_left := by decide +kernel

private def box30325_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram10_run0 0 0 6 10 (-77096513922737) true).map Grid.toRows)
private def box30325_9_gram10_right : Option (Grid 12) := box30325_9_gram10_rightRows.map Grid.ofRows
private theorem box30325_9_gram10_right_eq : splitChild? row30325Orientation.signs box30325_9_gram10_run0 0 0 6 10 (-77096513922737) true = box30325_9_gram10_right := by decide +kernel

private def box30325_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram10_left.bind (run row30325Orientation.signs 32 0xb1977196917671a561759184716398a297a28152a832a13271303120321075ba31b921b961a932a8a3b792a69376a2b572b5a1b5819498a297a2ba62a862b391312075ba31b921b992a6a8969376a2b598a297a2ba62615275a692a6a2b572b565b2658275ba21b9a8b682b675a6b2a692a672a6ba86a862))).map Grid.toRows)
private def box30325_9_gram11_run0 : Option (Grid 12) := box30325_9_gram11_run0Rows.map Grid.ofRows
private theorem box30325_9_gram11_run0_eq : (box30325_9_gram10_left.bind (run row30325Orientation.signs 32 0xb1977196917671a561759184716398a297a28152a832a13271303120321075ba31b921b961a932a8a3b792a69376a2b572b5a1b5819498a297a2ba62a862b391312075ba31b921b992a6a8969376a2b598a297a2ba62615275a692a6a2b572b565b2658275ba21b9a8b682b675a6b2a692a672a6ba86a862)) = box30325_9_gram11_run0 := by decide +kernel

private def box30325_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram11_run0.bind (run row30325Orientation.signs 28 0xb1977196917671a561759184716398a297a28152a832a13271303120321075ba31b921b961a932a8a3b792a69376a2b572b5a1b5819498a2))).map Grid.toRows)
private def box30325_9_gram11_run32 : Option (Grid 12) := box30325_9_gram11_run32Rows.map Grid.ofRows
private theorem box30325_9_gram11_run32_eq : (box30325_9_gram11_run0.bind (run row30325Orientation.signs 28 0xb1977196917671a561759184716398a297a28152a832a13271303120321075ba31b921b961a932a8a3b792a69376a2b572b5a1b5819498a2)) = box30325_9_gram11_run32 := by decide +kernel

private theorem box30325_9_gram11_run : box30325_9_gram10_left.bind (run row30325Orientation.signs 60 0xb1977196917671a561759184716398a297a28152a832a13271303120321075ba31b921b961a932a8a3b792a69376a2b572b5a1b5819498a297a2ba62a862b391312075ba31b921b992a6a8969376a2b598a297a2ba62615275a692a6a2b572b565b2658275ba21b9a8b682b675a6b2a692a672a6ba86a862) = box30325_9_gram11_run32 :=
  run_from_eq row30325Orientation.signs 32 28 0xb1977196917671a561759184716398a297a28152a832a13271303120321075ba31b921b961a932a8a3b792a69376a2b572b5a1b5819498a297a2ba62a862b391312075ba31b921b992a6a8969376a2b598a297a2ba62615275a692a6a2b572b565b2658275ba21b9a8b682b675a6b2a692a672a6ba86a862 box30325_9_gram11_run0_eq (box30325_9_gram11_run32_eq)

def box30325_9_gram11 : Tree 12 := .close 60 0xb1977196917671a561759184716398a297a28152a832a13271303120321075ba31b921b961a932a8a3b792a69376a2b572b5a1b5819498a297a2ba62a862b391312075ba31b921b992a6a8969376a2b598a297a2ba62615275a692a6a2b572b565b2658275ba21b9a8b682b675a6b2a692a672a6ba86a862
private theorem box30325_9_gram11_checked : box30325_9_gram11.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box30325_9_gram11_run (by decide +kernel)

private theorem box30325_9_gram12_run : box30325_9_gram10_right.bind (run row30325Orientation.signs 0 0x0) = box30325_9_gram10_right :=
  run_from_zero row30325Orientation.signs 0 box30325_9_gram10_right

private def box30325_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram10_right 0 0 10 11 (162505405643904) false).map Grid.toRows)
private def box30325_9_gram12_left : Option (Grid 12) := box30325_9_gram12_leftRows.map Grid.ofRows
private theorem box30325_9_gram12_left_eq : splitChild? row30325Orientation.signs box30325_9_gram10_right 0 0 10 11 (162505405643904) false = box30325_9_gram12_left := by decide +kernel

private def box30325_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram10_right 0 0 10 11 (162505405643904) true).map Grid.toRows)
private def box30325_9_gram12_right : Option (Grid 12) := box30325_9_gram12_rightRows.map Grid.ofRows
private theorem box30325_9_gram12_right_eq : splitChild? row30325Orientation.signs box30325_9_gram10_right 0 0 10 11 (162505405643904) true = box30325_9_gram12_right := by decide +kernel

private def box30325_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram12_left.bind (run row30325Orientation.signs 1 0x75ba))).map Grid.toRows)
private def box30325_9_gram13_run0 : Option (Grid 12) := box30325_9_gram13_run0Rows.map Grid.ofRows
private theorem box30325_9_gram13_run0_eq : (box30325_9_gram12_left.bind (run row30325Orientation.signs 1 0x75ba)) = box30325_9_gram13_run0 := by decide +kernel

private theorem box30325_9_gram13_run : box30325_9_gram12_left.bind (run row30325Orientation.signs 1 0x75ba) = box30325_9_gram13_run0 :=
  box30325_9_gram13_run0_eq

private def box30325_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram13_run0 0 0 6 10 (-50206960392326) false).map Grid.toRows)
private def box30325_9_gram13_left : Option (Grid 12) := box30325_9_gram13_leftRows.map Grid.ofRows
private theorem box30325_9_gram13_left_eq : splitChild? row30325Orientation.signs box30325_9_gram13_run0 0 0 6 10 (-50206960392326) false = box30325_9_gram13_left := by decide +kernel

private def box30325_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram13_run0 0 0 6 10 (-50206960392326) true).map Grid.toRows)
private def box30325_9_gram13_right : Option (Grid 12) := box30325_9_gram13_rightRows.map Grid.ofRows
private theorem box30325_9_gram13_right_eq : splitChild? row30325Orientation.signs box30325_9_gram13_run0 0 0 6 10 (-50206960392326) true = box30325_9_gram13_right := by decide +kernel

private def box30325_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram13_left.bind (run row30325Orientation.signs 24 0xb197b1a571a571636152a13271303120321031b921b992a632a69376a2b5312021b961a965a797a693a6b2a692a6a376))).map Grid.toRows)
private def box30325_9_gram14_run0 : Option (Grid 12) := box30325_9_gram14_run0Rows.map Grid.ofRows
private theorem box30325_9_gram14_run0_eq : (box30325_9_gram13_left.bind (run row30325Orientation.signs 24 0xb197b1a571a571636152a13271303120321031b921b992a632a69376a2b5312021b961a965a797a693a6b2a692a6a376)) = box30325_9_gram14_run0 := by decide +kernel

private theorem box30325_9_gram14_run : box30325_9_gram13_left.bind (run row30325Orientation.signs 24 0xb197b1a571a571636152a13271303120321031b921b992a632a69376a2b5312021b961a965a797a693a6b2a692a6a376) = box30325_9_gram14_run0 :=
  box30325_9_gram14_run0_eq

def box30325_9_gram14 : Tree 12 := .close 24 0xb197b1a571a571636152a13271303120321031b921b992a632a69376a2b5312021b961a965a797a693a6b2a692a6a376
private theorem box30325_9_gram14_checked : box30325_9_gram14.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box30325_9_gram14_run (by decide +kernel)

private def box30325_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram13_right.bind (run row30325Orientation.signs 32 0xb1a7b1a571a5a19591b47163615295b165b1312021b961a9a1b7b1a591b4a1b7b1a571a5a163716361527130312021b961a965a37063603253a7b2a692a632a6a376))).map Grid.toRows)
private def box30325_9_gram15_run0 : Option (Grid 12) := box30325_9_gram15_run0Rows.map Grid.ofRows
private theorem box30325_9_gram15_run0_eq : (box30325_9_gram13_right.bind (run row30325Orientation.signs 32 0xb1a7b1a571a5a19591b47163615295b165b1312021b961a9a1b7b1a591b4a1b7b1a571a5a163716361527130312021b961a965a37063603253a7b2a692a632a6a376)) = box30325_9_gram15_run0 := by decide +kernel

private def box30325_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram15_run0.bind (run row30325Orientation.signs 1 0xb1a7))).map Grid.toRows)
private def box30325_9_gram15_run32 : Option (Grid 12) := box30325_9_gram15_run32Rows.map Grid.ofRows
private theorem box30325_9_gram15_run32_eq : (box30325_9_gram15_run0.bind (run row30325Orientation.signs 1 0xb1a7)) = box30325_9_gram15_run32 := by decide +kernel

private theorem box30325_9_gram15_run : box30325_9_gram13_right.bind (run row30325Orientation.signs 33 0xb1a7b1a571a5a19591b47163615295b165b1312021b961a9a1b7b1a591b4a1b7b1a571a5a163716361527130312021b961a965a37063603253a7b2a692a632a6a376) = box30325_9_gram15_run32 :=
  run_from_eq row30325Orientation.signs 32 1 0xb1a7b1a571a5a19591b47163615295b165b1312021b961a9a1b7b1a591b4a1b7b1a571a5a163716361527130312021b961a965a37063603253a7b2a692a632a6a376 box30325_9_gram15_run0_eq (box30325_9_gram15_run32_eq)

def box30325_9_gram15 : Tree 12 := .close 33 0xb1a7b1a571a5a19591b47163615295b165b1312021b961a9a1b7b1a591b4a1b7b1a571a5a163716361527130312021b961a965a37063603253a7b2a692a632a6a376
private theorem box30325_9_gram15_checked : box30325_9_gram15.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box30325_9_gram15_run (by decide +kernel)

def box30325_9_gram13 : Tree 12 := .split 1 0x75ba 6 10 (-50206960392326) box30325_9_gram14 box30325_9_gram15
private theorem box30325_9_gram13_checked : box30325_9_gram13.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box30325_9_gram13_run box30325_9_gram13_left_eq box30325_9_gram13_right_eq box30325_9_gram14_checked box30325_9_gram15_checked

private theorem box30325_9_gram16_run : box30325_9_gram12_right.bind (run row30325Orientation.signs 0 0x0) = box30325_9_gram12_right :=
  run_from_zero row30325Orientation.signs 0 box30325_9_gram12_right

private def box30325_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram12_right 0 0 6 10 (-47351474653386) false).map Grid.toRows)
private def box30325_9_gram16_left : Option (Grid 12) := box30325_9_gram16_leftRows.map Grid.ofRows
private theorem box30325_9_gram16_left_eq : splitChild? row30325Orientation.signs box30325_9_gram12_right 0 0 6 10 (-47351474653386) false = box30325_9_gram16_left := by decide +kernel

private def box30325_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_9_gram12_right 0 0 6 10 (-47351474653386) true).map Grid.toRows)
private def box30325_9_gram16_right : Option (Grid 12) := box30325_9_gram16_rightRows.map Grid.ofRows
private theorem box30325_9_gram16_right_eq : splitChild? row30325Orientation.signs box30325_9_gram12_right 0 0 6 10 (-47351474653386) true = box30325_9_gram16_right := by decide +kernel

private def box30325_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram16_left.bind (run row30325Orientation.signs 1 0xb0a6))).map Grid.toRows)
private def box30325_9_gram17_run0 : Option (Grid 12) := box30325_9_gram17_run0Rows.map Grid.ofRows
private theorem box30325_9_gram17_run0_eq : (box30325_9_gram16_left.bind (run row30325Orientation.signs 1 0xb0a6)) = box30325_9_gram17_run0 := by decide +kernel

private theorem box30325_9_gram17_run : box30325_9_gram16_left.bind (run row30325Orientation.signs 1 0xb0a6) = box30325_9_gram17_run0 :=
  box30325_9_gram17_run0_eq

def box30325_9_gram17 : Tree 12 := .close 1 0xb0a6
private theorem box30325_9_gram17_checked : box30325_9_gram17.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box30325_9_gram17_run (by decide +kernel)

private def box30325_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_9_gram16_right.bind (run row30325Orientation.signs 14 0xb931932121303120321031b921b9b3a7b9a693a6b2a692a632a6a376))).map Grid.toRows)
private def box30325_9_gram18_run0 : Option (Grid 12) := box30325_9_gram18_run0Rows.map Grid.ofRows
private theorem box30325_9_gram18_run0_eq : (box30325_9_gram16_right.bind (run row30325Orientation.signs 14 0xb931932121303120321031b921b9b3a7b9a693a6b2a692a632a6a376)) = box30325_9_gram18_run0 := by decide +kernel

private theorem box30325_9_gram18_run : box30325_9_gram16_right.bind (run row30325Orientation.signs 14 0xb931932121303120321031b921b9b3a7b9a693a6b2a692a632a6a376) = box30325_9_gram18_run0 :=
  box30325_9_gram18_run0_eq

def box30325_9_gram18 : Tree 12 := .close 14 0xb931932121303120321031b921b9b3a7b9a693a6b2a692a632a6a376
private theorem box30325_9_gram18_checked : box30325_9_gram18.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box30325_9_gram18_run (by decide +kernel)

def box30325_9_gram16 : Tree 12 := .split 0 0x0 6 10 (-47351474653386) box30325_9_gram17 box30325_9_gram18
private theorem box30325_9_gram16_checked : box30325_9_gram16.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box30325_9_gram16_run box30325_9_gram16_left_eq box30325_9_gram16_right_eq box30325_9_gram17_checked box30325_9_gram18_checked

def box30325_9_gram12 : Tree 12 := .split 0 0x0 10 11 (162505405643904) box30325_9_gram13 box30325_9_gram16
private theorem box30325_9_gram12_checked : box30325_9_gram12.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box30325_9_gram12_run box30325_9_gram12_left_eq box30325_9_gram12_right_eq box30325_9_gram13_checked box30325_9_gram16_checked

def box30325_9_gram10 : Tree 12 := .split 2 0xa6b9b3a7 6 10 (-77096513922737) box30325_9_gram11 box30325_9_gram12
private theorem box30325_9_gram10_checked : box30325_9_gram10.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_9_gram10_run box30325_9_gram10_left_eq box30325_9_gram10_right_eq box30325_9_gram11_checked box30325_9_gram12_checked

def box30325_9_gram0 : Tree 12 := .split 5 0xb37691b4706365823260 10 11 (117528569079968) box30325_9_gram1 box30325_9_gram10
private theorem box30325_9_gram0_checked : box30325_9_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_9_start = true :=
  Tree.checkToFrom_split_eq box30325_9_gram0_run box30325_9_gram0_left_eq box30325_9_gram0_right_eq box30325_9_gram1_checked box30325_9_gram10_checked

def box30325_9 : CoherenceTree 12 := .box box30325_9_gram0

theorem box30325_9_checked : box30325_9.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30325_9_gram0)
    box30325_9_start_eq box30325_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
