module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.Bounds

/-! # Gram checks for row 17156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_15_gram41_run : box17156_15_gram1_right.bind (run row17156Orientation.signs 0 0x0) = box17156_15_gram1_right :=
  run_from_zero row17156Orientation.signs 0 box17156_15_gram1_right

private def box17156_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram1_right 0 0 1 6 (-148724307947864) false).map Grid.toRows)
private def box17156_15_gram41_left : Option (Grid 12) := box17156_15_gram41_leftRows.map Grid.ofRows
private theorem box17156_15_gram41_left_eq : splitChild? row17156Orientation.signs box17156_15_gram1_right 0 0 1 6 (-148724307947864) false = box17156_15_gram41_left := by decide +kernel

private def box17156_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram1_right 0 0 1 6 (-148724307947864) true).map Grid.toRows)
private def box17156_15_gram41_right : Option (Grid 12) := box17156_15_gram41_rightRows.map Grid.ofRows
private theorem box17156_15_gram41_right_eq : splitChild? row17156Orientation.signs box17156_15_gram1_right 0 0 1 6 (-148724307947864) true = box17156_15_gram41_right := by decide +kernel

private def box17156_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram41_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_15_gram42_run0 : Option (Grid 12) := box17156_15_gram42_run0Rows.map Grid.ofRows
private theorem box17156_15_gram42_run0_eq : (box17156_15_gram41_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_15_gram42_run0 := by decide +kernel

private theorem box17156_15_gram42_run : box17156_15_gram41_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_15_gram42_run0 :=
  box17156_15_gram42_run0_eq

def box17156_15_gram42 : Tree 12 := .close 1 0x6021
private theorem box17156_15_gram42_checked : box17156_15_gram42.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram42_run (by decide +kernel)

private theorem box17156_15_gram43_run : box17156_15_gram41_right.bind (run row17156Orientation.signs 0 0x0) = box17156_15_gram41_right :=
  run_from_zero row17156Orientation.signs 0 box17156_15_gram41_right

private def box17156_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram41_right 0 0 1 2 (94447898902482) false).map Grid.toRows)
private def box17156_15_gram43_left : Option (Grid 12) := box17156_15_gram43_leftRows.map Grid.ofRows
private theorem box17156_15_gram43_left_eq : splitChild? row17156Orientation.signs box17156_15_gram41_right 0 0 1 2 (94447898902482) false = box17156_15_gram43_left := by decide +kernel

private def box17156_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram41_right 0 0 1 2 (94447898902482) true).map Grid.toRows)
private def box17156_15_gram43_right : Option (Grid 12) := box17156_15_gram43_rightRows.map Grid.ofRows
private theorem box17156_15_gram43_right_eq : splitChild? row17156Orientation.signs box17156_15_gram41_right 0 0 1 2 (94447898902482) true = box17156_15_gram43_right := by decide +kernel

private def box17156_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram43_left.bind (run row17156Orientation.signs 8 0x71647432736271625132632143213210))).map Grid.toRows)
private def box17156_15_gram44_run0 : Option (Grid 12) := box17156_15_gram44_run0Rows.map Grid.ofRows
private theorem box17156_15_gram44_run0_eq : (box17156_15_gram43_left.bind (run row17156Orientation.signs 8 0x71647432736271625132632143213210)) = box17156_15_gram44_run0 := by decide +kernel

private theorem box17156_15_gram44_run : box17156_15_gram43_left.bind (run row17156Orientation.signs 8 0x71647432736271625132632143213210) = box17156_15_gram44_run0 :=
  box17156_15_gram44_run0_eq

private def box17156_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram44_run0 0 0 1 6 (-135225339280515) false).map Grid.toRows)
private def box17156_15_gram44_left : Option (Grid 12) := box17156_15_gram44_leftRows.map Grid.ofRows
private theorem box17156_15_gram44_left_eq : splitChild? row17156Orientation.signs box17156_15_gram44_run0 0 0 1 6 (-135225339280515) false = box17156_15_gram44_left := by decide +kernel

private def box17156_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram44_run0 0 0 1 6 (-135225339280515) true).map Grid.toRows)
private def box17156_15_gram44_right : Option (Grid 12) := box17156_15_gram44_rightRows.map Grid.ofRows
private theorem box17156_15_gram44_right_eq : splitChild? row17156Orientation.signs box17156_15_gram44_run0 0 0 1 6 (-135225339280515) true = box17156_15_gram44_right := by decide +kernel

private def box17156_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram44_left.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_15_gram45_run0 : Option (Grid 12) := box17156_15_gram45_run0Rows.map Grid.ofRows
private theorem box17156_15_gram45_run0_eq : (box17156_15_gram44_left.bind (run row17156Orientation.signs 1 0x6021)) = box17156_15_gram45_run0 := by decide +kernel

private theorem box17156_15_gram45_run : box17156_15_gram44_left.bind (run row17156Orientation.signs 1 0x6021) = box17156_15_gram45_run0 :=
  box17156_15_gram45_run0_eq

def box17156_15_gram45 : Tree 12 := .close 1 0x6021
private theorem box17156_15_gram45_checked : box17156_15_gram45.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram44_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram45_run (by decide +kernel)

private def box17156_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram44_right.bind (run row17156Orientation.signs 32 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5b975a1b4b2a4ba848693a983b263916384a263728762b162b132813287a18671a5718571a2718271a32173b9b7a8b3a882b5b975a1b4b2a4ba848693b26384a263728762b162b132813287a186718571a271827173b9b7a8b3a882b5b975b2a4a1648762813287a182a1a67186718571a271a321b960a1b4ba8484a2b162b062b132813282b5b7a4b2a4869398718571a2718271ba61862184214276a1648273b263a5726372b142514287a1a671a27174617321a276716491637461a6416031))).map Grid.toRows)
private def box17156_15_gram46_run0 : Option (Grid 12) := box17156_15_gram46_run0Rows.map Grid.ofRows
private theorem box17156_15_gram46_run0_eq : (box17156_15_gram44_right.bind (run row17156Orientation.signs 32 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5b975a1b4b2a4ba848693a983b263916384a263728762b162b132813287a18671a5718571a2718271a32173b9b7a8b3a882b5b975a1b4b2a4ba848693b26384a263728762b162b132813287a186718571a271827173b9b7a8b3a882b5b975b2a4a1648762813287a182a1a67186718571a271a321b960a1b4ba8484a2b162b062b132813282b5b7a4b2a4869398718571a2718271ba61862184214276a1648273b263a5726372b142514287a1a671a27174617321a276716491637461a6416031)) = box17156_15_gram46_run0 := by decide +kernel

private def box17156_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram46_run0.bind (run row17156Orientation.signs 32 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5b975a1b4b2a4ba848693a983b263916384a263728762b162b132813287a18671a5718571a2718271a32173b9b7a8b3a882b5b975a1b4b2a4ba848693b26384a263728762b162b132813287a186718571a271827173b9b7a8b3a882b5b975b2a4a1648762813287a182a1a67186718571a271a321b960a1b4ba8484a2b162b062))).map Grid.toRows)
private def box17156_15_gram46_run32 : Option (Grid 12) := box17156_15_gram46_run32Rows.map Grid.ofRows
private theorem box17156_15_gram46_run32_eq : (box17156_15_gram46_run0.bind (run row17156Orientation.signs 32 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5b975a1b4b2a4ba848693a983b263916384a263728762b162b132813287a18671a5718571a2718271a32173b9b7a8b3a882b5b975a1b4b2a4ba848693b26384a263728762b162b132813287a186718571a271827173b9b7a8b3a882b5b975b2a4a1648762813287a182a1a67186718571a271a321b960a1b4ba8484a2b162b062)) = box17156_15_gram46_run32 := by decide +kernel

private def box17156_15_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram46_run32.bind (run row17156Orientation.signs 32 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5b975a1b4b2a4ba848693a983b263916384a263728762b162b132813287a18671a5718571a2718271a32173b9b7a8b3a882b5b975a1b4b2a4ba848693b26384a2))).map Grid.toRows)
private def box17156_15_gram46_run64 : Option (Grid 12) := box17156_15_gram46_run64Rows.map Grid.ofRows
private theorem box17156_15_gram46_run64_eq : (box17156_15_gram46_run32.bind (run row17156Orientation.signs 32 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5b975a1b4b2a4ba848693a983b263916384a263728762b162b132813287a18671a5718571a2718271a32173b9b7a8b3a882b5b975a1b4b2a4ba848693b26384a2)) = box17156_15_gram46_run64 := by decide +kernel

private def box17156_15_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram46_run64.bind (run row17156Orientation.signs 32 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5))).map Grid.toRows)
private def box17156_15_gram46_run96 : Option (Grid 12) := box17156_15_gram46_run96Rows.map Grid.ofRows
private theorem box17156_15_gram46_run96_eq : (box17156_15_gram46_run64.bind (run row17156Orientation.signs 32 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5)) = box17156_15_gram46_run96 := by decide +kernel

private def box17156_15_gram46_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram46_run96.bind (run row17156Orientation.signs 16 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8))).map Grid.toRows)
private def box17156_15_gram46_run128 : Option (Grid 12) := box17156_15_gram46_run128Rows.map Grid.ofRows
private theorem box17156_15_gram46_run128_eq : (box17156_15_gram46_run96.bind (run row17156Orientation.signs 16 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8)) = box17156_15_gram46_run128 := by decide +kernel

private theorem box17156_15_gram46_run : box17156_15_gram44_right.bind (run row17156Orientation.signs 144 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5b975a1b4b2a4ba848693a983b263916384a263728762b162b132813287a18671a5718571a2718271a32173b9b7a8b3a882b5b975a1b4b2a4ba848693b26384a263728762b162b132813287a186718571a271827173b9b7a8b3a882b5b975b2a4a1648762813287a182a1a67186718571a271a321b960a1b4ba8484a2b162b062b132813282b5b7a4b2a4869398718571a2718271ba61862184214276a1648273b263a5726372b142514287a1a671a27174617321a276716491637461a6416031) = box17156_15_gram46_run128 :=
  run_from_eq row17156Orientation.signs 32 112 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5b975a1b4b2a4ba848693a983b263916384a263728762b162b132813287a18671a5718571a2718271a32173b9b7a8b3a882b5b975a1b4b2a4ba848693b26384a263728762b162b132813287a186718571a271827173b9b7a8b3a882b5b975b2a4a1648762813287a182a1a67186718571a271a321b960a1b4ba8484a2b162b062b132813282b5b7a4b2a4869398718571a2718271ba61862184214276a1648273b263a5726372b142514287a1a671a27174617321a276716491637461a6416031 box17156_15_gram46_run0_eq (run_from_eq row17156Orientation.signs 32 80 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5b975a1b4b2a4ba848693a983b263916384a263728762b162b132813287a18671a5718571a2718271a32173b9b7a8b3a882b5b975a1b4b2a4ba848693b26384a263728762b162b132813287a186718571a271827173b9b7a8b3a882b5b975b2a4a1648762813287a182a1a67186718571a271a321b960a1b4ba8484a2b162b062 box17156_15_gram46_run32_eq (run_from_eq row17156Orientation.signs 32 48 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5b975a1b4b2a4ba848693a983b263916384a263728762b162b132813287a18671a5718571a2718271a32173b9b7a8b3a882b5b975a1b4b2a4ba848693b26384a2 box17156_15_gram46_run64_eq (run_from_eq row17156Orientation.signs 32 16 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5 box17156_15_gram46_run96_eq (box17156_15_gram46_run128_eq))))

def box17156_15_gram46 : Tree 12 := .close 144 0x926565939283827398637382867265725372653287a173b963b953a9a5b875b8b7a8827682b5b975a1b4b6a4ba84b9a38693a983b273b26384a2a382738263728762b162b732b132813287a1a681a971867182718461852173b9b7a8b3a882b5b975a1b4b2a4ba848693a983b263916384a263728762b162b132813287a18671a5718571a2718271a32173b9b7a8b3a882b5b975a1b4b2a4ba848693b26384a263728762b162b132813287a186718571a271827173b9b7a8b3a882b5b975b2a4a1648762813287a182a1a67186718571a271a321b960a1b4ba8484a2b162b062b132813282b5b7a4b2a4869398718571a2718271ba61862184214276a1648273b263a5726372b142514287a1a671a27174617321a276716491637461a6416031
private theorem box17156_15_gram46_checked : box17156_15_gram46.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram44_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram46_run (by decide +kernel)

def box17156_15_gram44 : Tree 12 := .split 8 0x71647432736271625132632143213210 1 6 (-135225339280515) box17156_15_gram45 box17156_15_gram46
private theorem box17156_15_gram44_checked : box17156_15_gram44.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram44_run box17156_15_gram44_left_eq box17156_15_gram44_right_eq box17156_15_gram45_checked box17156_15_gram46_checked

private def box17156_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram43_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_15_gram47_run0 : Option (Grid 12) := box17156_15_gram47_run0Rows.map Grid.ofRows
private theorem box17156_15_gram47_run0_eq : (box17156_15_gram43_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_15_gram47_run0 := by decide +kernel

private theorem box17156_15_gram47_run : box17156_15_gram43_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_15_gram47_run0 :=
  box17156_15_gram47_run0_eq

def box17156_15_gram47 : Tree 12 := .close 1 0x6021
private theorem box17156_15_gram47_checked : box17156_15_gram47.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram47_run (by decide +kernel)

def box17156_15_gram43 : Tree 12 := .split 0 0x0 1 2 (94447898902482) box17156_15_gram44 box17156_15_gram47
private theorem box17156_15_gram43_checked : box17156_15_gram43.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram43_run box17156_15_gram43_left_eq box17156_15_gram43_right_eq box17156_15_gram44_checked box17156_15_gram47_checked

def box17156_15_gram41 : Tree 12 := .split 0 0x0 1 6 (-148724307947864) box17156_15_gram42 box17156_15_gram43
theorem box17156_15_gram41_checked : box17156_15_gram41.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram41_run box17156_15_gram41_left_eq box17156_15_gram41_right_eq box17156_15_gram42_checked box17156_15_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
