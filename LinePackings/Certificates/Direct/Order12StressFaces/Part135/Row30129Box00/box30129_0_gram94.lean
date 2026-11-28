module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.Bounds

/-! # Gram checks for row 30129 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_0_gram94_run : box30129_0_gram0_right.bind (run row30129Orientation.signs 0 0x0) = box30129_0_gram0_right :=
  run_from_zero row30129Orientation.signs 0 box30129_0_gram0_right

private def box30129_0_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram0_right 0 0 4 5 (111320701832466) false).map Grid.toRows)
private def box30129_0_gram94_left : Option (Grid 12) := box30129_0_gram94_leftRows.map Grid.ofRows
private theorem box30129_0_gram94_left_eq : splitChild? row30129Orientation.signs box30129_0_gram0_right 0 0 4 5 (111320701832466) false = box30129_0_gram94_left := by decide +kernel

private def box30129_0_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram0_right 0 0 4 5 (111320701832466) true).map Grid.toRows)
private def box30129_0_gram94_right : Option (Grid 12) := box30129_0_gram94_rightRows.map Grid.ofRows
private theorem box30129_0_gram94_right_eq : splitChild? row30129Orientation.signs box30129_0_gram0_right 0 0 4 5 (111320701832466) true = box30129_0_gram94_right := by decide +kernel

private def box30129_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram94_left.bind (run row30129Orientation.signs 3 0xb49542959154))).map Grid.toRows)
private def box30129_0_gram95_run0 : Option (Grid 12) := box30129_0_gram95_run0Rows.map Grid.ofRows
private theorem box30129_0_gram95_run0_eq : (box30129_0_gram94_left.bind (run row30129Orientation.signs 3 0xb49542959154)) = box30129_0_gram95_run0 := by decide +kernel

private theorem box30129_0_gram95_run : box30129_0_gram94_left.bind (run row30129Orientation.signs 3 0xb49542959154) = box30129_0_gram95_run0 :=
  box30129_0_gram95_run0_eq

private def box30129_0_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram95_run0 0 0 2 8 (31895001929345) false).map Grid.toRows)
private def box30129_0_gram95_left : Option (Grid 12) := box30129_0_gram95_leftRows.map Grid.ofRows
private theorem box30129_0_gram95_left_eq : splitChild? row30129Orientation.signs box30129_0_gram95_run0 0 0 2 8 (31895001929345) false = box30129_0_gram95_left := by decide +kernel

private def box30129_0_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram95_run0 0 0 2 8 (31895001929345) true).map Grid.toRows)
private def box30129_0_gram95_right : Option (Grid 12) := box30129_0_gram95_rightRows.map Grid.ofRows
private theorem box30129_0_gram95_right_eq : splitChild? row30129Orientation.signs box30129_0_gram95_run0 0 0 2 8 (31895001929345) true = box30129_0_gram95_right := by decide +kernel

private def box30129_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram95_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_0_gram96_run0 : Option (Grid 12) := box30129_0_gram96_run0Rows.map Grid.ofRows
private theorem box30129_0_gram96_run0_eq : (box30129_0_gram95_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_0_gram96_run0 := by decide +kernel

private theorem box30129_0_gram96_run : box30129_0_gram95_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_0_gram96_run0 :=
  box30129_0_gram96_run0_eq

private def box30129_0_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram96_run0 0 0 5 8 (-78516463634980) false).map Grid.toRows)
private def box30129_0_gram96_left : Option (Grid 12) := box30129_0_gram96_leftRows.map Grid.ofRows
private theorem box30129_0_gram96_left_eq : splitChild? row30129Orientation.signs box30129_0_gram96_run0 0 0 5 8 (-78516463634980) false = box30129_0_gram96_left := by decide +kernel

private def box30129_0_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram96_run0 0 0 5 8 (-78516463634980) true).map Grid.toRows)
private def box30129_0_gram96_right : Option (Grid 12) := box30129_0_gram96_rightRows.map Grid.ofRows
private theorem box30129_0_gram96_right_eq : splitChild? row30129Orientation.signs box30129_0_gram96_run0 0 0 5 8 (-78516463634980) true = box30129_0_gram96_right := by decide +kernel

private def box30129_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram96_left.bind (run row30129Orientation.signs 29 0x5241542142b882b52194b2845492425142b882b5b2852194b2845492b482425185ba42b8ba85b285549285ba42b8b49821988295ba85b2859852))).map Grid.toRows)
private def box30129_0_gram97_run0 : Option (Grid 12) := box30129_0_gram97_run0Rows.map Grid.ofRows
private theorem box30129_0_gram97_run0_eq : (box30129_0_gram96_left.bind (run row30129Orientation.signs 29 0x5241542142b882b52194b2845492425142b882b5b2852194b2845492b482425185ba42b8ba85b285549285ba42b8b49821988295ba85b2859852)) = box30129_0_gram97_run0 := by decide +kernel

private theorem box30129_0_gram97_run : box30129_0_gram96_left.bind (run row30129Orientation.signs 29 0x5241542142b882b52194b2845492425142b882b5b2852194b2845492b482425185ba42b8ba85b285549285ba42b8b49821988295ba85b2859852) = box30129_0_gram97_run0 :=
  box30129_0_gram97_run0_eq

def box30129_0_gram97 : Tree 12 := .close 29 0x5241542142b882b52194b2845492425142b882b5b2852194b2845492b482425185ba42b8ba85b285549285ba42b8b49821988295ba85b2859852
private theorem box30129_0_gram97_checked : box30129_0_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram96_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram97_run (by decide +kernel)

private def box30129_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram96_right.bind (run row30129Orientation.signs 4 0x42b8ba85b285a285))).map Grid.toRows)
private def box30129_0_gram98_run0 : Option (Grid 12) := box30129_0_gram98_run0Rows.map Grid.ofRows
private theorem box30129_0_gram98_run0_eq : (box30129_0_gram96_right.bind (run row30129Orientation.signs 4 0x42b8ba85b285a285)) = box30129_0_gram98_run0 := by decide +kernel

private theorem box30129_0_gram98_run : box30129_0_gram96_right.bind (run row30129Orientation.signs 4 0x42b8ba85b285a285) = box30129_0_gram98_run0 :=
  box30129_0_gram98_run0_eq

private def box30129_0_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram98_run0 0 0 4 5 (64902393225976) false).map Grid.toRows)
private def box30129_0_gram98_left : Option (Grid 12) := box30129_0_gram98_leftRows.map Grid.ofRows
private theorem box30129_0_gram98_left_eq : splitChild? row30129Orientation.signs box30129_0_gram98_run0 0 0 4 5 (64902393225976) false = box30129_0_gram98_left := by decide +kernel

private def box30129_0_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram98_run0 0 0 4 5 (64902393225976) true).map Grid.toRows)
private def box30129_0_gram98_right : Option (Grid 12) := box30129_0_gram98_rightRows.map Grid.ofRows
private theorem box30129_0_gram98_right_eq : splitChild? row30129Orientation.signs box30129_0_gram98_run0 0 0 4 5 (64902393225976) true = box30129_0_gram98_right := by decide +kernel

private def box30129_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram98_left.bind (run row30129Orientation.signs 9 0xb874b7548754854254b942b84295b4857594))).map Grid.toRows)
private def box30129_0_gram99_run0 : Option (Grid 12) := box30129_0_gram99_run0Rows.map Grid.ofRows
private theorem box30129_0_gram99_run0_eq : (box30129_0_gram98_left.bind (run row30129Orientation.signs 9 0xb874b7548754854254b942b84295b4857594)) = box30129_0_gram99_run0 := by decide +kernel

private theorem box30129_0_gram99_run : box30129_0_gram98_left.bind (run row30129Orientation.signs 9 0xb874b7548754854254b942b84295b4857594) = box30129_0_gram99_run0 :=
  box30129_0_gram99_run0_eq

def box30129_0_gram99 : Tree 12 := .close 9 0xb874b7548754854254b942b84295b4857594
private theorem box30129_0_gram99_checked : box30129_0_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram98_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram99_run (by decide +kernel)

private def box30129_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram98_right.bind (run row30129Orientation.signs 21 0xb495b58454b8b4989842425142a8a4b8b49821989842425142b8b49821989842425142b8b49521949154))).map Grid.toRows)
private def box30129_0_gram100_run0 : Option (Grid 12) := box30129_0_gram100_run0Rows.map Grid.ofRows
private theorem box30129_0_gram100_run0_eq : (box30129_0_gram98_right.bind (run row30129Orientation.signs 21 0xb495b58454b8b4989842425142a8a4b8b49821989842425142b8b49821989842425142b8b49521949154)) = box30129_0_gram100_run0 := by decide +kernel

private theorem box30129_0_gram100_run : box30129_0_gram98_right.bind (run row30129Orientation.signs 21 0xb495b58454b8b4989842425142a8a4b8b49821989842425142b8b49821989842425142b8b49521949154) = box30129_0_gram100_run0 :=
  box30129_0_gram100_run0_eq

def box30129_0_gram100 : Tree 12 := .close 21 0xb495b58454b8b4989842425142a8a4b8b49821989842425142b8b49821989842425142b8b49521949154
private theorem box30129_0_gram100_checked : box30129_0_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram98_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram100_run (by decide +kernel)

def box30129_0_gram98 : Tree 12 := .split 4 0x42b8ba85b285a285 4 5 (64902393225976) box30129_0_gram99 box30129_0_gram100
private theorem box30129_0_gram98_checked : box30129_0_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram96_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram98_run box30129_0_gram98_left_eq box30129_0_gram98_right_eq box30129_0_gram99_checked box30129_0_gram100_checked

def box30129_0_gram96 : Tree 12 := .split 1 0x9852 5 8 (-78516463634980) box30129_0_gram97 box30129_0_gram98
private theorem box30129_0_gram96_checked : box30129_0_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram95_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram96_run box30129_0_gram96_left_eq box30129_0_gram96_right_eq box30129_0_gram97_checked box30129_0_gram98_checked

private def box30129_0_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram95_right.bind (run row30129Orientation.signs 25 0x21b5b2858594b19498b2b49254929842b25142b942a8b285b19421948592b152a4b842b8b4982198b28598b28592ba829852))).map Grid.toRows)
private def box30129_0_gram101_run0 : Option (Grid 12) := box30129_0_gram101_run0Rows.map Grid.ofRows
private theorem box30129_0_gram101_run0_eq : (box30129_0_gram95_right.bind (run row30129Orientation.signs 25 0x21b5b2858594b19498b2b49254929842b25142b942a8b285b19421948592b152a4b842b8b4982198b28598b28592ba829852)) = box30129_0_gram101_run0 := by decide +kernel

private theorem box30129_0_gram101_run : box30129_0_gram95_right.bind (run row30129Orientation.signs 25 0x21b5b2858594b19498b2b49254929842b25142b942a8b285b19421948592b152a4b842b8b4982198b28598b28592ba829852) = box30129_0_gram101_run0 :=
  box30129_0_gram101_run0_eq

def box30129_0_gram101 : Tree 12 := .close 25 0x21b5b2858594b19498b2b49254929842b25142b942a8b285b19421948592b152a4b842b8b4982198b28598b28592ba829852
private theorem box30129_0_gram101_checked : box30129_0_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram95_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram101_run (by decide +kernel)

def box30129_0_gram95 : Tree 12 := .split 3 0xb49542959154 2 8 (31895001929345) box30129_0_gram96 box30129_0_gram101
private theorem box30129_0_gram95_checked : box30129_0_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram94_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram95_run box30129_0_gram95_left_eq box30129_0_gram95_right_eq box30129_0_gram96_checked box30129_0_gram101_checked

private def box30129_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram94_right.bind (run row30129Orientation.signs 3 0x42a881a4a451))).map Grid.toRows)
private def box30129_0_gram102_run0 : Option (Grid 12) := box30129_0_gram102_run0Rows.map Grid.ofRows
private theorem box30129_0_gram102_run0_eq : (box30129_0_gram94_right.bind (run row30129Orientation.signs 3 0x42a881a4a451)) = box30129_0_gram102_run0 := by decide +kernel

private theorem box30129_0_gram102_run : box30129_0_gram94_right.bind (run row30129Orientation.signs 3 0x42a881a4a451) = box30129_0_gram102_run0 :=
  box30129_0_gram102_run0_eq

private def box30129_0_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram102_run0 0 0 2 8 (31895001929345) false).map Grid.toRows)
private def box30129_0_gram102_left : Option (Grid 12) := box30129_0_gram102_leftRows.map Grid.ofRows
private theorem box30129_0_gram102_left_eq : splitChild? row30129Orientation.signs box30129_0_gram102_run0 0 0 2 8 (31895001929345) false = box30129_0_gram102_left := by decide +kernel

private def box30129_0_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram102_run0 0 0 2 8 (31895001929345) true).map Grid.toRows)
private def box30129_0_gram102_right : Option (Grid 12) := box30129_0_gram102_rightRows.map Grid.ofRows
private theorem box30129_0_gram102_right_eq : splitChild? row30129Orientation.signs box30129_0_gram102_run0 0 0 2 8 (31895001929345) true = box30129_0_gram102_right := by decide +kernel

private def box30129_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram102_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_0_gram103_run0 : Option (Grid 12) := box30129_0_gram103_run0Rows.map Grid.ofRows
private theorem box30129_0_gram103_run0_eq : (box30129_0_gram102_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_0_gram103_run0 := by decide +kernel

private theorem box30129_0_gram103_run : box30129_0_gram102_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_0_gram103_run0 :=
  box30129_0_gram103_run0_eq

private def box30129_0_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram103_run0 0 0 5 8 (-78516463634980) false).map Grid.toRows)
private def box30129_0_gram103_left : Option (Grid 12) := box30129_0_gram103_leftRows.map Grid.ofRows
private theorem box30129_0_gram103_left_eq : splitChild? row30129Orientation.signs box30129_0_gram103_run0 0 0 5 8 (-78516463634980) false = box30129_0_gram103_left := by decide +kernel

private def box30129_0_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram103_run0 0 0 5 8 (-78516463634980) true).map Grid.toRows)
private def box30129_0_gram103_right : Option (Grid 12) := box30129_0_gram103_rightRows.map Grid.ofRows
private theorem box30129_0_gram103_right_eq : splitChild? row30129Orientation.signs box30129_0_gram103_run0 0 0 5 8 (-78516463634980) true = box30129_0_gram103_right := by decide +kernel

private def box30129_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram103_left.bind (run row30129Orientation.signs 22 0x918291428142425142b882b5b2852194b284825491545482918298428542425154b82198b485428591859852))).map Grid.toRows)
private def box30129_0_gram104_run0 : Option (Grid 12) := box30129_0_gram104_run0Rows.map Grid.ofRows
private theorem box30129_0_gram104_run0_eq : (box30129_0_gram103_left.bind (run row30129Orientation.signs 22 0x918291428142425142b882b5b2852194b284825491545482918298428542425154b82198b485428591859852)) = box30129_0_gram104_run0 := by decide +kernel

private theorem box30129_0_gram104_run : box30129_0_gram103_left.bind (run row30129Orientation.signs 22 0x918291428142425142b882b5b2852194b284825491545482918298428542425154b82198b485428591859852) = box30129_0_gram104_run0 :=
  box30129_0_gram104_run0_eq

def box30129_0_gram104 : Tree 12 := .close 22 0x918291428142425142b882b5b2852194b284825491545482918298428542425154b82198b485428591859852
private theorem box30129_0_gram104_checked : box30129_0_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram103_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram104_run (by decide +kernel)

private theorem box30129_0_gram105_run : box30129_0_gram103_right.bind (run row30129Orientation.signs 0 0x0) = box30129_0_gram103_right :=
  run_from_zero row30129Orientation.signs 0 box30129_0_gram103_right

private def box30129_0_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram103_right 0 0 4 5 (157739010438956) false).map Grid.toRows)
private def box30129_0_gram105_left : Option (Grid 12) := box30129_0_gram105_leftRows.map Grid.ofRows
private theorem box30129_0_gram105_left_eq : splitChild? row30129Orientation.signs box30129_0_gram103_right 0 0 4 5 (157739010438956) false = box30129_0_gram105_left := by decide +kernel

private def box30129_0_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram103_right 0 0 4 5 (157739010438956) true).map Grid.toRows)
private def box30129_0_gram105_right : Option (Grid 12) := box30129_0_gram105_rightRows.map Grid.ofRows
private theorem box30129_0_gram105_right_eq : splitChild? row30129Orientation.signs box30129_0_gram103_right 0 0 4 5 (157739010438956) true = box30129_0_gram105_right := by decide +kernel

private def box30129_0_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram105_left.bind (run row30129Orientation.signs 19 0xb9849842425142b8b498b298219898b4984242a8b498a2549842425121989842425121989154))).map Grid.toRows)
private def box30129_0_gram106_run0 : Option (Grid 12) := box30129_0_gram106_run0Rows.map Grid.ofRows
private theorem box30129_0_gram106_run0_eq : (box30129_0_gram105_left.bind (run row30129Orientation.signs 19 0xb9849842425142b8b498b298219898b4984242a8b498a2549842425121989842425121989154)) = box30129_0_gram106_run0 := by decide +kernel

private theorem box30129_0_gram106_run : box30129_0_gram105_left.bind (run row30129Orientation.signs 19 0xb9849842425142b8b498b298219898b4984242a8b498a2549842425121989842425121989154) = box30129_0_gram106_run0 :=
  box30129_0_gram106_run0_eq

def box30129_0_gram106 : Tree 12 := .close 19 0xb9849842425142b8b498b298219898b4984242a8b498a2549842425121989842425121989154
private theorem box30129_0_gram106_checked : box30129_0_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram105_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram106_run (by decide +kernel)

private def box30129_0_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram105_right.bind (run row30129Orientation.signs 14 0x4251215050414051504140515041b485428581a49154a45140515041))).map Grid.toRows)
private def box30129_0_gram107_run0 : Option (Grid 12) := box30129_0_gram107_run0Rows.map Grid.ofRows
private theorem box30129_0_gram107_run0_eq : (box30129_0_gram105_right.bind (run row30129Orientation.signs 14 0x4251215050414051504140515041b485428581a49154a45140515041)) = box30129_0_gram107_run0 := by decide +kernel

private theorem box30129_0_gram107_run : box30129_0_gram105_right.bind (run row30129Orientation.signs 14 0x4251215050414051504140515041b485428581a49154a45140515041) = box30129_0_gram107_run0 :=
  box30129_0_gram107_run0_eq

private def box30129_0_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram107_run0 0 0 2 8 (-7447051566454) false).map Grid.toRows)
private def box30129_0_gram107_left : Option (Grid 12) := box30129_0_gram107_leftRows.map Grid.ofRows
private theorem box30129_0_gram107_left_eq : splitChild? row30129Orientation.signs box30129_0_gram107_run0 0 0 2 8 (-7447051566454) false = box30129_0_gram107_left := by decide +kernel

private def box30129_0_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram107_run0 0 0 2 8 (-7447051566454) true).map Grid.toRows)
private def box30129_0_gram107_right : Option (Grid 12) := box30129_0_gram107_rightRows.map Grid.ofRows
private theorem box30129_0_gram107_right_eq : splitChild? row30129Orientation.signs box30129_0_gram107_run0 0 0 2 8 (-7447051566454) true = box30129_0_gram107_right := by decide +kernel

private def box30129_0_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram107_left.bind (run row30129Orientation.signs 1 0x9852))).map Grid.toRows)
private def box30129_0_gram108_run0 : Option (Grid 12) := box30129_0_gram108_run0Rows.map Grid.ofRows
private theorem box30129_0_gram108_run0_eq : (box30129_0_gram107_left.bind (run row30129Orientation.signs 1 0x9852)) = box30129_0_gram108_run0 := by decide +kernel

private theorem box30129_0_gram108_run : box30129_0_gram107_left.bind (run row30129Orientation.signs 1 0x9852) = box30129_0_gram108_run0 :=
  box30129_0_gram108_run0_eq

private def box30129_0_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram108_run0 0 0 5 8 (-46063170854445) false).map Grid.toRows)
private def box30129_0_gram108_left : Option (Grid 12) := box30129_0_gram108_leftRows.map Grid.ofRows
private theorem box30129_0_gram108_left_eq : splitChild? row30129Orientation.signs box30129_0_gram108_run0 0 0 5 8 (-46063170854445) false = box30129_0_gram108_left := by decide +kernel

private def box30129_0_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram108_run0 0 0 5 8 (-46063170854445) true).map Grid.toRows)
private def box30129_0_gram108_right : Option (Grid 12) := box30129_0_gram108_rightRows.map Grid.ofRows
private theorem box30129_0_gram108_right_eq : splitChild? row30129Orientation.signs box30129_0_gram108_run0 0 0 5 8 (-46063170854445) true = box30129_0_gram108_right := by decide +kernel

private def box30129_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram108_left.bind (run row30129Orientation.signs 7 0xa2412198a485a285428598548154))).map Grid.toRows)
private def box30129_0_gram109_run0 : Option (Grid 12) := box30129_0_gram109_run0Rows.map Grid.ofRows
private theorem box30129_0_gram109_run0_eq : (box30129_0_gram108_left.bind (run row30129Orientation.signs 7 0xa2412198a485a285428598548154)) = box30129_0_gram109_run0 := by decide +kernel

private theorem box30129_0_gram109_run : box30129_0_gram108_left.bind (run row30129Orientation.signs 7 0xa2412198a485a285428598548154) = box30129_0_gram109_run0 :=
  box30129_0_gram109_run0_eq

def box30129_0_gram109 : Tree 12 := .close 7 0xa2412198a485a285428598548154
private theorem box30129_0_gram109_checked : box30129_0_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram108_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram109_run (by decide +kernel)

private def box30129_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram108_right.bind (run row30129Orientation.signs 32 0x65b161b9b19861989685b1849182815261529842425121989842425121ba42b89185b265b1846582815221ba86b5b265658286b5658286b5658286b565b2ba85b285a285b185b1848152))).map Grid.toRows)
private def box30129_0_gram110_run0 : Option (Grid 12) := box30129_0_gram110_run0Rows.map Grid.ofRows
private theorem box30129_0_gram110_run0_eq : (box30129_0_gram108_right.bind (run row30129Orientation.signs 32 0x65b161b9b19861989685b1849182815261529842425121989842425121ba42b89185b265b1846582815221ba86b5b265658286b5658286b5658286b565b2ba85b285a285b185b1848152)) = box30129_0_gram110_run0 := by decide +kernel

private def box30129_0_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram110_run0.bind (run row30129Orientation.signs 5 0x65b161b9b19861989685))).map Grid.toRows)
private def box30129_0_gram110_run32 : Option (Grid 12) := box30129_0_gram110_run32Rows.map Grid.ofRows
private theorem box30129_0_gram110_run32_eq : (box30129_0_gram110_run0.bind (run row30129Orientation.signs 5 0x65b161b9b19861989685)) = box30129_0_gram110_run32 := by decide +kernel

private theorem box30129_0_gram110_run : box30129_0_gram108_right.bind (run row30129Orientation.signs 37 0x65b161b9b19861989685b1849182815261529842425121989842425121ba42b89185b265b1846582815221ba86b5b265658286b5658286b5658286b565b2ba85b285a285b185b1848152) = box30129_0_gram110_run32 :=
  run_from_eq row30129Orientation.signs 32 5 0x65b161b9b19861989685b1849182815261529842425121989842425121ba42b89185b265b1846582815221ba86b5b265658286b5658286b5658286b565b2ba85b285a285b185b1848152 box30129_0_gram110_run0_eq (box30129_0_gram110_run32_eq)

def box30129_0_gram110 : Tree 12 := .close 37 0x65b161b9b19861989685b1849182815261529842425121989842425121ba42b89185b265b1846582815221ba86b5b265658286b5658286b5658286b565b2ba85b285a285b185b1848152
private theorem box30129_0_gram110_checked : box30129_0_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram108_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram110_run (by decide +kernel)

def box30129_0_gram108 : Tree 12 := .split 1 0x9852 5 8 (-46063170854445) box30129_0_gram109 box30129_0_gram110
private theorem box30129_0_gram108_checked : box30129_0_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram107_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram108_run box30129_0_gram108_left_eq box30129_0_gram108_right_eq box30129_0_gram109_checked box30129_0_gram110_checked

private def box30129_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram107_right.bind (run row30129Orientation.signs 3 0x519491829842))).map Grid.toRows)
private def box30129_0_gram111_run0 : Option (Grid 12) := box30129_0_gram111_run0Rows.map Grid.ofRows
private theorem box30129_0_gram111_run0_eq : (box30129_0_gram107_right.bind (run row30129Orientation.signs 3 0x519491829842)) = box30129_0_gram111_run0 := by decide +kernel

private theorem box30129_0_gram111_run : box30129_0_gram107_right.bind (run row30129Orientation.signs 3 0x519491829842) = box30129_0_gram111_run0 :=
  box30129_0_gram111_run0_eq

def box30129_0_gram111 : Tree 12 := .close 3 0x519491829842
private theorem box30129_0_gram111_checked : box30129_0_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram107_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram111_run (by decide +kernel)

def box30129_0_gram107 : Tree 12 := .split 14 0x4251215050414051504140515041b485428581a49154a45140515041 2 8 (-7447051566454) box30129_0_gram108 box30129_0_gram111
private theorem box30129_0_gram107_checked : box30129_0_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram105_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram107_run box30129_0_gram107_left_eq box30129_0_gram107_right_eq box30129_0_gram108_checked box30129_0_gram111_checked

def box30129_0_gram105 : Tree 12 := .split 0 0x0 4 5 (157739010438956) box30129_0_gram106 box30129_0_gram107
private theorem box30129_0_gram105_checked : box30129_0_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram103_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram105_run box30129_0_gram105_left_eq box30129_0_gram105_right_eq box30129_0_gram106_checked box30129_0_gram107_checked

def box30129_0_gram103 : Tree 12 := .split 1 0x9852 5 8 (-78516463634980) box30129_0_gram104 box30129_0_gram105
private theorem box30129_0_gram103_checked : box30129_0_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram102_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram103_run box30129_0_gram103_left_eq box30129_0_gram103_right_eq box30129_0_gram104_checked box30129_0_gram105_checked

private def box30129_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram102_right.bind (run row30129Orientation.signs 22 0x9154548291828152984285424251542121b5b19421949182b1529842425142b942a8b4982198b28585929852))).map Grid.toRows)
private def box30129_0_gram112_run0 : Option (Grid 12) := box30129_0_gram112_run0Rows.map Grid.ofRows
private theorem box30129_0_gram112_run0_eq : (box30129_0_gram102_right.bind (run row30129Orientation.signs 22 0x9154548291828152984285424251542121b5b19421949182b1529842425142b942a8b4982198b28585929852)) = box30129_0_gram112_run0 := by decide +kernel

private theorem box30129_0_gram112_run : box30129_0_gram102_right.bind (run row30129Orientation.signs 22 0x9154548291828152984285424251542121b5b19421949182b1529842425142b942a8b4982198b28585929852) = box30129_0_gram112_run0 :=
  box30129_0_gram112_run0_eq

def box30129_0_gram112 : Tree 12 := .close 22 0x9154548291828152984285424251542121b5b19421949182b1529842425142b942a8b4982198b28585929852
private theorem box30129_0_gram112_checked : box30129_0_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram102_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram112_run (by decide +kernel)

def box30129_0_gram102 : Tree 12 := .split 3 0x42a881a4a451 2 8 (31895001929345) box30129_0_gram103 box30129_0_gram112
private theorem box30129_0_gram102_checked : box30129_0_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram94_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram102_run box30129_0_gram102_left_eq box30129_0_gram102_right_eq box30129_0_gram103_checked box30129_0_gram112_checked

def box30129_0_gram94 : Tree 12 := .split 0 0x0 4 5 (111320701832466) box30129_0_gram95 box30129_0_gram102
theorem box30129_0_gram94_checked : box30129_0_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram94_run box30129_0_gram94_left_eq box30129_0_gram94_right_eq box30129_0_gram95_checked box30129_0_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
