module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Box15.Bounds

/-! # Gram checks for row 28249 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28249_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram0_right.bind (run row28249Orientation.signs 2 0xa930a430))).map Grid.toRows)
private def box28249_15_gram28_run0 : Option (Grid 12) := box28249_15_gram28_run0Rows.map Grid.ofRows
private theorem box28249_15_gram28_run0_eq : (box28249_15_gram0_right.bind (run row28249Orientation.signs 2 0xa930a430)) = box28249_15_gram28_run0 := by decide +kernel

private theorem box28249_15_gram28_run : box28249_15_gram0_right.bind (run row28249Orientation.signs 2 0xa930a430) = box28249_15_gram28_run0 :=
  box28249_15_gram28_run0_eq

private def box28249_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram28_run0 0 0 0 7 (82338199613548) false).map Grid.toRows)
private def box28249_15_gram28_left : Option (Grid 12) := box28249_15_gram28_leftRows.map Grid.ofRows
private theorem box28249_15_gram28_left_eq : splitChild? row28249Orientation.signs box28249_15_gram28_run0 0 0 0 7 (82338199613548) false = box28249_15_gram28_left := by decide +kernel

private def box28249_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram28_run0 0 0 0 7 (82338199613548) true).map Grid.toRows)
private def box28249_15_gram28_right : Option (Grid 12) := box28249_15_gram28_rightRows.map Grid.ofRows
private theorem box28249_15_gram28_right_eq : splitChild? row28249Orientation.signs box28249_15_gram28_run0 0 0 0 7 (82338199613548) true = box28249_15_gram28_right := by decide +kernel

private def box28249_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram28_left.bind (run row28249Orientation.signs 3 0xb78187939740))).map Grid.toRows)
private def box28249_15_gram29_run0 : Option (Grid 12) := box28249_15_gram29_run0Rows.map Grid.ofRows
private theorem box28249_15_gram29_run0_eq : (box28249_15_gram28_left.bind (run row28249Orientation.signs 3 0xb78187939740)) = box28249_15_gram29_run0 := by decide +kernel

private theorem box28249_15_gram29_run : box28249_15_gram28_left.bind (run row28249Orientation.signs 3 0xb78187939740) = box28249_15_gram29_run0 :=
  box28249_15_gram29_run0_eq

private def box28249_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram29_run0 0 0 0 10 (-32747400552773) false).map Grid.toRows)
private def box28249_15_gram29_left : Option (Grid 12) := box28249_15_gram29_leftRows.map Grid.ofRows
private theorem box28249_15_gram29_left_eq : splitChild? row28249Orientation.signs box28249_15_gram29_run0 0 0 0 10 (-32747400552773) false = box28249_15_gram29_left := by decide +kernel

private def box28249_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram29_run0 0 0 0 10 (-32747400552773) true).map Grid.toRows)
private def box28249_15_gram29_right : Option (Grid 12) := box28249_15_gram29_rightRows.map Grid.ofRows
private theorem box28249_15_gram29_right_eq : splitChild? row28249Orientation.signs box28249_15_gram29_run0 0 0 0 10 (-32747400552773) true = box28249_15_gram29_right := by decide +kernel

private def box28249_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram29_left.bind (run row28249Orientation.signs 2 0xa340a470))).map Grid.toRows)
private def box28249_15_gram30_run0 : Option (Grid 12) := box28249_15_gram30_run0Rows.map Grid.ofRows
private theorem box28249_15_gram30_run0_eq : (box28249_15_gram29_left.bind (run row28249Orientation.signs 2 0xa340a470)) = box28249_15_gram30_run0 := by decide +kernel

private theorem box28249_15_gram30_run : box28249_15_gram29_left.bind (run row28249Orientation.signs 2 0xa340a470) = box28249_15_gram30_run0 :=
  box28249_15_gram30_run0_eq

private def box28249_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram30_run0 0 0 0 7 (56107285783575) false).map Grid.toRows)
private def box28249_15_gram30_left : Option (Grid 12) := box28249_15_gram30_leftRows.map Grid.ofRows
private theorem box28249_15_gram30_left_eq : splitChild? row28249Orientation.signs box28249_15_gram30_run0 0 0 0 7 (56107285783575) false = box28249_15_gram30_left := by decide +kernel

private def box28249_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram30_run0 0 0 0 7 (56107285783575) true).map Grid.toRows)
private def box28249_15_gram30_right : Option (Grid 12) := box28249_15_gram30_rightRows.map Grid.ofRows
private theorem box28249_15_gram30_right_eq : splitChild? row28249Orientation.signs box28249_15_gram30_run0 0 0 0 7 (56107285783575) true = box28249_15_gram30_right := by decide +kernel

private def box28249_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram30_left.bind (run row28249Orientation.signs 7 0xa08480a3a083a390a970a4709740))).map Grid.toRows)
private def box28249_15_gram31_run0 : Option (Grid 12) := box28249_15_gram31_run0Rows.map Grid.ofRows
private theorem box28249_15_gram31_run0_eq : (box28249_15_gram30_left.bind (run row28249Orientation.signs 7 0xa08480a3a083a390a970a4709740)) = box28249_15_gram31_run0 := by decide +kernel

private theorem box28249_15_gram31_run : box28249_15_gram30_left.bind (run row28249Orientation.signs 7 0xa08480a3a083a390a970a4709740) = box28249_15_gram31_run0 :=
  box28249_15_gram31_run0_eq

def box28249_15_gram31 : Tree 12 := .close 7 0xa08480a3a083a390a970a4709740
private theorem box28249_15_gram31_checked : box28249_15_gram31.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box28249_15_gram31_run (by decide +kernel)

private def box28249_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram30_right.bind (run row28249Orientation.signs 12 0xa083a37073a880a78793a083a34073a88793a47097407340))).map Grid.toRows)
private def box28249_15_gram32_run0 : Option (Grid 12) := box28249_15_gram32_run0Rows.map Grid.ofRows
private theorem box28249_15_gram32_run0_eq : (box28249_15_gram30_right.bind (run row28249Orientation.signs 12 0xa083a37073a880a78793a083a34073a88793a47097407340)) = box28249_15_gram32_run0 := by decide +kernel

private theorem box28249_15_gram32_run : box28249_15_gram30_right.bind (run row28249Orientation.signs 12 0xa083a37073a880a78793a083a34073a88793a47097407340) = box28249_15_gram32_run0 :=
  box28249_15_gram32_run0_eq

def box28249_15_gram32 : Tree 12 := .close 12 0xa083a37073a880a78793a083a34073a88793a47097407340
private theorem box28249_15_gram32_checked : box28249_15_gram32.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box28249_15_gram32_run (by decide +kernel)

def box28249_15_gram30 : Tree 12 := .split 2 0xa340a470 0 7 (56107285783575) box28249_15_gram31 box28249_15_gram32
private theorem box28249_15_gram30_checked : box28249_15_gram30.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box28249_15_gram30_run box28249_15_gram30_left_eq box28249_15_gram30_right_eq box28249_15_gram31_checked box28249_15_gram32_checked

private def box28249_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram29_right.bind (run row28249Orientation.signs 23 0x98b1b9818130b1a5ba90a190b970a9b8b7a8b0a8ba90b97087409810b7a8b0a887a380a3a983ba81a190a970a340))).map Grid.toRows)
private def box28249_15_gram33_run0 : Option (Grid 12) := box28249_15_gram33_run0Rows.map Grid.ofRows
private theorem box28249_15_gram33_run0_eq : (box28249_15_gram29_right.bind (run row28249Orientation.signs 23 0x98b1b9818130b1a5ba90a190b970a9b8b7a8b0a8ba90b97087409810b7a8b0a887a380a3a983ba81a190a970a340)) = box28249_15_gram33_run0 := by decide +kernel

private theorem box28249_15_gram33_run : box28249_15_gram29_right.bind (run row28249Orientation.signs 23 0x98b1b9818130b1a5ba90a190b970a9b8b7a8b0a8ba90b97087409810b7a8b0a887a380a3a983ba81a190a970a340) = box28249_15_gram33_run0 :=
  box28249_15_gram33_run0_eq

def box28249_15_gram33 : Tree 12 := .close 23 0x98b1b9818130b1a5ba90a190b970a9b8b7a8b0a8ba90b97087409810b7a8b0a887a380a3a983ba81a190a970a340
private theorem box28249_15_gram33_checked : box28249_15_gram33.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box28249_15_gram33_run (by decide +kernel)

def box28249_15_gram29 : Tree 12 := .split 3 0xb78187939740 0 10 (-32747400552773) box28249_15_gram30 box28249_15_gram33
private theorem box28249_15_gram29_checked : box28249_15_gram29.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box28249_15_gram29_run box28249_15_gram29_left_eq box28249_15_gram29_right_eq box28249_15_gram30_checked box28249_15_gram33_checked

private def box28249_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram28_right.bind (run row28249Orientation.signs 4 0x7032327097407032))).map Grid.toRows)
private def box28249_15_gram34_run0 : Option (Grid 12) := box28249_15_gram34_run0Rows.map Grid.ofRows
private theorem box28249_15_gram34_run0_eq : (box28249_15_gram28_right.bind (run row28249Orientation.signs 4 0x7032327097407032)) = box28249_15_gram34_run0 := by decide +kernel

private theorem box28249_15_gram34_run : box28249_15_gram28_right.bind (run row28249Orientation.signs 4 0x7032327097407032) = box28249_15_gram34_run0 :=
  box28249_15_gram34_run0_eq

private def box28249_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram34_run0 0 0 0 10 (-40222748915222) false).map Grid.toRows)
private def box28249_15_gram34_left : Option (Grid 12) := box28249_15_gram34_leftRows.map Grid.ofRows
private theorem box28249_15_gram34_left_eq : splitChild? row28249Orientation.signs box28249_15_gram34_run0 0 0 0 10 (-40222748915222) false = box28249_15_gram34_left := by decide +kernel

private def box28249_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram34_run0 0 0 0 10 (-40222748915222) true).map Grid.toRows)
private def box28249_15_gram34_right : Option (Grid 12) := box28249_15_gram34_rightRows.map Grid.ofRows
private theorem box28249_15_gram34_right_eq : splitChild? row28249Orientation.signs box28249_15_gram34_run0 0 0 0 10 (-40222748915222) true = box28249_15_gram34_right := by decide +kernel

private def box28249_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram34_left.bind (run row28249Orientation.signs 3 0xa940a430a130))).map Grid.toRows)
private def box28249_15_gram35_run0 : Option (Grid 12) := box28249_15_gram35_run0Rows.map Grid.ofRows
private theorem box28249_15_gram35_run0_eq : (box28249_15_gram34_left.bind (run row28249Orientation.signs 3 0xa940a430a130)) = box28249_15_gram35_run0 := by decide +kernel

private theorem box28249_15_gram35_run : box28249_15_gram34_left.bind (run row28249Orientation.signs 3 0xa940a430a130) = box28249_15_gram35_run0 :=
  box28249_15_gram35_run0_eq

private def box28249_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram35_run0 0 0 0 7 (107346775922147) false).map Grid.toRows)
private def box28249_15_gram35_left : Option (Grid 12) := box28249_15_gram35_leftRows.map Grid.ofRows
private theorem box28249_15_gram35_left_eq : splitChild? row28249Orientation.signs box28249_15_gram35_run0 0 0 0 7 (107346775922147) false = box28249_15_gram35_left := by decide +kernel

private def box28249_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram35_run0 0 0 0 7 (107346775922147) true).map Grid.toRows)
private def box28249_15_gram35_right : Option (Grid 12) := box28249_15_gram35_rightRows.map Grid.ofRows
private theorem box28249_15_gram35_right_eq : splitChild? row28249Orientation.signs box28249_15_gram35_run0 0 0 0 7 (107346775922147) true = box28249_15_gram35_right := by decide +kernel

private def box28249_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram35_left.bind (run row28249Orientation.signs 13 0xb062b7816097879371407394769292a07190a970a37092709740))).map Grid.toRows)
private def box28249_15_gram36_run0 : Option (Grid 12) := box28249_15_gram36_run0Rows.map Grid.ofRows
private theorem box28249_15_gram36_run0_eq : (box28249_15_gram35_left.bind (run row28249Orientation.signs 13 0xb062b7816097879371407394769292a07190a970a37092709740)) = box28249_15_gram36_run0 := by decide +kernel

private theorem box28249_15_gram36_run : box28249_15_gram35_left.bind (run row28249Orientation.signs 13 0xb062b7816097879371407394769292a07190a970a37092709740) = box28249_15_gram36_run0 :=
  box28249_15_gram36_run0_eq

private def box28249_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram36_run0 0 0 0 10 (-60099064705057) false).map Grid.toRows)
private def box28249_15_gram36_left : Option (Grid 12) := box28249_15_gram36_leftRows.map Grid.ofRows
private theorem box28249_15_gram36_left_eq : splitChild? row28249Orientation.signs box28249_15_gram36_run0 0 0 0 10 (-60099064705057) false = box28249_15_gram36_left := by decide +kernel

private def box28249_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram36_run0 0 0 0 10 (-60099064705057) true).map Grid.toRows)
private def box28249_15_gram36_right : Option (Grid 12) := box28249_15_gram36_rightRows.map Grid.ofRows
private theorem box28249_15_gram36_right_eq : splitChild? row28249Orientation.signs box28249_15_gram36_run0 0 0 0 10 (-60099064705057) true = box28249_15_gram36_right := by decide +kernel

private def box28249_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram36_left.bind (run row28249Orientation.signs 32 0xb031b3a0b130b3a8b1a5b084ba32b091b481b371b490b3a8b0a8b296b1a5b072ba32b7a1b4a1b791b481b971b321b3a8b296b4a5b1a5ba32b971b321b7a8b3a8b296b1a5b971ba90b7a8b0a8b796b9a5b1a5769295a187a092a0ba90a190b970951050a9b7a8b0a887a380a3a983a27395715041ba90a34021309510b0a880a375a154a132a0a390a190a970a470a270))).map Grid.toRows)
private def box28249_15_gram37_run0 : Option (Grid 12) := box28249_15_gram37_run0Rows.map Grid.ofRows
private theorem box28249_15_gram37_run0_eq : (box28249_15_gram36_left.bind (run row28249Orientation.signs 32 0xb031b3a0b130b3a8b1a5b084ba32b091b481b371b490b3a8b0a8b296b1a5b072ba32b7a1b4a1b791b481b971b321b3a8b296b4a5b1a5ba32b971b321b7a8b3a8b296b1a5b971ba90b7a8b0a8b796b9a5b1a5769295a187a092a0ba90a190b970951050a9b7a8b0a887a380a3a983a27395715041ba90a34021309510b0a880a375a154a132a0a390a190a970a470a270)) = box28249_15_gram37_run0 := by decide +kernel

private def box28249_15_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram37_run0.bind (run row28249Orientation.signs 32 0xb031b3a0b130b3a8b1a5b084ba32b091b481b371b490b3a8b0a8b296b1a5b072ba32b7a1b4a1b791b481b971b321b3a8b296b4a5b1a5ba32b971b321b7a8b3a8b296b1a5b971ba90b7a8b0a8b796b9a5))).map Grid.toRows)
private def box28249_15_gram37_run32 : Option (Grid 12) := box28249_15_gram37_run32Rows.map Grid.ofRows
private theorem box28249_15_gram37_run32_eq : (box28249_15_gram37_run0.bind (run row28249Orientation.signs 32 0xb031b3a0b130b3a8b1a5b084ba32b091b481b371b490b3a8b0a8b296b1a5b072ba32b7a1b4a1b791b481b971b321b3a8b296b4a5b1a5ba32b971b321b7a8b3a8b296b1a5b971ba90b7a8b0a8b796b9a5)) = box28249_15_gram37_run32 := by decide +kernel

private def box28249_15_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram37_run32.bind (run row28249Orientation.signs 8 0xb031b3a0b130b3a8b1a5b084ba32b091))).map Grid.toRows)
private def box28249_15_gram37_run64 : Option (Grid 12) := box28249_15_gram37_run64Rows.map Grid.ofRows
private theorem box28249_15_gram37_run64_eq : (box28249_15_gram37_run32.bind (run row28249Orientation.signs 8 0xb031b3a0b130b3a8b1a5b084ba32b091)) = box28249_15_gram37_run64 := by decide +kernel

private theorem box28249_15_gram37_run : box28249_15_gram36_left.bind (run row28249Orientation.signs 72 0xb031b3a0b130b3a8b1a5b084ba32b091b481b371b490b3a8b0a8b296b1a5b072ba32b7a1b4a1b791b481b971b321b3a8b296b4a5b1a5ba32b971b321b7a8b3a8b296b1a5b971ba90b7a8b0a8b796b9a5b1a5769295a187a092a0ba90a190b970951050a9b7a8b0a887a380a3a983a27395715041ba90a34021309510b0a880a375a154a132a0a390a190a970a470a270) = box28249_15_gram37_run64 :=
  run_from_eq row28249Orientation.signs 32 40 0xb031b3a0b130b3a8b1a5b084ba32b091b481b371b490b3a8b0a8b296b1a5b072ba32b7a1b4a1b791b481b971b321b3a8b296b4a5b1a5ba32b971b321b7a8b3a8b296b1a5b971ba90b7a8b0a8b796b9a5b1a5769295a187a092a0ba90a190b970951050a9b7a8b0a887a380a3a983a27395715041ba90a34021309510b0a880a375a154a132a0a390a190a970a470a270 box28249_15_gram37_run0_eq (run_from_eq row28249Orientation.signs 32 8 0xb031b3a0b130b3a8b1a5b084ba32b091b481b371b490b3a8b0a8b296b1a5b072ba32b7a1b4a1b791b481b971b321b3a8b296b4a5b1a5ba32b971b321b7a8b3a8b296b1a5b971ba90b7a8b0a8b796b9a5 box28249_15_gram37_run32_eq (box28249_15_gram37_run64_eq))

def box28249_15_gram37 : Tree 12 := .close 72 0xb031b3a0b130b3a8b1a5b084ba32b091b481b371b490b3a8b0a8b296b1a5b072ba32b7a1b4a1b791b481b971b321b3a8b296b4a5b1a5ba32b971b321b7a8b3a8b296b1a5b971ba90b7a8b0a8b796b9a5b1a5769295a187a092a0ba90a190b970951050a9b7a8b0a887a380a3a983a27395715041ba90a34021309510b0a880a375a154a132a0a390a190a970a470a270
private theorem box28249_15_gram37_checked : box28249_15_gram37.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box28249_15_gram37_run (by decide +kernel)

private def box28249_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram36_right.bind (run row28249Orientation.signs 32 0xba93a3b2b3a2a9b1ba51b341b9a0b4a0ba90b490b190b296b1a5b084ba91b091b981b481ba71b490b0a8b1a58493b073b3a2b791b981b481ba71b7a8b296b1a5b791b981b971ba909840b0a8b796b4a5b1a5849354a1b9a0ba90a190b970a94098408130b7a8b0a887a380a3ba8192a032a0a190a970a470a370a270))).map Grid.toRows)
private def box28249_15_gram38_run0 : Option (Grid 12) := box28249_15_gram38_run0Rows.map Grid.ofRows
private theorem box28249_15_gram38_run0_eq : (box28249_15_gram36_right.bind (run row28249Orientation.signs 32 0xba93a3b2b3a2a9b1ba51b341b9a0b4a0ba90b490b190b296b1a5b084ba91b091b981b481ba71b490b0a8b1a58493b073b3a2b791b981b481ba71b7a8b296b1a5b791b981b971ba909840b0a8b796b4a5b1a5849354a1b9a0ba90a190b970a94098408130b7a8b0a887a380a3ba8192a032a0a190a970a470a370a270)) = box28249_15_gram38_run0 := by decide +kernel

private def box28249_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram38_run0.bind (run row28249Orientation.signs 30 0xba93a3b2b3a2a9b1ba51b341b9a0b4a0ba90b490b190b296b1a5b084ba91b091b981b481ba71b490b0a8b1a58493b073b3a2b791b981b481ba71b7a8))).map Grid.toRows)
private def box28249_15_gram38_run32 : Option (Grid 12) := box28249_15_gram38_run32Rows.map Grid.ofRows
private theorem box28249_15_gram38_run32_eq : (box28249_15_gram38_run0.bind (run row28249Orientation.signs 30 0xba93a3b2b3a2a9b1ba51b341b9a0b4a0ba90b490b190b296b1a5b084ba91b091b981b481ba71b490b0a8b1a58493b073b3a2b791b981b481ba71b7a8)) = box28249_15_gram38_run32 := by decide +kernel

private theorem box28249_15_gram38_run : box28249_15_gram36_right.bind (run row28249Orientation.signs 62 0xba93a3b2b3a2a9b1ba51b341b9a0b4a0ba90b490b190b296b1a5b084ba91b091b981b481ba71b490b0a8b1a58493b073b3a2b791b981b481ba71b7a8b296b1a5b791b981b971ba909840b0a8b796b4a5b1a5849354a1b9a0ba90a190b970a94098408130b7a8b0a887a380a3ba8192a032a0a190a970a470a370a270) = box28249_15_gram38_run32 :=
  run_from_eq row28249Orientation.signs 32 30 0xba93a3b2b3a2a9b1ba51b341b9a0b4a0ba90b490b190b296b1a5b084ba91b091b981b481ba71b490b0a8b1a58493b073b3a2b791b981b481ba71b7a8b296b1a5b791b981b971ba909840b0a8b796b4a5b1a5849354a1b9a0ba90a190b970a94098408130b7a8b0a887a380a3ba8192a032a0a190a970a470a370a270 box28249_15_gram38_run0_eq (box28249_15_gram38_run32_eq)

def box28249_15_gram38 : Tree 12 := .close 62 0xba93a3b2b3a2a9b1ba51b341b9a0b4a0ba90b490b190b296b1a5b084ba91b091b981b481ba71b490b0a8b1a58493b073b3a2b791b981b481ba71b7a8b296b1a5b791b981b971ba909840b0a8b796b4a5b1a5849354a1b9a0ba90a190b970a94098408130b7a8b0a887a380a3ba8192a032a0a190a970a470a370a270
private theorem box28249_15_gram38_checked : box28249_15_gram38.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box28249_15_gram38_run (by decide +kernel)

def box28249_15_gram36 : Tree 12 := .split 13 0xb062b7816097879371407394769292a07190a970a37092709740 0 10 (-60099064705057) box28249_15_gram37 box28249_15_gram38
private theorem box28249_15_gram36_checked : box28249_15_gram36.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box28249_15_gram36_run box28249_15_gram36_left_eq box28249_15_gram36_right_eq box28249_15_gram37_checked box28249_15_gram38_checked

private def box28249_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram35_right.bind (run row28249Orientation.signs 28 0x2130b29621737032b9a192a032a0a190a970a370a27097407140b1a580a37032ba8132a0a190a970a370a2709740703232a0a370a2707320))).map Grid.toRows)
private def box28249_15_gram39_run0 : Option (Grid 12) := box28249_15_gram39_run0Rows.map Grid.ofRows
private theorem box28249_15_gram39_run0_eq : (box28249_15_gram35_right.bind (run row28249Orientation.signs 28 0x2130b29621737032b9a192a032a0a190a970a370a27097407140b1a580a37032ba8132a0a190a970a370a2709740703232a0a370a2707320)) = box28249_15_gram39_run0 := by decide +kernel

private theorem box28249_15_gram39_run : box28249_15_gram35_right.bind (run row28249Orientation.signs 28 0x2130b29621737032b9a192a032a0a190a970a370a27097407140b1a580a37032ba8132a0a190a970a370a2709740703232a0a370a2707320) = box28249_15_gram39_run0 :=
  box28249_15_gram39_run0_eq

private def box28249_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram39_run0 0 0 0 10 (-60099064705057) false).map Grid.toRows)
private def box28249_15_gram39_left : Option (Grid 12) := box28249_15_gram39_leftRows.map Grid.ofRows
private theorem box28249_15_gram39_left_eq : splitChild? row28249Orientation.signs box28249_15_gram39_run0 0 0 0 10 (-60099064705057) false = box28249_15_gram39_left := by decide +kernel

private def box28249_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_15_gram39_run0 0 0 0 10 (-60099064705057) true).map Grid.toRows)
private def box28249_15_gram39_right : Option (Grid 12) := box28249_15_gram39_rightRows.map Grid.ofRows
private theorem box28249_15_gram39_right_eq : splitChild? row28249Orientation.signs box28249_15_gram39_run0 0 0 0 10 (-60099064705057) true = box28249_15_gram39_right := by decide +kernel

private def box28249_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram39_left.bind (run row28249Orientation.signs 32 0xb3a2ba82b382a382a2b182b13271ba2182a0a2707140712021b8b296b1a580a3b9832173b3a2703282b1ba2192a082a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba2192a032a0a190a270a940a430a130))).map Grid.toRows)
private def box28249_15_gram40_run0 : Option (Grid 12) := box28249_15_gram40_run0Rows.map Grid.ofRows
private theorem box28249_15_gram40_run0_eq : (box28249_15_gram39_left.bind (run row28249Orientation.signs 32 0xb3a2ba82b382a382a2b182b13271ba2182a0a2707140712021b8b296b1a580a3b9832173b3a2703282b1ba2192a082a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba2192a032a0a190a270a940a430a130)) = box28249_15_gram40_run0 := by decide +kernel

private def box28249_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram40_run0.bind (run row28249Orientation.signs 13 0xb3a2ba82b382a382a2b182b13271ba2182a0a2707140712021b8))).map Grid.toRows)
private def box28249_15_gram40_run32 : Option (Grid 12) := box28249_15_gram40_run32Rows.map Grid.ofRows
private theorem box28249_15_gram40_run32_eq : (box28249_15_gram40_run0.bind (run row28249Orientation.signs 13 0xb3a2ba82b382a382a2b182b13271ba2182a0a2707140712021b8)) = box28249_15_gram40_run32 := by decide +kernel

private theorem box28249_15_gram40_run : box28249_15_gram39_left.bind (run row28249Orientation.signs 45 0xb3a2ba82b382a382a2b182b13271ba2182a0a2707140712021b8b296b1a580a3b9832173b3a2703282b1ba2192a082a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba2192a032a0a190a270a940a430a130) = box28249_15_gram40_run32 :=
  run_from_eq row28249Orientation.signs 32 13 0xb3a2ba82b382a382a2b182b13271ba2182a0a2707140712021b8b296b1a580a3b9832173b3a2703282b1ba2192a082a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba2192a032a0a190a270a940a430a130 box28249_15_gram40_run0_eq (box28249_15_gram40_run32_eq)

def box28249_15_gram40 : Tree 12 := .close 45 0xb3a2ba82b382a382a2b182b13271ba2182a0a2707140712021b8b296b1a580a3b9832173b3a2703282b1ba2192a082a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba2192a032a0a190a270a940a430a130
private theorem box28249_15_gram40_checked : box28249_15_gram40.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram39_left = true :=
  Tree.checkToFrom_close_eq box28249_15_gram40_run (by decide +kernel)

private def box28249_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram39_right.bind (run row28249Orientation.signs 32 0xb082b0728072b762873282b1b781827081302130b0a882a7b296b9a5b7a5b1a587a375a380a39573217395a1ba8192a032a0a190a970a370a270a940a430a130))).map Grid.toRows)
private def box28249_15_gram41_run0 : Option (Grid 12) := box28249_15_gram41_run0Rows.map Grid.ofRows
private theorem box28249_15_gram41_run0_eq : (box28249_15_gram39_right.bind (run row28249Orientation.signs 32 0xb082b0728072b762873282b1b781827081302130b0a882a7b296b9a5b7a5b1a587a375a380a39573217395a1ba8192a032a0a190a970a370a270a940a430a130)) = box28249_15_gram41_run0 := by decide +kernel

private theorem box28249_15_gram41_run : box28249_15_gram39_right.bind (run row28249Orientation.signs 32 0xb082b0728072b762873282b1b781827081302130b0a882a7b296b9a5b7a5b1a587a375a380a39573217395a1ba8192a032a0a190a970a370a270a940a430a130) = box28249_15_gram41_run0 :=
  box28249_15_gram41_run0_eq

def box28249_15_gram41 : Tree 12 := .close 32 0xb082b0728072b762873282b1b781827081302130b0a882a7b296b9a5b7a5b1a587a375a380a39573217395a1ba8192a032a0a190a970a370a270a940a430a130
private theorem box28249_15_gram41_checked : box28249_15_gram41.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram39_right = true :=
  Tree.checkToFrom_close_eq box28249_15_gram41_run (by decide +kernel)

def box28249_15_gram39 : Tree 12 := .split 28 0x2130b29621737032b9a192a032a0a190a970a370a27097407140b1a580a37032ba8132a0a190a970a370a2709740703232a0a370a2707320 0 10 (-60099064705057) box28249_15_gram40 box28249_15_gram41
private theorem box28249_15_gram39_checked : box28249_15_gram39.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box28249_15_gram39_run box28249_15_gram39_left_eq box28249_15_gram39_right_eq box28249_15_gram40_checked box28249_15_gram41_checked

def box28249_15_gram35 : Tree 12 := .split 3 0xa940a430a130 0 7 (107346775922147) box28249_15_gram36 box28249_15_gram39
private theorem box28249_15_gram35_checked : box28249_15_gram35.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box28249_15_gram35_run box28249_15_gram35_left_eq box28249_15_gram35_right_eq box28249_15_gram36_checked box28249_15_gram39_checked

private def box28249_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram34_right.bind (run row28249Orientation.signs 32 0xb190b1808130b1a580b4b08480a3b091b481ba90b490b1a5b0848493b491ba81b981b481b9a0a190a370a9409840a43084308130b0a8b1a580a370a3a073ba8173a0a190a970a470a370))).map Grid.toRows)
private def box28249_15_gram42_run0 : Option (Grid 12) := box28249_15_gram42_run0Rows.map Grid.ofRows
private theorem box28249_15_gram42_run0_eq : (box28249_15_gram34_right.bind (run row28249Orientation.signs 32 0xb190b1808130b1a580b4b08480a3b091b481ba90b490b1a5b0848493b491ba81b981b481b9a0a190a370a9409840a43084308130b0a8b1a580a370a3a073ba8173a0a190a970a470a370)) = box28249_15_gram42_run0 := by decide +kernel

private def box28249_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_15_gram42_run0.bind (run row28249Orientation.signs 5 0xb190b1808130b1a580b4))).map Grid.toRows)
private def box28249_15_gram42_run32 : Option (Grid 12) := box28249_15_gram42_run32Rows.map Grid.ofRows
private theorem box28249_15_gram42_run32_eq : (box28249_15_gram42_run0.bind (run row28249Orientation.signs 5 0xb190b1808130b1a580b4)) = box28249_15_gram42_run32 := by decide +kernel

private theorem box28249_15_gram42_run : box28249_15_gram34_right.bind (run row28249Orientation.signs 37 0xb190b1808130b1a580b4b08480a3b091b481ba90b490b1a5b0848493b491ba81b981b481b9a0a190a370a9409840a43084308130b0a8b1a580a370a3a073ba8173a0a190a970a470a370) = box28249_15_gram42_run32 :=
  run_from_eq row28249Orientation.signs 32 5 0xb190b1808130b1a580b4b08480a3b091b481ba90b490b1a5b0848493b491ba81b981b481b9a0a190a370a9409840a43084308130b0a8b1a580a370a3a073ba8173a0a190a970a470a370 box28249_15_gram42_run0_eq (box28249_15_gram42_run32_eq)

def box28249_15_gram42 : Tree 12 := .close 37 0xb190b1808130b1a580b4b08480a3b091b481ba90b490b1a5b0848493b491ba81b981b481b9a0a190a370a9409840a43084308130b0a8b1a580a370a3a073ba8173a0a190a970a470a370
private theorem box28249_15_gram42_checked : box28249_15_gram42.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box28249_15_gram42_run (by decide +kernel)

def box28249_15_gram34 : Tree 12 := .split 4 0x7032327097407032 0 10 (-40222748915222) box28249_15_gram35 box28249_15_gram42
private theorem box28249_15_gram34_checked : box28249_15_gram34.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box28249_15_gram34_run box28249_15_gram34_left_eq box28249_15_gram34_right_eq box28249_15_gram35_checked box28249_15_gram42_checked

def box28249_15_gram28 : Tree 12 := .split 2 0xa930a430 0 7 (82338199613548) box28249_15_gram29 box28249_15_gram34
theorem box28249_15_gram28_checked : box28249_15_gram28.checkToFrom row28249Orientation.signs (fun _ => false) box28249_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_15_gram28_run box28249_15_gram28_left_eq box28249_15_gram28_right_eq box28249_15_gram29_checked box28249_15_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
