module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box08.Bounds

/-! # Gram checks for row 8145 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_8_gram1_run : box8145_8_gram0_left.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram0_left :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram0_left

private def box8145_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram0_left 0 0 5 6 (110333807079551) false).map Grid.toRows)
private def box8145_8_gram1_left : Option (Grid 12) := box8145_8_gram1_leftRows.map Grid.ofRows
private theorem box8145_8_gram1_left_eq : splitChild? row8145Orientation.signs box8145_8_gram0_left 0 0 5 6 (110333807079551) false = box8145_8_gram1_left := by decide +kernel

private def box8145_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram0_left 0 0 5 6 (110333807079551) true).map Grid.toRows)
private def box8145_8_gram1_right : Option (Grid 12) := box8145_8_gram1_rightRows.map Grid.ofRows
private theorem box8145_8_gram1_right_eq : splitChild? row8145Orientation.signs box8145_8_gram0_left 0 0 5 6 (110333807079551) true = box8145_8_gram1_right := by decide +kernel

private theorem box8145_8_gram2_run : box8145_8_gram1_left.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram1_left :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram1_left

private def box8145_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram1_left 0 0 1 5 (-11855182823638) false).map Grid.toRows)
private def box8145_8_gram2_left : Option (Grid 12) := box8145_8_gram2_leftRows.map Grid.ofRows
private theorem box8145_8_gram2_left_eq : splitChild? row8145Orientation.signs box8145_8_gram1_left 0 0 1 5 (-11855182823638) false = box8145_8_gram2_left := by decide +kernel

private def box8145_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram1_left 0 0 1 5 (-11855182823638) true).map Grid.toRows)
private def box8145_8_gram2_right : Option (Grid 12) := box8145_8_gram2_rightRows.map Grid.ofRows
private theorem box8145_8_gram2_right_eq : splitChild? row8145Orientation.signs box8145_8_gram1_left 0 0 1 5 (-11855182823638) true = box8145_8_gram2_right := by decide +kernel

private def box8145_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram2_left.bind (run row8145Orientation.signs 32 0x82a68165218461542154a152514286516521542182a68165218461542154514286516521542182a6816521842154514286516521542182a68165218451428651652182a68165218451428651652182a681652184514286516521816521845142652182a681652184865182a68165514286516521218482a6816586518241a26581652154546186516521))).map Grid.toRows)
private def box8145_8_gram3_run0 : Option (Grid 12) := box8145_8_gram3_run0Rows.map Grid.ofRows
private theorem box8145_8_gram3_run0_eq : (box8145_8_gram2_left.bind (run row8145Orientation.signs 32 0x82a68165218461542154a152514286516521542182a68165218461542154514286516521542182a6816521842154514286516521542182a68165218451428651652182a68165218451428651652182a681652184514286516521816521845142652182a681652184865182a68165514286516521218482a6816586518241a26581652154546186516521)) = box8145_8_gram3_run0 := by decide +kernel

private def box8145_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram3_run0.bind (run row8145Orientation.signs 32 0x82a68165218461542154a152514286516521542182a68165218461542154514286516521542182a6816521842154514286516521542182a68165218451428651652182a6816521845142))).map Grid.toRows)
private def box8145_8_gram3_run32 : Option (Grid 12) := box8145_8_gram3_run32Rows.map Grid.ofRows
private theorem box8145_8_gram3_run32_eq : (box8145_8_gram3_run0.bind (run row8145Orientation.signs 32 0x82a68165218461542154a152514286516521542182a68165218461542154514286516521542182a6816521842154514286516521542182a68165218451428651652182a6816521845142)) = box8145_8_gram3_run32 := by decide +kernel

private def box8145_8_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram3_run32.bind (run row8145Orientation.signs 5 0x82a68165218461542154))).map Grid.toRows)
private def box8145_8_gram3_run64 : Option (Grid 12) := box8145_8_gram3_run64Rows.map Grid.ofRows
private theorem box8145_8_gram3_run64_eq : (box8145_8_gram3_run32.bind (run row8145Orientation.signs 5 0x82a68165218461542154)) = box8145_8_gram3_run64 := by decide +kernel

private theorem box8145_8_gram3_run : box8145_8_gram2_left.bind (run row8145Orientation.signs 69 0x82a68165218461542154a152514286516521542182a68165218461542154514286516521542182a6816521842154514286516521542182a68165218451428651652182a68165218451428651652182a681652184514286516521816521845142652182a681652184865182a68165514286516521218482a6816586518241a26581652154546186516521) = box8145_8_gram3_run64 :=
  run_from_eq row8145Orientation.signs 32 37 0x82a68165218461542154a152514286516521542182a68165218461542154514286516521542182a6816521842154514286516521542182a68165218451428651652182a68165218451428651652182a681652184514286516521816521845142652182a681652184865182a68165514286516521218482a6816586518241a26581652154546186516521 box8145_8_gram3_run0_eq (run_from_eq row8145Orientation.signs 32 5 0x82a68165218461542154a152514286516521542182a68165218461542154514286516521542182a6816521842154514286516521542182a68165218451428651652182a6816521845142 box8145_8_gram3_run32_eq (box8145_8_gram3_run64_eq))

private def box8145_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram3_run64 0 0 5 6 (74651838302924) false).map Grid.toRows)
private def box8145_8_gram3_left : Option (Grid 12) := box8145_8_gram3_leftRows.map Grid.ofRows
private theorem box8145_8_gram3_left_eq : splitChild? row8145Orientation.signs box8145_8_gram3_run64 0 0 5 6 (74651838302924) false = box8145_8_gram3_left := by decide +kernel

private def box8145_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram3_run64 0 0 5 6 (74651838302924) true).map Grid.toRows)
private def box8145_8_gram3_right : Option (Grid 12) := box8145_8_gram3_rightRows.map Grid.ofRows
private theorem box8145_8_gram3_right_eq : splitChild? row8145Orientation.signs box8145_8_gram3_run64 0 0 5 6 (74651838302924) true = box8145_8_gram3_right := by decide +kernel

private def box8145_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram3_left.bind (run row8145Orientation.signs 27 0x85a28541823154218321321082a62184215486a28342814286514251824154214321321082a6a2658165218421545142865165215421))).map Grid.toRows)
private def box8145_8_gram4_run0 : Option (Grid 12) := box8145_8_gram4_run0Rows.map Grid.ofRows
private theorem box8145_8_gram4_run0_eq : (box8145_8_gram3_left.bind (run row8145Orientation.signs 27 0x85a28541823154218321321082a62184215486a28342814286514251824154214321321082a6a2658165218421545142865165215421)) = box8145_8_gram4_run0 := by decide +kernel

private theorem box8145_8_gram4_run : box8145_8_gram3_left.bind (run row8145Orientation.signs 27 0x85a28541823154218321321082a62184215486a28342814286514251824154214321321082a6a2658165218421545142865165215421) = box8145_8_gram4_run0 :=
  box8145_8_gram4_run0_eq

def box8145_8_gram4 : Tree 12 := .close 27 0x85a28541823154218321321082a62184215486a28342814286514251824154214321321082a6a2658165218421545142865165215421
private theorem box8145_8_gram4_checked : box8145_8_gram4.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram4_run (by decide +kernel)

private def box8145_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram3_right.bind (run row8145Orientation.signs 13 0xa184a461a19881a6a165a184915461549142a461546186519251))).map Grid.toRows)
private def box8145_8_gram5_run0 : Option (Grid 12) := box8145_8_gram5_run0Rows.map Grid.ofRows
private theorem box8145_8_gram5_run0_eq : (box8145_8_gram3_right.bind (run row8145Orientation.signs 13 0xa184a461a19881a6a165a184915461549142a461546186519251)) = box8145_8_gram5_run0 := by decide +kernel

private theorem box8145_8_gram5_run : box8145_8_gram3_right.bind (run row8145Orientation.signs 13 0xa184a461a19881a6a165a184915461549142a461546186519251) = box8145_8_gram5_run0 :=
  box8145_8_gram5_run0_eq

def box8145_8_gram5 : Tree 12 := .close 13 0xa184a461a19881a6a165a184915461549142a461546186519251
private theorem box8145_8_gram5_checked : box8145_8_gram5.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram5_run (by decide +kernel)

def box8145_8_gram3 : Tree 12 := .split 69 0x82a68165218461542154a152514286516521542182a68165218461542154514286516521542182a6816521842154514286516521542182a68165218451428651652182a68165218451428651652182a681652184514286516521816521845142652182a681652184865182a68165514286516521218482a6816586518241a26581652154546186516521 5 6 (74651838302924) box8145_8_gram4 box8145_8_gram5
private theorem box8145_8_gram3_checked : box8145_8_gram3.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram3_run box8145_8_gram3_left_eq box8145_8_gram3_right_eq box8145_8_gram4_checked box8145_8_gram5_checked

private theorem box8145_8_gram6_run : box8145_8_gram2_right.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram2_right :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram2_right

private def box8145_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram2_right 0 0 4 5 (86140137893235) false).map Grid.toRows)
private def box8145_8_gram6_left : Option (Grid 12) := box8145_8_gram6_leftRows.map Grid.ofRows
private theorem box8145_8_gram6_left_eq : splitChild? row8145Orientation.signs box8145_8_gram2_right 0 0 4 5 (86140137893235) false = box8145_8_gram6_left := by decide +kernel

private def box8145_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram2_right 0 0 4 5 (86140137893235) true).map Grid.toRows)
private def box8145_8_gram6_right : Option (Grid 12) := box8145_8_gram6_rightRows.map Grid.ofRows
private theorem box8145_8_gram6_right_eq : splitChild? row8145Orientation.signs box8145_8_gram2_right 0 0 4 5 (86140137893235) true = box8145_8_gram6_right := by decide +kernel

private theorem box8145_8_gram7_run : box8145_8_gram6_left.bind (run row8145Orientation.signs 0 0x0) = box8145_8_gram6_left :=
  run_from_zero row8145Orientation.signs 0 box8145_8_gram6_left

private def box8145_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram6_left 0 0 5 6 (66282420738821) false).map Grid.toRows)
private def box8145_8_gram7_left : Option (Grid 12) := box8145_8_gram7_leftRows.map Grid.ofRows
private theorem box8145_8_gram7_left_eq : splitChild? row8145Orientation.signs box8145_8_gram6_left 0 0 5 6 (66282420738821) false = box8145_8_gram7_left := by decide +kernel

private def box8145_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram6_left 0 0 5 6 (66282420738821) true).map Grid.toRows)
private def box8145_8_gram7_right : Option (Grid 12) := box8145_8_gram7_rightRows.map Grid.ofRows
private theorem box8145_8_gram7_right_eq : splitChild? row8145Orientation.signs box8145_8_gram6_left 0 0 5 6 (66282420738821) true = box8145_8_gram7_right := by decide +kernel

private def box8145_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram7_left.bind (run row8145Orientation.signs 3 0xa26565a2a265))).map Grid.toRows)
private def box8145_8_gram8_run0 : Option (Grid 12) := box8145_8_gram8_run0Rows.map Grid.ofRows
private theorem box8145_8_gram8_run0_eq : (box8145_8_gram7_left.bind (run row8145Orientation.signs 3 0xa26565a2a265)) = box8145_8_gram8_run0 := by decide +kernel

private theorem box8145_8_gram8_run : box8145_8_gram7_left.bind (run row8145Orientation.signs 3 0xa26565a2a265) = box8145_8_gram8_run0 :=
  box8145_8_gram8_run0_eq

def box8145_8_gram8 : Tree 12 := .close 3 0xa26565a2a265
private theorem box8145_8_gram8_checked : box8145_8_gram8.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram8_run (by decide +kernel)

private def box8145_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram7_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_8_gram9_run0 : Option (Grid 12) := box8145_8_gram9_run0Rows.map Grid.ofRows
private theorem box8145_8_gram9_run0_eq : (box8145_8_gram7_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_8_gram9_run0 := by decide +kernel

private theorem box8145_8_gram9_run : box8145_8_gram7_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_8_gram9_run0 :=
  box8145_8_gram9_run0_eq

private def box8145_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram9_run0 0 0 1 5 (24639482030453) false).map Grid.toRows)
private def box8145_8_gram9_left : Option (Grid 12) := box8145_8_gram9_leftRows.map Grid.ofRows
private theorem box8145_8_gram9_left_eq : splitChild? row8145Orientation.signs box8145_8_gram9_run0 0 0 1 5 (24639482030453) false = box8145_8_gram9_left := by decide +kernel

private def box8145_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram9_run0 0 0 1 5 (24639482030453) true).map Grid.toRows)
private def box8145_8_gram9_right : Option (Grid 12) := box8145_8_gram9_rightRows.map Grid.ofRows
private theorem box8145_8_gram9_right_eq : splitChild? row8145Orientation.signs box8145_8_gram9_run0 0 0 1 5 (24639482030453) true = box8145_8_gram9_right := by decide +kernel

private def box8145_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram9_left.bind (run row8145Orientation.signs 10 0xa461a184a461a184a461a184a461a1658165a152))).map Grid.toRows)
private def box8145_8_gram10_run0 : Option (Grid 12) := box8145_8_gram10_run0Rows.map Grid.ofRows
private theorem box8145_8_gram10_run0_eq : (box8145_8_gram9_left.bind (run row8145Orientation.signs 10 0xa461a184a461a184a461a184a461a1658165a152)) = box8145_8_gram10_run0 := by decide +kernel

private theorem box8145_8_gram10_run : box8145_8_gram9_left.bind (run row8145Orientation.signs 10 0xa461a184a461a184a461a184a461a1658165a152) = box8145_8_gram10_run0 :=
  box8145_8_gram10_run0_eq

private def box8145_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram10_run0 0 0 4 5 (54185586145663) false).map Grid.toRows)
private def box8145_8_gram10_left : Option (Grid 12) := box8145_8_gram10_leftRows.map Grid.ofRows
private theorem box8145_8_gram10_left_eq : splitChild? row8145Orientation.signs box8145_8_gram10_run0 0 0 4 5 (54185586145663) false = box8145_8_gram10_left := by decide +kernel

private def box8145_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram10_run0 0 0 4 5 (54185586145663) true).map Grid.toRows)
private def box8145_8_gram10_right : Option (Grid 12) := box8145_8_gram10_rightRows.map Grid.ofRows
private theorem box8145_8_gram10_right_eq : splitChild? row8145Orientation.signs box8145_8_gram10_run0 0 0 4 5 (54185586145663) true = box8145_8_gram10_right := by decide +kernel

private def box8145_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram10_left.bind (run row8145Orientation.signs 27 0x658185618651854185a681a686a5a165a18461848651854181a686a5a184a461865185418165a1848654a46185418165865461548541))).map Grid.toRows)
private def box8145_8_gram11_run0 : Option (Grid 12) := box8145_8_gram11_run0Rows.map Grid.ofRows
private theorem box8145_8_gram11_run0_eq : (box8145_8_gram10_left.bind (run row8145Orientation.signs 27 0x658185618651854185a681a686a5a165a18461848651854181a686a5a184a461865185418165a1848654a46185418165865461548541)) = box8145_8_gram11_run0 := by decide +kernel

private theorem box8145_8_gram11_run : box8145_8_gram10_left.bind (run row8145Orientation.signs 27 0x658185618651854185a681a686a5a165a18461848651854181a686a5a184a461865185418165a1848654a46185418165865461548541) = box8145_8_gram11_run0 :=
  box8145_8_gram11_run0_eq

def box8145_8_gram11 : Tree 12 := .close 27 0x658185618651854185a681a686a5a165a18461848651854181a686a5a184a461865185418165a1848654a46185418165865461548541
private theorem box8145_8_gram11_checked : box8145_8_gram11.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram11_run (by decide +kernel)

private def box8145_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram10_right.bind (run row8145Orientation.signs 28 0x51a8a19885a681a651a686a561a5a165a18461848691a46196519641854186b991a881a6a1658165a18491649654865491546154a4526541))).map Grid.toRows)
private def box8145_8_gram12_run0 : Option (Grid 12) := box8145_8_gram12_run0Rows.map Grid.ofRows
private theorem box8145_8_gram12_run0_eq : (box8145_8_gram10_right.bind (run row8145Orientation.signs 28 0x51a8a19885a681a651a686a561a5a165a18461848691a46196519641854186b991a881a6a1658165a18491649654865491546154a4526541)) = box8145_8_gram12_run0 := by decide +kernel

private theorem box8145_8_gram12_run : box8145_8_gram10_right.bind (run row8145Orientation.signs 28 0x51a8a19885a681a651a686a561a5a165a18461848691a46196519641854186b991a881a6a1658165a18491649654865491546154a4526541) = box8145_8_gram12_run0 :=
  box8145_8_gram12_run0_eq

def box8145_8_gram12 : Tree 12 := .close 28 0x51a8a19885a681a651a686a561a5a165a18461848691a46196519641854186b991a881a6a1658165a18491649654865491546154a4526541
private theorem box8145_8_gram12_checked : box8145_8_gram12.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram12_run (by decide +kernel)

def box8145_8_gram10 : Tree 12 := .split 10 0xa461a184a461a184a461a184a461a1658165a152 4 5 (54185586145663) box8145_8_gram11 box8145_8_gram12
private theorem box8145_8_gram10_checked : box8145_8_gram10.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram10_run box8145_8_gram10_left_eq box8145_8_gram10_right_eq box8145_8_gram11_checked box8145_8_gram12_checked

private def box8145_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram9_right.bind (run row8145Orientation.signs 1 0xa152))).map Grid.toRows)
private def box8145_8_gram13_run0 : Option (Grid 12) := box8145_8_gram13_run0Rows.map Grid.ofRows
private theorem box8145_8_gram13_run0_eq : (box8145_8_gram9_right.bind (run row8145Orientation.signs 1 0xa152)) = box8145_8_gram13_run0 := by decide +kernel

private theorem box8145_8_gram13_run : box8145_8_gram9_right.bind (run row8145Orientation.signs 1 0xa152) = box8145_8_gram13_run0 :=
  box8145_8_gram13_run0_eq

private def box8145_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram13_run0 0 0 4 5 (54185586145663) false).map Grid.toRows)
private def box8145_8_gram13_left : Option (Grid 12) := box8145_8_gram13_leftRows.map Grid.ofRows
private theorem box8145_8_gram13_left_eq : splitChild? row8145Orientation.signs box8145_8_gram13_run0 0 0 4 5 (54185586145663) false = box8145_8_gram13_left := by decide +kernel

private def box8145_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram13_run0 0 0 4 5 (54185586145663) true).map Grid.toRows)
private def box8145_8_gram13_right : Option (Grid 12) := box8145_8_gram13_rightRows.map Grid.ofRows
private theorem box8145_8_gram13_right_eq : splitChild? row8145Orientation.signs box8145_8_gram13_run0 0 0 4 5 (54185586145663) true = box8145_8_gram13_right := by decide +kernel

private def box8145_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram13_left.bind (run row8145Orientation.signs 5 0x2130321086b996542154))).map Grid.toRows)
private def box8145_8_gram14_run0 : Option (Grid 12) := box8145_8_gram14_run0Rows.map Grid.ofRows
private theorem box8145_8_gram14_run0_eq : (box8145_8_gram13_left.bind (run row8145Orientation.signs 5 0x2130321086b996542154)) = box8145_8_gram14_run0 := by decide +kernel

private theorem box8145_8_gram14_run : box8145_8_gram13_left.bind (run row8145Orientation.signs 5 0x2130321086b996542154) = box8145_8_gram14_run0 :=
  box8145_8_gram14_run0_eq

private def box8145_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram14_run0 0 0 5 6 (88308113909186) false).map Grid.toRows)
private def box8145_8_gram14_left : Option (Grid 12) := box8145_8_gram14_leftRows.map Grid.ofRows
private theorem box8145_8_gram14_left_eq : splitChild? row8145Orientation.signs box8145_8_gram14_run0 0 0 5 6 (88308113909186) false = box8145_8_gram14_left := by decide +kernel

private def box8145_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram14_run0 0 0 5 6 (88308113909186) true).map Grid.toRows)
private def box8145_8_gram14_right : Option (Grid 12) := box8145_8_gram14_rightRows.map Grid.ofRows
private theorem box8145_8_gram14_right_eq : splitChild? row8145Orientation.signs box8145_8_gram14_run0 0 0 5 6 (88308113909186) true = box8145_8_gram14_right := by decide +kernel

private def box8145_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram14_left.bind (run row8145Orientation.signs 32 0x83212130321082a686a521848342814285418241432121304310321085a682a681a621a686a5a1848654854142a681a6a465a1848654a4528541a265a16581658654))).map Grid.toRows)
private def box8145_8_gram15_run0 : Option (Grid 12) := box8145_8_gram15_run0Rows.map Grid.ofRows
private theorem box8145_8_gram15_run0_eq : (box8145_8_gram14_left.bind (run row8145Orientation.signs 32 0x83212130321082a686a521848342814285418241432121304310321085a682a681a621a686a5a1848654854142a681a6a465a1848654a4528541a265a16581658654)) = box8145_8_gram15_run0 := by decide +kernel

private def box8145_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram15_run0.bind (run row8145Orientation.signs 1 0x8321))).map Grid.toRows)
private def box8145_8_gram15_run32 : Option (Grid 12) := box8145_8_gram15_run32Rows.map Grid.ofRows
private theorem box8145_8_gram15_run32_eq : (box8145_8_gram15_run0.bind (run row8145Orientation.signs 1 0x8321)) = box8145_8_gram15_run32 := by decide +kernel

private theorem box8145_8_gram15_run : box8145_8_gram14_left.bind (run row8145Orientation.signs 33 0x83212130321082a686a521848342814285418241432121304310321085a682a681a621a686a5a1848654854142a681a6a465a1848654a4528541a265a16581658654) = box8145_8_gram15_run32 :=
  run_from_eq row8145Orientation.signs 32 1 0x83212130321082a686a521848342814285418241432121304310321085a682a681a621a686a5a1848654854142a681a6a465a1848654a4528541a265a16581658654 box8145_8_gram15_run0_eq (box8145_8_gram15_run32_eq)

def box8145_8_gram15 : Tree 12 := .close 33 0x83212130321082a686a521848342814285418241432121304310321085a682a681a621a686a5a1848654854142a681a6a465a1848654a4528541a265a16581658654
private theorem box8145_8_gram15_checked : box8145_8_gram15.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram15_run (by decide +kernel)

private def box8145_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram14_right.bind (run row8145Orientation.signs 25 0x82a5854182412130321085a642a681a686a5a465a165a1848654a45281526152854182412130321082a6a265816521658654))).map Grid.toRows)
private def box8145_8_gram16_run0 : Option (Grid 12) := box8145_8_gram16_run0Rows.map Grid.ofRows
private theorem box8145_8_gram16_run0_eq : (box8145_8_gram14_right.bind (run row8145Orientation.signs 25 0x82a5854182412130321085a642a681a686a5a465a165a1848654a45281526152854182412130321082a6a265816521658654)) = box8145_8_gram16_run0 := by decide +kernel

private theorem box8145_8_gram16_run : box8145_8_gram14_right.bind (run row8145Orientation.signs 25 0x82a5854182412130321085a642a681a686a5a465a165a1848654a45281526152854182412130321082a6a265816521658654) = box8145_8_gram16_run0 :=
  box8145_8_gram16_run0_eq

def box8145_8_gram16 : Tree 12 := .close 25 0x82a5854182412130321085a642a681a686a5a465a165a1848654a45281526152854182412130321082a6a265816521658654
private theorem box8145_8_gram16_checked : box8145_8_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram16_run (by decide +kernel)

def box8145_8_gram14 : Tree 12 := .split 5 0x2130321086b996542154 5 6 (88308113909186) box8145_8_gram15 box8145_8_gram16
private theorem box8145_8_gram14_checked : box8145_8_gram14.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram14_run box8145_8_gram14_left_eq box8145_8_gram14_right_eq box8145_8_gram15_checked box8145_8_gram16_checked

private def box8145_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram13_right.bind (run row8145Orientation.signs 32 0xba95a973a392a36263419321632121303210b598938721848342914285412130321082a686a52184865443828542834281428291854143212130321082a686a5218486548142854182a681a6a1848654a152a461854121303210a38721848192a152834291428291432121303210a184218481928291934121304310321082a982a621848192829186b9a4b882a6b4658194965486549254915461542154a452))).map Grid.toRows)
private def box8145_8_gram17_run0 : Option (Grid 12) := box8145_8_gram17_run0Rows.map Grid.ofRows
private theorem box8145_8_gram17_run0_eq : (box8145_8_gram13_right.bind (run row8145Orientation.signs 32 0xba95a973a392a36263419321632121303210b598938721848342914285412130321082a686a52184865443828542834281428291854143212130321082a686a5218486548142854182a681a6a1848654a152a461854121303210a38721848192a152834291428291432121303210a184218481928291934121304310321082a982a621848192829186b9a4b882a6b4658194965486549254915461542154a452)) = box8145_8_gram17_run0 := by decide +kernel

private def box8145_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram17_run0.bind (run row8145Orientation.signs 32 0xba95a973a392a36263419321632121303210b598938721848342914285412130321082a686a52184865443828542834281428291854143212130321082a686a5218486548142854182a681a6a1848654a152a461854121303210a38721848192))).map Grid.toRows)
private def box8145_8_gram17_run32 : Option (Grid 12) := box8145_8_gram17_run32Rows.map Grid.ofRows
private theorem box8145_8_gram17_run32_eq : (box8145_8_gram17_run0.bind (run row8145Orientation.signs 32 0xba95a973a392a36263419321632121303210b598938721848342914285412130321082a686a52184865443828542834281428291854143212130321082a686a5218486548142854182a681a6a1848654a152a461854121303210a38721848192)) = box8145_8_gram17_run32 := by decide +kernel

private def box8145_8_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram17_run32.bind (run row8145Orientation.signs 16 0xba95a973a392a36263419321632121303210b598938721848342914285412130))).map Grid.toRows)
private def box8145_8_gram17_run64 : Option (Grid 12) := box8145_8_gram17_run64Rows.map Grid.ofRows
private theorem box8145_8_gram17_run64_eq : (box8145_8_gram17_run32.bind (run row8145Orientation.signs 16 0xba95a973a392a36263419321632121303210b598938721848342914285412130)) = box8145_8_gram17_run64 := by decide +kernel

private theorem box8145_8_gram17_run : box8145_8_gram13_right.bind (run row8145Orientation.signs 80 0xba95a973a392a36263419321632121303210b598938721848342914285412130321082a686a52184865443828542834281428291854143212130321082a686a5218486548142854182a681a6a1848654a152a461854121303210a38721848192a152834291428291432121303210a184218481928291934121304310321082a982a621848192829186b9a4b882a6b4658194965486549254915461542154a452) = box8145_8_gram17_run64 :=
  run_from_eq row8145Orientation.signs 32 48 0xba95a973a392a36263419321632121303210b598938721848342914285412130321082a686a52184865443828542834281428291854143212130321082a686a5218486548142854182a681a6a1848654a152a461854121303210a38721848192a152834291428291432121303210a184218481928291934121304310321082a982a621848192829186b9a4b882a6b4658194965486549254915461542154a452 box8145_8_gram17_run0_eq (run_from_eq row8145Orientation.signs 32 16 0xba95a973a392a36263419321632121303210b598938721848342914285412130321082a686a52184865443828542834281428291854143212130321082a686a5218486548142854182a681a6a1848654a152a461854121303210a38721848192 box8145_8_gram17_run32_eq (box8145_8_gram17_run64_eq))

def box8145_8_gram17 : Tree 12 := .close 80 0xba95a973a392a36263419321632121303210b598938721848342914285412130321082a686a52184865443828542834281428291854143212130321082a686a5218486548142854182a681a6a1848654a152a461854121303210a38721848192a152834291428291432121303210a184218481928291934121304310321082a982a621848192829186b9a4b882a6b4658194965486549254915461542154a452
private theorem box8145_8_gram17_checked : box8145_8_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram17_run (by decide +kernel)

def box8145_8_gram13 : Tree 12 := .split 1 0xa152 4 5 (54185586145663) box8145_8_gram14 box8145_8_gram17
private theorem box8145_8_gram13_checked : box8145_8_gram13.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram13_run box8145_8_gram13_left_eq box8145_8_gram13_right_eq box8145_8_gram14_checked box8145_8_gram17_checked

def box8145_8_gram9 : Tree 12 := .split 1 0xa265 1 5 (24639482030453) box8145_8_gram10 box8145_8_gram13
private theorem box8145_8_gram9_checked : box8145_8_gram9.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram9_run box8145_8_gram9_left_eq box8145_8_gram9_right_eq box8145_8_gram10_checked box8145_8_gram13_checked

def box8145_8_gram7 : Tree 12 := .split 0 0x0 5 6 (66282420738821) box8145_8_gram8 box8145_8_gram9
private theorem box8145_8_gram7_checked : box8145_8_gram7.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram7_run box8145_8_gram7_left_eq box8145_8_gram7_right_eq box8145_8_gram8_checked box8145_8_gram9_checked

private def box8145_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram6_right.bind (run row8145Orientation.signs 1 0xa452))).map Grid.toRows)
private def box8145_8_gram18_run0 : Option (Grid 12) := box8145_8_gram18_run0Rows.map Grid.ofRows
private theorem box8145_8_gram18_run0_eq : (box8145_8_gram6_right.bind (run row8145Orientation.signs 1 0xa452)) = box8145_8_gram18_run0 := by decide +kernel

private theorem box8145_8_gram18_run : box8145_8_gram6_right.bind (run row8145Orientation.signs 1 0xa452) = box8145_8_gram18_run0 :=
  box8145_8_gram18_run0_eq

private def box8145_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram18_run0 0 0 5 6 (57822139626441) false).map Grid.toRows)
private def box8145_8_gram18_left : Option (Grid 12) := box8145_8_gram18_leftRows.map Grid.ofRows
private theorem box8145_8_gram18_left_eq : splitChild? row8145Orientation.signs box8145_8_gram18_run0 0 0 5 6 (57822139626441) false = box8145_8_gram18_left := by decide +kernel

private def box8145_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram18_run0 0 0 5 6 (57822139626441) true).map Grid.toRows)
private def box8145_8_gram18_right : Option (Grid 12) := box8145_8_gram18_rightRows.map Grid.ofRows
private theorem box8145_8_gram18_right_eq : splitChild? row8145Orientation.signs box8145_8_gram18_run0 0 0 5 6 (57822139626441) true = box8145_8_gram18_right := by decide +kernel

private def box8145_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram18_left.bind (run row8145Orientation.signs 1 0xa652))).map Grid.toRows)
private def box8145_8_gram19_run0 : Option (Grid 12) := box8145_8_gram19_run0Rows.map Grid.ofRows
private theorem box8145_8_gram19_run0_eq : (box8145_8_gram18_left.bind (run row8145Orientation.signs 1 0xa652)) = box8145_8_gram19_run0 := by decide +kernel

private theorem box8145_8_gram19_run : box8145_8_gram18_left.bind (run row8145Orientation.signs 1 0xa652) = box8145_8_gram19_run0 :=
  box8145_8_gram19_run0_eq

def box8145_8_gram19 : Tree 12 := .close 1 0xa652
private theorem box8145_8_gram19_checked : box8145_8_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram19_run (by decide +kernel)

private def box8145_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram18_right.bind (run row8145Orientation.signs 25 0x21737261321071a97298a1842184915461542154a15282915461a4b882a6b465a26581945164865492549154615421545461))).map Grid.toRows)
private def box8145_8_gram20_run0 : Option (Grid 12) := box8145_8_gram20_run0Rows.map Grid.ofRows
private theorem box8145_8_gram20_run0_eq : (box8145_8_gram18_right.bind (run row8145Orientation.signs 25 0x21737261321071a97298a1842184915461542154a15282915461a4b882a6b465a26581945164865492549154615421545461)) = box8145_8_gram20_run0 := by decide +kernel

private theorem box8145_8_gram20_run : box8145_8_gram18_right.bind (run row8145Orientation.signs 25 0x21737261321071a97298a1842184915461542154a15282915461a4b882a6b465a26581945164865492549154615421545461) = box8145_8_gram20_run0 :=
  box8145_8_gram20_run0_eq

def box8145_8_gram20 : Tree 12 := .close 25 0x21737261321071a97298a1842184915461542154a15282915461a4b882a6b465a26581945164865492549154615421545461
private theorem box8145_8_gram20_checked : box8145_8_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram20_run (by decide +kernel)

def box8145_8_gram18 : Tree 12 := .split 1 0xa452 5 6 (57822139626441) box8145_8_gram19 box8145_8_gram20
private theorem box8145_8_gram18_checked : box8145_8_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram18_run box8145_8_gram18_left_eq box8145_8_gram18_right_eq box8145_8_gram19_checked box8145_8_gram20_checked

def box8145_8_gram6 : Tree 12 := .split 0 0x0 4 5 (86140137893235) box8145_8_gram7 box8145_8_gram18
private theorem box8145_8_gram6_checked : box8145_8_gram6.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram6_run box8145_8_gram6_left_eq box8145_8_gram6_right_eq box8145_8_gram7_checked box8145_8_gram18_checked

def box8145_8_gram2 : Tree 12 := .split 0 0x0 1 5 (-11855182823638) box8145_8_gram3 box8145_8_gram6
private theorem box8145_8_gram2_checked : box8145_8_gram2.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram2_run box8145_8_gram2_left_eq box8145_8_gram2_right_eq box8145_8_gram3_checked box8145_8_gram6_checked

private def box8145_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram1_right.bind (run row8145Orientation.signs 14 0xa18481b5b561b154b561a195b1949164965491545461a4b8b4655164))).map Grid.toRows)
private def box8145_8_gram21_run0 : Option (Grid 12) := box8145_8_gram21_run0Rows.map Grid.ofRows
private theorem box8145_8_gram21_run0_eq : (box8145_8_gram1_right.bind (run row8145Orientation.signs 14 0xa18481b5b561b154b561a195b1949164965491545461a4b8b4655164)) = box8145_8_gram21_run0 := by decide +kernel

private theorem box8145_8_gram21_run : box8145_8_gram1_right.bind (run row8145Orientation.signs 14 0xa18481b5b561b154b561a195b1949164965491545461a4b8b4655164) = box8145_8_gram21_run0 :=
  box8145_8_gram21_run0_eq

private def box8145_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram21_run0 0 0 1 5 (23814258708293) false).map Grid.toRows)
private def box8145_8_gram21_left : Option (Grid 12) := box8145_8_gram21_leftRows.map Grid.ofRows
private theorem box8145_8_gram21_left_eq : splitChild? row8145Orientation.signs box8145_8_gram21_run0 0 0 1 5 (23814258708293) false = box8145_8_gram21_left := by decide +kernel

private def box8145_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram21_run0 0 0 1 5 (23814258708293) true).map Grid.toRows)
private def box8145_8_gram21_right : Option (Grid 12) := box8145_8_gram21_rightRows.map Grid.ofRows
private theorem box8145_8_gram21_right_eq : splitChild? row8145Orientation.signs box8145_8_gram21_run0 0 0 1 5 (23814258708293) true = box8145_8_gram21_right := by decide +kernel

private def box8145_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram21_left.bind (run row8145Orientation.signs 15 0xa165a1846184865465a1a461854186b951a681b5a165b154615454616541))).map Grid.toRows)
private def box8145_8_gram22_run0 : Option (Grid 12) := box8145_8_gram22_run0Rows.map Grid.ofRows
private theorem box8145_8_gram22_run0_eq : (box8145_8_gram21_left.bind (run row8145Orientation.signs 15 0xa165a1846184865465a1a461854186b951a681b5a165b154615454616541)) = box8145_8_gram22_run0 := by decide +kernel

private theorem box8145_8_gram22_run : box8145_8_gram21_left.bind (run row8145Orientation.signs 15 0xa165a1846184865465a1a461854186b951a681b5a165b154615454616541) = box8145_8_gram22_run0 :=
  box8145_8_gram22_run0_eq

def box8145_8_gram22 : Tree 12 := .close 15 0xa165a1846184865465a1a461854186b951a681b5a165b154615454616541
private theorem box8145_8_gram22_checked : box8145_8_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram22_run (by decide +kernel)

private def box8145_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram21_right.bind (run row8145Orientation.signs 8 0xa18481b5b154b5618654b154b5615461))).map Grid.toRows)
private def box8145_8_gram23_run0 : Option (Grid 12) := box8145_8_gram23_run0Rows.map Grid.ofRows
private theorem box8145_8_gram23_run0_eq : (box8145_8_gram21_right.bind (run row8145Orientation.signs 8 0xa18481b5b154b5618654b154b5615461)) = box8145_8_gram23_run0 := by decide +kernel

private theorem box8145_8_gram23_run : box8145_8_gram21_right.bind (run row8145Orientation.signs 8 0xa18481b5b154b5618654b154b5615461) = box8145_8_gram23_run0 :=
  box8145_8_gram23_run0_eq

private def box8145_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram23_run0 0 0 5 6 (144963739731733) false).map Grid.toRows)
private def box8145_8_gram23_left : Option (Grid 12) := box8145_8_gram23_leftRows.map Grid.ofRows
private theorem box8145_8_gram23_left_eq : splitChild? row8145Orientation.signs box8145_8_gram23_run0 0 0 5 6 (144963739731733) false = box8145_8_gram23_left := by decide +kernel

private def box8145_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_8_gram23_run0 0 0 5 6 (144963739731733) true).map Grid.toRows)
private def box8145_8_gram23_right : Option (Grid 12) := box8145_8_gram23_rightRows.map Grid.ofRows
private theorem box8145_8_gram23_right_eq : splitChild? row8145Orientation.signs box8145_8_gram23_run0 0 0 5 6 (144963739731733) true = box8145_8_gram23_right := by decide +kernel

private def box8145_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram23_left.bind (run row8145Orientation.signs 18 0x61a881a686a561a5a165a184516286526152854182412130321082a681a621a6a265a165))).map Grid.toRows)
private def box8145_8_gram24_run0 : Option (Grid 12) := box8145_8_gram24_run0Rows.map Grid.ofRows
private theorem box8145_8_gram24_run0_eq : (box8145_8_gram23_left.bind (run row8145Orientation.signs 18 0x61a881a686a561a5a165a184516286526152854182412130321082a681a621a6a265a165)) = box8145_8_gram24_run0 := by decide +kernel

private theorem box8145_8_gram24_run : box8145_8_gram23_left.bind (run row8145Orientation.signs 18 0x61a881a686a561a5a165a184516286526152854182412130321082a681a621a6a265a165) = box8145_8_gram24_run0 :=
  box8145_8_gram24_run0_eq

def box8145_8_gram24 : Tree 12 := .close 18 0x61a881a686a561a5a165a184516286526152854182412130321082a681a621a6a265a165
private theorem box8145_8_gram24_checked : box8145_8_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box8145_8_gram24_run (by decide +kernel)

private def box8145_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_8_gram23_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_8_gram25_run0 : Option (Grid 12) := box8145_8_gram25_run0Rows.map Grid.ofRows
private theorem box8145_8_gram25_run0_eq : (box8145_8_gram23_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_8_gram25_run0 := by decide +kernel

private theorem box8145_8_gram25_run : box8145_8_gram23_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_8_gram25_run0 :=
  box8145_8_gram25_run0_eq

def box8145_8_gram25 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_8_gram25_checked : box8145_8_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box8145_8_gram25_run (by decide +kernel)

def box8145_8_gram23 : Tree 12 := .split 8 0xa18481b5b154b5618654b154b5615461 5 6 (144963739731733) box8145_8_gram24 box8145_8_gram25
private theorem box8145_8_gram23_checked : box8145_8_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram23_run box8145_8_gram23_left_eq box8145_8_gram23_right_eq box8145_8_gram24_checked box8145_8_gram25_checked

def box8145_8_gram21 : Tree 12 := .split 14 0xa18481b5b561b154b561a195b1949164965491545461a4b8b4655164 1 5 (23814258708293) box8145_8_gram22 box8145_8_gram23
private theorem box8145_8_gram21_checked : box8145_8_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box8145_8_gram21_run box8145_8_gram21_left_eq box8145_8_gram21_right_eq box8145_8_gram22_checked box8145_8_gram23_checked

def box8145_8_gram1 : Tree 12 := .split 0 0x0 5 6 (110333807079551) box8145_8_gram2 box8145_8_gram21
theorem box8145_8_gram1_checked : box8145_8_gram1.checkToFrom row8145Orientation.signs (fun _ => false) box8145_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box8145_8_gram1_run box8145_8_gram1_left_eq box8145_8_gram1_right_eq box8145_8_gram2_checked box8145_8_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
