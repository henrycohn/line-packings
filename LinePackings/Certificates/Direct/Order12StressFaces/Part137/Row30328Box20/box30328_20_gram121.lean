module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram73_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75))).map Grid.toRows)
private def box30328_20_gram121_run0 : Option (Grid 12) := box30328_20_gram121_run0Rows.map Grid.ofRows
private theorem box30328_20_gram121_run0_eq : (box30328_20_gram73_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75)) = box30328_20_gram121_run0 := by decide +kernel

private theorem box30328_20_gram121_run : box30328_20_gram73_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75) = box30328_20_gram121_run0 :=
  box30328_20_gram121_run0_eq

private def box30328_20_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram121_run0 0 0 0 7 (161851649837042) false).map Grid.toRows)
private def box30328_20_gram121_left : Option (Grid 12) := box30328_20_gram121_leftRows.map Grid.ofRows
private theorem box30328_20_gram121_left_eq : splitChild? row30328Orientation.signs box30328_20_gram121_run0 0 0 0 7 (161851649837042) false = box30328_20_gram121_left := by decide +kernel

private def box30328_20_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram121_run0 0 0 0 7 (161851649837042) true).map Grid.toRows)
private def box30328_20_gram121_right : Option (Grid 12) := box30328_20_gram121_rightRows.map Grid.ofRows
private theorem box30328_20_gram121_right_eq : splitChild? row30328Orientation.signs box30328_20_gram121_run0 0 0 0 7 (161851649837042) true = box30328_20_gram121_right := by decide +kernel

private def box30328_20_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram121_left.bind (run row30328Orientation.signs 2 0x80733270))).map Grid.toRows)
private def box30328_20_gram122_run0 : Option (Grid 12) := box30328_20_gram122_run0Rows.map Grid.ofRows
private theorem box30328_20_gram122_run0_eq : (box30328_20_gram121_left.bind (run row30328Orientation.signs 2 0x80733270)) = box30328_20_gram122_run0 := by decide +kernel

private theorem box30328_20_gram122_run : box30328_20_gram121_left.bind (run row30328Orientation.signs 2 0x80733270) = box30328_20_gram122_run0 :=
  box30328_20_gram122_run0_eq

private def box30328_20_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram122_run0 0 0 0 5 (70221029188514) false).map Grid.toRows)
private def box30328_20_gram122_left : Option (Grid 12) := box30328_20_gram122_leftRows.map Grid.ofRows
private theorem box30328_20_gram122_left_eq : splitChild? row30328Orientation.signs box30328_20_gram122_run0 0 0 0 5 (70221029188514) false = box30328_20_gram122_left := by decide +kernel

private def box30328_20_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram122_run0 0 0 0 5 (70221029188514) true).map Grid.toRows)
private def box30328_20_gram122_right : Option (Grid 12) := box30328_20_gram122_rightRows.map Grid.ofRows
private theorem box30328_20_gram122_right_eq : splitChild? row30328Orientation.signs box30328_20_gram122_run0 0 0 0 5 (70221029188514) true = box30328_20_gram122_right := by decide +kernel

private def box30328_20_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram122_left.bind (run row30328Orientation.signs 21 0x85735321538031808570327087508150215087307230312070b8b0a7a0b5b0838073b051502187502150))).map Grid.toRows)
private def box30328_20_gram123_run0 : Option (Grid 12) := box30328_20_gram123_run0Rows.map Grid.ofRows
private theorem box30328_20_gram123_run0_eq : (box30328_20_gram122_left.bind (run row30328Orientation.signs 21 0x85735321538031808570327087508150215087307230312070b8b0a7a0b5b0838073b051502187502150)) = box30328_20_gram123_run0 := by decide +kernel

private theorem box30328_20_gram123_run : box30328_20_gram122_left.bind (run row30328Orientation.signs 21 0x85735321538031808570327087508150215087307230312070b8b0a7a0b5b0838073b051502187502150) = box30328_20_gram123_run0 :=
  box30328_20_gram123_run0_eq

def box30328_20_gram123 : Tree 12 := .close 21 0x85735321538031808570327087508150215087307230312070b8b0a7a0b5b0838073b051502187502150
private theorem box30328_20_gram123_checked : box30328_20_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram122_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram123_run (by decide +kernel)

private theorem box30328_20_gram124_run : box30328_20_gram122_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram122_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram122_right

private def box30328_20_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram122_right 0 0 5 7 (-84341197657057) false).map Grid.toRows)
private def box30328_20_gram124_left : Option (Grid 12) := box30328_20_gram124_leftRows.map Grid.ofRows
private theorem box30328_20_gram124_left_eq : splitChild? row30328Orientation.signs box30328_20_gram122_right 0 0 5 7 (-84341197657057) false = box30328_20_gram124_left := by decide +kernel

private def box30328_20_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram122_right 0 0 5 7 (-84341197657057) true).map Grid.toRows)
private def box30328_20_gram124_right : Option (Grid 12) := box30328_20_gram124_rightRows.map Grid.ofRows
private theorem box30328_20_gram124_right_eq : splitChild? row30328Orientation.signs box30328_20_gram122_right 0 0 5 7 (-84341197657057) true = box30328_20_gram124_right := by decide +kernel

private def box30328_20_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram124_left.bind (run row30328Orientation.signs 10 0x72a68675a072a8b7a6b765b7b3a7b2a687b5ba75))).map Grid.toRows)
private def box30328_20_gram125_run0 : Option (Grid 12) := box30328_20_gram125_run0Rows.map Grid.ofRows
private theorem box30328_20_gram125_run0_eq : (box30328_20_gram124_left.bind (run row30328Orientation.signs 10 0x72a68675a072a8b7a6b765b7b3a7b2a687b5ba75)) = box30328_20_gram125_run0 := by decide +kernel

private theorem box30328_20_gram125_run : box30328_20_gram124_left.bind (run row30328Orientation.signs 10 0x72a68675a072a8b7a6b765b7b3a7b2a687b5ba75) = box30328_20_gram125_run0 :=
  box30328_20_gram125_run0_eq

private def box30328_20_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram125_run0 0 0 0 5 (93128684350646) false).map Grid.toRows)
private def box30328_20_gram125_left : Option (Grid 12) := box30328_20_gram125_leftRows.map Grid.ofRows
private theorem box30328_20_gram125_left_eq : splitChild? row30328Orientation.signs box30328_20_gram125_run0 0 0 0 5 (93128684350646) false = box30328_20_gram125_left := by decide +kernel

private def box30328_20_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram125_run0 0 0 0 5 (93128684350646) true).map Grid.toRows)
private def box30328_20_gram125_right : Option (Grid 12) := box30328_20_gram125_rightRows.map Grid.ofRows
private theorem box30328_20_gram125_right_eq : splitChild? row30328Orientation.signs box30328_20_gram125_run0 0 0 0 5 (93128684350646) true = box30328_20_gram125_right := by decide +kernel

private def box30328_20_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram125_left.bind (run row30328Orientation.signs 19 0x8230321082b6807331808750865081503120b210b0a7a085a87560758073b052605287502150))).map Grid.toRows)
private def box30328_20_gram126_run0 : Option (Grid 12) := box30328_20_gram126_run0Rows.map Grid.ofRows
private theorem box30328_20_gram126_run0_eq : (box30328_20_gram125_left.bind (run row30328Orientation.signs 19 0x8230321082b6807331808750865081503120b210b0a7a085a87560758073b052605287502150)) = box30328_20_gram126_run0 := by decide +kernel

private theorem box30328_20_gram126_run : box30328_20_gram125_left.bind (run row30328Orientation.signs 19 0x8230321082b6807331808750865081503120b210b0a7a085a87560758073b052605287502150) = box30328_20_gram126_run0 :=
  box30328_20_gram126_run0_eq

def box30328_20_gram126 : Tree 12 := .close 19 0x8230321082b6807331808750865081503120b210b0a7a085a87560758073b052605287502150
private theorem box30328_20_gram126_checked : box30328_20_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram125_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram126_run (by decide +kernel)

private def box30328_20_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram125_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_20_gram127_run0 : Option (Grid 12) := box30328_20_gram127_run0Rows.map Grid.ofRows
private theorem box30328_20_gram127_run0_eq : (box30328_20_gram125_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_20_gram127_run0 := by decide +kernel

private theorem box30328_20_gram127_run : box30328_20_gram125_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_20_gram127_run0 :=
  box30328_20_gram127_run0_eq

private def box30328_20_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram127_run0 0 0 0 7 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram127_left : Option (Grid 12) := box30328_20_gram127_leftRows.map Grid.ofRows
private theorem box30328_20_gram127_left_eq : splitChild? row30328Orientation.signs box30328_20_gram127_run0 0 0 0 7 (138943994674910) false = box30328_20_gram127_left := by decide +kernel

private def box30328_20_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram127_run0 0 0 0 7 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram127_right : Option (Grid 12) := box30328_20_gram127_rightRows.map Grid.ofRows
private theorem box30328_20_gram127_right_eq : splitChild? row30328Orientation.signs box30328_20_gram127_run0 0 0 0 7 (138943994674910) true = box30328_20_gram127_right := by decide +kernel

private def box30328_20_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram127_left.bind (run row30328Orientation.signs 11 0x762060b8b0a7a085a8758073a0727251875071507120))).map Grid.toRows)
private def box30328_20_gram128_run0 : Option (Grid 12) := box30328_20_gram128_run0Rows.map Grid.ofRows
private theorem box30328_20_gram128_run0_eq : (box30328_20_gram127_left.bind (run row30328Orientation.signs 11 0x762060b8b0a7a085a8758073a0727251875071507120)) = box30328_20_gram128_run0 := by decide +kernel

private theorem box30328_20_gram128_run : box30328_20_gram127_left.bind (run row30328Orientation.signs 11 0x762060b8b0a7a085a8758073a0727251875071507120) = box30328_20_gram128_run0 :=
  box30328_20_gram128_run0_eq

def box30328_20_gram128 : Tree 12 := .close 11 0x762060b8b0a7a085a8758073a0727251875071507120
private theorem box30328_20_gram128_checked : box30328_20_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram127_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram128_run (by decide +kernel)

private def box30328_20_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram127_right.bind (run row30328Orientation.signs 30 0x607565737063637260727632653272a03250532063b853b7b3a5a372a07272a032708650532053a772a6a0738073a672a3726372a072607232707230))).map Grid.toRows)
private def box30328_20_gram129_run0 : Option (Grid 12) := box30328_20_gram129_run0Rows.map Grid.ofRows
private theorem box30328_20_gram129_run0_eq : (box30328_20_gram127_right.bind (run row30328Orientation.signs 30 0x607565737063637260727632653272a03250532063b853b7b3a5a372a07272a032708650532053a772a6a0738073a672a3726372a072607232707230)) = box30328_20_gram129_run0 := by decide +kernel

private theorem box30328_20_gram129_run : box30328_20_gram127_right.bind (run row30328Orientation.signs 30 0x607565737063637260727632653272a03250532063b853b7b3a5a372a07272a032708650532053a772a6a0738073a672a3726372a072607232707230) = box30328_20_gram129_run0 :=
  box30328_20_gram129_run0_eq

def box30328_20_gram129 : Tree 12 := .close 30 0x607565737063637260727632653272a03250532063b853b7b3a5a372a07272a032708650532053a772a6a0738073a672a3726372a072607232707230
private theorem box30328_20_gram129_checked : box30328_20_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram127_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram129_run (by decide +kernel)

def box30328_20_gram127 : Tree 12 := .split 2 0xb0522150 0 7 (138943994674910) box30328_20_gram128 box30328_20_gram129
private theorem box30328_20_gram127_checked : box30328_20_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram125_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram127_run box30328_20_gram127_left_eq box30328_20_gram127_right_eq box30328_20_gram128_checked box30328_20_gram129_checked

def box30328_20_gram125 : Tree 12 := .split 10 0x72a68675a072a8b7a6b765b7b3a7b2a687b5ba75 0 5 (93128684350646) box30328_20_gram126 box30328_20_gram127
private theorem box30328_20_gram125_checked : box30328_20_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram124_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram125_run box30328_20_gram125_left_eq box30328_20_gram125_right_eq box30328_20_gram126_checked box30328_20_gram127_checked

private def box30328_20_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram124_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_20_gram130_run0 : Option (Grid 12) := box30328_20_gram130_run0Rows.map Grid.ofRows
private theorem box30328_20_gram130_run0_eq : (box30328_20_gram124_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_20_gram130_run0 := by decide +kernel

private theorem box30328_20_gram130_run : box30328_20_gram124_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_20_gram130_run0 :=
  box30328_20_gram130_run0_eq

def box30328_20_gram130 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_20_gram130_checked : box30328_20_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram124_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram130_run (by decide +kernel)

def box30328_20_gram124 : Tree 12 := .split 0 0x0 5 7 (-84341197657057) box30328_20_gram125 box30328_20_gram130
private theorem box30328_20_gram124_checked : box30328_20_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram122_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram124_run box30328_20_gram124_left_eq box30328_20_gram124_right_eq box30328_20_gram125_checked box30328_20_gram130_checked

def box30328_20_gram122 : Tree 12 := .split 2 0x80733270 0 5 (70221029188514) box30328_20_gram123 box30328_20_gram124
private theorem box30328_20_gram122_checked : box30328_20_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram121_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram122_run box30328_20_gram122_left_eq box30328_20_gram122_right_eq box30328_20_gram123_checked box30328_20_gram124_checked

private def box30328_20_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram121_right.bind (run row30328Orientation.signs 6 0xa762723032a7a37232707230))).map Grid.toRows)
private def box30328_20_gram131_run0 : Option (Grid 12) := box30328_20_gram131_run0Rows.map Grid.ofRows
private theorem box30328_20_gram131_run0_eq : (box30328_20_gram121_right.bind (run row30328Orientation.signs 6 0xa762723032a7a37232707230)) = box30328_20_gram131_run0 := by decide +kernel

private theorem box30328_20_gram131_run : box30328_20_gram121_right.bind (run row30328Orientation.signs 6 0xa762723032a7a37232707230) = box30328_20_gram131_run0 :=
  box30328_20_gram131_run0_eq

def box30328_20_gram131 : Tree 12 := .close 6 0xa762723032a7a37232707230
private theorem box30328_20_gram131_checked : box30328_20_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram121_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram131_run (by decide +kernel)

def box30328_20_gram121 : Tree 12 := .split 4 0x65a7b3a787b5ba75 0 7 (161851649837042) box30328_20_gram122 box30328_20_gram131
theorem box30328_20_gram121_checked : box30328_20_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram73_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram121_run box30328_20_gram121_left_eq box30328_20_gram121_right_eq box30328_20_gram122_checked box30328_20_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
