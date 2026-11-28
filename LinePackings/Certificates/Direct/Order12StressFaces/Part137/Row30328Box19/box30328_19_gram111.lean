module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram67_right.bind (run row30328Orientation.signs 5 0x87b5ba7575a665b765a7))).map Grid.toRows)
private def box30328_19_gram111_run0 : Option (Grid 12) := box30328_19_gram111_run0Rows.map Grid.ofRows
private theorem box30328_19_gram111_run0_eq : (box30328_19_gram67_right.bind (run row30328Orientation.signs 5 0x87b5ba7575a665b765a7)) = box30328_19_gram111_run0 := by decide +kernel

private theorem box30328_19_gram111_run : box30328_19_gram67_right.bind (run row30328Orientation.signs 5 0x87b5ba7575a665b765a7) = box30328_19_gram111_run0 :=
  box30328_19_gram111_run0_eq

private def box30328_19_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram111_run0 0 0 0 7 (161577011761072) false).map Grid.toRows)
private def box30328_19_gram111_left : Option (Grid 12) := box30328_19_gram111_leftRows.map Grid.ofRows
private theorem box30328_19_gram111_left_eq : splitChild? row30328Orientation.signs box30328_19_gram111_run0 0 0 0 7 (161577011761072) false = box30328_19_gram111_left := by decide +kernel

private def box30328_19_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram111_run0 0 0 0 7 (161577011761072) true).map Grid.toRows)
private def box30328_19_gram111_right : Option (Grid 12) := box30328_19_gram111_rightRows.map Grid.ofRows
private theorem box30328_19_gram111_right_eq : splitChild? row30328Orientation.signs box30328_19_gram111_run0 0 0 0 7 (161577011761072) true = box30328_19_gram111_right := by decide +kernel

private def box30328_19_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram111_left.bind (run row30328Orientation.signs 3 0x8073a0723270))).map Grid.toRows)
private def box30328_19_gram112_run0 : Option (Grid 12) := box30328_19_gram112_run0Rows.map Grid.ofRows
private theorem box30328_19_gram112_run0_eq : (box30328_19_gram111_left.bind (run row30328Orientation.signs 3 0x8073a0723270)) = box30328_19_gram112_run0 := by decide +kernel

private theorem box30328_19_gram112_run : box30328_19_gram111_left.bind (run row30328Orientation.signs 3 0x8073a0723270) = box30328_19_gram112_run0 :=
  box30328_19_gram112_run0_eq

private def box30328_19_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram112_run0 0 0 0 5 (69766550867536) false).map Grid.toRows)
private def box30328_19_gram112_left : Option (Grid 12) := box30328_19_gram112_leftRows.map Grid.ofRows
private theorem box30328_19_gram112_left_eq : splitChild? row30328Orientation.signs box30328_19_gram112_run0 0 0 0 5 (69766550867536) false = box30328_19_gram112_left := by decide +kernel

private def box30328_19_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram112_run0 0 0 0 5 (69766550867536) true).map Grid.toRows)
private def box30328_19_gram112_right : Option (Grid 12) := box30328_19_gram112_rightRows.map Grid.ofRows
private theorem box30328_19_gram112_right_eq : splitChild? row30328Orientation.signs box30328_19_gram112_run0 0 0 0 5 (69766550867536) true = box30328_19_gram112_right := by decide +kernel

private def box30328_19_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram112_left.bind (run row30328Orientation.signs 20 0x8753532153803180857032708150215087307230312070b8b0a7a0b5b0838073b051502187502150))).map Grid.toRows)
private def box30328_19_gram113_run0 : Option (Grid 12) := box30328_19_gram113_run0Rows.map Grid.ofRows
private theorem box30328_19_gram113_run0_eq : (box30328_19_gram112_left.bind (run row30328Orientation.signs 20 0x8753532153803180857032708150215087307230312070b8b0a7a0b5b0838073b051502187502150)) = box30328_19_gram113_run0 := by decide +kernel

private theorem box30328_19_gram113_run : box30328_19_gram112_left.bind (run row30328Orientation.signs 20 0x8753532153803180857032708150215087307230312070b8b0a7a0b5b0838073b051502187502150) = box30328_19_gram113_run0 :=
  box30328_19_gram113_run0_eq

def box30328_19_gram113 : Tree 12 := .close 20 0x8753532153803180857032708150215087307230312070b8b0a7a0b5b0838073b051502187502150
private theorem box30328_19_gram113_checked : box30328_19_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram112_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram113_run (by decide +kernel)

private theorem box30328_19_gram114_run : box30328_19_gram112_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram112_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram112_right

private def box30328_19_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram112_right 0 0 5 7 (-83486005438292) false).map Grid.toRows)
private def box30328_19_gram114_left : Option (Grid 12) := box30328_19_gram114_leftRows.map Grid.ofRows
private theorem box30328_19_gram114_left_eq : splitChild? row30328Orientation.signs box30328_19_gram112_right 0 0 5 7 (-83486005438292) false = box30328_19_gram114_left := by decide +kernel

private def box30328_19_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram112_right 0 0 5 7 (-83486005438292) true).map Grid.toRows)
private def box30328_19_gram114_right : Option (Grid 12) := box30328_19_gram114_rightRows.map Grid.ofRows
private theorem box30328_19_gram114_right_eq : splitChild? row30328Orientation.signs box30328_19_gram112_right 0 0 5 7 (-83486005438292) true = box30328_19_gram114_right := by decide +kernel

private def box30328_19_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram114_left.bind (run row30328Orientation.signs 4 0xa8b7b2a687b5ba75))).map Grid.toRows)
private def box30328_19_gram115_run0 : Option (Grid 12) := box30328_19_gram115_run0Rows.map Grid.ofRows
private theorem box30328_19_gram115_run0_eq : (box30328_19_gram114_left.bind (run row30328Orientation.signs 4 0xa8b7b2a687b5ba75)) = box30328_19_gram115_run0 := by decide +kernel

private theorem box30328_19_gram115_run : box30328_19_gram114_left.bind (run row30328Orientation.signs 4 0xa8b7b2a687b5ba75) = box30328_19_gram115_run0 :=
  box30328_19_gram115_run0_eq

private def box30328_19_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram115_run0 0 0 0 5 (92719166090920) false).map Grid.toRows)
private def box30328_19_gram115_left : Option (Grid 12) := box30328_19_gram115_leftRows.map Grid.ofRows
private theorem box30328_19_gram115_left_eq : splitChild? row30328Orientation.signs box30328_19_gram115_run0 0 0 0 5 (92719166090920) false = box30328_19_gram115_left := by decide +kernel

private def box30328_19_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram115_run0 0 0 0 5 (92719166090920) true).map Grid.toRows)
private def box30328_19_gram115_right : Option (Grid 12) := box30328_19_gram115_rightRows.map Grid.ofRows
private theorem box30328_19_gram115_right_eq : splitChild? row30328Orientation.signs box30328_19_gram115_run0 0 0 0 5 (92719166090920) true = box30328_19_gram115_right := by decide +kernel

private def box30328_19_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram115_left.bind (run row30328Orientation.signs 19 0x8230321082b6807331808750865081503120b210b0a7a085a87560758073b052605287502150))).map Grid.toRows)
private def box30328_19_gram116_run0 : Option (Grid 12) := box30328_19_gram116_run0Rows.map Grid.ofRows
private theorem box30328_19_gram116_run0_eq : (box30328_19_gram115_left.bind (run row30328Orientation.signs 19 0x8230321082b6807331808750865081503120b210b0a7a085a87560758073b052605287502150)) = box30328_19_gram116_run0 := by decide +kernel

private theorem box30328_19_gram116_run : box30328_19_gram115_left.bind (run row30328Orientation.signs 19 0x8230321082b6807331808750865081503120b210b0a7a085a87560758073b052605287502150) = box30328_19_gram116_run0 :=
  box30328_19_gram116_run0_eq

def box30328_19_gram116 : Tree 12 := .close 19 0x8230321082b6807331808750865081503120b210b0a7a085a87560758073b052605287502150
private theorem box30328_19_gram116_checked : box30328_19_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram115_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram116_run (by decide +kernel)

private def box30328_19_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram115_right.bind (run row30328Orientation.signs 4 0x8650b05260522150))).map Grid.toRows)
private def box30328_19_gram117_run0 : Option (Grid 12) := box30328_19_gram117_run0Rows.map Grid.ofRows
private theorem box30328_19_gram117_run0_eq : (box30328_19_gram115_right.bind (run row30328Orientation.signs 4 0x8650b05260522150)) = box30328_19_gram117_run0 := by decide +kernel

private theorem box30328_19_gram117_run : box30328_19_gram115_right.bind (run row30328Orientation.signs 4 0x8650b05260522150) = box30328_19_gram117_run0 :=
  box30328_19_gram117_run0_eq

private def box30328_19_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram117_run0 0 0 0 7 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram117_left : Option (Grid 12) := box30328_19_gram117_leftRows.map Grid.ofRows
private theorem box30328_19_gram117_left_eq : splitChild? row30328Orientation.signs box30328_19_gram117_run0 0 0 0 7 (138624396537688) false = box30328_19_gram117_left := by decide +kernel

private def box30328_19_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram117_run0 0 0 0 7 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram117_right : Option (Grid 12) := box30328_19_gram117_rightRows.map Grid.ofRows
private theorem box30328_19_gram117_right_eq : splitChild? row30328Orientation.signs box30328_19_gram117_run0 0 0 0 7 (138624396537688) true = box30328_19_gram117_right := by decide +kernel

private def box30328_19_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram117_left.bind (run row30328Orientation.signs 12 0x762060b8b0a7a085a8758073a07272518570875071507120))).map Grid.toRows)
private def box30328_19_gram118_run0 : Option (Grid 12) := box30328_19_gram118_run0Rows.map Grid.ofRows
private theorem box30328_19_gram118_run0_eq : (box30328_19_gram117_left.bind (run row30328Orientation.signs 12 0x762060b8b0a7a085a8758073a07272518570875071507120)) = box30328_19_gram118_run0 := by decide +kernel

private theorem box30328_19_gram118_run : box30328_19_gram117_left.bind (run row30328Orientation.signs 12 0x762060b8b0a7a085a8758073a07272518570875071507120) = box30328_19_gram118_run0 :=
  box30328_19_gram118_run0_eq

def box30328_19_gram118 : Tree 12 := .close 12 0x762060b8b0a7a085a8758073a07272518570875071507120
private theorem box30328_19_gram118_checked : box30328_19_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram117_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram118_run (by decide +kernel)

private def box30328_19_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram117_right.bind (run row30328Orientation.signs 18 0x852082b68573827380738750865087305320b21053a7b0a7a0738073a372607232707230))).map Grid.toRows)
private def box30328_19_gram119_run0 : Option (Grid 12) := box30328_19_gram119_run0Rows.map Grid.ofRows
private theorem box30328_19_gram119_run0_eq : (box30328_19_gram117_right.bind (run row30328Orientation.signs 18 0x852082b68573827380738750865087305320b21053a7b0a7a0738073a372607232707230)) = box30328_19_gram119_run0 := by decide +kernel

private theorem box30328_19_gram119_run : box30328_19_gram117_right.bind (run row30328Orientation.signs 18 0x852082b68573827380738750865087305320b21053a7b0a7a0738073a372607232707230) = box30328_19_gram119_run0 :=
  box30328_19_gram119_run0_eq

def box30328_19_gram119 : Tree 12 := .close 18 0x852082b68573827380738750865087305320b21053a7b0a7a0738073a372607232707230
private theorem box30328_19_gram119_checked : box30328_19_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram117_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram119_run (by decide +kernel)

def box30328_19_gram117 : Tree 12 := .split 4 0x8650b05260522150 0 7 (138624396537688) box30328_19_gram118 box30328_19_gram119
private theorem box30328_19_gram117_checked : box30328_19_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram115_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram117_run box30328_19_gram117_left_eq box30328_19_gram117_right_eq box30328_19_gram118_checked box30328_19_gram119_checked

def box30328_19_gram115 : Tree 12 := .split 4 0xa8b7b2a687b5ba75 0 5 (92719166090920) box30328_19_gram116 box30328_19_gram117
private theorem box30328_19_gram115_checked : box30328_19_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram114_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram115_run box30328_19_gram115_left_eq box30328_19_gram115_right_eq box30328_19_gram116_checked box30328_19_gram117_checked

private def box30328_19_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram114_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_19_gram120_run0 : Option (Grid 12) := box30328_19_gram120_run0Rows.map Grid.ofRows
private theorem box30328_19_gram120_run0_eq : (box30328_19_gram114_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_19_gram120_run0 := by decide +kernel

private theorem box30328_19_gram120_run : box30328_19_gram114_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_19_gram120_run0 :=
  box30328_19_gram120_run0_eq

def box30328_19_gram120 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_19_gram120_checked : box30328_19_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram114_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram120_run (by decide +kernel)

def box30328_19_gram114 : Tree 12 := .split 0 0x0 5 7 (-83486005438292) box30328_19_gram115 box30328_19_gram120
private theorem box30328_19_gram114_checked : box30328_19_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram114_run box30328_19_gram114_left_eq box30328_19_gram114_right_eq box30328_19_gram115_checked box30328_19_gram120_checked

def box30328_19_gram112 : Tree 12 := .split 3 0x8073a0723270 0 5 (69766550867536) box30328_19_gram113 box30328_19_gram114
private theorem box30328_19_gram112_checked : box30328_19_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram111_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram112_run box30328_19_gram112_left_eq box30328_19_gram112_right_eq box30328_19_gram113_checked box30328_19_gram114_checked

private def box30328_19_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram111_right.bind (run row30328Orientation.signs 7 0xa2733270723032a7a37232707230))).map Grid.toRows)
private def box30328_19_gram121_run0 : Option (Grid 12) := box30328_19_gram121_run0Rows.map Grid.ofRows
private theorem box30328_19_gram121_run0_eq : (box30328_19_gram111_right.bind (run row30328Orientation.signs 7 0xa2733270723032a7a37232707230)) = box30328_19_gram121_run0 := by decide +kernel

private theorem box30328_19_gram121_run : box30328_19_gram111_right.bind (run row30328Orientation.signs 7 0xa2733270723032a7a37232707230) = box30328_19_gram121_run0 :=
  box30328_19_gram121_run0_eq

def box30328_19_gram121 : Tree 12 := .close 7 0xa2733270723032a7a37232707230
private theorem box30328_19_gram121_checked : box30328_19_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram111_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram121_run (by decide +kernel)

def box30328_19_gram111 : Tree 12 := .split 5 0x87b5ba7575a665b765a7 0 7 (161577011761072) box30328_19_gram112 box30328_19_gram121
theorem box30328_19_gram111_checked : box30328_19_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram67_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram111_run box30328_19_gram111_left_eq box30328_19_gram111_right_eq box30328_19_gram112_checked box30328_19_gram121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
