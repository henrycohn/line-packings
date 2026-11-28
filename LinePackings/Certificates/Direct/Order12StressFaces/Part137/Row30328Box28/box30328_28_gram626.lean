module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_28_gram626_run : box30328_28_gram625_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram625_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram625_left

private def box30328_28_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram625_left 0 0 5 7 (-91432236094843) false).map Grid.toRows)
private def box30328_28_gram626_left : Option (Grid 12) := box30328_28_gram626_leftRows.map Grid.ofRows
private theorem box30328_28_gram626_left_eq : splitChild? row30328Orientation.signs box30328_28_gram625_left 0 0 5 7 (-91432236094843) false = box30328_28_gram626_left := by decide +kernel

private def box30328_28_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram625_left 0 0 5 7 (-91432236094843) true).map Grid.toRows)
private def box30328_28_gram626_right : Option (Grid 12) := box30328_28_gram626_rightRows.map Grid.ofRows
private theorem box30328_28_gram626_right_eq : splitChild? row30328Orientation.signs box30328_28_gram625_left 0 0 5 7 (-91432236094843) true = box30328_28_gram626_right := by decide +kernel

private def box30328_28_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram626_left.bind (run row30328Orientation.signs 5 0x605265b7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_28_gram627_run0 : Option (Grid 12) := box30328_28_gram627_run0Rows.map Grid.ofRows
private theorem box30328_28_gram627_run0_eq : (box30328_28_gram626_left.bind (run row30328Orientation.signs 5 0x605265b7b2a6a6b5ba75)) = box30328_28_gram627_run0 := by decide +kernel

private theorem box30328_28_gram627_run : box30328_28_gram626_left.bind (run row30328Orientation.signs 5 0x605265b7b2a6a6b5ba75) = box30328_28_gram627_run0 :=
  box30328_28_gram627_run0_eq

private def box30328_28_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram627_run0 0 0 0 5 (186598911097747) false).map Grid.toRows)
private def box30328_28_gram627_left : Option (Grid 12) := box30328_28_gram627_leftRows.map Grid.ofRows
private theorem box30328_28_gram627_left_eq : splitChild? row30328Orientation.signs box30328_28_gram627_run0 0 0 0 5 (186598911097747) false = box30328_28_gram627_left := by decide +kernel

private def box30328_28_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram627_run0 0 0 0 5 (186598911097747) true).map Grid.toRows)
private def box30328_28_gram627_right : Option (Grid 12) := box30328_28_gram627_rightRows.map Grid.ofRows
private theorem box30328_28_gram627_right_eq : splitChild? row30328Orientation.signs box30328_28_gram627_run0 0 0 0 5 (186598911097747) true = box30328_28_gram627_right := by decide +kernel

private def box30328_28_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram627_left.bind (run row30328Orientation.signs 19 0x715071a5a1657051657075607160765061506520712072a6a6b571a5a1656152605265702150))).map Grid.toRows)
private def box30328_28_gram628_run0 : Option (Grid 12) := box30328_28_gram628_run0Rows.map Grid.ofRows
private theorem box30328_28_gram628_run0_eq : (box30328_28_gram627_left.bind (run row30328Orientation.signs 19 0x715071a5a1657051657075607160765061506520712072a6a6b571a5a1656152605265702150)) = box30328_28_gram628_run0 := by decide +kernel

private theorem box30328_28_gram628_run : box30328_28_gram627_left.bind (run row30328Orientation.signs 19 0x715071a5a1657051657075607160765061506520712072a6a6b571a5a1656152605265702150) = box30328_28_gram628_run0 :=
  box30328_28_gram628_run0_eq

def box30328_28_gram628 : Tree 12 := .close 19 0x715071a5a1657051657075607160765061506520712072a6a6b571a5a1656152605265702150
private theorem box30328_28_gram628_checked : box30328_28_gram628.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram627_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram628_run (by decide +kernel)

private def box30328_28_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram627_right.bind (run row30328Orientation.signs 2 0xa1522150))).map Grid.toRows)
private def box30328_28_gram629_run0 : Option (Grid 12) := box30328_28_gram629_run0Rows.map Grid.ofRows
private theorem box30328_28_gram629_run0_eq : (box30328_28_gram627_right.bind (run row30328Orientation.signs 2 0xa1522150)) = box30328_28_gram629_run0 := by decide +kernel

private theorem box30328_28_gram629_run : box30328_28_gram627_right.bind (run row30328Orientation.signs 2 0xa1522150) = box30328_28_gram629_run0 :=
  box30328_28_gram629_run0_eq

private def box30328_28_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram629_run0 0 0 0 7 (51324154950001) false).map Grid.toRows)
private def box30328_28_gram629_left : Option (Grid 12) := box30328_28_gram629_leftRows.map Grid.ofRows
private theorem box30328_28_gram629_left_eq : splitChild? row30328Orientation.signs box30328_28_gram629_run0 0 0 0 7 (51324154950001) false = box30328_28_gram629_left := by decide +kernel

private def box30328_28_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram629_run0 0 0 0 7 (51324154950001) true).map Grid.toRows)
private def box30328_28_gram629_right : Option (Grid 12) := box30328_28_gram629_rightRows.map Grid.ofRows
private theorem box30328_28_gram629_right_eq : splitChild? row30328Orientation.signs box30328_28_gram629_run0 0 0 0 7 (51324154950001) true = box30328_28_gram629_right := by decide +kernel

private theorem box30328_28_gram630_run : box30328_28_gram629_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram629_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram629_left

private def box30328_28_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram629_left 0 0 5 7 (-110072460114927) false).map Grid.toRows)
private def box30328_28_gram630_left : Option (Grid 12) := box30328_28_gram630_leftRows.map Grid.ofRows
private theorem box30328_28_gram630_left_eq : splitChild? row30328Orientation.signs box30328_28_gram629_left 0 0 5 7 (-110072460114927) false = box30328_28_gram630_left := by decide +kernel

private def box30328_28_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram629_left 0 0 5 7 (-110072460114927) true).map Grid.toRows)
private def box30328_28_gram630_right : Option (Grid 12) := box30328_28_gram630_rightRows.map Grid.ofRows
private theorem box30328_28_gram630_right_eq : splitChild? row30328Orientation.signs box30328_28_gram629_left 0 0 5 7 (-110072460114927) true = box30328_28_gram630_right := by decide +kernel

private def box30328_28_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram630_left.bind (run row30328Orientation.signs 11 0x7150712071a5a152502121707250712072a672b571a5))).map Grid.toRows)
private def box30328_28_gram631_run0 : Option (Grid 12) := box30328_28_gram631_run0Rows.map Grid.ofRows
private theorem box30328_28_gram631_run0_eq : (box30328_28_gram630_left.bind (run row30328Orientation.signs 11 0x7150712071a5a152502121707250712072a672b571a5)) = box30328_28_gram631_run0 := by decide +kernel

private theorem box30328_28_gram631_run : box30328_28_gram630_left.bind (run row30328Orientation.signs 11 0x7150712071a5a152502121707250712072a672b571a5) = box30328_28_gram631_run0 :=
  box30328_28_gram631_run0_eq

def box30328_28_gram631 : Tree 12 := .close 11 0x7150712071a5a152502121707250712072a672b571a5
private theorem box30328_28_gram631_checked : box30328_28_gram631.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram630_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram631_run (by decide +kernel)

private def box30328_28_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram630_right.bind (run row30328Orientation.signs 2 0x50626570))).map Grid.toRows)
private def box30328_28_gram632_run0 : Option (Grid 12) := box30328_28_gram632_run0Rows.map Grid.ofRows
private theorem box30328_28_gram632_run0_eq : (box30328_28_gram630_right.bind (run row30328Orientation.signs 2 0x50626570)) = box30328_28_gram632_run0 := by decide +kernel

private theorem box30328_28_gram632_run : box30328_28_gram630_right.bind (run row30328Orientation.signs 2 0x50626570) = box30328_28_gram632_run0 :=
  box30328_28_gram632_run0_eq

def box30328_28_gram632 : Tree 12 := .close 2 0x50626570
private theorem box30328_28_gram632_checked : box30328_28_gram632.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram630_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram632_run (by decide +kernel)

def box30328_28_gram630 : Tree 12 := .split 0 0x0 5 7 (-110072460114927) box30328_28_gram631 box30328_28_gram632
private theorem box30328_28_gram630_checked : box30328_28_gram630.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram629_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram630_run box30328_28_gram630_left_eq box30328_28_gram630_right_eq box30328_28_gram631_checked box30328_28_gram632_checked

private theorem box30328_28_gram633_run : box30328_28_gram629_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram629_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram629_right

private def box30328_28_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram629_right 0 0 5 7 (-110072460114927) false).map Grid.toRows)
private def box30328_28_gram633_left : Option (Grid 12) := box30328_28_gram633_leftRows.map Grid.ofRows
private theorem box30328_28_gram633_left_eq : splitChild? row30328Orientation.signs box30328_28_gram629_right 0 0 5 7 (-110072460114927) false = box30328_28_gram633_left := by decide +kernel

private def box30328_28_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram629_right 0 0 5 7 (-110072460114927) true).map Grid.toRows)
private def box30328_28_gram633_right : Option (Grid 12) := box30328_28_gram633_rightRows.map Grid.ofRows
private theorem box30328_28_gram633_right_eq : splitChild? row30328Orientation.signs box30328_28_gram629_right 0 0 5 7 (-110072460114927) true = box30328_28_gram633_right := by decide +kernel

private def box30328_28_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram633_left.bind (run row30328Orientation.signs 7 0x71a5a152a2b572b5b3a7b2a6ba75))).map Grid.toRows)
private def box30328_28_gram634_run0 : Option (Grid 12) := box30328_28_gram634_run0Rows.map Grid.ofRows
private theorem box30328_28_gram634_run0_eq : (box30328_28_gram633_left.bind (run row30328Orientation.signs 7 0x71a5a152a2b572b5b3a7b2a6ba75)) = box30328_28_gram634_run0 := by decide +kernel

private theorem box30328_28_gram634_run : box30328_28_gram633_left.bind (run row30328Orientation.signs 7 0x71a5a152a2b572b5b3a7b2a6ba75) = box30328_28_gram634_run0 :=
  box30328_28_gram634_run0_eq

private def box30328_28_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram634_run0 0 0 0 5 (197871807443393) false).map Grid.toRows)
private def box30328_28_gram634_left : Option (Grid 12) := box30328_28_gram634_leftRows.map Grid.ofRows
private theorem box30328_28_gram634_left_eq : splitChild? row30328Orientation.signs box30328_28_gram634_run0 0 0 0 5 (197871807443393) false = box30328_28_gram634_left := by decide +kernel

private def box30328_28_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram634_run0 0 0 0 5 (197871807443393) true).map Grid.toRows)
private def box30328_28_gram634_right : Option (Grid 12) := box30328_28_gram634_rightRows.map Grid.ofRows
private theorem box30328_28_gram634_right_eq : splitChild? row30328Orientation.signs box30328_28_gram634_run0 0 0 0 5 (197871807443393) true = box30328_28_gram634_right := by decide +kernel

private def box30328_28_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram634_left.bind (run row30328Orientation.signs 4 0x2170725071502150))).map Grid.toRows)
private def box30328_28_gram635_run0 : Option (Grid 12) := box30328_28_gram635_run0Rows.map Grid.ofRows
private theorem box30328_28_gram635_run0_eq : (box30328_28_gram634_left.bind (run row30328Orientation.signs 4 0x2170725071502150)) = box30328_28_gram635_run0 := by decide +kernel

private theorem box30328_28_gram635_run : box30328_28_gram634_left.bind (run row30328Orientation.signs 4 0x2170725071502150) = box30328_28_gram635_run0 :=
  box30328_28_gram635_run0_eq

def box30328_28_gram635 : Tree 12 := .close 4 0x2170725071502150
private theorem box30328_28_gram635_checked : box30328_28_gram635.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram634_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram635_run (by decide +kernel)

private def box30328_28_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram634_right.bind (run row30328Orientation.signs 11 0x8765a05165206372607232707120721071a5a1522150))).map Grid.toRows)
private def box30328_28_gram636_run0 : Option (Grid 12) := box30328_28_gram636_run0Rows.map Grid.ofRows
private theorem box30328_28_gram636_run0_eq : (box30328_28_gram634_right.bind (run row30328Orientation.signs 11 0x8765a05165206372607232707120721071a5a1522150)) = box30328_28_gram636_run0 := by decide +kernel

private theorem box30328_28_gram636_run : box30328_28_gram634_right.bind (run row30328Orientation.signs 11 0x8765a05165206372607232707120721071a5a1522150) = box30328_28_gram636_run0 :=
  box30328_28_gram636_run0_eq

private def box30328_28_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram636_run0 0 0 0 7 (62597051295646) false).map Grid.toRows)
private def box30328_28_gram636_left : Option (Grid 12) := box30328_28_gram636_leftRows.map Grid.ofRows
private theorem box30328_28_gram636_left_eq : splitChild? row30328Orientation.signs box30328_28_gram636_run0 0 0 0 7 (62597051295646) false = box30328_28_gram636_left := by decide +kernel

private def box30328_28_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram636_run0 0 0 0 7 (62597051295646) true).map Grid.toRows)
private def box30328_28_gram636_right : Option (Grid 12) := box30328_28_gram636_rightRows.map Grid.ofRows
private theorem box30328_28_gram636_right_eq : splitChild? row30328Orientation.signs box30328_28_gram636_run0 0 0 0 7 (62597051295646) true = box30328_28_gram636_right := by decide +kernel

private def box30328_28_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram636_left.bind (run row30328Orientation.signs 3 0x217072507150))).map Grid.toRows)
private def box30328_28_gram637_run0 : Option (Grid 12) := box30328_28_gram637_run0Rows.map Grid.ofRows
private theorem box30328_28_gram637_run0_eq : (box30328_28_gram636_left.bind (run row30328Orientation.signs 3 0x217072507150)) = box30328_28_gram637_run0 := by decide +kernel

private theorem box30328_28_gram637_run : box30328_28_gram636_left.bind (run row30328Orientation.signs 3 0x217072507150) = box30328_28_gram637_run0 :=
  box30328_28_gram637_run0_eq

def box30328_28_gram637 : Tree 12 := .close 3 0x217072507150
private theorem box30328_28_gram637_checked : box30328_28_gram637.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram636_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram637_run (by decide +kernel)

private def box30328_28_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram636_right.bind (run row30328Orientation.signs 19 0x82b6867380a282a063b8a8b782b6b376867363b8b376867363b8b37663b8b376867380736370))).map Grid.toRows)
private def box30328_28_gram638_run0 : Option (Grid 12) := box30328_28_gram638_run0Rows.map Grid.ofRows
private theorem box30328_28_gram638_run0_eq : (box30328_28_gram636_right.bind (run row30328Orientation.signs 19 0x82b6867380a282a063b8a8b782b6b376867363b8b376867363b8b37663b8b376867380736370)) = box30328_28_gram638_run0 := by decide +kernel

private theorem box30328_28_gram638_run : box30328_28_gram636_right.bind (run row30328Orientation.signs 19 0x82b6867380a282a063b8a8b782b6b376867363b8b376867363b8b37663b8b376867380736370) = box30328_28_gram638_run0 :=
  box30328_28_gram638_run0_eq

private def box30328_28_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram638_run0 0 0 5 7 (-119392572124969) false).map Grid.toRows)
private def box30328_28_gram638_left : Option (Grid 12) := box30328_28_gram638_leftRows.map Grid.ofRows
private theorem box30328_28_gram638_left_eq : splitChild? row30328Orientation.signs box30328_28_gram638_run0 0 0 5 7 (-119392572124969) false = box30328_28_gram638_left := by decide +kernel

private def box30328_28_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram638_run0 0 0 5 7 (-119392572124969) true).map Grid.toRows)
private def box30328_28_gram638_right : Option (Grid 12) := box30328_28_gram638_rightRows.map Grid.ofRows
private theorem box30328_28_gram638_right_eq : splitChild? row30328Orientation.signs box30328_28_gram638_run0 0 0 5 7 (-119392572124969) true = box30328_28_gram638_right := by decide +kernel

private def box30328_28_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram638_left.bind (run row30328Orientation.signs 32 0x918498a298729172817282a072a0217087307120a8b782b6728587658673807397a280a2a05182a0637087306520a8b781b782b692a6a17587658673807380a26572a07260728752a05182a07120721063b8a8b7a6b765b7b3a7a2b572b571a5ba75b275a17587658730))).map Grid.toRows)
private def box30328_28_gram639_run0 : Option (Grid 12) := box30328_28_gram639_run0Rows.map Grid.ofRows
private theorem box30328_28_gram639_run0_eq : (box30328_28_gram638_left.bind (run row30328Orientation.signs 32 0x918498a298729172817282a072a0217087307120a8b782b6728587658673807397a280a2a05182a0637087306520a8b781b782b692a6a17587658673807380a26572a07260728752a05182a07120721063b8a8b7a6b765b7b3a7a2b572b571a5ba75b275a17587658730)) = box30328_28_gram639_run0 := by decide +kernel

private def box30328_28_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram639_run0.bind (run row30328Orientation.signs 21 0x918498a298729172817282a072a0217087307120a8b782b6728587658673807397a280a2a05182a06370))).map Grid.toRows)
private def box30328_28_gram639_run32 : Option (Grid 12) := box30328_28_gram639_run32Rows.map Grid.ofRows
private theorem box30328_28_gram639_run32_eq : (box30328_28_gram639_run0.bind (run row30328Orientation.signs 21 0x918498a298729172817282a072a0217087307120a8b782b6728587658673807397a280a2a05182a06370)) = box30328_28_gram639_run32 := by decide +kernel

private theorem box30328_28_gram639_run : box30328_28_gram638_left.bind (run row30328Orientation.signs 53 0x918498a298729172817282a072a0217087307120a8b782b6728587658673807397a280a2a05182a0637087306520a8b781b782b692a6a17587658673807380a26572a07260728752a05182a07120721063b8a8b7a6b765b7b3a7a2b572b571a5ba75b275a17587658730) = box30328_28_gram639_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x918498a298729172817282a072a0217087307120a8b782b6728587658673807397a280a2a05182a0637087306520a8b781b782b692a6a17587658673807380a26572a07260728752a05182a07120721063b8a8b7a6b765b7b3a7a2b572b571a5ba75b275a17587658730 box30328_28_gram639_run0_eq (box30328_28_gram639_run32_eq)

def box30328_28_gram639 : Tree 12 := .close 53 0x918498a298729172817282a072a0217087307120a8b782b6728587658673807397a280a2a05182a0637087306520a8b781b782b692a6a17587658673807380a26572a07260728752a05182a07120721063b8a8b7a6b765b7b3a7a2b572b571a5ba75b275a17587658730
private theorem box30328_28_gram639_checked : box30328_28_gram639.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram638_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram639_run (by decide +kernel)

private def box30328_28_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram638_right.bind (run row30328Orientation.signs 5 0x21707250715072b571a5))).map Grid.toRows)
private def box30328_28_gram640_run0 : Option (Grid 12) := box30328_28_gram640_run0Rows.map Grid.ofRows
private theorem box30328_28_gram640_run0_eq : (box30328_28_gram638_right.bind (run row30328Orientation.signs 5 0x21707250715072b571a5)) = box30328_28_gram640_run0 := by decide +kernel

private theorem box30328_28_gram640_run : box30328_28_gram638_right.bind (run row30328Orientation.signs 5 0x21707250715072b571a5) = box30328_28_gram640_run0 :=
  box30328_28_gram640_run0_eq

def box30328_28_gram640 : Tree 12 := .close 5 0x21707250715072b571a5
private theorem box30328_28_gram640_checked : box30328_28_gram640.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram638_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram640_run (by decide +kernel)

def box30328_28_gram638 : Tree 12 := .split 19 0x82b6867380a282a063b8a8b782b6b376867363b8b376867363b8b37663b8b376867380736370 5 7 (-119392572124969) box30328_28_gram639 box30328_28_gram640
private theorem box30328_28_gram638_checked : box30328_28_gram638.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram636_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram638_run box30328_28_gram638_left_eq box30328_28_gram638_right_eq box30328_28_gram639_checked box30328_28_gram640_checked

def box30328_28_gram636 : Tree 12 := .split 11 0x8765a05165206372607232707120721071a5a1522150 0 7 (62597051295646) box30328_28_gram637 box30328_28_gram638
private theorem box30328_28_gram636_checked : box30328_28_gram636.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram634_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram636_run box30328_28_gram636_left_eq box30328_28_gram636_right_eq box30328_28_gram637_checked box30328_28_gram638_checked

def box30328_28_gram634 : Tree 12 := .split 7 0x71a5a152a2b572b5b3a7b2a6ba75 0 5 (197871807443393) box30328_28_gram635 box30328_28_gram636
private theorem box30328_28_gram634_checked : box30328_28_gram634.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram633_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram634_run box30328_28_gram634_left_eq box30328_28_gram634_right_eq box30328_28_gram635_checked box30328_28_gram636_checked

private def box30328_28_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram633_right.bind (run row30328Orientation.signs 17 0x7150712072b571a5b265a1655062657072506520612072656052657065b765a772b5))).map Grid.toRows)
private def box30328_28_gram641_run0 : Option (Grid 12) := box30328_28_gram641_run0Rows.map Grid.ofRows
private theorem box30328_28_gram641_run0_eq : (box30328_28_gram633_right.bind (run row30328Orientation.signs 17 0x7150712072b571a5b265a1655062657072506520612072656052657065b765a772b5)) = box30328_28_gram641_run0 := by decide +kernel

private theorem box30328_28_gram641_run : box30328_28_gram633_right.bind (run row30328Orientation.signs 17 0x7150712072b571a5b265a1655062657072506520612072656052657065b765a772b5) = box30328_28_gram641_run0 :=
  box30328_28_gram641_run0_eq

def box30328_28_gram641 : Tree 12 := .close 17 0x7150712072b571a5b265a1655062657072506520612072656052657065b765a772b5
private theorem box30328_28_gram641_checked : box30328_28_gram641.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram633_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram641_run (by decide +kernel)

def box30328_28_gram633 : Tree 12 := .split 0 0x0 5 7 (-110072460114927) box30328_28_gram634 box30328_28_gram641
private theorem box30328_28_gram633_checked : box30328_28_gram633.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram629_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram633_run box30328_28_gram633_left_eq box30328_28_gram633_right_eq box30328_28_gram634_checked box30328_28_gram641_checked

def box30328_28_gram629 : Tree 12 := .split 2 0xa1522150 0 7 (51324154950001) box30328_28_gram630 box30328_28_gram633
private theorem box30328_28_gram629_checked : box30328_28_gram629.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram627_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram629_run box30328_28_gram629_left_eq box30328_28_gram629_right_eq box30328_28_gram630_checked box30328_28_gram633_checked

def box30328_28_gram627 : Tree 12 := .split 5 0x605265b7b2a6a6b5ba75 0 5 (186598911097747) box30328_28_gram628 box30328_28_gram629
private theorem box30328_28_gram627_checked : box30328_28_gram627.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram626_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram627_run box30328_28_gram627_left_eq box30328_28_gram627_right_eq box30328_28_gram628_checked box30328_28_gram629_checked

private def box30328_28_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram626_right.bind (run row30328Orientation.signs 3 0x607550626570))).map Grid.toRows)
private def box30328_28_gram642_run0 : Option (Grid 12) := box30328_28_gram642_run0Rows.map Grid.ofRows
private theorem box30328_28_gram642_run0_eq : (box30328_28_gram626_right.bind (run row30328Orientation.signs 3 0x607550626570)) = box30328_28_gram642_run0 := by decide +kernel

private theorem box30328_28_gram642_run : box30328_28_gram626_right.bind (run row30328Orientation.signs 3 0x607550626570) = box30328_28_gram642_run0 :=
  box30328_28_gram642_run0_eq

def box30328_28_gram642 : Tree 12 := .close 3 0x607550626570
private theorem box30328_28_gram642_checked : box30328_28_gram642.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram626_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram642_run (by decide +kernel)

def box30328_28_gram626 : Tree 12 := .split 0 0x0 5 7 (-91432236094843) box30328_28_gram627 box30328_28_gram642
theorem box30328_28_gram626_checked : box30328_28_gram626.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram625_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram626_run box30328_28_gram626_left_eq box30328_28_gram626_right_eq box30328_28_gram627_checked box30328_28_gram642_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
