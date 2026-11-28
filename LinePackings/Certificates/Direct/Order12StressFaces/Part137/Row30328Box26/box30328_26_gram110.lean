module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram109_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75))).map Grid.toRows)
private def box30328_26_gram110_run0 : Option (Grid 12) := box30328_26_gram110_run0Rows.map Grid.ofRows
private theorem box30328_26_gram110_run0_eq : (box30328_26_gram109_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75)) = box30328_26_gram110_run0 := by decide +kernel

private theorem box30328_26_gram110_run : box30328_26_gram109_left.bind (run row30328Orientation.signs 3 0xb2a572a5ba75) = box30328_26_gram110_run0 :=
  box30328_26_gram110_run0_eq

private def box30328_26_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram110_run0 0 0 0 5 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram110_left : Option (Grid 12) := box30328_26_gram110_leftRows.map Grid.ofRows
private theorem box30328_26_gram110_left_eq : splitChild? row30328Orientation.signs box30328_26_gram110_run0 0 0 0 5 (95592158019744) false = box30328_26_gram110_left := by decide +kernel

private def box30328_26_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram110_run0 0 0 0 5 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram110_right : Option (Grid 12) := box30328_26_gram110_rightRows.map Grid.ofRows
private theorem box30328_26_gram110_right_eq : splitChild? row30328Orientation.signs box30328_26_gram110_run0 0 0 0 5 (95592158019744) true = box30328_26_gram110_right := by decide +kernel

private def box30328_26_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram110_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_26_gram111_run0 : Option (Grid 12) := box30328_26_gram111_run0Rows.map Grid.ofRows
private theorem box30328_26_gram111_run0_eq : (box30328_26_gram110_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram111_run0 := by decide +kernel

private theorem box30328_26_gram111_run : box30328_26_gram110_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram111_run0 :=
  box30328_26_gram111_run0_eq

private def box30328_26_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram111_run0 0 0 0 7 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram111_left : Option (Grid 12) := box30328_26_gram111_leftRows.map Grid.ofRows
private theorem box30328_26_gram111_left_eq : splitChild? row30328Orientation.signs box30328_26_gram111_run0 0 0 0 7 (140865401964689) false = box30328_26_gram111_left := by decide +kernel

private def box30328_26_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram111_run0 0 0 0 7 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram111_right : Option (Grid 12) := box30328_26_gram111_rightRows.map Grid.ofRows
private theorem box30328_26_gram111_right_eq : splitChild? row30328Orientation.signs box30328_26_gram111_run0 0 0 0 7 (140865401964689) true = box30328_26_gram111_right := by decide +kernel

private def box30328_26_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram111_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_26_gram112_run0 : Option (Grid 12) := box30328_26_gram112_run0Rows.map Grid.ofRows
private theorem box30328_26_gram112_run0_eq : (box30328_26_gram111_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_26_gram112_run0 := by decide +kernel

private theorem box30328_26_gram112_run : box30328_26_gram111_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_26_gram112_run0 :=
  box30328_26_gram112_run0_eq

private def box30328_26_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram112_run0 0 0 5 7 (-188398786697939) false).map Grid.toRows)
private def box30328_26_gram112_left : Option (Grid 12) := box30328_26_gram112_leftRows.map Grid.ofRows
private theorem box30328_26_gram112_left_eq : splitChild? row30328Orientation.signs box30328_26_gram112_run0 0 0 5 7 (-188398786697939) false = box30328_26_gram112_left := by decide +kernel

private def box30328_26_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram112_run0 0 0 5 7 (-188398786697939) true).map Grid.toRows)
private def box30328_26_gram112_right : Option (Grid 12) := box30328_26_gram112_rightRows.map Grid.ofRows
private theorem box30328_26_gram112_right_eq : splitChild? row30328Orientation.signs box30328_26_gram112_run0 0 0 5 7 (-188398786697939) true = box30328_26_gram112_right := by decide +kernel

private def box30328_26_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram112_left.bind (run row30328Orientation.signs 32 0x63203276607370626370726076206320607363726072321063b872b531a586b0a1b0b3a086508053a372b05265b032a053203120b21053b7b073a372b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram113_run0 : Option (Grid 12) := box30328_26_gram113_run0Rows.map Grid.ofRows
private theorem box30328_26_gram113_run0_eq : (box30328_26_gram112_left.bind (run row30328Orientation.signs 32 0x63203276607370626370726076206320607363726072321063b872b531a586b0a1b0b3a086508053a372b05265b032a053203120b21053b7b073a372b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75)) = box30328_26_gram113_run0 := by decide +kernel

private def box30328_26_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram113_run0.bind (run row30328Orientation.signs 12 0x632032766073706263707260762063206073637260723210))).map Grid.toRows)
private def box30328_26_gram113_run32 : Option (Grid 12) := box30328_26_gram113_run32Rows.map Grid.ofRows
private theorem box30328_26_gram113_run32_eq : (box30328_26_gram113_run0.bind (run row30328Orientation.signs 12 0x632032766073706263707260762063206073637260723210)) = box30328_26_gram113_run32 := by decide +kernel

private theorem box30328_26_gram113_run : box30328_26_gram112_left.bind (run row30328Orientation.signs 44 0x63203276607370626370726076206320607363726072321063b872b531a586b0a1b0b3a086508053a372b05265b032a053203120b21053b7b073a372b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75) = box30328_26_gram113_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x63203276607370626370726076206320607363726072321063b872b531a586b0a1b0b3a086508053a372b05265b032a053203120b21053b7b073a372b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75 box30328_26_gram113_run0_eq (box30328_26_gram113_run32_eq)

def box30328_26_gram113 : Tree 12 := .close 44 0x63203276607370626370726076206320607363726072321063b872b531a586b0a1b0b3a086508053a372b05265b032a053203120b21053b7b073a372b3a032a0b073b3a26572a372a0726072b0523270b2a772b5b2a5ba75
private theorem box30328_26_gram113_checked : box30328_26_gram113.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram112_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram113_run (by decide +kernel)

private def box30328_26_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram112_right.bind (run row30328Orientation.signs 6 0xb3a7a372b2a772b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram114_run0 : Option (Grid 12) := box30328_26_gram114_run0Rows.map Grid.ofRows
private theorem box30328_26_gram114_run0_eq : (box30328_26_gram112_right.bind (run row30328Orientation.signs 6 0xb3a7a372b2a772b5b2a5ba75)) = box30328_26_gram114_run0 := by decide +kernel

private theorem box30328_26_gram114_run : box30328_26_gram112_right.bind (run row30328Orientation.signs 6 0xb3a7a372b2a772b5b2a5ba75) = box30328_26_gram114_run0 :=
  box30328_26_gram114_run0_eq

private def box30328_26_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram114_run0 0 0 0 5 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram114_left : Option (Grid 12) := box30328_26_gram114_leftRows.map Grid.ofRows
private theorem box30328_26_gram114_left_eq : splitChild? row30328Orientation.signs box30328_26_gram114_run0 0 0 0 5 (84273847033508) false = box30328_26_gram114_left := by decide +kernel

private def box30328_26_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram114_run0 0 0 0 5 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram114_right : Option (Grid 12) := box30328_26_gram114_rightRows.map Grid.ofRows
private theorem box30328_26_gram114_right_eq : splitChild? row30328Orientation.signs box30328_26_gram114_run0 0 0 0 5 (84273847033508) true = box30328_26_gram114_right := by decide +kernel

private def box30328_26_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram114_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_26_gram115_run0 : Option (Grid 12) := box30328_26_gram115_run0Rows.map Grid.ofRows
private theorem box30328_26_gram115_run0_eq : (box30328_26_gram114_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram115_run0 := by decide +kernel

private theorem box30328_26_gram115_run : box30328_26_gram114_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram115_run0 :=
  box30328_26_gram115_run0_eq

private def box30328_26_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram115_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram115_left : Option (Grid 12) := box30328_26_gram115_leftRows.map Grid.ofRows
private theorem box30328_26_gram115_left_eq : splitChild? row30328Orientation.signs box30328_26_gram115_run0 0 0 0 7 (129547090978453) false = box30328_26_gram115_left := by decide +kernel

private def box30328_26_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram115_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram115_right : Option (Grid 12) := box30328_26_gram115_rightRows.map Grid.ofRows
private theorem box30328_26_gram115_right_eq : splitChild? row30328Orientation.signs box30328_26_gram115_run0 0 0 0 7 (129547090978453) true = box30328_26_gram115_right := by decide +kernel

private def box30328_26_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram115_left.bind (run row30328Orientation.signs 10 0xb75050b7b0a5a075b073b3a2a372a07232707250))).map Grid.toRows)
private def box30328_26_gram116_run0 : Option (Grid 12) := box30328_26_gram116_run0Rows.map Grid.ofRows
private theorem box30328_26_gram116_run0_eq : (box30328_26_gram115_left.bind (run row30328Orientation.signs 10 0xb75050b7b0a5a075b073b3a2a372a07232707250)) = box30328_26_gram116_run0 := by decide +kernel

private theorem box30328_26_gram116_run : box30328_26_gram115_left.bind (run row30328Orientation.signs 10 0xb75050b7b0a5a075b073b3a2a372a07232707250) = box30328_26_gram116_run0 :=
  box30328_26_gram116_run0_eq

def box30328_26_gram116 : Tree 12 := .close 10 0xb75050b7b0a5a075b073b3a2a372a07232707250
private theorem box30328_26_gram116_checked : box30328_26_gram116.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram115_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram116_run (by decide +kernel)

private def box30328_26_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram115_right.bind (run row30328Orientation.signs 19 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a07232707230))).map Grid.toRows)
private def box30328_26_gram117_run0 : Option (Grid 12) := box30328_26_gram117_run0Rows.map Grid.ofRows
private theorem box30328_26_gram117_run0_eq : (box30328_26_gram115_right.bind (run row30328Orientation.signs 19 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a07232707230)) = box30328_26_gram117_run0 := by decide +kernel

private theorem box30328_26_gram117_run : box30328_26_gram115_right.bind (run row30328Orientation.signs 19 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a07232707230) = box30328_26_gram117_run0 :=
  box30328_26_gram117_run0_eq

def box30328_26_gram117 : Tree 12 := .close 19 0x5031315053203120321053b731b771a5b3a0a12071203120b0a5b073a073a372a07232707230
private theorem box30328_26_gram117_checked : box30328_26_gram117.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram115_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram117_run (by decide +kernel)

def box30328_26_gram115 : Tree 12 := .split 1 0x2150 0 7 (129547090978453) box30328_26_gram116 box30328_26_gram117
private theorem box30328_26_gram115_checked : box30328_26_gram115.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram114_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram115_run box30328_26_gram115_left_eq box30328_26_gram115_right_eq box30328_26_gram116_checked box30328_26_gram117_checked

private def box30328_26_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram114_right.bind (run row30328Orientation.signs 2 0xb0522150))).map Grid.toRows)
private def box30328_26_gram118_run0 : Option (Grid 12) := box30328_26_gram118_run0Rows.map Grid.ofRows
private theorem box30328_26_gram118_run0_eq : (box30328_26_gram114_right.bind (run row30328Orientation.signs 2 0xb0522150)) = box30328_26_gram118_run0 := by decide +kernel

private theorem box30328_26_gram118_run : box30328_26_gram114_right.bind (run row30328Orientation.signs 2 0xb0522150) = box30328_26_gram118_run0 :=
  box30328_26_gram118_run0_eq

private def box30328_26_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram118_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram118_left : Option (Grid 12) := box30328_26_gram118_leftRows.map Grid.ofRows
private theorem box30328_26_gram118_left_eq : splitChild? row30328Orientation.signs box30328_26_gram118_run0 0 0 0 7 (129547090978453) false = box30328_26_gram118_left := by decide +kernel

private def box30328_26_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram118_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram118_right : Option (Grid 12) := box30328_26_gram118_rightRows.map Grid.ofRows
private theorem box30328_26_gram118_right_eq : splitChild? row30328Orientation.signs box30328_26_gram118_run0 0 0 0 7 (129547090978453) true = box30328_26_gram118_right := by decide +kernel

private def box30328_26_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram118_left.bind (run row30328Orientation.signs 32 0x76507630653063b8b37565836073865363726072763265b05320321063b853b731b772b5b3a5b0738653a372b05265b0b3a072a06370532071203120b210321063b853b731b771a5b073a372a0726072b3a072a08650a12071203120b0736572a372a072607232707250))).map Grid.toRows)
private def box30328_26_gram119_run0 : Option (Grid 12) := box30328_26_gram119_run0Rows.map Grid.ofRows
private theorem box30328_26_gram119_run0_eq : (box30328_26_gram118_left.bind (run row30328Orientation.signs 32 0x76507630653063b8b37565836073865363726072763265b05320321063b853b731b772b5b3a5b0738653a372b05265b0b3a072a06370532071203120b210321063b853b731b771a5b073a372a0726072b3a072a08650a12071203120b0736572a372a072607232707250)) = box30328_26_gram119_run0 := by decide +kernel

private def box30328_26_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram119_run0.bind (run row30328Orientation.signs 21 0x76507630653063b8b37565836073865363726072763265b05320321063b853b731b772b5b3a5b0738653))).map Grid.toRows)
private def box30328_26_gram119_run32 : Option (Grid 12) := box30328_26_gram119_run32Rows.map Grid.ofRows
private theorem box30328_26_gram119_run32_eq : (box30328_26_gram119_run0.bind (run row30328Orientation.signs 21 0x76507630653063b8b37565836073865363726072763265b05320321063b853b731b772b5b3a5b0738653)) = box30328_26_gram119_run32 := by decide +kernel

private theorem box30328_26_gram119_run : box30328_26_gram118_left.bind (run row30328Orientation.signs 53 0x76507630653063b8b37565836073865363726072763265b05320321063b853b731b772b5b3a5b0738653a372b05265b0b3a072a06370532071203120b210321063b853b731b771a5b073a372a0726072b3a072a08650a12071203120b0736572a372a072607232707250) = box30328_26_gram119_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x76507630653063b8b37565836073865363726072763265b05320321063b853b731b772b5b3a5b0738653a372b05265b0b3a072a06370532071203120b210321063b853b731b771a5b073a372a0726072b3a072a08650a12071203120b0736572a372a072607232707250 box30328_26_gram119_run0_eq (box30328_26_gram119_run32_eq)

def box30328_26_gram119 : Tree 12 := .close 53 0x76507630653063b8b37565836073865363726072763265b05320321063b853b731b772b5b3a5b0738653a372b05265b0b3a072a06370532071203120b210321063b853b731b771a5b073a372a0726072b3a072a08650a12071203120b0736572a372a072607232707250
private theorem box30328_26_gram119_checked : box30328_26_gram119.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram118_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram119_run (by decide +kernel)

private def box30328_26_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram118_right.bind (run row30328Orientation.signs 32 0x3120327676b572b56385658386536572637265b0b25031505320b210321053b731b771a5b073b3a072a0a12071203120b073a073b3a2a372a0726072327072507230))).map Grid.toRows)
private def box30328_26_gram120_run0 : Option (Grid 12) := box30328_26_gram120_run0Rows.map Grid.ofRows
private theorem box30328_26_gram120_run0_eq : (box30328_26_gram118_right.bind (run row30328Orientation.signs 32 0x3120327676b572b56385658386536572637265b0b25031505320b210321053b731b771a5b073b3a072a0a12071203120b073a073b3a2a372a0726072327072507230)) = box30328_26_gram120_run0 := by decide +kernel

private def box30328_26_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram120_run0.bind (run row30328Orientation.signs 1 0x3120))).map Grid.toRows)
private def box30328_26_gram120_run32 : Option (Grid 12) := box30328_26_gram120_run32Rows.map Grid.ofRows
private theorem box30328_26_gram120_run32_eq : (box30328_26_gram120_run0.bind (run row30328Orientation.signs 1 0x3120)) = box30328_26_gram120_run32 := by decide +kernel

private theorem box30328_26_gram120_run : box30328_26_gram118_right.bind (run row30328Orientation.signs 33 0x3120327676b572b56385658386536572637265b0b25031505320b210321053b731b771a5b073b3a072a0a12071203120b073a073b3a2a372a0726072327072507230) = box30328_26_gram120_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x3120327676b572b56385658386536572637265b0b25031505320b210321053b731b771a5b073b3a072a0a12071203120b073a073b3a2a372a0726072327072507230 box30328_26_gram120_run0_eq (box30328_26_gram120_run32_eq)

def box30328_26_gram120 : Tree 12 := .close 33 0x3120327676b572b56385658386536572637265b0b25031505320b210321053b731b771a5b073b3a072a0a12071203120b073a073b3a2a372a0726072327072507230
private theorem box30328_26_gram120_checked : box30328_26_gram120.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram118_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram120_run (by decide +kernel)

def box30328_26_gram118 : Tree 12 := .split 2 0xb0522150 0 7 (129547090978453) box30328_26_gram119 box30328_26_gram120
private theorem box30328_26_gram118_checked : box30328_26_gram118.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram114_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram118_run box30328_26_gram118_left_eq box30328_26_gram118_right_eq box30328_26_gram119_checked box30328_26_gram120_checked

def box30328_26_gram114 : Tree 12 := .split 6 0xb3a7a372b2a772b5b2a5ba75 0 5 (84273847033508) box30328_26_gram115 box30328_26_gram118
private theorem box30328_26_gram114_checked : box30328_26_gram114.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram112_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram114_run box30328_26_gram114_left_eq box30328_26_gram114_right_eq box30328_26_gram115_checked box30328_26_gram118_checked

def box30328_26_gram112 : Tree 12 := .split 2 0x63723270 5 7 (-188398786697939) box30328_26_gram113 box30328_26_gram114
private theorem box30328_26_gram112_checked : box30328_26_gram112.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram111_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram112_run box30328_26_gram112_left_eq box30328_26_gram112_right_eq box30328_26_gram113_checked box30328_26_gram114_checked

private def box30328_26_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram111_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_26_gram121_run0 : Option (Grid 12) := box30328_26_gram121_run0Rows.map Grid.ofRows
private theorem box30328_26_gram121_run0_eq : (box30328_26_gram111_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230)) = box30328_26_gram121_run0 := by decide +kernel

private theorem box30328_26_gram121_run : box30328_26_gram111_right.bind (run row30328Orientation.signs 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230) = box30328_26_gram121_run0 :=
  box30328_26_gram121_run0_eq

def box30328_26_gram121 : Tree 12 := .close 26 0x7620607363b8b3a0865065206073b052b21063b8b073b3a08650b073b3a2b0526052b2a7a07380736572a3726372a07232707230
private theorem box30328_26_gram121_checked : box30328_26_gram121.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram111_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram121_run (by decide +kernel)

def box30328_26_gram111 : Tree 12 := .split 1 0x2150 0 7 (140865401964689) box30328_26_gram112 box30328_26_gram121
private theorem box30328_26_gram111_checked : box30328_26_gram111.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram110_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram111_run box30328_26_gram111_left_eq box30328_26_gram111_right_eq box30328_26_gram112_checked box30328_26_gram121_checked

private def box30328_26_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram110_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_26_gram122_run0 : Option (Grid 12) := box30328_26_gram122_run0Rows.map Grid.ofRows
private theorem box30328_26_gram122_run0_eq : (box30328_26_gram110_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_26_gram122_run0 := by decide +kernel

private theorem box30328_26_gram122_run : box30328_26_gram110_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_26_gram122_run0 :=
  box30328_26_gram122_run0_eq

private def box30328_26_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram122_run0 0 0 0 7 (140865401964689) false).map Grid.toRows)
private def box30328_26_gram122_left : Option (Grid 12) := box30328_26_gram122_leftRows.map Grid.ofRows
private theorem box30328_26_gram122_left_eq : splitChild? row30328Orientation.signs box30328_26_gram122_run0 0 0 0 7 (140865401964689) false = box30328_26_gram122_left := by decide +kernel

private def box30328_26_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram122_run0 0 0 0 7 (140865401964689) true).map Grid.toRows)
private def box30328_26_gram122_right : Option (Grid 12) := box30328_26_gram122_rightRows.map Grid.ofRows
private theorem box30328_26_gram122_right_eq : splitChild? row30328Orientation.signs box30328_26_gram122_run0 0 0 0 7 (140865401964689) true = box30328_26_gram122_right := by decide +kernel

private theorem box30328_26_gram123_run : box30328_26_gram122_left.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram122_left :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram122_left

private def box30328_26_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram122_left 0 0 5 7 (-188398786697939) false).map Grid.toRows)
private def box30328_26_gram123_left : Option (Grid 12) := box30328_26_gram123_leftRows.map Grid.ofRows
private theorem box30328_26_gram123_left_eq : splitChild? row30328Orientation.signs box30328_26_gram122_left 0 0 5 7 (-188398786697939) false = box30328_26_gram123_left := by decide +kernel

private def box30328_26_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram122_left 0 0 5 7 (-188398786697939) true).map Grid.toRows)
private def box30328_26_gram123_right : Option (Grid 12) := box30328_26_gram123_rightRows.map Grid.ofRows
private theorem box30328_26_gram123_right_eq : splitChild? row30328Orientation.signs box30328_26_gram122_left 0 0 5 7 (-188398786697939) true = box30328_26_gram123_right := by decide +kernel

private def box30328_26_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram123_left.bind (run row30328Orientation.signs 32 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a372537232a0637063b872b58653a3725372a072605265b063703270b25063b853b772b5b073b052b3a0b210b073a372b3a032a08650b073a372a072b0526052b3a7b2a772b5b2a5ba756572a372637232707250))).map Grid.toRows)
private def box30328_26_gram124_run0 : Option (Grid 12) := box30328_26_gram124_run0Rows.map Grid.ofRows
private theorem box30328_26_gram124_run0_eq : (box30328_26_gram123_left.bind (run row30328Orientation.signs 32 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a372537232a0637063b872b58653a3725372a072605265b063703270b25063b853b772b5b073b052b3a0b210b073a372b3a032a08650b073a372a072b0526052b3a7b2a772b5b2a5ba756572a372637232707250)) = box30328_26_gram124_run0 := by decide +kernel

private def box30328_26_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram124_run0.bind (run row30328Orientation.signs 27 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a372537232a0637063b872b58653a3725372a072))).map Grid.toRows)
private def box30328_26_gram124_run32 : Option (Grid 12) := box30328_26_gram124_run32Rows.map Grid.ofRows
private theorem box30328_26_gram124_run32_eq : (box30328_26_gram124_run0.bind (run row30328Orientation.signs 27 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a372537232a0637063b872b58653a3725372a072)) = box30328_26_gram124_run32 := by decide +kernel

private theorem box30328_26_gram124_run : box30328_26_gram123_left.bind (run row30328Orientation.signs 59 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a372537232a0637063b872b58653a3725372a072605265b063703270b25063b853b772b5b073b052b3a0b210b073a372b3a032a08650b073a372a072b0526052b3a7b2a772b5b2a5ba756572a372637232707250) = box30328_26_gram124_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a372537232a0637063b872b58653a3725372a072605265b063703270b25063b853b772b5b073b052b3a0b210b073a372b3a032a08650b073a372a072b0526052b3a7b2a772b5b2a5ba756572a372637232707250 box30328_26_gram124_run0_eq (box30328_26_gram124_run32_eq)

def box30328_26_gram124 : Tree 12 := .close 59 0x7063706263707260763063b8607370638653537232a063707630652063b860738653a372537232a0637063b872b58653a3725372a072605265b063703270b25063b853b772b5b073b052b3a0b210b073a372b3a032a08650b073a372a072b0526052b3a7b2a772b5b2a5ba756572a372637232707250
private theorem box30328_26_gram124_checked : box30328_26_gram124.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram123_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram124_run (by decide +kernel)

private def box30328_26_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram123_right.bind (run row30328Orientation.signs 9 0xa372a0723270b2a772b5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_26_gram125_run0 : Option (Grid 12) := box30328_26_gram125_run0Rows.map Grid.ofRows
private theorem box30328_26_gram125_run0_eq : (box30328_26_gram123_right.bind (run row30328Orientation.signs 9 0xa372a0723270b2a772b5a1b5b2a5b0a5ba75)) = box30328_26_gram125_run0 := by decide +kernel

private theorem box30328_26_gram125_run : box30328_26_gram123_right.bind (run row30328Orientation.signs 9 0xa372a0723270b2a772b5a1b5b2a5b0a5ba75) = box30328_26_gram125_run0 :=
  box30328_26_gram125_run0_eq

private def box30328_26_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram125_run0 0 0 0 5 (106910469005980) false).map Grid.toRows)
private def box30328_26_gram125_left : Option (Grid 12) := box30328_26_gram125_leftRows.map Grid.ofRows
private theorem box30328_26_gram125_left_eq : splitChild? row30328Orientation.signs box30328_26_gram125_run0 0 0 0 5 (106910469005980) false = box30328_26_gram125_left := by decide +kernel

private def box30328_26_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram125_run0 0 0 0 5 (106910469005980) true).map Grid.toRows)
private def box30328_26_gram125_right : Option (Grid 12) := box30328_26_gram125_rightRows.map Grid.ofRows
private theorem box30328_26_gram125_right_eq : splitChild? row30328Orientation.signs box30328_26_gram125_run0 0 0 0 5 (106910469005980) true = box30328_26_gram125_right := by decide +kernel

private def box30328_26_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram125_left.bind (run row30328Orientation.signs 7 0xb3a0b073b3a0b073b3a0b0522150))).map Grid.toRows)
private def box30328_26_gram126_run0 : Option (Grid 12) := box30328_26_gram126_run0Rows.map Grid.ofRows
private theorem box30328_26_gram126_run0_eq : (box30328_26_gram125_left.bind (run row30328Orientation.signs 7 0xb3a0b073b3a0b073b3a0b0522150)) = box30328_26_gram126_run0 := by decide +kernel

private theorem box30328_26_gram126_run : box30328_26_gram125_left.bind (run row30328Orientation.signs 7 0xb3a0b073b3a0b073b3a0b0522150) = box30328_26_gram126_run0 :=
  box30328_26_gram126_run0_eq

private def box30328_26_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram126_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram126_left : Option (Grid 12) := box30328_26_gram126_leftRows.map Grid.ofRows
private theorem box30328_26_gram126_left_eq : splitChild? row30328Orientation.signs box30328_26_gram126_run0 0 0 0 7 (129547090978453) false = box30328_26_gram126_left := by decide +kernel

private def box30328_26_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram126_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram126_right : Option (Grid 12) := box30328_26_gram126_rightRows.map Grid.ofRows
private theorem box30328_26_gram126_right_eq : splitChild? row30328Orientation.signs box30328_26_gram126_run0 0 0 0 7 (129547090978453) true = box30328_26_gram126_right := by decide +kernel

private def box30328_26_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram126_left.bind (run row30328Orientation.signs 32 0x7632321063b886b0b3708650315053b731b7b07380536072b05265b0b3a072a05320b210321053b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a07232707250))).map Grid.toRows)
private def box30328_26_gram127_run0 : Option (Grid 12) := box30328_26_gram127_run0Rows.map Grid.ofRows
private theorem box30328_26_gram127_run0_eq : (box30328_26_gram126_left.bind (run row30328Orientation.signs 32 0x7632321063b886b0b3708650315053b731b7b07380536072b05265b0b3a072a05320b210321053b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a07232707250)) = box30328_26_gram127_run0 := by decide +kernel

private def box30328_26_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram127_run0.bind (run row30328Orientation.signs 8 0x7632321063b886b0b3708650315053b7))).map Grid.toRows)
private def box30328_26_gram127_run32 : Option (Grid 12) := box30328_26_gram127_run32Rows.map Grid.ofRows
private theorem box30328_26_gram127_run32_eq : (box30328_26_gram127_run0.bind (run row30328Orientation.signs 8 0x7632321063b886b0b3708650315053b7)) = box30328_26_gram127_run32 := by decide +kernel

private theorem box30328_26_gram127_run : box30328_26_gram126_left.bind (run row30328Orientation.signs 40 0x7632321063b886b0b3708650315053b731b7b07380536072b05265b0b3a072a05320b210321053b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a07232707250) = box30328_26_gram127_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x7632321063b886b0b3708650315053b731b7b07380536072b05265b0b3a072a05320b210321053b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a07232707250 box30328_26_gram127_run0_eq (box30328_26_gram127_run32_eq)

def box30328_26_gram127 : Tree 12 := .close 40 0x7632321063b886b0b3708650315053b731b7b07380536072b05265b0b3a072a05320b210321053b731b771a5b073a372a0726072b052a051b3a072a032a0a12071203120b210b073a372a07232707250
private theorem box30328_26_gram127_checked : box30328_26_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram126_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram127_run (by decide +kernel)

private def box30328_26_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram126_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6865380536372b052605265b05320b210321063b853b731b771a5b07365726052b3a072a08650a12071203120b275a07380736572a372a0726072327072507230))).map Grid.toRows)
private def box30328_26_gram128_run0 : Option (Grid 12) := box30328_26_gram128_run0Rows.map Grid.ofRows
private theorem box30328_26_gram128_run0_eq : (box30328_26_gram126_right.bind (run row30328Orientation.signs 32 0x763063b860b880b6865380536372b052605265b05320b210321063b853b731b771a5b07365726052b3a072a08650a12071203120b275a07380736572a372a0726072327072507230)) = box30328_26_gram128_run0 := by decide +kernel

private def box30328_26_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram128_run0.bind (run row30328Orientation.signs 4 0x763063b860b880b6))).map Grid.toRows)
private def box30328_26_gram128_run32 : Option (Grid 12) := box30328_26_gram128_run32Rows.map Grid.ofRows
private theorem box30328_26_gram128_run32_eq : (box30328_26_gram128_run0.bind (run row30328Orientation.signs 4 0x763063b860b880b6)) = box30328_26_gram128_run32 := by decide +kernel

private theorem box30328_26_gram128_run : box30328_26_gram126_right.bind (run row30328Orientation.signs 36 0x763063b860b880b6865380536372b052605265b05320b210321063b853b731b771a5b07365726052b3a072a08650a12071203120b275a07380736572a372a0726072327072507230) = box30328_26_gram128_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x763063b860b880b6865380536372b052605265b05320b210321063b853b731b771a5b07365726052b3a072a08650a12071203120b275a07380736572a372a0726072327072507230 box30328_26_gram128_run0_eq (box30328_26_gram128_run32_eq)

def box30328_26_gram128 : Tree 12 := .close 36 0x763063b860b880b6865380536372b052605265b05320b210321063b853b731b771a5b07365726052b3a072a08650a12071203120b275a07380736572a372a0726072327072507230
private theorem box30328_26_gram128_checked : box30328_26_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram126_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram128_run (by decide +kernel)

def box30328_26_gram126 : Tree 12 := .split 7 0xb3a0b073b3a0b073b3a0b0522150 0 7 (129547090978453) box30328_26_gram127 box30328_26_gram128
private theorem box30328_26_gram126_checked : box30328_26_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram125_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram126_run box30328_26_gram126_left_eq box30328_26_gram126_right_eq box30328_26_gram127_checked box30328_26_gram128_checked

private def box30328_26_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram125_right.bind (run row30328Orientation.signs 4 0x3120b0a5b0522150))).map Grid.toRows)
private def box30328_26_gram129_run0 : Option (Grid 12) := box30328_26_gram129_run0Rows.map Grid.ofRows
private theorem box30328_26_gram129_run0_eq : (box30328_26_gram125_right.bind (run row30328Orientation.signs 4 0x3120b0a5b0522150)) = box30328_26_gram129_run0 := by decide +kernel

private theorem box30328_26_gram129_run : box30328_26_gram125_right.bind (run row30328Orientation.signs 4 0x3120b0a5b0522150) = box30328_26_gram129_run0 :=
  box30328_26_gram129_run0_eq

private def box30328_26_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram129_run0 0 0 0 7 (129547090978453) false).map Grid.toRows)
private def box30328_26_gram129_left : Option (Grid 12) := box30328_26_gram129_leftRows.map Grid.ofRows
private theorem box30328_26_gram129_left_eq : splitChild? row30328Orientation.signs box30328_26_gram129_run0 0 0 0 7 (129547090978453) false = box30328_26_gram129_left := by decide +kernel

private def box30328_26_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram129_run0 0 0 0 7 (129547090978453) true).map Grid.toRows)
private def box30328_26_gram129_right : Option (Grid 12) := box30328_26_gram129_rightRows.map Grid.ofRows
private theorem box30328_26_gram129_right_eq : splitChild? row30328Orientation.signs box30328_26_gram129_run0 0 0 0 7 (129547090978453) true = box30328_26_gram129_right := by decide +kernel

private def box30328_26_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram129_left.bind (run row30328Orientation.signs 32 0x658385636372763265325310321063b8865365b0865031505320321063b853b772b531a5b07380738753a37263726072b3705320b210321053b731b772b5b073b052b3a0a120b210b073a372a072b052b3a072a032a08650b21071a5b0736572a372a172a0726072b3a0327072507120))).map Grid.toRows)
private def box30328_26_gram130_run0 : Option (Grid 12) := box30328_26_gram130_run0Rows.map Grid.ofRows
private theorem box30328_26_gram130_run0_eq : (box30328_26_gram129_left.bind (run row30328Orientation.signs 32 0x658385636372763265325310321063b8865365b0865031505320321063b853b772b531a5b07380738753a37263726072b3705320b210321053b731b772b5b073b052b3a0a120b210b073a372a072b052b3a072a032a08650b21071a5b0736572a372a172a0726072b3a0327072507120)) = box30328_26_gram130_run0 := by decide +kernel

private def box30328_26_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram130_run0.bind (run row30328Orientation.signs 24 0x658385636372763265325310321063b8865365b0865031505320321063b853b772b531a5b07380738753a37263726072))).map Grid.toRows)
private def box30328_26_gram130_run32 : Option (Grid 12) := box30328_26_gram130_run32Rows.map Grid.ofRows
private theorem box30328_26_gram130_run32_eq : (box30328_26_gram130_run0.bind (run row30328Orientation.signs 24 0x658385636372763265325310321063b8865365b0865031505320321063b853b772b531a5b07380738753a37263726072)) = box30328_26_gram130_run32 := by decide +kernel

private theorem box30328_26_gram130_run : box30328_26_gram129_left.bind (run row30328Orientation.signs 56 0x658385636372763265325310321063b8865365b0865031505320321063b853b772b531a5b07380738753a37263726072b3705320b210321053b731b772b5b073b052b3a0a120b210b073a372a072b052b3a072a032a08650b21071a5b0736572a372a172a0726072b3a0327072507120) = box30328_26_gram130_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x658385636372763265325310321063b8865365b0865031505320321063b853b772b531a5b07380738753a37263726072b3705320b210321053b731b772b5b073b052b3a0a120b210b073a372a072b052b3a072a032a08650b21071a5b0736572a372a172a0726072b3a0327072507120 box30328_26_gram130_run0_eq (box30328_26_gram130_run32_eq)

def box30328_26_gram130 : Tree 12 := .close 56 0x658385636372763265325310321063b8865365b0865031505320321063b853b772b531a5b07380738753a37263726072b3705320b210321053b731b772b5b073b052b3a0a120b210b073a372a072b052b3a072a032a08650b21071a5b0736572a372a172a0726072b3a0327072507120
private theorem box30328_26_gram130_checked : box30328_26_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram129_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram130_run (by decide +kernel)

private def box30328_26_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram129_right.bind (run row30328Orientation.signs 23 0x763063b86073865365b0532063b853b7b0736052b3a032a063708650a07380736572a3726372a072607272507230))).map Grid.toRows)
private def box30328_26_gram131_run0 : Option (Grid 12) := box30328_26_gram131_run0Rows.map Grid.ofRows
private theorem box30328_26_gram131_run0_eq : (box30328_26_gram129_right.bind (run row30328Orientation.signs 23 0x763063b86073865365b0532063b853b7b0736052b3a032a063708650a07380736572a3726372a072607272507230)) = box30328_26_gram131_run0 := by decide +kernel

private theorem box30328_26_gram131_run : box30328_26_gram129_right.bind (run row30328Orientation.signs 23 0x763063b86073865365b0532063b853b7b0736052b3a032a063708650a07380736572a3726372a072607272507230) = box30328_26_gram131_run0 :=
  box30328_26_gram131_run0_eq

def box30328_26_gram131 : Tree 12 := .close 23 0x763063b86073865365b0532063b853b7b0736052b3a032a063708650a07380736572a3726372a072607272507230
private theorem box30328_26_gram131_checked : box30328_26_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram129_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram131_run (by decide +kernel)

def box30328_26_gram129 : Tree 12 := .split 4 0x3120b0a5b0522150 0 7 (129547090978453) box30328_26_gram130 box30328_26_gram131
private theorem box30328_26_gram129_checked : box30328_26_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram125_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram129_run box30328_26_gram129_left_eq box30328_26_gram129_right_eq box30328_26_gram130_checked box30328_26_gram131_checked

def box30328_26_gram125 : Tree 12 := .split 9 0xa372a0723270b2a772b5a1b5b2a5b0a5ba75 0 5 (106910469005980) box30328_26_gram126 box30328_26_gram129
private theorem box30328_26_gram125_checked : box30328_26_gram125.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram123_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram125_run box30328_26_gram125_left_eq box30328_26_gram125_right_eq box30328_26_gram126_checked box30328_26_gram129_checked

def box30328_26_gram123 : Tree 12 := .split 0 0x0 5 7 (-188398786697939) box30328_26_gram124 box30328_26_gram125
private theorem box30328_26_gram123_checked : box30328_26_gram123.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram122_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram123_run box30328_26_gram123_left_eq box30328_26_gram123_right_eq box30328_26_gram124_checked box30328_26_gram125_checked

private def box30328_26_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram122_right.bind (run row30328Orientation.signs 27 0x763063b8b387607387638650873063b880b6b073605265a0b3a063708650b0526052b2a7b0a5a07380736572a3726372a07232707230))).map Grid.toRows)
private def box30328_26_gram132_run0 : Option (Grid 12) := box30328_26_gram132_run0Rows.map Grid.ofRows
private theorem box30328_26_gram132_run0_eq : (box30328_26_gram122_right.bind (run row30328Orientation.signs 27 0x763063b8b387607387638650873063b880b6b073605265a0b3a063708650b0526052b2a7b0a5a07380736572a3726372a07232707230)) = box30328_26_gram132_run0 := by decide +kernel

private theorem box30328_26_gram132_run : box30328_26_gram122_right.bind (run row30328Orientation.signs 27 0x763063b8b387607387638650873063b880b6b073605265a0b3a063708650b0526052b2a7b0a5a07380736572a3726372a07232707230) = box30328_26_gram132_run0 :=
  box30328_26_gram132_run0_eq

def box30328_26_gram132 : Tree 12 := .close 27 0x763063b8b387607387638650873063b880b6b073605265a0b3a063708650b0526052b2a7b0a5a07380736572a3726372a07232707230
private theorem box30328_26_gram132_checked : box30328_26_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram122_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram132_run (by decide +kernel)

def box30328_26_gram122 : Tree 12 := .split 1 0x2150 0 7 (140865401964689) box30328_26_gram123 box30328_26_gram132
private theorem box30328_26_gram122_checked : box30328_26_gram122.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram110_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram122_run box30328_26_gram122_left_eq box30328_26_gram122_right_eq box30328_26_gram123_checked box30328_26_gram132_checked

def box30328_26_gram110 : Tree 12 := .split 3 0xb2a572a5ba75 0 5 (95592158019744) box30328_26_gram111 box30328_26_gram122
theorem box30328_26_gram110_checked : box30328_26_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram109_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram110_run box30328_26_gram110_left_eq box30328_26_gram110_right_eq box30328_26_gram111_checked box30328_26_gram122_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
