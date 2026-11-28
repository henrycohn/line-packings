module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_6_gram293_run : box36647_6_gram215_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram215_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram215_right

private def box36647_6_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram215_right 0 0 4 6 (-120908491555489) false).map Grid.toRows)
private def box36647_6_gram293_left : Option (Grid 11) := box36647_6_gram293_leftRows.map Grid.ofRows
private theorem box36647_6_gram293_left_eq : splitChild? row36647Orientation.signs box36647_6_gram215_right 0 0 4 6 (-120908491555489) false = box36647_6_gram293_left := by decide +kernel

private def box36647_6_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram215_right 0 0 4 6 (-120908491555489) true).map Grid.toRows)
private def box36647_6_gram293_right : Option (Grid 11) := box36647_6_gram293_rightRows.map Grid.ofRows
private theorem box36647_6_gram293_right_eq : splitChild? row36647Orientation.signs box36647_6_gram215_right 0 0 4 6 (-120908491555489) true = box36647_6_gram293_right := by decide +kernel

private theorem box36647_6_gram294_run : box36647_6_gram293_left.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram293_left :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram293_left

private def box36647_6_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram293_left 0 0 5 6 (171787356780042) false).map Grid.toRows)
private def box36647_6_gram294_left : Option (Grid 11) := box36647_6_gram294_leftRows.map Grid.ofRows
private theorem box36647_6_gram294_left_eq : splitChild? row36647Orientation.signs box36647_6_gram293_left 0 0 5 6 (171787356780042) false = box36647_6_gram294_left := by decide +kernel

private def box36647_6_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram293_left 0 0 5 6 (171787356780042) true).map Grid.toRows)
private def box36647_6_gram294_right : Option (Grid 11) := box36647_6_gram294_rightRows.map Grid.ofRows
private theorem box36647_6_gram294_right_eq : splitChild? row36647Orientation.signs box36647_6_gram293_left 0 0 5 6 (171787356780042) true = box36647_6_gram294_right := by decide +kernel

private def box36647_6_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram294_left.bind (run row36647Orientation.signs 3 0x426542a6a265))).map Grid.toRows)
private def box36647_6_gram295_run0 : Option (Grid 11) := box36647_6_gram295_run0Rows.map Grid.ofRows
private theorem box36647_6_gram295_run0_eq : (box36647_6_gram294_left.bind (run row36647Orientation.signs 3 0x426542a6a265)) = box36647_6_gram295_run0 := by decide +kernel

private theorem box36647_6_gram295_run : box36647_6_gram294_left.bind (run row36647Orientation.signs 3 0x426542a6a265) = box36647_6_gram295_run0 :=
  box36647_6_gram295_run0_eq

private def box36647_6_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram295_run0 0 0 4 5 (19150761106380) false).map Grid.toRows)
private def box36647_6_gram295_left : Option (Grid 11) := box36647_6_gram295_leftRows.map Grid.ofRows
private theorem box36647_6_gram295_left_eq : splitChild? row36647Orientation.signs box36647_6_gram295_run0 0 0 4 5 (19150761106380) false = box36647_6_gram295_left := by decide +kernel

private def box36647_6_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram295_run0 0 0 4 5 (19150761106380) true).map Grid.toRows)
private def box36647_6_gram295_right : Option (Grid 11) := box36647_6_gram295_rightRows.map Grid.ofRows
private theorem box36647_6_gram295_right_eq : splitChild? row36647Orientation.signs box36647_6_gram295_run0 0 0 4 5 (19150761106380) true = box36647_6_gram295_right := by decide +kernel

private def box36647_6_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram295_left.bind (run row36647Orientation.signs 8 0x6152619491542154a4654265425140515041))).map Grid.toRows)
private def box36647_6_gram296_run0 : Option (Grid 11) := box36647_6_gram296_run0Rows.map Grid.ofRows
private theorem box36647_6_gram296_run0_eq : (box36647_6_gram295_left.bind (run row36647Orientation.signs 8 0x6152619491542154a4654265425140515041)) = box36647_6_gram296_run0 := by decide +kernel

private def box36647_6_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram296_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_6_gram296_run8 : Option (Grid 11) := box36647_6_gram296_run8Rows.map Grid.ofRows
private theorem box36647_6_gram296_run8_eq : (box36647_6_gram296_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_6_gram296_run8 := by decide +kernel

private theorem box36647_6_gram296_run : box36647_6_gram295_left.bind (run row36647Orientation.signs 9 0x6152619491542154a4654265425140515041) = box36647_6_gram296_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6152619491542154a4654265425140515041 box36647_6_gram296_run0_eq (box36647_6_gram296_run8_eq)

private def box36647_6_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram296_run8 0 0 4 6 (-133628207861628) false).map Grid.toRows)
private def box36647_6_gram296_left : Option (Grid 11) := box36647_6_gram296_leftRows.map Grid.ofRows
private theorem box36647_6_gram296_left_eq : splitChild? row36647Orientation.signs box36647_6_gram296_run8 0 0 4 6 (-133628207861628) false = box36647_6_gram296_left := by decide +kernel

private def box36647_6_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram296_run8 0 0 4 6 (-133628207861628) true).map Grid.toRows)
private def box36647_6_gram296_right : Option (Grid 11) := box36647_6_gram296_rightRows.map Grid.ofRows
private theorem box36647_6_gram296_right_eq : splitChild? row36647Orientation.signs box36647_6_gram296_run8 0 0 4 6 (-133628207861628) true = box36647_6_gram296_right := by decide +kernel

private def box36647_6_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram296_left.bind (run row36647Orientation.signs 6 0x98646152216586a461949164))).map Grid.toRows)
private def box36647_6_gram297_run0 : Option (Grid 11) := box36647_6_gram297_run0Rows.map Grid.ofRows
private theorem box36647_6_gram297_run0_eq : (box36647_6_gram296_left.bind (run row36647Orientation.signs 6 0x98646152216586a461949164)) = box36647_6_gram297_run0 := by decide +kernel

private theorem box36647_6_gram297_run : box36647_6_gram296_left.bind (run row36647Orientation.signs 6 0x98646152216586a461949164) = box36647_6_gram297_run0 :=
  box36647_6_gram297_run0_eq

private def box36647_6_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram297_run0 0 0 5 6 (159067640473903) false).map Grid.toRows)
private def box36647_6_gram297_left : Option (Grid 11) := box36647_6_gram297_leftRows.map Grid.ofRows
private theorem box36647_6_gram297_left_eq : splitChild? row36647Orientation.signs box36647_6_gram297_run0 0 0 5 6 (159067640473903) false = box36647_6_gram297_left := by decide +kernel

private def box36647_6_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram297_run0 0 0 5 6 (159067640473903) true).map Grid.toRows)
private def box36647_6_gram297_right : Option (Grid 11) := box36647_6_gram297_rightRows.map Grid.ofRows
private theorem box36647_6_gram297_right_eq : splitChild? row36647Orientation.signs box36647_6_gram297_run0 0 0 5 6 (159067640473903) true = box36647_6_gram297_right := by decide +kernel

private def box36647_6_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram297_left.bind (run row36647Orientation.signs 8 0xa210a0988096a084a96498649054a05260524052504286a1806150619051405190415021a4654265a1652165819495649164615260525061))).map Grid.toRows)
private def box36647_6_gram298_run0 : Option (Grid 11) := box36647_6_gram298_run0Rows.map Grid.ofRows
private theorem box36647_6_gram298_run0_eq : (box36647_6_gram297_left.bind (run row36647Orientation.signs 8 0xa210a0988096a084a96498649054a05260524052504286a1806150619051405190415021a4654265a1652165819495649164615260525061)) = box36647_6_gram298_run0 := by decide +kernel

private def box36647_6_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram298_run0.bind (run row36647Orientation.signs 8 0xa210a0988096a084a96498649054a05260524052504286a1806150619051405190415021a4654265))).map Grid.toRows)
private def box36647_6_gram298_run8 : Option (Grid 11) := box36647_6_gram298_run8Rows.map Grid.ofRows
private theorem box36647_6_gram298_run8_eq : (box36647_6_gram298_run0.bind (run row36647Orientation.signs 8 0xa210a0988096a084a96498649054a05260524052504286a1806150619051405190415021a4654265)) = box36647_6_gram298_run8 := by decide +kernel

private def box36647_6_gram298_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram298_run8.bind (run row36647Orientation.signs 8 0xa210a0988096a084a96498649054a05260524052504286a1))).map Grid.toRows)
private def box36647_6_gram298_run16 : Option (Grid 11) := box36647_6_gram298_run16Rows.map Grid.ofRows
private theorem box36647_6_gram298_run16_eq : (box36647_6_gram298_run8.bind (run row36647Orientation.signs 8 0xa210a0988096a084a96498649054a05260524052504286a1)) = box36647_6_gram298_run16 := by decide +kernel

private def box36647_6_gram298_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram298_run16.bind (run row36647Orientation.signs 4 0xa210a0988096a084))).map Grid.toRows)
private def box36647_6_gram298_run24 : Option (Grid 11) := box36647_6_gram298_run24Rows.map Grid.ofRows
private theorem box36647_6_gram298_run24_eq : (box36647_6_gram298_run16.bind (run row36647Orientation.signs 4 0xa210a0988096a084)) = box36647_6_gram298_run24 := by decide +kernel

private theorem box36647_6_gram298_run : box36647_6_gram297_left.bind (run row36647Orientation.signs 28 0xa210a0988096a084a96498649054a05260524052504286a1806150619051405190415021a4654265a1652165819495649164615260525061) = box36647_6_gram298_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa210a0988096a084a96498649054a05260524052504286a1806150619051405190415021a4654265a1652165819495649164615260525061 box36647_6_gram298_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa210a0988096a084a96498649054a05260524052504286a1806150619051405190415021a4654265 box36647_6_gram298_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa210a0988096a084a96498649054a05260524052504286a1 box36647_6_gram298_run16_eq (box36647_6_gram298_run24_eq)))

def box36647_6_gram298 : Tree 11 := .close 28 0xa210a0988096a084a96498649054a05260524052504286a1806150619051405190415021a4654265a1652165819495649164615260525061
private theorem box36647_6_gram298_checked : box36647_6_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram297_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram298_run (by decide +kernel)

private def box36647_6_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram297_right.bind (run row36647Orientation.signs 8 0x6542421040a88096a065406586a49054a05260525042a06190519041a46542654065956460525061))).map Grid.toRows)
private def box36647_6_gram299_run0 : Option (Grid 11) := box36647_6_gram299_run0Rows.map Grid.ofRows
private theorem box36647_6_gram299_run0_eq : (box36647_6_gram297_right.bind (run row36647Orientation.signs 8 0x6542421040a88096a065406586a49054a05260525042a06190519041a46542654065956460525061)) = box36647_6_gram299_run0 := by decide +kernel

private def box36647_6_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram299_run0.bind (run row36647Orientation.signs 8 0x6542421040a88096a065406586a49054a05260525042a061))).map Grid.toRows)
private def box36647_6_gram299_run8 : Option (Grid 11) := box36647_6_gram299_run8Rows.map Grid.ofRows
private theorem box36647_6_gram299_run8_eq : (box36647_6_gram299_run0.bind (run row36647Orientation.signs 8 0x6542421040a88096a065406586a49054a05260525042a061)) = box36647_6_gram299_run8 := by decide +kernel

private def box36647_6_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram299_run8.bind (run row36647Orientation.signs 4 0x6542421040a88096))).map Grid.toRows)
private def box36647_6_gram299_run16 : Option (Grid 11) := box36647_6_gram299_run16Rows.map Grid.ofRows
private theorem box36647_6_gram299_run16_eq : (box36647_6_gram299_run8.bind (run row36647Orientation.signs 4 0x6542421040a88096)) = box36647_6_gram299_run16 := by decide +kernel

private theorem box36647_6_gram299_run : box36647_6_gram297_right.bind (run row36647Orientation.signs 20 0x6542421040a88096a065406586a49054a05260525042a06190519041a46542654065956460525061) = box36647_6_gram299_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x6542421040a88096a065406586a49054a05260525042a06190519041a46542654065956460525061 box36647_6_gram299_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x6542421040a88096a065406586a49054a05260525042a061 box36647_6_gram299_run8_eq (box36647_6_gram299_run16_eq))

def box36647_6_gram299 : Tree 11 := .close 20 0x6542421040a88096a065406586a49054a05260525042a06190519041a46542654065956460525061
private theorem box36647_6_gram299_checked : box36647_6_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram297_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram299_run (by decide +kernel)

def box36647_6_gram297 : Tree 11 := .split 6 0x98646152216586a461949164 5 6 (159067640473903) box36647_6_gram298 box36647_6_gram299
private theorem box36647_6_gram297_checked : box36647_6_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram296_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram297_run box36647_6_gram297_left_eq box36647_6_gram297_right_eq box36647_6_gram298_checked box36647_6_gram299_checked

private def box36647_6_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram296_right.bind (run row36647Orientation.signs 8 0xa120a0988096a08498649054a0526052504286a1806150614061905140519164816460546152605250429041a4654265216586a46194a96495649164))).map Grid.toRows)
private def box36647_6_gram300_run0 : Option (Grid 11) := box36647_6_gram300_run0Rows.map Grid.ofRows
private theorem box36647_6_gram300_run0_eq : (box36647_6_gram296_right.bind (run row36647Orientation.signs 8 0xa120a0988096a08498649054a0526052504286a1806150614061905140519164816460546152605250429041a4654265216586a46194a96495649164)) = box36647_6_gram300_run0 := by decide +kernel

private def box36647_6_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram300_run0.bind (run row36647Orientation.signs 8 0xa120a0988096a08498649054a0526052504286a1806150614061905140519164816460546152605250429041))).map Grid.toRows)
private def box36647_6_gram300_run8 : Option (Grid 11) := box36647_6_gram300_run8Rows.map Grid.ofRows
private theorem box36647_6_gram300_run8_eq : (box36647_6_gram300_run0.bind (run row36647Orientation.signs 8 0xa120a0988096a08498649054a0526052504286a1806150614061905140519164816460546152605250429041)) = box36647_6_gram300_run8 := by decide +kernel

private def box36647_6_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram300_run8.bind (run row36647Orientation.signs 8 0xa120a0988096a08498649054a0526052504286a18061506140619051))).map Grid.toRows)
private def box36647_6_gram300_run16 : Option (Grid 11) := box36647_6_gram300_run16Rows.map Grid.ofRows
private theorem box36647_6_gram300_run16_eq : (box36647_6_gram300_run8.bind (run row36647Orientation.signs 8 0xa120a0988096a08498649054a0526052504286a18061506140619051)) = box36647_6_gram300_run16 := by decide +kernel

private def box36647_6_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram300_run16.bind (run row36647Orientation.signs 6 0xa120a0988096a08498649054))).map Grid.toRows)
private def box36647_6_gram300_run24 : Option (Grid 11) := box36647_6_gram300_run24Rows.map Grid.ofRows
private theorem box36647_6_gram300_run24_eq : (box36647_6_gram300_run16.bind (run row36647Orientation.signs 6 0xa120a0988096a08498649054)) = box36647_6_gram300_run24 := by decide +kernel

private theorem box36647_6_gram300_run : box36647_6_gram296_right.bind (run row36647Orientation.signs 30 0xa120a0988096a08498649054a0526052504286a1806150614061905140519164816460546152605250429041a4654265216586a46194a96495649164) = box36647_6_gram300_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0xa120a0988096a08498649054a0526052504286a1806150614061905140519164816460546152605250429041a4654265216586a46194a96495649164 box36647_6_gram300_run0_eq (run_from_eq row36647Orientation.signs 8 14 0xa120a0988096a08498649054a0526052504286a1806150614061905140519164816460546152605250429041 box36647_6_gram300_run8_eq (run_from_eq row36647Orientation.signs 8 6 0xa120a0988096a08498649054a0526052504286a18061506140619051 box36647_6_gram300_run16_eq (box36647_6_gram300_run24_eq)))

def box36647_6_gram300 : Tree 11 := .close 30 0xa120a0988096a08498649054a0526052504286a1806150614061905140519164816460546152605250429041a4654265216586a46194a96495649164
private theorem box36647_6_gram300_checked : box36647_6_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram296_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram300_run (by decide +kernel)

def box36647_6_gram296 : Tree 11 := .split 9 0x6152619491542154a4654265425140515041 4 6 (-133628207861628) box36647_6_gram297 box36647_6_gram300
private theorem box36647_6_gram296_checked : box36647_6_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram295_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram296_run box36647_6_gram296_left_eq box36647_6_gram296_right_eq box36647_6_gram297_checked box36647_6_gram300_checked

private def box36647_6_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram295_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_6_gram301_run0 : Option (Grid 11) := box36647_6_gram301_run0Rows.map Grid.ofRows
private theorem box36647_6_gram301_run0_eq : (box36647_6_gram295_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_6_gram301_run0 := by decide +kernel

private theorem box36647_6_gram301_run : box36647_6_gram295_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_6_gram301_run0 :=
  box36647_6_gram301_run0_eq

def box36647_6_gram301 : Tree 11 := .close 2 0x65424251
private theorem box36647_6_gram301_checked : box36647_6_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram295_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram301_run (by decide +kernel)

def box36647_6_gram295 : Tree 11 := .split 3 0x426542a6a265 4 5 (19150761106380) box36647_6_gram296 box36647_6_gram301
private theorem box36647_6_gram295_checked : box36647_6_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram294_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram295_run box36647_6_gram295_left_eq box36647_6_gram295_right_eq box36647_6_gram296_checked box36647_6_gram301_checked

private def box36647_6_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram294_right.bind (run row36647Orientation.signs 5 0x429676a5a75221a5a265))).map Grid.toRows)
private def box36647_6_gram302_run0 : Option (Grid 11) := box36647_6_gram302_run0Rows.map Grid.ofRows
private theorem box36647_6_gram302_run0_eq : (box36647_6_gram294_right.bind (run row36647Orientation.signs 5 0x429676a5a75221a5a265)) = box36647_6_gram302_run0 := by decide +kernel

private theorem box36647_6_gram302_run : box36647_6_gram294_right.bind (run row36647Orientation.signs 5 0x429676a5a75221a5a265) = box36647_6_gram302_run0 :=
  box36647_6_gram302_run0_eq

private def box36647_6_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram302_run0 0 0 4 5 (19150761106380) false).map Grid.toRows)
private def box36647_6_gram302_left : Option (Grid 11) := box36647_6_gram302_leftRows.map Grid.ofRows
private theorem box36647_6_gram302_left_eq : splitChild? row36647Orientation.signs box36647_6_gram302_run0 0 0 4 5 (19150761106380) false = box36647_6_gram302_left := by decide +kernel

private def box36647_6_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram302_run0 0 0 4 5 (19150761106380) true).map Grid.toRows)
private def box36647_6_gram302_right : Option (Grid 11) := box36647_6_gram302_rightRows.map Grid.ofRows
private theorem box36647_6_gram302_right_eq : splitChild? row36647Orientation.signs box36647_6_gram302_run0 0 0 4 5 (19150761106380) true = box36647_6_gram302_right := by decide +kernel

private def box36647_6_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram302_left.bind (run row36647Orientation.signs 5 0x90419154425140515041))).map Grid.toRows)
private def box36647_6_gram303_run0 : Option (Grid 11) := box36647_6_gram303_run0Rows.map Grid.ofRows
private theorem box36647_6_gram303_run0_eq : (box36647_6_gram302_left.bind (run row36647Orientation.signs 5 0x90419154425140515041)) = box36647_6_gram303_run0 := by decide +kernel

private theorem box36647_6_gram303_run : box36647_6_gram302_left.bind (run row36647Orientation.signs 5 0x90419154425140515041) = box36647_6_gram303_run0 :=
  box36647_6_gram303_run0_eq

private def box36647_6_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram303_run0 0 0 4 6 (-133628207861628) false).map Grid.toRows)
private def box36647_6_gram303_left : Option (Grid 11) := box36647_6_gram303_leftRows.map Grid.ofRows
private theorem box36647_6_gram303_left_eq : splitChild? row36647Orientation.signs box36647_6_gram303_run0 0 0 4 6 (-133628207861628) false = box36647_6_gram303_left := by decide +kernel

private def box36647_6_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram303_run0 0 0 4 6 (-133628207861628) true).map Grid.toRows)
private def box36647_6_gram303_right : Option (Grid 11) := box36647_6_gram303_rightRows.map Grid.ofRows
private theorem box36647_6_gram303_right_eq : splitChild? row36647Orientation.signs box36647_6_gram303_run0 0 0 4 6 (-133628207861628) true = box36647_6_gram303_right := by decide +kernel

private def box36647_6_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram303_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_6_gram304_run0 : Option (Grid 11) := box36647_6_gram304_run0Rows.map Grid.ofRows
private theorem box36647_6_gram304_run0_eq : (box36647_6_gram303_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_6_gram304_run0 := by decide +kernel

private theorem box36647_6_gram304_run : box36647_6_gram303_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_6_gram304_run0 :=
  box36647_6_gram304_run0_eq

private def box36647_6_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram304_run0 0 0 5 6 (184507073086180) false).map Grid.toRows)
private def box36647_6_gram304_left : Option (Grid 11) := box36647_6_gram304_leftRows.map Grid.ofRows
private theorem box36647_6_gram304_left_eq : splitChild? row36647Orientation.signs box36647_6_gram304_run0 0 0 5 6 (184507073086180) false = box36647_6_gram304_left := by decide +kernel

private def box36647_6_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram304_run0 0 0 5 6 (184507073086180) true).map Grid.toRows)
private def box36647_6_gram304_right : Option (Grid 11) := box36647_6_gram304_rightRows.map Grid.ofRows
private theorem box36647_6_gram304_right_eq : splitChild? row36647Orientation.signs box36647_6_gram304_run0 0 0 5 6 (184507073086180) true = box36647_6_gram304_right := by decide +kernel

private def box36647_6_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram304_left.bind (run row36647Orientation.signs 8 0xa210a098a0848054a0529041402121508065916498549054605250424051421085a9619498648564615250424051215086a4a9645042a4654265))).map Grid.toRows)
private def box36647_6_gram305_run0 : Option (Grid 11) := box36647_6_gram305_run0Rows.map Grid.ofRows
private theorem box36647_6_gram305_run0_eq : (box36647_6_gram304_left.bind (run row36647Orientation.signs 8 0xa210a098a0848054a0529041402121508065916498549054605250424051421085a9619498648564615250424051215086a4a9645042a4654265)) = box36647_6_gram305_run0 := by decide +kernel

private def box36647_6_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram305_run0.bind (run row36647Orientation.signs 8 0xa210a098a0848054a0529041402121508065916498549054605250424051421085a96194986485646152))).map Grid.toRows)
private def box36647_6_gram305_run8 : Option (Grid 11) := box36647_6_gram305_run8Rows.map Grid.ofRows
private theorem box36647_6_gram305_run8_eq : (box36647_6_gram305_run0.bind (run row36647Orientation.signs 8 0xa210a098a0848054a0529041402121508065916498549054605250424051421085a96194986485646152)) = box36647_6_gram305_run8 := by decide +kernel

private def box36647_6_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram305_run8.bind (run row36647Orientation.signs 8 0xa210a098a0848054a05290414021215080659164985490546052))).map Grid.toRows)
private def box36647_6_gram305_run16 : Option (Grid 11) := box36647_6_gram305_run16Rows.map Grid.ofRows
private theorem box36647_6_gram305_run16_eq : (box36647_6_gram305_run8.bind (run row36647Orientation.signs 8 0xa210a098a0848054a05290414021215080659164985490546052)) = box36647_6_gram305_run16 := by decide +kernel

private def box36647_6_gram305_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram305_run16.bind (run row36647Orientation.signs 5 0xa210a098a0848054a052))).map Grid.toRows)
private def box36647_6_gram305_run24 : Option (Grid 11) := box36647_6_gram305_run24Rows.map Grid.ofRows
private theorem box36647_6_gram305_run24_eq : (box36647_6_gram305_run16.bind (run row36647Orientation.signs 5 0xa210a098a0848054a052)) = box36647_6_gram305_run24 := by decide +kernel

private theorem box36647_6_gram305_run : box36647_6_gram304_left.bind (run row36647Orientation.signs 29 0xa210a098a0848054a0529041402121508065916498549054605250424051421085a9619498648564615250424051215086a4a9645042a4654265) = box36647_6_gram305_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa210a098a0848054a0529041402121508065916498549054605250424051421085a9619498648564615250424051215086a4a9645042a4654265 box36647_6_gram305_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa210a098a0848054a0529041402121508065916498549054605250424051421085a96194986485646152 box36647_6_gram305_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa210a098a0848054a05290414021215080659164985490546052 box36647_6_gram305_run16_eq (box36647_6_gram305_run24_eq)))

def box36647_6_gram305 : Tree 11 := .close 29 0xa210a098a0848054a0529041402121508065916498549054605250424051421085a9619498648564615250424051215086a4a9645042a4654265
private theorem box36647_6_gram305_checked : box36647_6_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram304_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram305_run (by decide +kernel)

private def box36647_6_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram304_right.bind (run row36647Orientation.signs 5 0x986486a4a964a4654265))).map Grid.toRows)
private def box36647_6_gram306_run0 : Option (Grid 11) := box36647_6_gram306_run0Rows.map Grid.ofRows
private theorem box36647_6_gram306_run0_eq : (box36647_6_gram304_right.bind (run row36647Orientation.signs 5 0x986486a4a964a4654265)) = box36647_6_gram306_run0 := by decide +kernel

private theorem box36647_6_gram306_run : box36647_6_gram304_right.bind (run row36647Orientation.signs 5 0x986486a4a964a4654265) = box36647_6_gram306_run0 :=
  box36647_6_gram306_run0_eq

private def box36647_6_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram306_run0 0 0 4 5 (6431044800242) false).map Grid.toRows)
private def box36647_6_gram306_left : Option (Grid 11) := box36647_6_gram306_leftRows.map Grid.ofRows
private theorem box36647_6_gram306_left_eq : splitChild? row36647Orientation.signs box36647_6_gram306_run0 0 0 4 5 (6431044800242) false = box36647_6_gram306_left := by decide +kernel

private def box36647_6_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram306_run0 0 0 4 5 (6431044800242) true).map Grid.toRows)
private def box36647_6_gram306_right : Option (Grid 11) := box36647_6_gram306_rightRows.map Grid.ofRows
private theorem box36647_6_gram306_right_eq : splitChild? row36647Orientation.signs box36647_6_gram306_run0 0 0 4 5 (6431044800242) true = box36647_6_gram306_right := by decide +kernel

private def box36647_6_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram306_left.bind (run row36647Orientation.signs 8 0xa065a08450848054605240525042421085a98095a465426595648564215490545062605240525041))).map Grid.toRows)
private def box36647_6_gram307_run0 : Option (Grid 11) := box36647_6_gram307_run0Rows.map Grid.ofRows
private theorem box36647_6_gram307_run0_eq : (box36647_6_gram306_left.bind (run row36647Orientation.signs 8 0xa065a08450848054605240525042421085a98095a465426595648564215490545062605240525041)) = box36647_6_gram307_run0 := by decide +kernel

private def box36647_6_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram307_run0.bind (run row36647Orientation.signs 8 0xa065a08450848054605240525042421085a98095a4654265))).map Grid.toRows)
private def box36647_6_gram307_run8 : Option (Grid 11) := box36647_6_gram307_run8Rows.map Grid.ofRows
private theorem box36647_6_gram307_run8_eq : (box36647_6_gram307_run0.bind (run row36647Orientation.signs 8 0xa065a08450848054605240525042421085a98095a4654265)) = box36647_6_gram307_run8 := by decide +kernel

private def box36647_6_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram307_run8.bind (run row36647Orientation.signs 4 0xa065a08450848054))).map Grid.toRows)
private def box36647_6_gram307_run16 : Option (Grid 11) := box36647_6_gram307_run16Rows.map Grid.ofRows
private theorem box36647_6_gram307_run16_eq : (box36647_6_gram307_run8.bind (run row36647Orientation.signs 4 0xa065a08450848054)) = box36647_6_gram307_run16 := by decide +kernel

private theorem box36647_6_gram307_run : box36647_6_gram306_left.bind (run row36647Orientation.signs 20 0xa065a08450848054605240525042421085a98095a465426595648564215490545062605240525041) = box36647_6_gram307_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0xa065a08450848054605240525042421085a98095a465426595648564215490545062605240525041 box36647_6_gram307_run0_eq (run_from_eq row36647Orientation.signs 8 4 0xa065a08450848054605240525042421085a98095a4654265 box36647_6_gram307_run8_eq (box36647_6_gram307_run16_eq))

def box36647_6_gram307 : Tree 11 := .close 20 0xa065a08450848054605240525042421085a98095a465426595648564215490545062605240525041
private theorem box36647_6_gram307_checked : box36647_6_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram306_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram307_run (by decide +kernel)

private def box36647_6_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram306_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_6_gram308_run0 : Option (Grid 11) := box36647_6_gram308_run0Rows.map Grid.ofRows
private theorem box36647_6_gram308_run0_eq : (box36647_6_gram306_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_6_gram308_run0 := by decide +kernel

private theorem box36647_6_gram308_run : box36647_6_gram306_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_6_gram308_run0 :=
  box36647_6_gram308_run0_eq

def box36647_6_gram308 : Tree 11 := .close 2 0x65424251
private theorem box36647_6_gram308_checked : box36647_6_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram306_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram308_run (by decide +kernel)

def box36647_6_gram306 : Tree 11 := .split 5 0x986486a4a964a4654265 4 5 (6431044800242) box36647_6_gram307 box36647_6_gram308
private theorem box36647_6_gram306_checked : box36647_6_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram304_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram306_run box36647_6_gram306_left_eq box36647_6_gram306_right_eq box36647_6_gram307_checked box36647_6_gram308_checked

def box36647_6_gram304 : Tree 11 := .split 2 0x91549564 5 6 (184507073086180) box36647_6_gram305 box36647_6_gram306
private theorem box36647_6_gram304_checked : box36647_6_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram303_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram304_run box36647_6_gram304_left_eq box36647_6_gram304_right_eq box36647_6_gram305_checked box36647_6_gram306_checked

private def box36647_6_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram303_right.bind (run row36647Orientation.signs 8 0x986486a4619491542154a46542659564))).map Grid.toRows)
private def box36647_6_gram309_run0 : Option (Grid 11) := box36647_6_gram309_run0Rows.map Grid.ofRows
private theorem box36647_6_gram309_run0_eq : (box36647_6_gram303_right.bind (run row36647Orientation.signs 8 0x986486a4619491542154a46542659564)) = box36647_6_gram309_run0 := by decide +kernel

private theorem box36647_6_gram309_run : box36647_6_gram303_right.bind (run row36647Orientation.signs 8 0x986486a4619491542154a46542659564) = box36647_6_gram309_run0 :=
  box36647_6_gram309_run0_eq

private def box36647_6_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram309_run0 0 0 5 6 (184507073086180) false).map Grid.toRows)
private def box36647_6_gram309_left : Option (Grid 11) := box36647_6_gram309_leftRows.map Grid.ofRows
private theorem box36647_6_gram309_left_eq : splitChild? row36647Orientation.signs box36647_6_gram309_run0 0 0 5 6 (184507073086180) false = box36647_6_gram309_left := by decide +kernel

private def box36647_6_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram309_run0 0 0 5 6 (184507073086180) true).map Grid.toRows)
private def box36647_6_gram309_right : Option (Grid 11) := box36647_6_gram309_rightRows.map Grid.ofRows
private theorem box36647_6_gram309_right_eq : splitChild? row36647Orientation.signs box36647_6_gram309_run0 0 0 5 6 (184507073086180) true = box36647_6_gram309_right := by decide +kernel

private def box36647_6_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram309_left.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084986460528061506190516051405186a4a96491648164905461525042a46542652165819461949164a0626152))).map Grid.toRows)
private def box36647_6_gram310_run0 : Option (Grid 11) := box36647_6_gram310_run0Rows.map Grid.ofRows
private theorem box36647_6_gram310_run0_eq : (box36647_6_gram309_left.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084986460528061506190516051405186a4a96491648164905461525042a46542652165819461949164a0626152)) = box36647_6_gram310_run0 := by decide +kernel

private def box36647_6_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram310_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084986460528061506190516051405186a4a96491648164905461525042))).map Grid.toRows)
private def box36647_6_gram310_run8 : Option (Grid 11) := box36647_6_gram310_run8Rows.map Grid.ofRows
private theorem box36647_6_gram310_run8_eq : (box36647_6_gram310_run0.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084986460528061506190516051405186a4a96491648164905461525042)) = box36647_6_gram310_run8 := by decide +kernel

private def box36647_6_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram310_run8.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084986460528061506190516051))).map Grid.toRows)
private def box36647_6_gram310_run16 : Option (Grid 11) := box36647_6_gram310_run16Rows.map Grid.ofRows
private theorem box36647_6_gram310_run16_eq : (box36647_6_gram310_run8.bind (run row36647Orientation.signs 8 0x90a8a0988096a065a084986460528061506190516051)) = box36647_6_gram310_run16 := by decide +kernel

private def box36647_6_gram310_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram310_run16.bind (run row36647Orientation.signs 3 0x90a8a0988096))).map Grid.toRows)
private def box36647_6_gram310_run24 : Option (Grid 11) := box36647_6_gram310_run24Rows.map Grid.ofRows
private theorem box36647_6_gram310_run24_eq : (box36647_6_gram310_run16.bind (run row36647Orientation.signs 3 0x90a8a0988096)) = box36647_6_gram310_run24 := by decide +kernel

private theorem box36647_6_gram310_run : box36647_6_gram309_left.bind (run row36647Orientation.signs 27 0x90a8a0988096a065a084986460528061506190516051405186a4a96491648164905461525042a46542652165819461949164a0626152) = box36647_6_gram310_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x90a8a0988096a065a084986460528061506190516051405186a4a96491648164905461525042a46542652165819461949164a0626152 box36647_6_gram310_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x90a8a0988096a065a084986460528061506190516051405186a4a96491648164905461525042 box36647_6_gram310_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x90a8a0988096a065a084986460528061506190516051 box36647_6_gram310_run16_eq (box36647_6_gram310_run24_eq)))

def box36647_6_gram310 : Tree 11 := .close 27 0x90a8a0988096a065a084986460528061506190516051405186a4a96491648164905461525042a46542652165819461949164a0626152
private theorem box36647_6_gram310_checked : box36647_6_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram309_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram310_run (by decide +kernel)

private def box36647_6_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram309_right.bind (run row36647Orientation.signs 8 0x5462421040a88095a0659854905460525042405185a985a686a4a964a0525042a46542659564))).map Grid.toRows)
private def box36647_6_gram311_run0 : Option (Grid 11) := box36647_6_gram311_run0Rows.map Grid.ofRows
private theorem box36647_6_gram311_run0_eq : (box36647_6_gram309_right.bind (run row36647Orientation.signs 8 0x5462421040a88095a0659854905460525042405185a985a686a4a964a0525042a46542659564)) = box36647_6_gram311_run0 := by decide +kernel

private def box36647_6_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram311_run0.bind (run row36647Orientation.signs 8 0x5462421040a88095a0659854905460525042405185a9))).map Grid.toRows)
private def box36647_6_gram311_run8 : Option (Grid 11) := box36647_6_gram311_run8Rows.map Grid.ofRows
private theorem box36647_6_gram311_run8_eq : (box36647_6_gram311_run0.bind (run row36647Orientation.signs 8 0x5462421040a88095a0659854905460525042405185a9)) = box36647_6_gram311_run8 := by decide +kernel

private def box36647_6_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram311_run8.bind (run row36647Orientation.signs 3 0x5462421040a8))).map Grid.toRows)
private def box36647_6_gram311_run16 : Option (Grid 11) := box36647_6_gram311_run16Rows.map Grid.ofRows
private theorem box36647_6_gram311_run16_eq : (box36647_6_gram311_run8.bind (run row36647Orientation.signs 3 0x5462421040a8)) = box36647_6_gram311_run16 := by decide +kernel

private theorem box36647_6_gram311_run : box36647_6_gram309_right.bind (run row36647Orientation.signs 19 0x5462421040a88095a0659854905460525042405185a985a686a4a964a0525042a46542659564) = box36647_6_gram311_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x5462421040a88095a0659854905460525042405185a985a686a4a964a0525042a46542659564 box36647_6_gram311_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x5462421040a88095a0659854905460525042405185a9 box36647_6_gram311_run8_eq (box36647_6_gram311_run16_eq))

def box36647_6_gram311 : Tree 11 := .close 19 0x5462421040a88095a0659854905460525042405185a985a686a4a964a0525042a46542659564
private theorem box36647_6_gram311_checked : box36647_6_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram309_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram311_run (by decide +kernel)

def box36647_6_gram309 : Tree 11 := .split 8 0x986486a4619491542154a46542659564 5 6 (184507073086180) box36647_6_gram310 box36647_6_gram311
private theorem box36647_6_gram309_checked : box36647_6_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram303_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram309_run box36647_6_gram309_left_eq box36647_6_gram309_right_eq box36647_6_gram310_checked box36647_6_gram311_checked

def box36647_6_gram303 : Tree 11 := .split 5 0x90419154425140515041 4 6 (-133628207861628) box36647_6_gram304 box36647_6_gram309
private theorem box36647_6_gram303_checked : box36647_6_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram302_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram303_run box36647_6_gram303_left_eq box36647_6_gram303_right_eq box36647_6_gram304_checked box36647_6_gram309_checked

private def box36647_6_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram302_right.bind (run row36647Orientation.signs 8 0x526464526542429692544297956474624251))).map Grid.toRows)
private def box36647_6_gram312_run0 : Option (Grid 11) := box36647_6_gram312_run0Rows.map Grid.ofRows
private theorem box36647_6_gram312_run0_eq : (box36647_6_gram302_right.bind (run row36647Orientation.signs 8 0x526464526542429692544297956474624251)) = box36647_6_gram312_run0 := by decide +kernel

private def box36647_6_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram312_run0.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_6_gram312_run8 : Option (Grid 11) := box36647_6_gram312_run8Rows.map Grid.ofRows
private theorem box36647_6_gram312_run8_eq : (box36647_6_gram312_run0.bind (run row36647Orientation.signs 1 0x5264)) = box36647_6_gram312_run8 := by decide +kernel

private theorem box36647_6_gram312_run : box36647_6_gram302_right.bind (run row36647Orientation.signs 9 0x526464526542429692544297956474624251) = box36647_6_gram312_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x526464526542429692544297956474624251 box36647_6_gram312_run0_eq (box36647_6_gram312_run8_eq)

def box36647_6_gram312 : Tree 11 := .close 9 0x526464526542429692544297956474624251
private theorem box36647_6_gram312_checked : box36647_6_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram302_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram312_run (by decide +kernel)

def box36647_6_gram302 : Tree 11 := .split 5 0x429676a5a75221a5a265 4 5 (19150761106380) box36647_6_gram303 box36647_6_gram312
private theorem box36647_6_gram302_checked : box36647_6_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram294_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram302_run box36647_6_gram302_left_eq box36647_6_gram302_right_eq box36647_6_gram303_checked box36647_6_gram312_checked

def box36647_6_gram294 : Tree 11 := .split 0 0x0 5 6 (171787356780042) box36647_6_gram295 box36647_6_gram302
private theorem box36647_6_gram294_checked : box36647_6_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram293_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram294_run box36647_6_gram294_left_eq box36647_6_gram294_right_eq box36647_6_gram295_checked box36647_6_gram302_checked

private def box36647_6_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram293_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_6_gram313_run0 : Option (Grid 11) := box36647_6_gram313_run0Rows.map Grid.ofRows
private theorem box36647_6_gram313_run0_eq : (box36647_6_gram293_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_6_gram313_run0 := by decide +kernel

private theorem box36647_6_gram313_run : box36647_6_gram293_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_6_gram313_run0 :=
  box36647_6_gram313_run0_eq

private def box36647_6_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram313_run0 0 0 5 6 (171787356780042) false).map Grid.toRows)
private def box36647_6_gram313_left : Option (Grid 11) := box36647_6_gram313_leftRows.map Grid.ofRows
private theorem box36647_6_gram313_left_eq : splitChild? row36647Orientation.signs box36647_6_gram313_run0 0 0 5 6 (171787356780042) false = box36647_6_gram313_left := by decide +kernel

private def box36647_6_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram313_run0 0 0 5 6 (171787356780042) true).map Grid.toRows)
private def box36647_6_gram313_right : Option (Grid 11) := box36647_6_gram313_rightRows.map Grid.ofRows
private theorem box36647_6_gram313_right_eq : splitChild? row36647Orientation.signs box36647_6_gram313_run0 0 0 5 6 (171787356780042) true = box36647_6_gram313_right := by decide +kernel

private def box36647_6_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram313_left.bind (run row36647Orientation.signs 1 0x4265))).map Grid.toRows)
private def box36647_6_gram314_run0 : Option (Grid 11) := box36647_6_gram314_run0Rows.map Grid.ofRows
private theorem box36647_6_gram314_run0_eq : (box36647_6_gram313_left.bind (run row36647Orientation.signs 1 0x4265)) = box36647_6_gram314_run0 := by decide +kernel

private theorem box36647_6_gram314_run : box36647_6_gram313_left.bind (run row36647Orientation.signs 1 0x4265) = box36647_6_gram314_run0 :=
  box36647_6_gram314_run0_eq

private def box36647_6_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram314_run0 0 0 4 5 (19150761106380) false).map Grid.toRows)
private def box36647_6_gram314_left : Option (Grid 11) := box36647_6_gram314_leftRows.map Grid.ofRows
private theorem box36647_6_gram314_left_eq : splitChild? row36647Orientation.signs box36647_6_gram314_run0 0 0 4 5 (19150761106380) false = box36647_6_gram314_left := by decide +kernel

private def box36647_6_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram314_run0 0 0 4 5 (19150761106380) true).map Grid.toRows)
private def box36647_6_gram314_right : Option (Grid 11) := box36647_6_gram314_rightRows.map Grid.ofRows
private theorem box36647_6_gram314_right_eq : splitChild? row36647Orientation.signs box36647_6_gram314_run0 0 0 4 5 (19150761106380) true = box36647_6_gram314_right := by decide +kernel

private def box36647_6_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram314_left.bind (run row36647Orientation.signs 4 0x6542425154624251))).map Grid.toRows)
private def box36647_6_gram315_run0 : Option (Grid 11) := box36647_6_gram315_run0Rows.map Grid.ofRows
private theorem box36647_6_gram315_run0_eq : (box36647_6_gram314_left.bind (run row36647Orientation.signs 4 0x6542425154624251)) = box36647_6_gram315_run0 := by decide +kernel

private theorem box36647_6_gram315_run : box36647_6_gram314_left.bind (run row36647Orientation.signs 4 0x6542425154624251) = box36647_6_gram315_run0 :=
  box36647_6_gram315_run0_eq

def box36647_6_gram315 : Tree 11 := .close 4 0x6542425154624251
private theorem box36647_6_gram315_checked : box36647_6_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram314_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram315_run (by decide +kernel)

private def box36647_6_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram314_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_6_gram316_run0 : Option (Grid 11) := box36647_6_gram316_run0Rows.map Grid.ofRows
private theorem box36647_6_gram316_run0_eq : (box36647_6_gram314_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_6_gram316_run0 := by decide +kernel

private theorem box36647_6_gram316_run : box36647_6_gram314_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_6_gram316_run0 :=
  box36647_6_gram316_run0_eq

def box36647_6_gram316 : Tree 11 := .close 2 0x65424251
private theorem box36647_6_gram316_checked : box36647_6_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram314_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram316_run (by decide +kernel)

def box36647_6_gram314 : Tree 11 := .split 1 0x4265 4 5 (19150761106380) box36647_6_gram315 box36647_6_gram316
private theorem box36647_6_gram314_checked : box36647_6_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram313_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram314_run box36647_6_gram314_left_eq box36647_6_gram314_right_eq box36647_6_gram315_checked box36647_6_gram316_checked

private def box36647_6_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram313_right.bind (run row36647Orientation.signs 4 0x4276749595647652))).map Grid.toRows)
private def box36647_6_gram317_run0 : Option (Grid 11) := box36647_6_gram317_run0Rows.map Grid.ofRows
private theorem box36647_6_gram317_run0_eq : (box36647_6_gram313_right.bind (run row36647Orientation.signs 4 0x4276749595647652)) = box36647_6_gram317_run0 := by decide +kernel

private theorem box36647_6_gram317_run : box36647_6_gram313_right.bind (run row36647Orientation.signs 4 0x4276749595647652) = box36647_6_gram317_run0 :=
  box36647_6_gram317_run0_eq

private def box36647_6_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram317_run0 0 0 4 5 (19150761106380) false).map Grid.toRows)
private def box36647_6_gram317_left : Option (Grid 11) := box36647_6_gram317_leftRows.map Grid.ofRows
private theorem box36647_6_gram317_left_eq : splitChild? row36647Orientation.signs box36647_6_gram317_run0 0 0 4 5 (19150761106380) false = box36647_6_gram317_left := by decide +kernel

private def box36647_6_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram317_run0 0 0 4 5 (19150761106380) true).map Grid.toRows)
private def box36647_6_gram317_right : Option (Grid 11) := box36647_6_gram317_rightRows.map Grid.ofRows
private theorem box36647_6_gram317_right_eq : splitChild? row36647Orientation.signs box36647_6_gram317_run0 0 0 4 5 (19150761106380) true = box36647_6_gram317_right := by decide +kernel

private def box36647_6_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram317_left.bind (run row36647Orientation.signs 8 0x65424210405121505042405142654251))).map Grid.toRows)
private def box36647_6_gram318_run0 : Option (Grid 11) := box36647_6_gram318_run0Rows.map Grid.ofRows
private theorem box36647_6_gram318_run0_eq : (box36647_6_gram317_left.bind (run row36647Orientation.signs 8 0x65424210405121505042405142654251)) = box36647_6_gram318_run0 := by decide +kernel

private theorem box36647_6_gram318_run : box36647_6_gram317_left.bind (run row36647Orientation.signs 8 0x65424210405121505042405142654251) = box36647_6_gram318_run0 :=
  box36647_6_gram318_run0_eq

def box36647_6_gram318 : Tree 11 := .close 8 0x65424210405121505042405142654251
private theorem box36647_6_gram318_checked : box36647_6_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram317_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram318_run (by decide +kernel)

private def box36647_6_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram317_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_6_gram319_run0 : Option (Grid 11) := box36647_6_gram319_run0Rows.map Grid.ofRows
private theorem box36647_6_gram319_run0_eq : (box36647_6_gram317_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_6_gram319_run0 := by decide +kernel

private theorem box36647_6_gram319_run : box36647_6_gram317_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_6_gram319_run0 :=
  box36647_6_gram319_run0_eq

def box36647_6_gram319 : Tree 11 := .close 2 0x65424251
private theorem box36647_6_gram319_checked : box36647_6_gram319.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram317_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram319_run (by decide +kernel)

def box36647_6_gram317 : Tree 11 := .split 4 0x4276749595647652 4 5 (19150761106380) box36647_6_gram318 box36647_6_gram319
private theorem box36647_6_gram317_checked : box36647_6_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram313_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram317_run box36647_6_gram317_left_eq box36647_6_gram317_right_eq box36647_6_gram318_checked box36647_6_gram319_checked

def box36647_6_gram313 : Tree 11 := .split 1 0x4296 5 6 (171787356780042) box36647_6_gram314 box36647_6_gram317
private theorem box36647_6_gram313_checked : box36647_6_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram293_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram313_run box36647_6_gram313_left_eq box36647_6_gram313_right_eq box36647_6_gram314_checked box36647_6_gram317_checked

def box36647_6_gram293 : Tree 11 := .split 0 0x0 4 6 (-120908491555489) box36647_6_gram294 box36647_6_gram313
theorem box36647_6_gram293_checked : box36647_6_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram215_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram293_run box36647_6_gram293_left_eq box36647_6_gram293_right_eq box36647_6_gram294_checked box36647_6_gram313_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
