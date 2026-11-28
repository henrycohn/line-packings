module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box06.Bounds

/-! # Gram checks for row 30378 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram0_left.bind (run row30378Orientation.signs 8 0x7260708687a998a7a387758370839873))).map Grid.toRows)
private def box30378_6_gram1_run0 : Option (Grid 12) := box30378_6_gram1_run0Rows.map Grid.ofRows
private theorem box30378_6_gram1_run0_eq : (box30378_6_gram0_left.bind (run row30378Orientation.signs 8 0x7260708687a998a7a387758370839873)) = box30378_6_gram1_run0 := by decide +kernel

private theorem box30378_6_gram1_run : box30378_6_gram0_left.bind (run row30378Orientation.signs 8 0x7260708687a998a7a387758370839873) = box30378_6_gram1_run0 :=
  box30378_6_gram1_run0_eq

private def box30378_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram1_run0 0 0 7 11 (59975782870651) false).map Grid.toRows)
private def box30378_6_gram1_left : Option (Grid 12) := box30378_6_gram1_leftRows.map Grid.ofRows
private theorem box30378_6_gram1_left_eq : splitChild? row30378Orientation.signs box30378_6_gram1_run0 0 0 7 11 (59975782870651) false = box30378_6_gram1_left := by decide +kernel

private def box30378_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram1_run0 0 0 7 11 (59975782870651) true).map Grid.toRows)
private def box30378_6_gram1_right : Option (Grid 12) := box30378_6_gram1_rightRows.map Grid.ofRows
private theorem box30378_6_gram1_right_eq : splitChild? row30378Orientation.signs box30378_6_gram1_run0 0 0 7 11 (59975782870651) true = box30378_6_gram1_right := by decide +kernel

private def box30378_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram1_left.bind (run row30378Orientation.signs 4 0x908698b796b775b6))).map Grid.toRows)
private def box30378_6_gram2_run0 : Option (Grid 12) := box30378_6_gram2_run0Rows.map Grid.ofRows
private theorem box30378_6_gram2_run0_eq : (box30378_6_gram1_left.bind (run row30378Orientation.signs 4 0x908698b796b775b6)) = box30378_6_gram2_run0 := by decide +kernel

private theorem box30378_6_gram2_run : box30378_6_gram1_left.bind (run row30378Orientation.signs 4 0x908698b796b775b6) = box30378_6_gram2_run0 :=
  box30378_6_gram2_run0_eq

private def box30378_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram2_run0 0 0 7 8 (84090046990383) false).map Grid.toRows)
private def box30378_6_gram2_left : Option (Grid 12) := box30378_6_gram2_leftRows.map Grid.ofRows
private theorem box30378_6_gram2_left_eq : splitChild? row30378Orientation.signs box30378_6_gram2_run0 0 0 7 8 (84090046990383) false = box30378_6_gram2_left := by decide +kernel

private def box30378_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram2_run0 0 0 7 8 (84090046990383) true).map Grid.toRows)
private def box30378_6_gram2_right : Option (Grid 12) := box30378_6_gram2_rightRows.map Grid.ofRows
private theorem box30378_6_gram2_right_eq : splitChild? row30378Orientation.signs box30378_6_gram2_run0 0 0 7 8 (84090046990383) true = box30378_6_gram2_right := by decide +kernel

private def box30378_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram2_left.bind (run row30378Orientation.signs 2 0x82767280))).map Grid.toRows)
private def box30378_6_gram3_run0 : Option (Grid 12) := box30378_6_gram3_run0Rows.map Grid.ofRows
private theorem box30378_6_gram3_run0_eq : (box30378_6_gram2_left.bind (run row30378Orientation.signs 2 0x82767280)) = box30378_6_gram3_run0 := by decide +kernel

private theorem box30378_6_gram3_run : box30378_6_gram2_left.bind (run row30378Orientation.signs 2 0x82767280) = box30378_6_gram3_run0 :=
  box30378_6_gram3_run0_eq

def box30378_6_gram3 : Tree 12 := .close 2 0x82767280
private theorem box30378_6_gram3_checked : box30378_6_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box30378_6_gram3_run (by decide +kernel)

private def box30378_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram2_right.bind (run row30378Orientation.signs 5 0x65b775b87598a3877086))).map Grid.toRows)
private def box30378_6_gram4_run0 : Option (Grid 12) := box30378_6_gram4_run0Rows.map Grid.ofRows
private theorem box30378_6_gram4_run0_eq : (box30378_6_gram2_right.bind (run row30378Orientation.signs 5 0x65b775b87598a3877086)) = box30378_6_gram4_run0 := by decide +kernel

private theorem box30378_6_gram4_run : box30378_6_gram2_right.bind (run row30378Orientation.signs 5 0x65b775b87598a3877086) = box30378_6_gram4_run0 :=
  box30378_6_gram4_run0_eq

private def box30378_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram4_run0 0 0 7 11 (40019945478314) false).map Grid.toRows)
private def box30378_6_gram4_left : Option (Grid 12) := box30378_6_gram4_leftRows.map Grid.ofRows
private theorem box30378_6_gram4_left_eq : splitChild? row30378Orientation.signs box30378_6_gram4_run0 0 0 7 11 (40019945478314) false = box30378_6_gram4_left := by decide +kernel

private def box30378_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram4_run0 0 0 7 11 (40019945478314) true).map Grid.toRows)
private def box30378_6_gram4_right : Option (Grid 12) := box30378_6_gram4_rightRows.map Grid.ofRows
private theorem box30378_6_gram4_right_eq : splitChild? row30378Orientation.signs box30378_6_gram4_run0 0 0 7 11 (40019945478314) true = box30378_6_gram4_right := by decide +kernel

private def box30378_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram4_left.bind (run row30378Orientation.signs 32 0x70527032329075b832a8709898b7a2b792b7ba87a387908687b582b5a2957295b7859875b27592757592975260529280923095b79086b27672b5927580935093756296b795b765b792869086b276927672b5978375b898b796b775b6))).map Grid.toRows)
private def box30378_6_gram5_run0 : Option (Grid 12) := box30378_6_gram5_run0Rows.map Grid.ofRows
private theorem box30378_6_gram5_run0_eq : (box30378_6_gram4_left.bind (run row30378Orientation.signs 32 0x70527032329075b832a8709898b7a2b792b7ba87a387908687b582b5a2957295b7859875b27592757592975260529280923095b79086b27672b5927580935093756296b795b765b792869086b276927672b5978375b898b796b775b6)) = box30378_6_gram5_run0 := by decide +kernel

private def box30378_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram5_run0.bind (run row30378Orientation.signs 14 0x70527032329075b832a8709898b7a2b792b7ba87a387908687b582b5))).map Grid.toRows)
private def box30378_6_gram5_run32 : Option (Grid 12) := box30378_6_gram5_run32Rows.map Grid.ofRows
private theorem box30378_6_gram5_run32_eq : (box30378_6_gram5_run0.bind (run row30378Orientation.signs 14 0x70527032329075b832a8709898b7a2b792b7ba87a387908687b582b5)) = box30378_6_gram5_run32 := by decide +kernel

private theorem box30378_6_gram5_run : box30378_6_gram4_left.bind (run row30378Orientation.signs 46 0x70527032329075b832a8709898b7a2b792b7ba87a387908687b582b5a2957295b7859875b27592757592975260529280923095b79086b27672b5927580935093756296b795b765b792869086b276927672b5978375b898b796b775b6) = box30378_6_gram5_run32 :=
  run_from_eq row30378Orientation.signs 32 14 0x70527032329075b832a8709898b7a2b792b7ba87a387908687b582b5a2957295b7859875b27592757592975260529280923095b79086b27672b5927580935093756296b795b765b792869086b276927672b5978375b898b796b775b6 box30378_6_gram5_run0_eq (box30378_6_gram5_run32_eq)

def box30378_6_gram5 : Tree 12 := .close 46 0x70527032329075b832a8709898b7a2b792b7ba87a387908687b582b5a2957295b7859875b27592757592975260529280923095b79086b27672b5927580935093756296b795b765b792869086b276927672b5978375b898b796b775b6
private theorem box30378_6_gram5_checked : box30378_6_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box30378_6_gram5_run (by decide +kernel)

private def box30378_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram4_right.bind (run row30378Orientation.signs 20 0x7052726060a975b870a8a68790a6a096a086708687b580935093a073986075b8a9b7a6b796b775b6))).map Grid.toRows)
private def box30378_6_gram6_run0 : Option (Grid 12) := box30378_6_gram6_run0Rows.map Grid.ofRows
private theorem box30378_6_gram6_run0_eq : (box30378_6_gram4_right.bind (run row30378Orientation.signs 20 0x7052726060a975b870a8a68790a6a096a086708687b580935093a073986075b8a9b7a6b796b775b6)) = box30378_6_gram6_run0 := by decide +kernel

private theorem box30378_6_gram6_run : box30378_6_gram4_right.bind (run row30378Orientation.signs 20 0x7052726060a975b870a8a68790a6a096a086708687b580935093a073986075b8a9b7a6b796b775b6) = box30378_6_gram6_run0 :=
  box30378_6_gram6_run0_eq

def box30378_6_gram6 : Tree 12 := .close 20 0x7052726060a975b870a8a68790a6a096a086708687b580935093a073986075b8a9b7a6b796b775b6
private theorem box30378_6_gram6_checked : box30378_6_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box30378_6_gram6_run (by decide +kernel)

def box30378_6_gram4 : Tree 12 := .split 5 0x65b775b87598a3877086 7 11 (40019945478314) box30378_6_gram5 box30378_6_gram6
private theorem box30378_6_gram4_checked : box30378_6_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30378_6_gram4_run box30378_6_gram4_left_eq box30378_6_gram4_right_eq box30378_6_gram5_checked box30378_6_gram6_checked

def box30378_6_gram2 : Tree 12 := .split 4 0x908698b796b775b6 7 8 (84090046990383) box30378_6_gram3 box30378_6_gram4
private theorem box30378_6_gram2_checked : box30378_6_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30378_6_gram2_run box30378_6_gram2_left_eq box30378_6_gram2_right_eq box30378_6_gram3_checked box30378_6_gram4_checked

private def box30378_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram1_right.bind (run row30378Orientation.signs 18 0x70baa0b9b0a9a9b7b0a7ba9790a6a096a086b076a073706297bab7a9a9b7a6b796b772b6))).map Grid.toRows)
private def box30378_6_gram7_run0 : Option (Grid 12) := box30378_6_gram7_run0Rows.map Grid.ofRows
private theorem box30378_6_gram7_run0_eq : (box30378_6_gram1_right.bind (run row30378Orientation.signs 18 0x70baa0b9b0a9a9b7b0a7ba9790a6a096a086b076a073706297bab7a9a9b7a6b796b772b6)) = box30378_6_gram7_run0 := by decide +kernel

private theorem box30378_6_gram7_run : box30378_6_gram1_right.bind (run row30378Orientation.signs 18 0x70baa0b9b0a9a9b7b0a7ba9790a6a096a086b076a073706297bab7a9a9b7a6b796b772b6) = box30378_6_gram7_run0 :=
  box30378_6_gram7_run0_eq

def box30378_6_gram7 : Tree 12 := .close 18 0x70baa0b9b0a9a9b7b0a7ba9790a6a096a086b076a073706297bab7a9a9b7a6b796b772b6
private theorem box30378_6_gram7_checked : box30378_6_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box30378_6_gram7_run (by decide +kernel)

def box30378_6_gram1 : Tree 12 := .split 8 0x7260708687a998a7a387758370839873 7 11 (59975782870651) box30378_6_gram2 box30378_6_gram7
theorem box30378_6_gram1_checked : box30378_6_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_6_gram1_run box30378_6_gram1_left_eq box30378_6_gram1_right_eq box30378_6_gram2_checked box30378_6_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
