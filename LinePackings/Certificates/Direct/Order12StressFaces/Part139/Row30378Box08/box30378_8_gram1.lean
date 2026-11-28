module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box08.Bounds

/-! # Gram checks for row 30378 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram0_left.bind (run row30378Orientation.signs 2 0x98a77083))).map Grid.toRows)
private def box30378_8_gram1_run0 : Option (Grid 12) := box30378_8_gram1_run0Rows.map Grid.ofRows
private theorem box30378_8_gram1_run0_eq : (box30378_8_gram0_left.bind (run row30378Orientation.signs 2 0x98a77083)) = box30378_8_gram1_run0 := by decide +kernel

private theorem box30378_8_gram1_run : box30378_8_gram0_left.bind (run row30378Orientation.signs 2 0x98a77083) = box30378_8_gram1_run0 :=
  box30378_8_gram1_run0_eq

private def box30378_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram1_run0 0 0 7 8 (87872495320777) false).map Grid.toRows)
private def box30378_8_gram1_left : Option (Grid 12) := box30378_8_gram1_leftRows.map Grid.ofRows
private theorem box30378_8_gram1_left_eq : splitChild? row30378Orientation.signs box30378_8_gram1_run0 0 0 7 8 (87872495320777) false = box30378_8_gram1_left := by decide +kernel

private def box30378_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram1_run0 0 0 7 8 (87872495320777) true).map Grid.toRows)
private def box30378_8_gram1_right : Option (Grid 12) := box30378_8_gram1_rightRows.map Grid.ofRows
private theorem box30378_8_gram1_right_eq : splitChild? row30378Orientation.signs box30378_8_gram1_run0 0 0 7 8 (87872495320777) true = box30378_8_gram1_right := by decide +kernel

private def box30378_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram1_left.bind (run row30378Orientation.signs 13 0x72b6b28672868276b7857562728072607598659898a770869873))).map Grid.toRows)
private def box30378_8_gram2_run0 : Option (Grid 12) := box30378_8_gram2_run0Rows.map Grid.ofRows
private theorem box30378_8_gram2_run0_eq : (box30378_8_gram1_left.bind (run row30378Orientation.signs 13 0x72b6b28672868276b7857562728072607598659898a770869873)) = box30378_8_gram2_run0 := by decide +kernel

private theorem box30378_8_gram2_run : box30378_8_gram1_left.bind (run row30378Orientation.signs 13 0x72b6b28672868276b7857562728072607598659898a770869873) = box30378_8_gram2_run0 :=
  box30378_8_gram2_run0_eq

def box30378_8_gram2 : Tree 12 := .close 13 0x72b6b28672868276b7857562728072607598659898a770869873
private theorem box30378_8_gram2_checked : box30378_8_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box30378_8_gram2_run (by decide +kernel)

private def box30378_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram1_right.bind (run row30378Orientation.signs 3 0x7260a3877086))).map Grid.toRows)
private def box30378_8_gram3_run0 : Option (Grid 12) := box30378_8_gram3_run0Rows.map Grid.ofRows
private theorem box30378_8_gram3_run0_eq : (box30378_8_gram1_right.bind (run row30378Orientation.signs 3 0x7260a3877086)) = box30378_8_gram3_run0 := by decide +kernel

private theorem box30378_8_gram3_run : box30378_8_gram1_right.bind (run row30378Orientation.signs 3 0x7260a3877086) = box30378_8_gram3_run0 :=
  box30378_8_gram3_run0_eq

private def box30378_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram3_run0 0 0 7 11 (55743935443884) false).map Grid.toRows)
private def box30378_8_gram3_left : Option (Grid 12) := box30378_8_gram3_leftRows.map Grid.ofRows
private theorem box30378_8_gram3_left_eq : splitChild? row30378Orientation.signs box30378_8_gram3_run0 0 0 7 11 (55743935443884) false = box30378_8_gram3_left := by decide +kernel

private def box30378_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram3_run0 0 0 7 11 (55743935443884) true).map Grid.toRows)
private def box30378_8_gram3_right : Option (Grid 12) := box30378_8_gram3_rightRows.map Grid.ofRows
private theorem box30378_8_gram3_right_eq : splitChild? row30378Orientation.signs box30378_8_gram3_run0 0 0 7 11 (55743935443884) true = box30378_8_gram3_right := by decide +kernel

private def box30378_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram3_left.bind (run row30378Orientation.signs 4 0x759898b796b775b6))).map Grid.toRows)
private def box30378_8_gram4_run0 : Option (Grid 12) := box30378_8_gram4_run0Rows.map Grid.ofRows
private theorem box30378_8_gram4_run0_eq : (box30378_8_gram3_left.bind (run row30378Orientation.signs 4 0x759898b796b775b6)) = box30378_8_gram4_run0 := by decide +kernel

private theorem box30378_8_gram4_run : box30378_8_gram3_left.bind (run row30378Orientation.signs 4 0x759898b796b775b6) = box30378_8_gram4_run0 :=
  box30378_8_gram4_run0_eq

private def box30378_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram4_run0 0 0 7 8 (106374505931427) false).map Grid.toRows)
private def box30378_8_gram4_left : Option (Grid 12) := box30378_8_gram4_leftRows.map Grid.ofRows
private theorem box30378_8_gram4_left_eq : splitChild? row30378Orientation.signs box30378_8_gram4_run0 0 0 7 8 (106374505931427) false = box30378_8_gram4_left := by decide +kernel

private def box30378_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram4_run0 0 0 7 8 (106374505931427) true).map Grid.toRows)
private def box30378_8_gram4_right : Option (Grid 12) := box30378_8_gram4_rightRows.map Grid.ofRows
private theorem box30378_8_gram4_right_eq : splitChild? row30378Orientation.signs box30378_8_gram4_run0 0 0 7 8 (106374505931427) true = box30378_8_gram4_right := by decide +kernel

private def box30378_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram4_left.bind (run row30378Orientation.signs 10 0x82b5b285b265657265b7b2867286827672b575b8))).map Grid.toRows)
private def box30378_8_gram5_run0 : Option (Grid 12) := box30378_8_gram5_run0Rows.map Grid.ofRows
private theorem box30378_8_gram5_run0_eq : (box30378_8_gram4_left.bind (run row30378Orientation.signs 10 0x82b5b285b265657265b7b2867286827672b575b8)) = box30378_8_gram5_run0 := by decide +kernel

private theorem box30378_8_gram5_run : box30378_8_gram4_left.bind (run row30378Orientation.signs 10 0x82b5b285b265657265b7b2867286827672b575b8) = box30378_8_gram5_run0 :=
  box30378_8_gram5_run0_eq

def box30378_8_gram5 : Tree 12 := .close 10 0x82b5b285b265657265b7b2867286827672b575b8
private theorem box30378_8_gram5_checked : box30378_8_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box30378_8_gram5_run (by decide +kernel)

private def box30378_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram4_right.bind (run row30378Orientation.signs 5 0x65b79086a07375b8a387))).map Grid.toRows)
private def box30378_8_gram6_run0 : Option (Grid 12) := box30378_8_gram6_run0Rows.map Grid.ofRows
private theorem box30378_8_gram6_run0_eq : (box30378_8_gram4_right.bind (run row30378Orientation.signs 5 0x65b79086a07375b8a387)) = box30378_8_gram6_run0 := by decide +kernel

private theorem box30378_8_gram6_run : box30378_8_gram4_right.bind (run row30378Orientation.signs 5 0x65b79086a07375b8a387) = box30378_8_gram6_run0 :=
  box30378_8_gram6_run0_eq

private def box30378_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram6_run0 0 0 7 11 (38987484920988) false).map Grid.toRows)
private def box30378_8_gram6_left : Option (Grid 12) := box30378_8_gram6_leftRows.map Grid.ofRows
private theorem box30378_8_gram6_left_eq : splitChild? row30378Orientation.signs box30378_8_gram6_run0 0 0 7 11 (38987484920988) false = box30378_8_gram6_left := by decide +kernel

private def box30378_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_8_gram6_run0 0 0 7 11 (38987484920988) true).map Grid.toRows)
private def box30378_8_gram6_right : Option (Grid 12) := box30378_8_gram6_rightRows.map Grid.ofRows
private theorem box30378_8_gram6_right_eq : splitChild? row30378Orientation.signs box30378_8_gram6_run0 0 0 7 11 (38987484920988) true = box30378_8_gram6_right := by decide +kernel

private def box30378_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram6_left.bind (run row30378Orientation.signs 32 0x97529280982098b795b792b7908682b57295b27592758093759297526052b2809280986095b772869086b276b07672b5927550938073756260529680b280923070b850b832a896b795b765b7b08792869086b276a27672b5b0935093978370639253968075b853b898b7a6b796b795b763b7b3a7ba8775b6b076))).map Grid.toRows)
private def box30378_8_gram7_run0 : Option (Grid 12) := box30378_8_gram7_run0Rows.map Grid.ofRows
private theorem box30378_8_gram7_run0_eq : (box30378_8_gram6_left.bind (run row30378Orientation.signs 32 0x97529280982098b795b792b7908682b57295b27592758093759297526052b2809280986095b772869086b276b07672b5927550938073756260529680b280923070b850b832a896b795b765b7b08792869086b276a27672b5b0935093978370639253968075b853b898b7a6b796b795b763b7b3a7ba8775b6b076)) = box30378_8_gram7_run0 := by decide +kernel

private def box30378_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram7_run0.bind (run row30378Orientation.signs 29 0x97529280982098b795b792b7908682b57295b27592758093759297526052b2809280986095b772869086b276b07672b592755093807375626052))).map Grid.toRows)
private def box30378_8_gram7_run32 : Option (Grid 12) := box30378_8_gram7_run32Rows.map Grid.ofRows
private theorem box30378_8_gram7_run32_eq : (box30378_8_gram7_run0.bind (run row30378Orientation.signs 29 0x97529280982098b795b792b7908682b57295b27592758093759297526052b2809280986095b772869086b276b07672b592755093807375626052)) = box30378_8_gram7_run32 := by decide +kernel

private theorem box30378_8_gram7_run : box30378_8_gram6_left.bind (run row30378Orientation.signs 61 0x97529280982098b795b792b7908682b57295b27592758093759297526052b2809280986095b772869086b276b07672b5927550938073756260529680b280923070b850b832a896b795b765b7b08792869086b276a27672b5b0935093978370639253968075b853b898b7a6b796b795b763b7b3a7ba8775b6b076) = box30378_8_gram7_run32 :=
  run_from_eq row30378Orientation.signs 32 29 0x97529280982098b795b792b7908682b57295b27592758093759297526052b2809280986095b772869086b276b07672b5927550938073756260529680b280923070b850b832a896b795b765b7b08792869086b276a27672b5b0935093978370639253968075b853b898b7a6b796b795b763b7b3a7ba8775b6b076 box30378_8_gram7_run0_eq (box30378_8_gram7_run32_eq)

def box30378_8_gram7 : Tree 12 := .close 61 0x97529280982098b795b792b7908682b57295b27592758093759297526052b2809280986095b772869086b276b07672b5927550938073756260529680b280923070b850b832a896b795b765b7b08792869086b276a27672b5b0935093978370639253968075b853b898b7a6b796b795b763b7b3a7ba8775b6b076
private theorem box30378_8_gram7_checked : box30378_8_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box30378_8_gram7_run (by decide +kernel)

private def box30378_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram6_right.bind (run row30378Orientation.signs 21 0x652060a996b765b7659775b65093a063975365a975b853a8a9b7a6b796b7a5b795b763b7b3a7ba8775b6))).map Grid.toRows)
private def box30378_8_gram8_run0 : Option (Grid 12) := box30378_8_gram8_run0Rows.map Grid.ofRows
private theorem box30378_8_gram8_run0_eq : (box30378_8_gram6_right.bind (run row30378Orientation.signs 21 0x652060a996b765b7659775b65093a063975365a975b853a8a9b7a6b796b7a5b795b763b7b3a7ba8775b6)) = box30378_8_gram8_run0 := by decide +kernel

private theorem box30378_8_gram8_run : box30378_8_gram6_right.bind (run row30378Orientation.signs 21 0x652060a996b765b7659775b65093a063975365a975b853a8a9b7a6b796b7a5b795b763b7b3a7ba8775b6) = box30378_8_gram8_run0 :=
  box30378_8_gram8_run0_eq

def box30378_8_gram8 : Tree 12 := .close 21 0x652060a996b765b7659775b65093a063975365a975b853a8a9b7a6b796b7a5b795b763b7b3a7ba8775b6
private theorem box30378_8_gram8_checked : box30378_8_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box30378_8_gram8_run (by decide +kernel)

def box30378_8_gram6 : Tree 12 := .split 5 0x65b79086a07375b8a387 7 11 (38987484920988) box30378_8_gram7 box30378_8_gram8
private theorem box30378_8_gram6_checked : box30378_8_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box30378_8_gram6_run box30378_8_gram6_left_eq box30378_8_gram6_right_eq box30378_8_gram7_checked box30378_8_gram8_checked

def box30378_8_gram4 : Tree 12 := .split 4 0x759898b796b775b6 7 8 (106374505931427) box30378_8_gram5 box30378_8_gram6
private theorem box30378_8_gram4_checked : box30378_8_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box30378_8_gram4_run box30378_8_gram4_left_eq box30378_8_gram4_right_eq box30378_8_gram5_checked box30378_8_gram6_checked

private def box30378_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_8_gram3_right.bind (run row30378Orientation.signs 26 0x9053506265ba65a960a9a5b853a8a6b796b7ba97a597a39775b6a0869086a07397bab7a965a9a5b87598a9b798b7a6b796b7ba97))).map Grid.toRows)
private def box30378_8_gram9_run0 : Option (Grid 12) := box30378_8_gram9_run0Rows.map Grid.ofRows
private theorem box30378_8_gram9_run0_eq : (box30378_8_gram3_right.bind (run row30378Orientation.signs 26 0x9053506265ba65a960a9a5b853a8a6b796b7ba97a597a39775b6a0869086a07397bab7a965a9a5b87598a9b798b7a6b796b7ba97)) = box30378_8_gram9_run0 := by decide +kernel

private theorem box30378_8_gram9_run : box30378_8_gram3_right.bind (run row30378Orientation.signs 26 0x9053506265ba65a960a9a5b853a8a6b796b7ba97a597a39775b6a0869086a07397bab7a965a9a5b87598a9b798b7a6b796b7ba97) = box30378_8_gram9_run0 :=
  box30378_8_gram9_run0_eq

def box30378_8_gram9 : Tree 12 := .close 26 0x9053506265ba65a960a9a5b853a8a6b796b7ba97a597a39775b6a0869086a07397bab7a965a9a5b87598a9b798b7a6b796b7ba97
private theorem box30378_8_gram9_checked : box30378_8_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box30378_8_gram9_run (by decide +kernel)

def box30378_8_gram3 : Tree 12 := .split 3 0x7260a3877086 7 11 (55743935443884) box30378_8_gram4 box30378_8_gram9
private theorem box30378_8_gram3_checked : box30378_8_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box30378_8_gram3_run box30378_8_gram3_left_eq box30378_8_gram3_right_eq box30378_8_gram4_checked box30378_8_gram9_checked

def box30378_8_gram1 : Tree 12 := .split 2 0x98a77083 7 8 (87872495320777) box30378_8_gram2 box30378_8_gram3
theorem box30378_8_gram1_checked : box30378_8_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_8_gram1_run box30378_8_gram1_left_eq box30378_8_gram1_right_eq box30378_8_gram2_checked box30378_8_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
