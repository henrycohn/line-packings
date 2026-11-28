module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box09.Bounds

/-! # Gram checks for row 30378 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram0_left.bind (run row30378Orientation.signs 4 0x9086726098a77083))).map Grid.toRows)
private def box30378_9_gram1_run0 : Option (Grid 12) := box30378_9_gram1_run0Rows.map Grid.ofRows
private theorem box30378_9_gram1_run0_eq : (box30378_9_gram0_left.bind (run row30378Orientation.signs 4 0x9086726098a77083)) = box30378_9_gram1_run0 := by decide +kernel

private theorem box30378_9_gram1_run : box30378_9_gram0_left.bind (run row30378Orientation.signs 4 0x9086726098a77083) = box30378_9_gram1_run0 :=
  box30378_9_gram1_run0_eq

private def box30378_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram1_run0 0 0 7 8 (89648428310916) false).map Grid.toRows)
private def box30378_9_gram1_left : Option (Grid 12) := box30378_9_gram1_leftRows.map Grid.ofRows
private theorem box30378_9_gram1_left_eq : splitChild? row30378Orientation.signs box30378_9_gram1_run0 0 0 7 8 (89648428310916) false = box30378_9_gram1_left := by decide +kernel

private def box30378_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram1_run0 0 0 7 8 (89648428310916) true).map Grid.toRows)
private def box30378_9_gram1_right : Option (Grid 12) := box30378_9_gram1_rightRows.map Grid.ofRows
private theorem box30378_9_gram1_right_eq : splitChild? row30378Orientation.signs box30378_9_gram1_run0 0 0 7 8 (89648428310916) true = box30378_9_gram1_right := by decide +kernel

private def box30378_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram1_left.bind (run row30378Orientation.signs 13 0x72b6b28672868276b7857562728072607598659898a770869873))).map Grid.toRows)
private def box30378_9_gram2_run0 : Option (Grid 12) := box30378_9_gram2_run0Rows.map Grid.ofRows
private theorem box30378_9_gram2_run0_eq : (box30378_9_gram1_left.bind (run row30378Orientation.signs 13 0x72b6b28672868276b7857562728072607598659898a770869873)) = box30378_9_gram2_run0 := by decide +kernel

private theorem box30378_9_gram2_run : box30378_9_gram1_left.bind (run row30378Orientation.signs 13 0x72b6b28672868276b7857562728072607598659898a770869873) = box30378_9_gram2_run0 :=
  box30378_9_gram2_run0_eq

def box30378_9_gram2 : Tree 12 := .close 13 0x72b6b28672868276b7857562728072607598659898a770869873
private theorem box30378_9_gram2_checked : box30378_9_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box30378_9_gram2_run (by decide +kernel)

private def box30378_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram1_right.bind (run row30378Orientation.signs 2 0xa073a387))).map Grid.toRows)
private def box30378_9_gram3_run0 : Option (Grid 12) := box30378_9_gram3_run0Rows.map Grid.ofRows
private theorem box30378_9_gram3_run0_eq : (box30378_9_gram1_right.bind (run row30378Orientation.signs 2 0xa073a387)) = box30378_9_gram3_run0 := by decide +kernel

private theorem box30378_9_gram3_run : box30378_9_gram1_right.bind (run row30378Orientation.signs 2 0xa073a387) = box30378_9_gram3_run0 :=
  box30378_9_gram3_run0_eq

private def box30378_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram3_run0 0 0 7 11 (53777430059264) false).map Grid.toRows)
private def box30378_9_gram3_left : Option (Grid 12) := box30378_9_gram3_leftRows.map Grid.ofRows
private theorem box30378_9_gram3_left_eq : splitChild? row30378Orientation.signs box30378_9_gram3_run0 0 0 7 11 (53777430059264) false = box30378_9_gram3_left := by decide +kernel

private def box30378_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram3_run0 0 0 7 11 (53777430059264) true).map Grid.toRows)
private def box30378_9_gram3_right : Option (Grid 12) := box30378_9_gram3_rightRows.map Grid.ofRows
private theorem box30378_9_gram3_right_eq : splitChild? row30378Orientation.signs box30378_9_gram3_run0 0 0 7 11 (53777430059264) true = box30378_9_gram3_right := by decide +kernel

private def box30378_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram3_left.bind (run row30378Orientation.signs 3 0x759898b775b6))).map Grid.toRows)
private def box30378_9_gram4_run0 : Option (Grid 12) := box30378_9_gram4_run0Rows.map Grid.ofRows
private theorem box30378_9_gram4_run0_eq : (box30378_9_gram3_left.bind (run row30378Orientation.signs 3 0x759898b775b6)) = box30378_9_gram4_run0 := by decide +kernel

private theorem box30378_9_gram4_run : box30378_9_gram3_left.bind (run row30378Orientation.signs 3 0x759898b775b6) = box30378_9_gram4_run0 :=
  box30378_9_gram4_run0_eq

private def box30378_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram4_run0 0 0 7 8 (107721625972316) false).map Grid.toRows)
private def box30378_9_gram4_left : Option (Grid 12) := box30378_9_gram4_leftRows.map Grid.ofRows
private theorem box30378_9_gram4_left_eq : splitChild? row30378Orientation.signs box30378_9_gram4_run0 0 0 7 8 (107721625972316) false = box30378_9_gram4_left := by decide +kernel

private def box30378_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram4_run0 0 0 7 8 (107721625972316) true).map Grid.toRows)
private def box30378_9_gram4_right : Option (Grid 12) := box30378_9_gram4_rightRows.map Grid.ofRows
private theorem box30378_9_gram4_right_eq : splitChild? row30378Orientation.signs box30378_9_gram4_run0 0 0 7 8 (107721625972316) true = box30378_9_gram4_right := by decide +kernel

private def box30378_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram4_left.bind (run row30378Orientation.signs 18 0x72b6b2867286827686b582b5b785b285b275b2656572756265b7b2867286827672b575b8))).map Grid.toRows)
private def box30378_9_gram5_run0 : Option (Grid 12) := box30378_9_gram5_run0Rows.map Grid.ofRows
private theorem box30378_9_gram5_run0_eq : (box30378_9_gram4_left.bind (run row30378Orientation.signs 18 0x72b6b2867286827686b582b5b785b285b275b2656572756265b7b2867286827672b575b8)) = box30378_9_gram5_run0 := by decide +kernel

private theorem box30378_9_gram5_run : box30378_9_gram4_left.bind (run row30378Orientation.signs 18 0x72b6b2867286827686b582b5b785b285b275b2656572756265b7b2867286827672b575b8) = box30378_9_gram5_run0 :=
  box30378_9_gram5_run0_eq

def box30378_9_gram5 : Tree 12 := .close 18 0x72b6b2867286827686b582b5b785b285b275b2656572756265b7b2867286827672b575b8
private theorem box30378_9_gram5_checked : box30378_9_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box30378_9_gram5_run (by decide +kernel)

private def box30378_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram4_right.bind (run row30378Orientation.signs 6 0x65b79086a07375b8b3a7a387))).map Grid.toRows)
private def box30378_9_gram6_run0 : Option (Grid 12) := box30378_9_gram6_run0Rows.map Grid.ofRows
private theorem box30378_9_gram6_run0_eq : (box30378_9_gram4_right.bind (run row30378Orientation.signs 6 0x65b79086a07375b8b3a7a387)) = box30378_9_gram6_run0 := by decide +kernel

private theorem box30378_9_gram6_run : box30378_9_gram4_right.bind (run row30378Orientation.signs 6 0x65b79086a07375b8b3a7a387) = box30378_9_gram6_run0 :=
  box30378_9_gram6_run0_eq

private def box30378_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram6_run0 0 0 7 11 (38547418460589) false).map Grid.toRows)
private def box30378_9_gram6_left : Option (Grid 12) := box30378_9_gram6_leftRows.map Grid.ofRows
private theorem box30378_9_gram6_left_eq : splitChild? row30378Orientation.signs box30378_9_gram6_run0 0 0 7 11 (38547418460589) false = box30378_9_gram6_left := by decide +kernel

private def box30378_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_9_gram6_run0 0 0 7 11 (38547418460589) true).map Grid.toRows)
private def box30378_9_gram6_right : Option (Grid 12) := box30378_9_gram6_rightRows.map Grid.ofRows
private theorem box30378_9_gram6_right_eq : splitChild? row30378Orientation.signs box30378_9_gram6_run0 0 0 7 11 (38547418460589) true = box30378_9_gram6_right := by decide +kernel

private def box30378_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram6_left.bind (run row30378Orientation.signs 32 0x97529280982075b898b795b792b7908687b582b57295b275927580939783759297526052b2809280986098b796b795b765b79086b276b0767295927580939753759260529680928065b79286908672b550938073756260529680923070b850b832a896b795b765b7b08732869086b276a276b07672b5b093509397837063985375b853b8709898b7a6b796b795b763b7b3a7ba87b387))).map Grid.toRows)
private def box30378_9_gram7_run0 : Option (Grid 12) := box30378_9_gram7_run0Rows.map Grid.ofRows
private theorem box30378_9_gram7_run0_eq : (box30378_9_gram6_left.bind (run row30378Orientation.signs 32 0x97529280982075b898b795b792b7908687b582b57295b275927580939783759297526052b2809280986098b796b795b765b79086b276b0767295927580939753759260529680928065b79286908672b550938073756260529680923070b850b832a896b795b765b7b08732869086b276a276b07672b5b093509397837063985375b853b8709898b7a6b796b795b763b7b3a7ba87b387)) = box30378_9_gram7_run0 := by decide +kernel

private def box30378_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram7_run0.bind (run row30378Orientation.signs 32 0x97529280982075b898b795b792b7908687b582b57295b275927580939783759297526052b2809280986098b796b795b765b79086b276b0767295927580939753759260529680928065b79286908672b5509380737562))).map Grid.toRows)
private def box30378_9_gram7_run32 : Option (Grid 12) := box30378_9_gram7_run32Rows.map Grid.ofRows
private theorem box30378_9_gram7_run32_eq : (box30378_9_gram7_run0.bind (run row30378Orientation.signs 32 0x97529280982075b898b795b792b7908687b582b57295b275927580939783759297526052b2809280986098b796b795b765b79086b276b0767295927580939753759260529680928065b79286908672b5509380737562)) = box30378_9_gram7_run32 := by decide +kernel

private def box30378_9_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram7_run32.bind (run row30378Orientation.signs 11 0x97529280982075b898b795b792b7908687b582b57295))).map Grid.toRows)
private def box30378_9_gram7_run64 : Option (Grid 12) := box30378_9_gram7_run64Rows.map Grid.ofRows
private theorem box30378_9_gram7_run64_eq : (box30378_9_gram7_run32.bind (run row30378Orientation.signs 11 0x97529280982075b898b795b792b7908687b582b57295)) = box30378_9_gram7_run64 := by decide +kernel

private theorem box30378_9_gram7_run : box30378_9_gram6_left.bind (run row30378Orientation.signs 75 0x97529280982075b898b795b792b7908687b582b57295b275927580939783759297526052b2809280986098b796b795b765b79086b276b0767295927580939753759260529680928065b79286908672b550938073756260529680923070b850b832a896b795b765b7b08732869086b276a276b07672b5b093509397837063985375b853b8709898b7a6b796b795b763b7b3a7ba87b387) = box30378_9_gram7_run64 :=
  run_from_eq row30378Orientation.signs 32 43 0x97529280982075b898b795b792b7908687b582b57295b275927580939783759297526052b2809280986098b796b795b765b79086b276b0767295927580939753759260529680928065b79286908672b550938073756260529680923070b850b832a896b795b765b7b08732869086b276a276b07672b5b093509397837063985375b853b8709898b7a6b796b795b763b7b3a7ba87b387 box30378_9_gram7_run0_eq (run_from_eq row30378Orientation.signs 32 11 0x97529280982075b898b795b792b7908687b582b57295b275927580939783759297526052b2809280986098b796b795b765b79086b276b0767295927580939753759260529680928065b79286908672b5509380737562 box30378_9_gram7_run32_eq (box30378_9_gram7_run64_eq))

def box30378_9_gram7 : Tree 12 := .close 75 0x97529280982075b898b795b792b7908687b582b57295b275927580939783759297526052b2809280986098b796b795b765b79086b276b0767295927580939753759260529680928065b79286908672b550938073756260529680923070b850b832a896b795b765b7b08732869086b276a276b07672b5b093509397837063985375b853b8709898b7a6b796b795b763b7b3a7ba87b387
private theorem box30378_9_gram7_checked : box30378_9_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box30378_9_gram7_run (by decide +kernel)

private def box30378_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram6_right.bind (run row30378Orientation.signs 22 0x652060a996b765b7659775b690a6a0865093975365a975b853b8a9b7a6b796b7a5b795b7b3a7ba87b38775b6))).map Grid.toRows)
private def box30378_9_gram8_run0 : Option (Grid 12) := box30378_9_gram8_run0Rows.map Grid.ofRows
private theorem box30378_9_gram8_run0_eq : (box30378_9_gram6_right.bind (run row30378Orientation.signs 22 0x652060a996b765b7659775b690a6a0865093975365a975b853b8a9b7a6b796b7a5b795b7b3a7ba87b38775b6)) = box30378_9_gram8_run0 := by decide +kernel

private theorem box30378_9_gram8_run : box30378_9_gram6_right.bind (run row30378Orientation.signs 22 0x652060a996b765b7659775b690a6a0865093975365a975b853b8a9b7a6b796b7a5b795b7b3a7ba87b38775b6) = box30378_9_gram8_run0 :=
  box30378_9_gram8_run0_eq

def box30378_9_gram8 : Tree 12 := .close 22 0x652060a996b765b7659775b690a6a0865093975365a975b853b8a9b7a6b796b7a5b795b7b3a7ba87b38775b6
private theorem box30378_9_gram8_checked : box30378_9_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box30378_9_gram8_run (by decide +kernel)

def box30378_9_gram6 : Tree 12 := .split 6 0x65b79086a07375b8b3a7a387 7 11 (38547418460589) box30378_9_gram7 box30378_9_gram8
private theorem box30378_9_gram6_checked : box30378_9_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box30378_9_gram6_run box30378_9_gram6_left_eq box30378_9_gram6_right_eq box30378_9_gram7_checked box30378_9_gram8_checked

def box30378_9_gram4 : Tree 12 := .split 3 0x759898b775b6 7 8 (107721625972316) box30378_9_gram5 box30378_9_gram6
private theorem box30378_9_gram4_checked : box30378_9_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box30378_9_gram4_run box30378_9_gram4_left_eq box30378_9_gram4_right_eq box30378_9_gram5_checked box30378_9_gram6_checked

private def box30378_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_9_gram3_right.bind (run row30378Orientation.signs 26 0x90535062652065ba60a9a5b853a8a6b796b7ba97a597a39775b6a0869086509397bab7a965a9a5b87598a9b798b7a6b796b7ba97))).map Grid.toRows)
private def box30378_9_gram9_run0 : Option (Grid 12) := box30378_9_gram9_run0Rows.map Grid.ofRows
private theorem box30378_9_gram9_run0_eq : (box30378_9_gram3_right.bind (run row30378Orientation.signs 26 0x90535062652065ba60a9a5b853a8a6b796b7ba97a597a39775b6a0869086509397bab7a965a9a5b87598a9b798b7a6b796b7ba97)) = box30378_9_gram9_run0 := by decide +kernel

private theorem box30378_9_gram9_run : box30378_9_gram3_right.bind (run row30378Orientation.signs 26 0x90535062652065ba60a9a5b853a8a6b796b7ba97a597a39775b6a0869086509397bab7a965a9a5b87598a9b798b7a6b796b7ba97) = box30378_9_gram9_run0 :=
  box30378_9_gram9_run0_eq

def box30378_9_gram9 : Tree 12 := .close 26 0x90535062652065ba60a9a5b853a8a6b796b7ba97a597a39775b6a0869086509397bab7a965a9a5b87598a9b798b7a6b796b7ba97
private theorem box30378_9_gram9_checked : box30378_9_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box30378_9_gram9_run (by decide +kernel)

def box30378_9_gram3 : Tree 12 := .split 2 0xa073a387 7 11 (53777430059264) box30378_9_gram4 box30378_9_gram9
private theorem box30378_9_gram3_checked : box30378_9_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30378_9_gram3_run box30378_9_gram3_left_eq box30378_9_gram3_right_eq box30378_9_gram4_checked box30378_9_gram9_checked

def box30378_9_gram1 : Tree 12 := .split 4 0x9086726098a77083 7 8 (89648428310916) box30378_9_gram2 box30378_9_gram3
theorem box30378_9_gram1_checked : box30378_9_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_9_gram1_run box30378_9_gram1_left_eq box30378_9_gram1_right_eq box30378_9_gram2_checked box30378_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
