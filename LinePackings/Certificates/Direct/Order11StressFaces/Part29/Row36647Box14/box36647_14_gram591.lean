module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram565_right.bind (run row36647Orientation.signs 4 0x429621a5a2657652))).map Grid.toRows)
private def box36647_14_gram591_run0 : Option (Grid 11) := box36647_14_gram591_run0Rows.map Grid.ofRows
private theorem box36647_14_gram591_run0_eq : (box36647_14_gram565_right.bind (run row36647Orientation.signs 4 0x429621a5a2657652)) = box36647_14_gram591_run0 := by decide +kernel

private theorem box36647_14_gram591_run : box36647_14_gram565_right.bind (run row36647Orientation.signs 4 0x429621a5a2657652) = box36647_14_gram591_run0 :=
  box36647_14_gram591_run0_eq

private def box36647_14_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram591_run0 0 0 4 5 (15741129565987) false).map Grid.toRows)
private def box36647_14_gram591_left : Option (Grid 11) := box36647_14_gram591_leftRows.map Grid.ofRows
private theorem box36647_14_gram591_left_eq : splitChild? row36647Orientation.signs box36647_14_gram591_run0 0 0 4 5 (15741129565987) false = box36647_14_gram591_left := by decide +kernel

private def box36647_14_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram591_run0 0 0 4 5 (15741129565987) true).map Grid.toRows)
private def box36647_14_gram591_right : Option (Grid 11) := box36647_14_gram591_rightRows.map Grid.ofRows
private theorem box36647_14_gram591_right_eq : splitChild? row36647Orientation.signs box36647_14_gram591_run0 0 0 4 5 (15741129565987) true = box36647_14_gram591_right := by decide +kernel

private def box36647_14_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram591_left.bind (run row36647Orientation.signs 5 0xa0626052a45174515041))).map Grid.toRows)
private def box36647_14_gram592_run0 : Option (Grid 11) := box36647_14_gram592_run0Rows.map Grid.ofRows
private theorem box36647_14_gram592_run0_eq : (box36647_14_gram591_left.bind (run row36647Orientation.signs 5 0xa0626052a45174515041)) = box36647_14_gram592_run0 := by decide +kernel

private theorem box36647_14_gram592_run : box36647_14_gram591_left.bind (run row36647Orientation.signs 5 0xa0626052a45174515041) = box36647_14_gram592_run0 :=
  box36647_14_gram592_run0_eq

private def box36647_14_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram592_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram592_left : Option (Grid 11) := box36647_14_gram592_leftRows.map Grid.ofRows
private theorem box36647_14_gram592_left_eq : splitChild? row36647Orientation.signs box36647_14_gram592_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram592_left := by decide +kernel

private def box36647_14_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram592_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram592_right : Option (Grid 11) := box36647_14_gram592_rightRows.map Grid.ofRows
private theorem box36647_14_gram592_right_eq : splitChild? row36647Orientation.signs box36647_14_gram592_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram592_right := by decide +kernel

private def box36647_14_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram592_left.bind (run row36647Orientation.signs 8 0x637240513270427676a56194a96491545062a7527041a265716586946594986495646154))).map Grid.toRows)
private def box36647_14_gram593_run0 : Option (Grid 11) := box36647_14_gram593_run0Rows.map Grid.ofRows
private theorem box36647_14_gram593_run0_eq : (box36647_14_gram592_left.bind (run row36647Orientation.signs 8 0x637240513270427676a56194a96491545062a7527041a265716586946594986495646154)) = box36647_14_gram593_run0 := by decide +kernel

private def box36647_14_gram593_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram593_run0.bind (run row36647Orientation.signs 8 0x637240513270427676a56194a96491545062a752))).map Grid.toRows)
private def box36647_14_gram593_run8 : Option (Grid 11) := box36647_14_gram593_run8Rows.map Grid.ofRows
private theorem box36647_14_gram593_run8_eq : (box36647_14_gram593_run0.bind (run row36647Orientation.signs 8 0x637240513270427676a56194a96491545062a752)) = box36647_14_gram593_run8 := by decide +kernel

private def box36647_14_gram593_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram593_run8.bind (run row36647Orientation.signs 2 0x63724051))).map Grid.toRows)
private def box36647_14_gram593_run16 : Option (Grid 11) := box36647_14_gram593_run16Rows.map Grid.ofRows
private theorem box36647_14_gram593_run16_eq : (box36647_14_gram593_run8.bind (run row36647Orientation.signs 2 0x63724051)) = box36647_14_gram593_run16 := by decide +kernel

private theorem box36647_14_gram593_run : box36647_14_gram592_left.bind (run row36647Orientation.signs 18 0x637240513270427676a56194a96491545062a7527041a265716586946594986495646154) = box36647_14_gram593_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x637240513270427676a56194a96491545062a7527041a265716586946594986495646154 box36647_14_gram593_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x637240513270427676a56194a96491545062a752 box36647_14_gram593_run8_eq (box36647_14_gram593_run16_eq))

private def box36647_14_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram593_run16 0 0 5 6 (187630473481534) false).map Grid.toRows)
private def box36647_14_gram593_left : Option (Grid 11) := box36647_14_gram593_leftRows.map Grid.ofRows
private theorem box36647_14_gram593_left_eq : splitChild? row36647Orientation.signs box36647_14_gram593_run16 0 0 5 6 (187630473481534) false = box36647_14_gram593_left := by decide +kernel

private def box36647_14_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram593_run16 0 0 5 6 (187630473481534) true).map Grid.toRows)
private def box36647_14_gram593_right : Option (Grid 11) := box36647_14_gram593_rightRows.map Grid.ofRows
private theorem box36647_14_gram593_right_eq : splitChild? row36647Orientation.signs box36647_14_gram593_run16 0 0 5 6 (187630473481534) true = box36647_14_gram593_right := by decide +kernel

private def box36647_14_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram593_left.bind (run row36647Orientation.signs 8 0xa482823032a1327080953154534270619041327082a943a898546052a3427061327085a943a89276217676a5a175a964985492545062a75260527061a32185a682a631762176a765a465a26542657165))).map Grid.toRows)
private def box36647_14_gram594_run0 : Option (Grid 11) := box36647_14_gram594_run0Rows.map Grid.ofRows
private theorem box36647_14_gram594_run0_eq : (box36647_14_gram593_left.bind (run row36647Orientation.signs 8 0xa482823032a1327080953154534270619041327082a943a898546052a3427061327085a943a89276217676a5a175a964985492545062a75260527061a32185a682a631762176a765a465a26542657165)) = box36647_14_gram594_run0 := by decide +kernel

private def box36647_14_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram594_run0.bind (run row36647Orientation.signs 8 0xa482823032a1327080953154534270619041327082a943a898546052a3427061327085a943a89276217676a5a175a964985492545062a75260527061a32185a6))).map Grid.toRows)
private def box36647_14_gram594_run8 : Option (Grid 11) := box36647_14_gram594_run8Rows.map Grid.ofRows
private theorem box36647_14_gram594_run8_eq : (box36647_14_gram594_run0.bind (run row36647Orientation.signs 8 0xa482823032a1327080953154534270619041327082a943a898546052a3427061327085a943a89276217676a5a175a964985492545062a75260527061a32185a6)) = box36647_14_gram594_run8 := by decide +kernel

private def box36647_14_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram594_run8.bind (run row36647Orientation.signs 8 0xa482823032a1327080953154534270619041327082a943a898546052a3427061327085a943a89276217676a5a175a964))).map Grid.toRows)
private def box36647_14_gram594_run16 : Option (Grid 11) := box36647_14_gram594_run16Rows.map Grid.ofRows
private theorem box36647_14_gram594_run16_eq : (box36647_14_gram594_run8.bind (run row36647Orientation.signs 8 0xa482823032a1327080953154534270619041327082a943a898546052a3427061327085a943a89276217676a5a175a964)) = box36647_14_gram594_run16 := by decide +kernel

private def box36647_14_gram594_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram594_run16.bind (run row36647Orientation.signs 8 0xa482823032a1327080953154534270619041327082a943a898546052a3427061))).map Grid.toRows)
private def box36647_14_gram594_run24 : Option (Grid 11) := box36647_14_gram594_run24Rows.map Grid.ofRows
private theorem box36647_14_gram594_run24_eq : (box36647_14_gram594_run16.bind (run row36647Orientation.signs 8 0xa482823032a1327080953154534270619041327082a943a898546052a3427061)) = box36647_14_gram594_run24 := by decide +kernel

private def box36647_14_gram594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram594_run24.bind (run row36647Orientation.signs 8 0xa482823032a132708095315453427061))).map Grid.toRows)
private def box36647_14_gram594_run32 : Option (Grid 11) := box36647_14_gram594_run32Rows.map Grid.ofRows
private theorem box36647_14_gram594_run32_eq : (box36647_14_gram594_run24.bind (run row36647Orientation.signs 8 0xa482823032a132708095315453427061)) = box36647_14_gram594_run32 := by decide +kernel

private theorem box36647_14_gram594_run : box36647_14_gram593_left.bind (run row36647Orientation.signs 40 0xa482823032a1327080953154534270619041327082a943a898546052a3427061327085a943a89276217676a5a175a964985492545062a75260527061a32185a682a631762176a765a465a26542657165) = box36647_14_gram594_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0xa482823032a1327080953154534270619041327082a943a898546052a3427061327085a943a89276217676a5a175a964985492545062a75260527061a32185a682a631762176a765a465a26542657165 box36647_14_gram594_run0_eq (run_from_eq row36647Orientation.signs 8 24 0xa482823032a1327080953154534270619041327082a943a898546052a3427061327085a943a89276217676a5a175a964985492545062a75260527061a32185a6 box36647_14_gram594_run8_eq (run_from_eq row36647Orientation.signs 8 16 0xa482823032a1327080953154534270619041327082a943a898546052a3427061327085a943a89276217676a5a175a964 box36647_14_gram594_run16_eq (run_from_eq row36647Orientation.signs 8 8 0xa482823032a1327080953154534270619041327082a943a898546052a3427061 box36647_14_gram594_run24_eq (box36647_14_gram594_run32_eq))))

def box36647_14_gram594 : Tree 11 := .close 40 0xa482823032a1327080953154534270619041327082a943a898546052a3427061327085a943a89276217676a5a175a964985492545062a75260527061a32185a682a631762176a765a465a26542657165
private theorem box36647_14_gram594_checked : box36647_14_gram594.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram593_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram594_run (by decide +kernel)

private def box36647_14_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram593_right.bind (run row36647Orientation.signs 8 0xa0988095a96498549054a0838073a372a07290725072a75287427041a321327085a982a985a682a692763176507672a5a765a4657465a26542657165956476526052))).map Grid.toRows)
private def box36647_14_gram595_run0 : Option (Grid 11) := box36647_14_gram595_run0Rows.map Grid.ofRows
private theorem box36647_14_gram595_run0_eq : (box36647_14_gram593_right.bind (run row36647Orientation.signs 8 0xa0988095a96498549054a0838073a372a07290725072a75287427041a321327085a982a985a682a692763176507672a5a765a4657465a26542657165956476526052)) = box36647_14_gram595_run0 := by decide +kernel

private def box36647_14_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram595_run0.bind (run row36647Orientation.signs 8 0xa0988095a96498549054a0838073a372a07290725072a75287427041a321327085a982a985a682a692763176507672a5a765))).map Grid.toRows)
private def box36647_14_gram595_run8 : Option (Grid 11) := box36647_14_gram595_run8Rows.map Grid.ofRows
private theorem box36647_14_gram595_run8_eq : (box36647_14_gram595_run0.bind (run row36647Orientation.signs 8 0xa0988095a96498549054a0838073a372a07290725072a75287427041a321327085a982a985a682a692763176507672a5a765)) = box36647_14_gram595_run8 := by decide +kernel

private def box36647_14_gram595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram595_run8.bind (run row36647Orientation.signs 8 0xa0988095a96498549054a0838073a372a07290725072a75287427041a321327085a9))).map Grid.toRows)
private def box36647_14_gram595_run16 : Option (Grid 11) := box36647_14_gram595_run16Rows.map Grid.ofRows
private theorem box36647_14_gram595_run16_eq : (box36647_14_gram595_run8.bind (run row36647Orientation.signs 8 0xa0988095a96498549054a0838073a372a07290725072a75287427041a321327085a9)) = box36647_14_gram595_run16 := by decide +kernel

private def box36647_14_gram595_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram595_run16.bind (run row36647Orientation.signs 8 0xa0988095a96498549054a0838073a372a072))).map Grid.toRows)
private def box36647_14_gram595_run24 : Option (Grid 11) := box36647_14_gram595_run24Rows.map Grid.ofRows
private theorem box36647_14_gram595_run24_eq : (box36647_14_gram595_run16.bind (run row36647Orientation.signs 8 0xa0988095a96498549054a0838073a372a072)) = box36647_14_gram595_run24 := by decide +kernel

private def box36647_14_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram595_run24.bind (run row36647Orientation.signs 1 0xa098))).map Grid.toRows)
private def box36647_14_gram595_run32 : Option (Grid 11) := box36647_14_gram595_run32Rows.map Grid.ofRows
private theorem box36647_14_gram595_run32_eq : (box36647_14_gram595_run24.bind (run row36647Orientation.signs 1 0xa098)) = box36647_14_gram595_run32 := by decide +kernel

private theorem box36647_14_gram595_run : box36647_14_gram593_right.bind (run row36647Orientation.signs 33 0xa0988095a96498549054a0838073a372a07290725072a75287427041a321327085a982a985a682a692763176507672a5a765a4657465a26542657165956476526052) = box36647_14_gram595_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa0988095a96498549054a0838073a372a07290725072a75287427041a321327085a982a985a682a692763176507672a5a765a4657465a26542657165956476526052 box36647_14_gram595_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa0988095a96498549054a0838073a372a07290725072a75287427041a321327085a982a985a682a692763176507672a5a765 box36647_14_gram595_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa0988095a96498549054a0838073a372a07290725072a75287427041a321327085a9 box36647_14_gram595_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa0988095a96498549054a0838073a372a072 box36647_14_gram595_run24_eq (box36647_14_gram595_run32_eq))))

def box36647_14_gram595 : Tree 11 := .close 33 0xa0988095a96498549054a0838073a372a07290725072a75287427041a321327085a982a985a682a692763176507672a5a765a4657465a26542657165956476526052
private theorem box36647_14_gram595_checked : box36647_14_gram595.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram593_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram595_run (by decide +kernel)

def box36647_14_gram593 : Tree 11 := .split 18 0x637240513270427676a56194a96491545062a7527041a265716586946594986495646154 5 6 (187630473481534) box36647_14_gram594 box36647_14_gram595
private theorem box36647_14_gram593_checked : box36647_14_gram593.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram592_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram593_run box36647_14_gram593_left_eq box36647_14_gram593_right_eq box36647_14_gram594_checked box36647_14_gram595_checked

private def box36647_14_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram592_right.bind (run row36647Orientation.signs 6 0x6194a9649154427698649564))).map Grid.toRows)
private def box36647_14_gram596_run0 : Option (Grid 11) := box36647_14_gram596_run0Rows.map Grid.ofRows
private theorem box36647_14_gram596_run0_eq : (box36647_14_gram592_right.bind (run row36647Orientation.signs 6 0x6194a9649154427698649564)) = box36647_14_gram596_run0 := by decide +kernel

private theorem box36647_14_gram596_run : box36647_14_gram592_right.bind (run row36647Orientation.signs 6 0x6194a9649154427698649564) = box36647_14_gram596_run0 :=
  box36647_14_gram596_run0_eq

private def box36647_14_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram596_run0 0 0 5 6 (188337404563329) false).map Grid.toRows)
private def box36647_14_gram596_left : Option (Grid 11) := box36647_14_gram596_leftRows.map Grid.ofRows
private theorem box36647_14_gram596_left_eq : splitChild? row36647Orientation.signs box36647_14_gram596_run0 0 0 5 6 (188337404563329) false = box36647_14_gram596_left := by decide +kernel

private def box36647_14_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram596_run0 0 0 5 6 (188337404563329) true).map Grid.toRows)
private def box36647_14_gram596_right : Option (Grid 11) := box36647_14_gram596_rightRows.map Grid.ofRows
private theorem box36647_14_gram596_right_eq : splitChild? row36647Orientation.signs box36647_14_gram596_run0 0 0 5 6 (188337404563329) true = box36647_14_gram596_right := by decide +kernel

private def box36647_14_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram596_left.bind (run row36647Orientation.signs 8 0x85a980959854904185a985a686a4a964405182a6a465a265426550626052))).map Grid.toRows)
private def box36647_14_gram597_run0 : Option (Grid 11) := box36647_14_gram597_run0Rows.map Grid.ofRows
private theorem box36647_14_gram597_run0_eq : (box36647_14_gram596_left.bind (run row36647Orientation.signs 8 0x85a980959854904185a985a686a4a964405182a6a465a265426550626052)) = box36647_14_gram597_run0 := by decide +kernel

private def box36647_14_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram597_run0.bind (run row36647Orientation.signs 7 0x85a980959854904185a985a686a4))).map Grid.toRows)
private def box36647_14_gram597_run8 : Option (Grid 11) := box36647_14_gram597_run8Rows.map Grid.ofRows
private theorem box36647_14_gram597_run8_eq : (box36647_14_gram597_run0.bind (run row36647Orientation.signs 7 0x85a980959854904185a985a686a4)) = box36647_14_gram597_run8 := by decide +kernel

private theorem box36647_14_gram597_run : box36647_14_gram596_left.bind (run row36647Orientation.signs 15 0x85a980959854904185a985a686a4a964405182a6a465a265426550626052) = box36647_14_gram597_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x85a980959854904185a985a686a4a964405182a6a465a265426550626052 box36647_14_gram597_run0_eq (box36647_14_gram597_run8_eq)

private def box36647_14_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram597_run8 0 0 4 5 (9576976887510) false).map Grid.toRows)
private def box36647_14_gram597_left : Option (Grid 11) := box36647_14_gram597_leftRows.map Grid.ofRows
private theorem box36647_14_gram597_left_eq : splitChild? row36647Orientation.signs box36647_14_gram597_run8 0 0 4 5 (9576976887510) false = box36647_14_gram597_left := by decide +kernel

private def box36647_14_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram597_run8 0 0 4 5 (9576976887510) true).map Grid.toRows)
private def box36647_14_gram597_right : Option (Grid 11) := box36647_14_gram597_rightRows.map Grid.ofRows
private theorem box36647_14_gram597_right_eq : splitChild? row36647Orientation.signs box36647_14_gram597_run8 0 0 4 5 (9576976887510) true = box36647_14_gram597_right := by decide +kernel

private def box36647_14_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram597_left.bind (run row36647Orientation.signs 8 0x509885a68096908686a59854905450626052854286108210421085a982a98095426561949564985491548154215490545062605240525041))).map Grid.toRows)
private def box36647_14_gram598_run0 : Option (Grid 11) := box36647_14_gram598_run0Rows.map Grid.ofRows
private theorem box36647_14_gram598_run0_eq : (box36647_14_gram597_left.bind (run row36647Orientation.signs 8 0x509885a68096908686a59854905450626052854286108210421085a982a98095426561949564985491548154215490545062605240525041)) = box36647_14_gram598_run0 := by decide +kernel

private def box36647_14_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram598_run0.bind (run row36647Orientation.signs 8 0x509885a68096908686a59854905450626052854286108210421085a982a980954265619495649854))).map Grid.toRows)
private def box36647_14_gram598_run8 : Option (Grid 11) := box36647_14_gram598_run8Rows.map Grid.ofRows
private theorem box36647_14_gram598_run8_eq : (box36647_14_gram598_run0.bind (run row36647Orientation.signs 8 0x509885a68096908686a59854905450626052854286108210421085a982a980954265619495649854)) = box36647_14_gram598_run8 := by decide +kernel

private def box36647_14_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram598_run8.bind (run row36647Orientation.signs 8 0x509885a68096908686a59854905450626052854286108210))).map Grid.toRows)
private def box36647_14_gram598_run16 : Option (Grid 11) := box36647_14_gram598_run16Rows.map Grid.ofRows
private theorem box36647_14_gram598_run16_eq : (box36647_14_gram598_run8.bind (run row36647Orientation.signs 8 0x509885a68096908686a59854905450626052854286108210)) = box36647_14_gram598_run16 := by decide +kernel

private def box36647_14_gram598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram598_run16.bind (run row36647Orientation.signs 4 0x509885a680969086))).map Grid.toRows)
private def box36647_14_gram598_run24 : Option (Grid 11) := box36647_14_gram598_run24Rows.map Grid.ofRows
private theorem box36647_14_gram598_run24_eq : (box36647_14_gram598_run16.bind (run row36647Orientation.signs 4 0x509885a680969086)) = box36647_14_gram598_run24 := by decide +kernel

private theorem box36647_14_gram598_run : box36647_14_gram597_left.bind (run row36647Orientation.signs 28 0x509885a68096908686a59854905450626052854286108210421085a982a98095426561949564985491548154215490545062605240525041) = box36647_14_gram598_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x509885a68096908686a59854905450626052854286108210421085a982a98095426561949564985491548154215490545062605240525041 box36647_14_gram598_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x509885a68096908686a59854905450626052854286108210421085a982a980954265619495649854 box36647_14_gram598_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x509885a68096908686a59854905450626052854286108210 box36647_14_gram598_run16_eq (box36647_14_gram598_run24_eq)))

def box36647_14_gram598 : Tree 11 := .close 28 0x509885a68096908686a59854905450626052854286108210421085a982a98095426561949564985491548154215490545062605240525041
private theorem box36647_14_gram598_checked : box36647_14_gram598.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram597_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram598_run (by decide +kernel)

private def box36647_14_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram597_right.bind (run row36647Orientation.signs 8 0x42a882a686a4a284a4828610821082a9216581946194985491548154805450626052405242515041))).map Grid.toRows)
private def box36647_14_gram599_run0 : Option (Grid 11) := box36647_14_gram599_run0Rows.map Grid.ofRows
private theorem box36647_14_gram599_run0_eq : (box36647_14_gram597_right.bind (run row36647Orientation.signs 8 0x42a882a686a4a284a4828610821082a9216581946194985491548154805450626052405242515041)) = box36647_14_gram599_run0 := by decide +kernel

private def box36647_14_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram599_run0.bind (run row36647Orientation.signs 8 0x42a882a686a4a284a4828610821082a92165819461949854))).map Grid.toRows)
private def box36647_14_gram599_run8 : Option (Grid 11) := box36647_14_gram599_run8Rows.map Grid.ofRows
private theorem box36647_14_gram599_run8_eq : (box36647_14_gram599_run0.bind (run row36647Orientation.signs 8 0x42a882a686a4a284a4828610821082a92165819461949854)) = box36647_14_gram599_run8 := by decide +kernel

private def box36647_14_gram599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram599_run8.bind (run row36647Orientation.signs 4 0x42a882a686a4a284))).map Grid.toRows)
private def box36647_14_gram599_run16 : Option (Grid 11) := box36647_14_gram599_run16Rows.map Grid.ofRows
private theorem box36647_14_gram599_run16_eq : (box36647_14_gram599_run8.bind (run row36647Orientation.signs 4 0x42a882a686a4a284)) = box36647_14_gram599_run16 := by decide +kernel

private theorem box36647_14_gram599_run : box36647_14_gram597_right.bind (run row36647Orientation.signs 20 0x42a882a686a4a284a4828610821082a9216581946194985491548154805450626052405242515041) = box36647_14_gram599_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x42a882a686a4a284a4828610821082a9216581946194985491548154805450626052405242515041 box36647_14_gram599_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x42a882a686a4a284a4828610821082a92165819461949854 box36647_14_gram599_run8_eq (box36647_14_gram599_run16_eq))

def box36647_14_gram599 : Tree 11 := .close 20 0x42a882a686a4a284a4828610821082a9216581946194985491548154805450626052405242515041
private theorem box36647_14_gram599_checked : box36647_14_gram599.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram597_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram599_run (by decide +kernel)

def box36647_14_gram597 : Tree 11 := .split 15 0x85a980959854904185a985a686a4a964405182a6a465a265426550626052 4 5 (9576976887510) box36647_14_gram598 box36647_14_gram599
private theorem box36647_14_gram597_checked : box36647_14_gram597.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram596_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram597_run box36647_14_gram597_left_eq box36647_14_gram597_right_eq box36647_14_gram598_checked box36647_14_gram599_checked

private def box36647_14_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram596_right.bind (run row36647Orientation.signs 8 0xa482823082a7807676a586a4a7526052874232a17041327082a982a69276317672a521a5a2756175a765a4657465a265426571657065637250627652))).map Grid.toRows)
private def box36647_14_gram600_run0 : Option (Grid 11) := box36647_14_gram600_run0Rows.map Grid.ofRows
private theorem box36647_14_gram600_run0_eq : (box36647_14_gram596_right.bind (run row36647Orientation.signs 8 0xa482823082a7807676a586a4a7526052874232a17041327082a982a69276317672a521a5a2756175a765a4657465a265426571657065637250627652)) = box36647_14_gram600_run0 := by decide +kernel

private def box36647_14_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram600_run0.bind (run row36647Orientation.signs 8 0xa482823082a7807676a586a4a7526052874232a17041327082a982a69276317672a521a5a2756175a765a465))).map Grid.toRows)
private def box36647_14_gram600_run8 : Option (Grid 11) := box36647_14_gram600_run8Rows.map Grid.ofRows
private theorem box36647_14_gram600_run8_eq : (box36647_14_gram600_run0.bind (run row36647Orientation.signs 8 0xa482823082a7807676a586a4a7526052874232a17041327082a982a69276317672a521a5a2756175a765a465)) = box36647_14_gram600_run8 := by decide +kernel

private def box36647_14_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram600_run8.bind (run row36647Orientation.signs 8 0xa482823082a7807676a586a4a7526052874232a17041327082a982a6))).map Grid.toRows)
private def box36647_14_gram600_run16 : Option (Grid 11) := box36647_14_gram600_run16Rows.map Grid.ofRows
private theorem box36647_14_gram600_run16_eq : (box36647_14_gram600_run8.bind (run row36647Orientation.signs 8 0xa482823082a7807676a586a4a7526052874232a17041327082a982a6)) = box36647_14_gram600_run16 := by decide +kernel

private def box36647_14_gram600_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram600_run16.bind (run row36647Orientation.signs 6 0xa482823082a7807676a586a4))).map Grid.toRows)
private def box36647_14_gram600_run24 : Option (Grid 11) := box36647_14_gram600_run24Rows.map Grid.ofRows
private theorem box36647_14_gram600_run24_eq : (box36647_14_gram600_run16.bind (run row36647Orientation.signs 6 0xa482823082a7807676a586a4)) = box36647_14_gram600_run24 := by decide +kernel

private theorem box36647_14_gram600_run : box36647_14_gram596_right.bind (run row36647Orientation.signs 30 0xa482823082a7807676a586a4a7526052874232a17041327082a982a69276317672a521a5a2756175a765a4657465a265426571657065637250627652) = box36647_14_gram600_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0xa482823082a7807676a586a4a7526052874232a17041327082a982a69276317672a521a5a2756175a765a4657465a265426571657065637250627652 box36647_14_gram600_run0_eq (run_from_eq row36647Orientation.signs 8 14 0xa482823082a7807676a586a4a7526052874232a17041327082a982a69276317672a521a5a2756175a765a465 box36647_14_gram600_run8_eq (run_from_eq row36647Orientation.signs 8 6 0xa482823082a7807676a586a4a7526052874232a17041327082a982a6 box36647_14_gram600_run16_eq (box36647_14_gram600_run24_eq)))

def box36647_14_gram600 : Tree 11 := .close 30 0xa482823082a7807676a586a4a7526052874232a17041327082a982a69276317672a521a5a2756175a765a4657465a265426571657065637250627652
private theorem box36647_14_gram600_checked : box36647_14_gram600.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram596_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram600_run (by decide +kernel)

def box36647_14_gram596 : Tree 11 := .split 6 0x6194a9649154427698649564 5 6 (188337404563329) box36647_14_gram597 box36647_14_gram600
private theorem box36647_14_gram596_checked : box36647_14_gram596.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram592_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram596_run box36647_14_gram596_left_eq box36647_14_gram596_right_eq box36647_14_gram597_checked box36647_14_gram600_checked

def box36647_14_gram592 : Tree 11 := .split 5 0xa0626052a45174515041 4 6 (-163680793849423) box36647_14_gram593 box36647_14_gram596
private theorem box36647_14_gram592_checked : box36647_14_gram592.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram591_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram592_run box36647_14_gram592_left_eq box36647_14_gram592_right_eq box36647_14_gram593_checked box36647_14_gram596_checked

private def box36647_14_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram591_right.bind (run row36647Orientation.signs 8 0x40515062605291545062605242767495746595648154a062506260525041))).map Grid.toRows)
private def box36647_14_gram601_run0 : Option (Grid 11) := box36647_14_gram601_run0Rows.map Grid.ofRows
private theorem box36647_14_gram601_run0_eq : (box36647_14_gram591_right.bind (run row36647Orientation.signs 8 0x40515062605291545062605242767495746595648154a062506260525041)) = box36647_14_gram601_run0 := by decide +kernel

private def box36647_14_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram601_run0.bind (run row36647Orientation.signs 7 0x4051506260529154506260524276))).map Grid.toRows)
private def box36647_14_gram601_run8 : Option (Grid 11) := box36647_14_gram601_run8Rows.map Grid.ofRows
private theorem box36647_14_gram601_run8_eq : (box36647_14_gram601_run0.bind (run row36647Orientation.signs 7 0x4051506260529154506260524276)) = box36647_14_gram601_run8 := by decide +kernel

private theorem box36647_14_gram601_run : box36647_14_gram591_right.bind (run row36647Orientation.signs 15 0x40515062605291545062605242767495746595648154a062506260525041) = box36647_14_gram601_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x40515062605291545062605242767495746595648154a062506260525041 box36647_14_gram601_run0_eq (box36647_14_gram601_run8_eq)

private def box36647_14_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram601_run8 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram601_left : Option (Grid 11) := box36647_14_gram601_leftRows.map Grid.ofRows
private theorem box36647_14_gram601_left_eq : splitChild? row36647Orientation.signs box36647_14_gram601_run8 0 0 4 6 (-163680793849423) false = box36647_14_gram601_left := by decide +kernel

private def box36647_14_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram601_run8 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram601_right : Option (Grid 11) := box36647_14_gram601_rightRows.map Grid.ofRows
private theorem box36647_14_gram601_right_eq : splitChild? row36647Orientation.signs box36647_14_gram601_run8 0 0 4 6 (-163680793849423) true = box36647_14_gram601_right := by decide +kernel

private def box36647_14_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram601_left.bind (run row36647Orientation.signs 8 0x6194915442512176869465946194a96498649564))).map Grid.toRows)
private def box36647_14_gram602_run0 : Option (Grid 11) := box36647_14_gram602_run0Rows.map Grid.ofRows
private theorem box36647_14_gram602_run0_eq : (box36647_14_gram601_left.bind (run row36647Orientation.signs 8 0x6194915442512176869465946194a96498649564)) = box36647_14_gram602_run0 := by decide +kernel

private def box36647_14_gram602_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram602_run0.bind (run row36647Orientation.signs 2 0x61949154))).map Grid.toRows)
private def box36647_14_gram602_run8 : Option (Grid 11) := box36647_14_gram602_run8Rows.map Grid.ofRows
private theorem box36647_14_gram602_run8_eq : (box36647_14_gram602_run0.bind (run row36647Orientation.signs 2 0x61949154)) = box36647_14_gram602_run8 := by decide +kernel

private theorem box36647_14_gram602_run : box36647_14_gram601_left.bind (run row36647Orientation.signs 10 0x6194915442512176869465946194a96498649564) = box36647_14_gram602_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6194915442512176869465946194a96498649564 box36647_14_gram602_run0_eq (box36647_14_gram602_run8_eq)

private def box36647_14_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram602_run8 0 0 5 6 (186573406075620) false).map Grid.toRows)
private def box36647_14_gram602_left : Option (Grid 11) := box36647_14_gram602_leftRows.map Grid.ofRows
private theorem box36647_14_gram602_left_eq : splitChild? row36647Orientation.signs box36647_14_gram602_run8 0 0 5 6 (186573406075620) false = box36647_14_gram602_left := by decide +kernel

private def box36647_14_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram602_run8 0 0 5 6 (186573406075620) true).map Grid.toRows)
private def box36647_14_gram602_right : Option (Grid 11) := box36647_14_gram602_rightRows.map Grid.ofRows
private theorem box36647_14_gram602_right_eq : splitChild? row36647Orientation.signs box36647_14_gram602_run8 0 0 5 6 (186573406075620) true = box36647_14_gram602_right := by decide +kernel

private def box36647_14_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram602_left.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243a88095a342905182a943a8429698549254a321327085a94296317698549254637276a5a175a964a752704185a682a6a765a465a265716521656154))).map Grid.toRows)
private def box36647_14_gram603_run0 : Option (Grid 11) := box36647_14_gram603_run0Rows.map Grid.ofRows
private theorem box36647_14_gram603_run0_eq : (box36647_14_gram602_left.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243a88095a342905182a943a8429698549254a321327085a94296317698549254637276a5a175a964a752704185a682a6a765a465a265716521656154)) = box36647_14_gram603_run0 := by decide +kernel

private def box36647_14_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram603_run0.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243a88095a342905182a943a8429698549254a321327085a94296317698549254637276a5a175a964a7527041))).map Grid.toRows)
private def box36647_14_gram603_run8 : Option (Grid 11) := box36647_14_gram603_run8Rows.map Grid.ofRows
private theorem box36647_14_gram603_run8_eq : (box36647_14_gram603_run0.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243a88095a342905182a943a8429698549254a321327085a94296317698549254637276a5a175a964a7527041)) = box36647_14_gram603_run8 := by decide +kernel

private def box36647_14_gram603_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram603_run8.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243a88095a342905182a943a8429698549254a321327085a942963176))).map Grid.toRows)
private def box36647_14_gram603_run16 : Option (Grid 11) := box36647_14_gram603_run16Rows.map Grid.ofRows
private theorem box36647_14_gram603_run16_eq : (box36647_14_gram603_run8.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243a88095a342905182a943a8429698549254a321327085a942963176)) = box36647_14_gram603_run16 := by decide +kernel

private def box36647_14_gram603_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram603_run16.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243a88095a342905182a943a8))).map Grid.toRows)
private def box36647_14_gram603_run24 : Option (Grid 11) := box36647_14_gram603_run24Rows.map Grid.ofRows
private theorem box36647_14_gram603_run24_eq : (box36647_14_gram603_run16.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243a88095a342905182a943a8)) = box36647_14_gram603_run24 := by decide +kernel

private def box36647_14_gram603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram603_run24.bind (run row36647Orientation.signs 4 0xa482823032545341))).map Grid.toRows)
private def box36647_14_gram603_run32 : Option (Grid 11) := box36647_14_gram603_run32Rows.map Grid.ofRows
private theorem box36647_14_gram603_run32_eq : (box36647_14_gram603_run24.bind (run row36647Orientation.signs 4 0xa482823032545341)) = box36647_14_gram603_run32 := by decide +kernel

private theorem box36647_14_gram603_run : box36647_14_gram602_left.bind (run row36647Orientation.signs 36 0xa48282303254534143a8a34243a88095a342905182a943a8429698549254a321327085a94296317698549254637276a5a175a964a752704185a682a6a765a465a265716521656154) = box36647_14_gram603_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa48282303254534143a8a34243a88095a342905182a943a8429698549254a321327085a94296317698549254637276a5a175a964a752704185a682a6a765a465a265716521656154 box36647_14_gram603_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa48282303254534143a8a34243a88095a342905182a943a8429698549254a321327085a94296317698549254637276a5a175a964a7527041 box36647_14_gram603_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa48282303254534143a8a34243a88095a342905182a943a8429698549254a321327085a942963176 box36647_14_gram603_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa48282303254534143a8a34243a88095a342905182a943a8 box36647_14_gram603_run24_eq (box36647_14_gram603_run32_eq))))

def box36647_14_gram603 : Tree 11 := .close 36 0xa48282303254534143a8a34243a88095a342905182a943a8429698549254a321327085a94296317698549254637276a5a175a964a752704185a682a6a765a465a265716521656154
private theorem box36647_14_gram603_checked : box36647_14_gram603.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram602_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram603_run (by decide +kernel)

private def box36647_14_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram602_right.bind (run row36647Orientation.signs 8 0x721070a880a7a0838073a372a072a752874232a17041a321327082a9319782a6749672a57695a7657465a265716598649564))).map Grid.toRows)
private def box36647_14_gram604_run0 : Option (Grid 11) := box36647_14_gram604_run0Rows.map Grid.ofRows
private theorem box36647_14_gram604_run0_eq : (box36647_14_gram602_right.bind (run row36647Orientation.signs 8 0x721070a880a7a0838073a372a072a752874232a17041a321327082a9319782a6749672a57695a7657465a265716598649564)) = box36647_14_gram604_run0 := by decide +kernel

private def box36647_14_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram604_run0.bind (run row36647Orientation.signs 8 0x721070a880a7a0838073a372a072a752874232a17041a321327082a9319782a67496))).map Grid.toRows)
private def box36647_14_gram604_run8 : Option (Grid 11) := box36647_14_gram604_run8Rows.map Grid.ofRows
private theorem box36647_14_gram604_run8_eq : (box36647_14_gram604_run0.bind (run row36647Orientation.signs 8 0x721070a880a7a0838073a372a072a752874232a17041a321327082a9319782a67496)) = box36647_14_gram604_run8 := by decide +kernel

private def box36647_14_gram604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram604_run8.bind (run row36647Orientation.signs 8 0x721070a880a7a0838073a372a072a7528742))).map Grid.toRows)
private def box36647_14_gram604_run16 : Option (Grid 11) := box36647_14_gram604_run16Rows.map Grid.ofRows
private theorem box36647_14_gram604_run16_eq : (box36647_14_gram604_run8.bind (run row36647Orientation.signs 8 0x721070a880a7a0838073a372a072a7528742)) = box36647_14_gram604_run16 := by decide +kernel

private def box36647_14_gram604_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram604_run16.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_14_gram604_run24 : Option (Grid 11) := box36647_14_gram604_run24Rows.map Grid.ofRows
private theorem box36647_14_gram604_run24_eq : (box36647_14_gram604_run16.bind (run row36647Orientation.signs 1 0x7210)) = box36647_14_gram604_run24 := by decide +kernel

private theorem box36647_14_gram604_run : box36647_14_gram602_right.bind (run row36647Orientation.signs 25 0x721070a880a7a0838073a372a072a752874232a17041a321327082a9319782a6749672a57695a7657465a265716598649564) = box36647_14_gram604_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x721070a880a7a0838073a372a072a752874232a17041a321327082a9319782a6749672a57695a7657465a265716598649564 box36647_14_gram604_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x721070a880a7a0838073a372a072a752874232a17041a321327082a9319782a67496 box36647_14_gram604_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x721070a880a7a0838073a372a072a7528742 box36647_14_gram604_run16_eq (box36647_14_gram604_run24_eq)))

def box36647_14_gram604 : Tree 11 := .close 25 0x721070a880a7a0838073a372a072a752874232a17041a321327082a9319782a6749672a57695a7657465a265716598649564
private theorem box36647_14_gram604_checked : box36647_14_gram604.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram602_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram604_run (by decide +kernel)

def box36647_14_gram602 : Tree 11 := .split 10 0x6194915442512176869465946194a96498649564 5 6 (186573406075620) box36647_14_gram603 box36647_14_gram604
private theorem box36647_14_gram602_checked : box36647_14_gram602.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram601_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram602_run box36647_14_gram602_left_eq box36647_14_gram602_right_eq box36647_14_gram603_checked box36647_14_gram604_checked

private def box36647_14_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram601_right.bind (run row36647Orientation.signs 8 0x823092546372704142966194a964925491547154425121767495a46561949564))).map Grid.toRows)
private def box36647_14_gram605_run0 : Option (Grid 11) := box36647_14_gram605_run0Rows.map Grid.ofRows
private theorem box36647_14_gram605_run0_eq : (box36647_14_gram601_right.bind (run row36647Orientation.signs 8 0x823092546372704142966194a964925491547154425121767495a46561949564)) = box36647_14_gram605_run0 := by decide +kernel

private def box36647_14_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram605_run0.bind (run row36647Orientation.signs 8 0x823092546372704142966194a9649254))).map Grid.toRows)
private def box36647_14_gram605_run8 : Option (Grid 11) := box36647_14_gram605_run8Rows.map Grid.ofRows
private theorem box36647_14_gram605_run8_eq : (box36647_14_gram605_run0.bind (run row36647Orientation.signs 8 0x823092546372704142966194a9649254)) = box36647_14_gram605_run8 := by decide +kernel

private theorem box36647_14_gram605_run : box36647_14_gram601_right.bind (run row36647Orientation.signs 16 0x823092546372704142966194a964925491547154425121767495a46561949564) = box36647_14_gram605_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x823092546372704142966194a964925491547154425121767495a46561949564 box36647_14_gram605_run0_eq (box36647_14_gram605_run8_eq)

private def box36647_14_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram605_run8 0 0 5 6 (188337404563329) false).map Grid.toRows)
private def box36647_14_gram605_left : Option (Grid 11) := box36647_14_gram605_leftRows.map Grid.ofRows
private theorem box36647_14_gram605_left_eq : splitChild? row36647Orientation.signs box36647_14_gram605_run8 0 0 5 6 (188337404563329) false = box36647_14_gram605_left := by decide +kernel

private def box36647_14_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram605_run8 0 0 5 6 (188337404563329) true).map Grid.toRows)
private def box36647_14_gram605_right : Option (Grid 11) := box36647_14_gram605_rightRows.map Grid.ofRows
private theorem box36647_14_gram605_right_eq : splitChild? row36647Orientation.signs box36647_14_gram605_run8 0 0 5 6 (188337404563329) true = box36647_14_gram605_right := by decide +kernel

private def box36647_14_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram605_left.bind (run row36647Orientation.signs 8 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a83176a17571659864637261524051a321a02150213270317676a5a17571652154a752615282a6a765a465a26542652165))).map Grid.toRows)
private def box36647_14_gram606_run0 : Option (Grid 11) := box36647_14_gram606_run0Rows.map Grid.ofRows
private theorem box36647_14_gram606_run0_eq : (box36647_14_gram605_left.bind (run row36647Orientation.signs 8 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a83176a17571659864637261524051a321a02150213270317676a5a17571652154a752615282a6a765a465a26542652165)) = box36647_14_gram606_run0 := by decide +kernel

private def box36647_14_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram606_run0.bind (run row36647Orientation.signs 8 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a83176a17571659864637261524051a321a02150213270317676a5a17571652154))).map Grid.toRows)
private def box36647_14_gram606_run8 : Option (Grid 11) := box36647_14_gram606_run8Rows.map Grid.ofRows
private theorem box36647_14_gram606_run8_eq : (box36647_14_gram606_run0.bind (run row36647Orientation.signs 8 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a83176a17571659864637261524051a321a02150213270317676a5a17571652154)) = box36647_14_gram606_run8 := by decide +kernel

private def box36647_14_gram606_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram606_run8.bind (run row36647Orientation.signs 8 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a83176a17571659864637261524051a321))).map Grid.toRows)
private def box36647_14_gram606_run16 : Option (Grid 11) := box36647_14_gram606_run16Rows.map Grid.ofRows
private theorem box36647_14_gram606_run16_eq : (box36647_14_gram606_run8.bind (run row36647Orientation.signs 8 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a83176a17571659864637261524051a321)) = box36647_14_gram606_run16 := by decide +kernel

private def box36647_14_gram606_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram606_run16.bind (run row36647Orientation.signs 8 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a8))).map Grid.toRows)
private def box36647_14_gram606_run24 : Option (Grid 11) := box36647_14_gram606_run24Rows.map Grid.ofRows
private theorem box36647_14_gram606_run24_eq : (box36647_14_gram606_run16.bind (run row36647Orientation.signs 8 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a8)) = box36647_14_gram606_run24 := by decide +kernel

private def box36647_14_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram606_run24.bind (run row36647Orientation.signs 8 0x84a2a482a4528230a21032108254325431548054a0838043a34253425341))).map Grid.toRows)
private def box36647_14_gram606_run32 : Option (Grid 11) := box36647_14_gram606_run32Rows.map Grid.ofRows
private theorem box36647_14_gram606_run32_eq : (box36647_14_gram606_run24.bind (run row36647Orientation.signs 8 0x84a2a482a4528230a21032108254325431548054a0838043a34253425341)) = box36647_14_gram606_run32 := by decide +kernel

private def box36647_14_gram606_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram606_run32.bind (run row36647Orientation.signs 7 0x84a2a482a4528230a21032108254))).map Grid.toRows)
private def box36647_14_gram606_run40 : Option (Grid 11) := box36647_14_gram606_run40Rows.map Grid.ofRows
private theorem box36647_14_gram606_run40_eq : (box36647_14_gram606_run32.bind (run row36647Orientation.signs 7 0x84a2a482a4528230a21032108254)) = box36647_14_gram606_run40 := by decide +kernel

private theorem box36647_14_gram606_run : box36647_14_gram605_left.bind (run row36647Orientation.signs 47 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a83176a17571659864637261524051a321a02150213270317676a5a17571652154a752615282a6a765a465a26542652165) = box36647_14_gram606_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a83176a17571659864637261524051a321a02150213270317676a5a17571652154a752615282a6a765a465a26542652165 box36647_14_gram606_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a83176a17571659864637261524051a321a02150213270317676a5a17571652154 box36647_14_gram606_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a83176a17571659864637261524051a321 box36647_14_gram606_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a8 box36647_14_gram606_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x84a2a482a4528230a21032108254325431548054a0838043a34253425341 box36647_14_gram606_run32_eq (box36647_14_gram606_run40_eq)))))

def box36647_14_gram606 : Tree 11 := .close 47 0x84a2a482a4528230a21032108254325431548054a0838043a3425342534185a943a88542a342a961321082a943a83176a17571659864637261524051a321a02150213270317676a5a17571652154a752615282a6a765a465a26542652165
private theorem box36647_14_gram606_checked : box36647_14_gram606.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram605_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram606_run (by decide +kernel)

private def box36647_14_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram605_right.bind (run row36647Orientation.signs 8 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041a321327082a9319782a674964296927672a576952195a275a965a7657465a26571656194986495648654925491549562))).map Grid.toRows)
private def box36647_14_gram607_run0 : Option (Grid 11) := box36647_14_gram607_run0Rows.map Grid.ofRows
private theorem box36647_14_gram607_run0_eq : (box36647_14_gram605_right.bind (run row36647Orientation.signs 8 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041a321327082a9319782a674964296927672a576952195a275a965a7657465a26571656194986495648654925491549562)) = box36647_14_gram607_run0 := by decide +kernel

private def box36647_14_gram607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram607_run0.bind (run row36647Orientation.signs 8 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041a321327082a9319782a674964296927672a576952195a275a965a7657465a265))).map Grid.toRows)
private def box36647_14_gram607_run8 : Option (Grid 11) := box36647_14_gram607_run8Rows.map Grid.ofRows
private theorem box36647_14_gram607_run8_eq : (box36647_14_gram607_run0.bind (run row36647Orientation.signs 8 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041a321327082a9319782a674964296927672a576952195a275a965a7657465a265)) = box36647_14_gram607_run8 := by decide +kernel

private def box36647_14_gram607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram607_run8.bind (run row36647Orientation.signs 8 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041a321327082a9319782a6749642969276))).map Grid.toRows)
private def box36647_14_gram607_run16 : Option (Grid 11) := box36647_14_gram607_run16Rows.map Grid.ofRows
private theorem box36647_14_gram607_run16_eq : (box36647_14_gram607_run8.bind (run row36647Orientation.signs 8 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041a321327082a9319782a6749642969276)) = box36647_14_gram607_run16 := by decide +kernel

private def box36647_14_gram607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram607_run16.bind (run row36647Orientation.signs 8 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041))).map Grid.toRows)
private def box36647_14_gram607_run24 : Option (Grid 11) := box36647_14_gram607_run24Rows.map Grid.ofRows
private theorem box36647_14_gram607_run24_eq : (box36647_14_gram607_run16.bind (run row36647Orientation.signs 8 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041)) = box36647_14_gram607_run24 := by decide +kernel

private def box36647_14_gram607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram607_run24.bind (run row36647Orientation.signs 8 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a072))).map Grid.toRows)
private def box36647_14_gram607_run32 : Option (Grid 11) := box36647_14_gram607_run32Rows.map Grid.ofRows
private theorem box36647_14_gram607_run32_eq : (box36647_14_gram607_run24.bind (run row36647Orientation.signs 8 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a072)) = box36647_14_gram607_run32 := by decide +kernel

private def box36647_14_gram607_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram607_run32.bind (run row36647Orientation.signs 8 0x80418120821081a940a882a780a78076a175217571656194))).map Grid.toRows)
private def box36647_14_gram607_run40 : Option (Grid 11) := box36647_14_gram607_run40Rows.map Grid.ofRows
private theorem box36647_14_gram607_run40_eq : (box36647_14_gram607_run32.bind (run row36647Orientation.signs 8 0x80418120821081a940a882a780a78076a175217571656194)) = box36647_14_gram607_run40 := by decide +kernel

private def box36647_14_gram607_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram607_run40.bind (run row36647Orientation.signs 4 0x80418120821081a9))).map Grid.toRows)
private def box36647_14_gram607_run48 : Option (Grid 11) := box36647_14_gram607_run48Rows.map Grid.ofRows
private theorem box36647_14_gram607_run48_eq : (box36647_14_gram607_run40.bind (run row36647Orientation.signs 4 0x80418120821081a9)) = box36647_14_gram607_run48 := by decide +kernel

private theorem box36647_14_gram607_run : box36647_14_gram605_right.bind (run row36647Orientation.signs 52 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041a321327082a9319782a674964296927672a576952195a275a965a7657465a26571656194986495648654925491549562) = box36647_14_gram607_run48 :=
  run_from_eq row36647Orientation.signs 8 44 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041a321327082a9319782a674964296927672a576952195a275a965a7657465a26571656194986495648654925491549562 box36647_14_gram607_run0_eq (run_from_eq row36647Orientation.signs 8 36 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041a321327082a9319782a674964296927672a576952195a275a965a7657465a265 box36647_14_gram607_run8_eq (run_from_eq row36647Orientation.signs 8 28 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041a321327082a9319782a6749642969276 box36647_14_gram607_run16_eq (run_from_eq row36647Orientation.signs 8 20 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041 box36647_14_gram607_run24_eq (run_from_eq row36647Orientation.signs 8 12 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a072 box36647_14_gram607_run32_eq (run_from_eq row36647Orientation.signs 8 4 0x80418120821081a940a882a780a78076a175217571656194 box36647_14_gram607_run40_eq (box36647_14_gram607_run48_eq))))))

def box36647_14_gram607 : Tree 11 := .close 52 0x80418120821081a940a882a780a78076a175217571656194a96498549154a0838073a472a372a0726072a7527652a4528742854232a17041a321327082a9319782a674964296927672a576952195a275a965a7657465a26571656194986495648654925491549562
private theorem box36647_14_gram607_checked : box36647_14_gram607.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram605_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram607_run (by decide +kernel)

def box36647_14_gram605 : Tree 11 := .split 16 0x823092546372704142966194a964925491547154425121767495a46561949564 5 6 (188337404563329) box36647_14_gram606 box36647_14_gram607
private theorem box36647_14_gram605_checked : box36647_14_gram605.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram601_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram605_run box36647_14_gram605_left_eq box36647_14_gram605_right_eq box36647_14_gram606_checked box36647_14_gram607_checked

def box36647_14_gram601 : Tree 11 := .split 15 0x40515062605291545062605242767495746595648154a062506260525041 4 6 (-163680793849423) box36647_14_gram602 box36647_14_gram605
private theorem box36647_14_gram601_checked : box36647_14_gram601.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram591_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram601_run box36647_14_gram601_left_eq box36647_14_gram601_right_eq box36647_14_gram602_checked box36647_14_gram605_checked

def box36647_14_gram591 : Tree 11 := .split 4 0x429621a5a2657652 4 5 (15741129565987) box36647_14_gram592 box36647_14_gram601
theorem box36647_14_gram591_checked : box36647_14_gram591.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram565_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram591_run box36647_14_gram591_left_eq box36647_14_gram591_right_eq box36647_14_gram592_checked box36647_14_gram601_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
