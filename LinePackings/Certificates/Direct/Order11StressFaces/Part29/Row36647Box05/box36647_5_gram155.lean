module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_5_gram155_run : box36647_5_gram131_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram131_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram131_right

private def box36647_5_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram131_right 0 0 5 6 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram155_left : Option (Grid 11) := box36647_5_gram155_leftRows.map Grid.ofRows
private theorem box36647_5_gram155_left_eq : splitChild? row36647Orientation.signs box36647_5_gram131_right 0 0 5 6 (171261116067000) false = box36647_5_gram155_left := by decide +kernel

private def box36647_5_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram131_right 0 0 5 6 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram155_right : Option (Grid 11) := box36647_5_gram155_rightRows.map Grid.ofRows
private theorem box36647_5_gram155_right_eq : splitChild? row36647Orientation.signs box36647_5_gram131_right 0 0 5 6 (171261116067000) true = box36647_5_gram155_right := by decide +kernel

private def box36647_5_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram155_left.bind (run row36647Orientation.signs 4 0x82a6426542a6a265))).map Grid.toRows)
private def box36647_5_gram156_run0 : Option (Grid 11) := box36647_5_gram156_run0Rows.map Grid.ofRows
private theorem box36647_5_gram156_run0_eq : (box36647_5_gram155_left.bind (run row36647Orientation.signs 4 0x82a6426542a6a265)) = box36647_5_gram156_run0 := by decide +kernel

private theorem box36647_5_gram156_run : box36647_5_gram155_left.bind (run row36647Orientation.signs 4 0x82a6426542a6a265) = box36647_5_gram156_run0 :=
  box36647_5_gram156_run0_eq

private def box36647_5_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram156_run0 0 0 4 6 (-158493211937339) false).map Grid.toRows)
private def box36647_5_gram156_left : Option (Grid 11) := box36647_5_gram156_leftRows.map Grid.ofRows
private theorem box36647_5_gram156_left_eq : splitChild? row36647Orientation.signs box36647_5_gram156_run0 0 0 4 6 (-158493211937339) false = box36647_5_gram156_left := by decide +kernel

private def box36647_5_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram156_run0 0 0 4 6 (-158493211937339) true).map Grid.toRows)
private def box36647_5_gram156_right : Option (Grid 11) := box36647_5_gram156_rightRows.map Grid.ofRows
private theorem box36647_5_gram156_right_eq : splitChild? row36647Orientation.signs box36647_5_gram156_run0 0 0 4 6 (-158493211937339) true = box36647_5_gram156_right := by decide +kernel

private def box36647_5_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram156_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a4a46586949564))).map Grid.toRows)
private def box36647_5_gram157_run0 : Option (Grid 11) := box36647_5_gram157_run0Rows.map Grid.ofRows
private theorem box36647_5_gram157_run0_eq : (box36647_5_gram156_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a686a4a46586949564)) = box36647_5_gram157_run0 := by decide +kernel

private def box36647_5_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram157_run0.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6))).map Grid.toRows)
private def box36647_5_gram157_run8 : Option (Grid 11) := box36647_5_gram157_run8Rows.map Grid.ofRows
private theorem box36647_5_gram157_run8_eq : (box36647_5_gram157_run0.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6)) = box36647_5_gram157_run8 := by decide +kernel

private theorem box36647_5_gram157_run : box36647_5_gram156_left.bind (run row36647Orientation.signs 13 0x85a6865485a6865485a6865485a6865485a686a4a46586949564) = box36647_5_gram157_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x85a6865485a6865485a6865485a6865485a686a4a46586949564 box36647_5_gram157_run0_eq (box36647_5_gram157_run8_eq)

private def box36647_5_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram157_run8 0 0 4 5 (5278362381397) false).map Grid.toRows)
private def box36647_5_gram157_left : Option (Grid 11) := box36647_5_gram157_leftRows.map Grid.ofRows
private theorem box36647_5_gram157_left_eq : splitChild? row36647Orientation.signs box36647_5_gram157_run8 0 0 4 5 (5278362381397) false = box36647_5_gram157_left := by decide +kernel

private def box36647_5_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram157_run8 0 0 4 5 (5278362381397) true).map Grid.toRows)
private def box36647_5_gram157_right : Option (Grid 11) := box36647_5_gram157_rightRows.map Grid.ofRows
private theorem box36647_5_gram157_right_eq : splitChild? row36647Orientation.signs box36647_5_gram157_run8 0 0 4 5 (5278362381397) true = box36647_5_gram157_right := by decide +kernel

private def box36647_5_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram157_left.bind (run row36647Orientation.signs 8 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a9649854865491548054506261524052a061421085a6426521658065619495648654915461542154a0526052405242515041))).map Grid.toRows)
private def box36647_5_gram158_run0 : Option (Grid 11) := box36647_5_gram158_run0Rows.map Grid.ofRows
private theorem box36647_5_gram158_run0_eq : (box36647_5_gram157_left.bind (run row36647Orientation.signs 8 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a9649854865491548054506261524052a061421085a6426521658065619495648654915461542154a0526052405242515041)) = box36647_5_gram158_run0 := by decide +kernel

private def box36647_5_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram158_run0.bind (run row36647Orientation.signs 8 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a9649854865491548054506261524052a061421085a6426521658065619495648654))).map Grid.toRows)
private def box36647_5_gram158_run8 : Option (Grid 11) := box36647_5_gram158_run8Rows.map Grid.ofRows
private theorem box36647_5_gram158_run8_eq : (box36647_5_gram158_run0.bind (run row36647Orientation.signs 8 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a9649854865491548054506261524052a061421085a6426521658065619495648654)) = box36647_5_gram158_run8 := by decide +kernel

private def box36647_5_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram158_run8.bind (run row36647Orientation.signs 8 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a9649854865491548054506261524052a061))).map Grid.toRows)
private def box36647_5_gram158_run16 : Option (Grid 11) := box36647_5_gram158_run16Rows.map Grid.ofRows
private theorem box36647_5_gram158_run16_eq : (box36647_5_gram158_run8.bind (run row36647Orientation.signs 8 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a9649854865491548054506261524052a061)) = box36647_5_gram158_run16 := by decide +kernel

private def box36647_5_gram158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram158_run16.bind (run row36647Orientation.signs 8 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a964))).map Grid.toRows)
private def box36647_5_gram158_run24 : Option (Grid 11) := box36647_5_gram158_run24Rows.map Grid.ofRows
private theorem box36647_5_gram158_run24_eq : (box36647_5_gram158_run16.bind (run row36647Orientation.signs 8 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a964)) = box36647_5_gram158_run24 := by decide +kernel

private def box36647_5_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram158_run24.bind (run row36647Orientation.signs 8 0xa210a098908686a59854854290418210))).map Grid.toRows)
private def box36647_5_gram158_run32 : Option (Grid 11) := box36647_5_gram158_run32Rows.map Grid.ofRows
private theorem box36647_5_gram158_run32_eq : (box36647_5_gram158_run24.bind (run row36647Orientation.signs 8 0xa210a098908686a59854854290418210)) = box36647_5_gram158_run32 := by decide +kernel

private theorem box36647_5_gram158_run : box36647_5_gram157_left.bind (run row36647Orientation.signs 40 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a9649854865491548054506261524052a061421085a6426521658065619495648654915461542154a0526052405242515041) = box36647_5_gram158_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a9649854865491548054506261524052a061421085a6426521658065619495648654915461542154a0526052405242515041 box36647_5_gram158_run0_eq (run_from_eq row36647Orientation.signs 8 24 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a9649854865491548054506261524052a061421085a6426521658065619495648654 box36647_5_gram158_run8_eq (run_from_eq row36647Orientation.signs 8 16 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a9649854865491548054506261524052a061 box36647_5_gram158_run16_eq (run_from_eq row36647Orientation.signs 8 8 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a964 box36647_5_gram158_run24_eq (box36647_5_gram158_run32_eq))))

def box36647_5_gram158 : Tree 11 := .close 40 0xa210a098908686a59854854290418210421082a940a885a681a68194a084a9649854865491548054506261524052a061421085a6426521658065619495648654915461542154a0526052405242515041
private theorem box36647_5_gram158_checked : box36647_5_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram157_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram158_run (by decide +kernel)

private def box36647_5_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram157_right.bind (run row36647Orientation.signs 8 0x80418120821040a88194a08491648254805440518041a021502185a681a661542154615221658694619491546452425121a64265619495649154a062))).map Grid.toRows)
private def box36647_5_gram159_run0 : Option (Grid 11) := box36647_5_gram159_run0Rows.map Grid.ofRows
private theorem box36647_5_gram159_run0_eq : (box36647_5_gram157_right.bind (run row36647Orientation.signs 8 0x80418120821040a88194a08491648254805440518041a021502185a681a661542154615221658694619491546452425121a64265619495649154a062)) = box36647_5_gram159_run0 := by decide +kernel

private def box36647_5_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram159_run0.bind (run row36647Orientation.signs 8 0x80418120821040a88194a08491648254805440518041a021502185a681a66154215461522165869461949154))).map Grid.toRows)
private def box36647_5_gram159_run8 : Option (Grid 11) := box36647_5_gram159_run8Rows.map Grid.ofRows
private theorem box36647_5_gram159_run8_eq : (box36647_5_gram159_run0.bind (run row36647Orientation.signs 8 0x80418120821040a88194a08491648254805440518041a021502185a681a66154215461522165869461949154)) = box36647_5_gram159_run8 := by decide +kernel

private def box36647_5_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram159_run8.bind (run row36647Orientation.signs 8 0x80418120821040a88194a08491648254805440518041a021502185a6))).map Grid.toRows)
private def box36647_5_gram159_run16 : Option (Grid 11) := box36647_5_gram159_run16Rows.map Grid.ofRows
private theorem box36647_5_gram159_run16_eq : (box36647_5_gram159_run8.bind (run row36647Orientation.signs 8 0x80418120821040a88194a08491648254805440518041a021502185a6)) = box36647_5_gram159_run16 := by decide +kernel

private def box36647_5_gram159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram159_run16.bind (run row36647Orientation.signs 6 0x80418120821040a88194a084))).map Grid.toRows)
private def box36647_5_gram159_run24 : Option (Grid 11) := box36647_5_gram159_run24Rows.map Grid.ofRows
private theorem box36647_5_gram159_run24_eq : (box36647_5_gram159_run16.bind (run row36647Orientation.signs 6 0x80418120821040a88194a084)) = box36647_5_gram159_run24 := by decide +kernel

private theorem box36647_5_gram159_run : box36647_5_gram157_right.bind (run row36647Orientation.signs 30 0x80418120821040a88194a08491648254805440518041a021502185a681a661542154615221658694619491546452425121a64265619495649154a062) = box36647_5_gram159_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x80418120821040a88194a08491648254805440518041a021502185a681a661542154615221658694619491546452425121a64265619495649154a062 box36647_5_gram159_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x80418120821040a88194a08491648254805440518041a021502185a681a66154215461522165869461949154 box36647_5_gram159_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x80418120821040a88194a08491648254805440518041a021502185a6 box36647_5_gram159_run16_eq (box36647_5_gram159_run24_eq)))

def box36647_5_gram159 : Tree 11 := .close 30 0x80418120821040a88194a08491648254805440518041a021502185a681a661542154615221658694619491546452425121a64265619495649154a062
private theorem box36647_5_gram159_checked : box36647_5_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram157_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram159_run (by decide +kernel)

def box36647_5_gram157 : Tree 11 := .split 13 0x85a6865485a6865485a6865485a6865485a686a4a46586949564 4 5 (5278362381397) box36647_5_gram158 box36647_5_gram159
private theorem box36647_5_gram157_checked : box36647_5_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram156_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram157_run box36647_5_gram157_left_eq box36647_5_gram157_right_eq box36647_5_gram158_checked box36647_5_gram159_checked

private def box36647_5_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram156_right.bind (run row36647Orientation.signs 8 0x916461522165615285a621a686a4619498649154615221a6a465426561949564))).map Grid.toRows)
private def box36647_5_gram160_run0 : Option (Grid 11) := box36647_5_gram160_run0Rows.map Grid.ofRows
private theorem box36647_5_gram160_run0_eq : (box36647_5_gram156_right.bind (run row36647Orientation.signs 8 0x916461522165615285a621a686a4619498649154615221a6a465426561949564)) = box36647_5_gram160_run0 := by decide +kernel

private def box36647_5_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram160_run0.bind (run row36647Orientation.signs 8 0x916461522165615285a621a686a46194))).map Grid.toRows)
private def box36647_5_gram160_run8 : Option (Grid 11) := box36647_5_gram160_run8Rows.map Grid.ofRows
private theorem box36647_5_gram160_run8_eq : (box36647_5_gram160_run0.bind (run row36647Orientation.signs 8 0x916461522165615285a621a686a46194)) = box36647_5_gram160_run8 := by decide +kernel

private theorem box36647_5_gram160_run : box36647_5_gram156_right.bind (run row36647Orientation.signs 16 0x916461522165615285a621a686a4619498649154615221a6a465426561949564) = box36647_5_gram160_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x916461522165615285a621a686a4619498649154615221a6a465426561949564 box36647_5_gram160_run0_eq (box36647_5_gram160_run8_eq)

private def box36647_5_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram160_run8 0 0 4 5 (5278362381397) false).map Grid.toRows)
private def box36647_5_gram160_left : Option (Grid 11) := box36647_5_gram160_leftRows.map Grid.ofRows
private theorem box36647_5_gram160_left_eq : splitChild? row36647Orientation.signs box36647_5_gram160_run8 0 0 4 5 (5278362381397) false = box36647_5_gram160_left := by decide +kernel

private def box36647_5_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram160_run8 0 0 4 5 (5278362381397) true).map Grid.toRows)
private def box36647_5_gram160_right : Option (Grid 11) := box36647_5_gram160_rightRows.map Grid.ofRows
private theorem box36647_5_gram160_right_eq : splitChild? row36647Orientation.signs box36647_5_gram160_run8 0 0 4 5 (5278362381397) true = box36647_5_gram160_right := by decide +kernel

private def box36647_5_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram160_left.bind (run row36647Orientation.signs 8 0xa210a098a08498549054504290418560421085a940a8809686a4a964985460525042a06190414210a46542659564a06250626052405242515041))).map Grid.toRows)
private def box36647_5_gram161_run0 : Option (Grid 11) := box36647_5_gram161_run0Rows.map Grid.ofRows
private theorem box36647_5_gram161_run0_eq : (box36647_5_gram160_left.bind (run row36647Orientation.signs 8 0xa210a098a08498549054504290418560421085a940a8809686a4a964985460525042a06190414210a46542659564a06250626052405242515041)) = box36647_5_gram161_run0 := by decide +kernel

private def box36647_5_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram161_run0.bind (run row36647Orientation.signs 8 0xa210a098a08498549054504290418560421085a940a8809686a4a964985460525042a06190414210a465))).map Grid.toRows)
private def box36647_5_gram161_run8 : Option (Grid 11) := box36647_5_gram161_run8Rows.map Grid.ofRows
private theorem box36647_5_gram161_run8_eq : (box36647_5_gram161_run0.bind (run row36647Orientation.signs 8 0xa210a098a08498549054504290418560421085a940a8809686a4a964985460525042a06190414210a465)) = box36647_5_gram161_run8 := by decide +kernel

private def box36647_5_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram161_run8.bind (run row36647Orientation.signs 8 0xa210a098a08498549054504290418560421085a940a8809686a4))).map Grid.toRows)
private def box36647_5_gram161_run16 : Option (Grid 11) := box36647_5_gram161_run16Rows.map Grid.ofRows
private theorem box36647_5_gram161_run16_eq : (box36647_5_gram161_run8.bind (run row36647Orientation.signs 8 0xa210a098a08498549054504290418560421085a940a8809686a4)) = box36647_5_gram161_run16 := by decide +kernel

private def box36647_5_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram161_run16.bind (run row36647Orientation.signs 5 0xa210a098a08498549054))).map Grid.toRows)
private def box36647_5_gram161_run24 : Option (Grid 11) := box36647_5_gram161_run24Rows.map Grid.ofRows
private theorem box36647_5_gram161_run24_eq : (box36647_5_gram161_run16.bind (run row36647Orientation.signs 5 0xa210a098a08498549054)) = box36647_5_gram161_run24 := by decide +kernel

private theorem box36647_5_gram161_run : box36647_5_gram160_left.bind (run row36647Orientation.signs 29 0xa210a098a08498549054504290418560421085a940a8809686a4a964985460525042a06190414210a46542659564a06250626052405242515041) = box36647_5_gram161_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa210a098a08498549054504290418560421085a940a8809686a4a964985460525042a06190414210a46542659564a06250626052405242515041 box36647_5_gram161_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa210a098a08498549054504290418560421085a940a8809686a4a964985460525042a06190414210a465 box36647_5_gram161_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa210a098a08498549054504290418560421085a940a8809686a4 box36647_5_gram161_run16_eq (box36647_5_gram161_run24_eq)))

def box36647_5_gram161 : Tree 11 := .close 29 0xa210a098a08498549054504290418560421085a940a8809686a4a964985460525042a06190414210a46542659564a06250626052405242515041
private theorem box36647_5_gram161_checked : box36647_5_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram160_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram161_run (by decide +kernel)

private def box36647_5_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram160_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_5_gram162_run0 : Option (Grid 11) := box36647_5_gram162_run0Rows.map Grid.ofRows
private theorem box36647_5_gram162_run0_eq : (box36647_5_gram160_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_5_gram162_run0 := by decide +kernel

private theorem box36647_5_gram162_run : box36647_5_gram160_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_5_gram162_run0 :=
  box36647_5_gram162_run0_eq

def box36647_5_gram162 : Tree 11 := .close 2 0x65424251
private theorem box36647_5_gram162_checked : box36647_5_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram160_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram162_run (by decide +kernel)

def box36647_5_gram160 : Tree 11 := .split 16 0x916461522165615285a621a686a4619498649154615221a6a465426561949564 4 5 (5278362381397) box36647_5_gram161 box36647_5_gram162
private theorem box36647_5_gram160_checked : box36647_5_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram156_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram160_run box36647_5_gram160_left_eq box36647_5_gram160_right_eq box36647_5_gram161_checked box36647_5_gram162_checked

def box36647_5_gram156 : Tree 11 := .split 4 0x82a6426542a6a265 4 6 (-158493211937339) box36647_5_gram157 box36647_5_gram160
private theorem box36647_5_gram156_checked : box36647_5_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram155_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram156_run box36647_5_gram156_left_eq box36647_5_gram156_right_eq box36647_5_gram157_checked box36647_5_gram160_checked

private def box36647_5_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram155_right.bind (run row36647Orientation.signs 3 0x42a6a465a265))).map Grid.toRows)
private def box36647_5_gram163_run0 : Option (Grid 11) := box36647_5_gram163_run0Rows.map Grid.ofRows
private theorem box36647_5_gram163_run0_eq : (box36647_5_gram155_right.bind (run row36647Orientation.signs 3 0x42a6a465a265)) = box36647_5_gram163_run0 := by decide +kernel

private theorem box36647_5_gram163_run : box36647_5_gram155_right.bind (run row36647Orientation.signs 3 0x42a6a465a265) = box36647_5_gram163_run0 :=
  box36647_5_gram163_run0_eq

private def box36647_5_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram163_run0 0 0 4 6 (-158493211937339) false).map Grid.toRows)
private def box36647_5_gram163_left : Option (Grid 11) := box36647_5_gram163_leftRows.map Grid.ofRows
private theorem box36647_5_gram163_left_eq : splitChild? row36647Orientation.signs box36647_5_gram163_run0 0 0 4 6 (-158493211937339) false = box36647_5_gram163_left := by decide +kernel

private def box36647_5_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram163_run0 0 0 4 6 (-158493211937339) true).map Grid.toRows)
private def box36647_5_gram163_right : Option (Grid 11) := box36647_5_gram163_rightRows.map Grid.ofRows
private theorem box36647_5_gram163_right_eq : splitChild? row36647Orientation.signs box36647_5_gram163_run0 0 0 4 6 (-158493211937339) true = box36647_5_gram163_right := by decide +kernel

private def box36647_5_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram163_left.bind (run row36647Orientation.signs 5 0x85a682a6869498649564))).map Grid.toRows)
private def box36647_5_gram164_run0 : Option (Grid 11) := box36647_5_gram164_run0Rows.map Grid.ofRows
private theorem box36647_5_gram164_run0_eq : (box36647_5_gram163_left.bind (run row36647Orientation.signs 5 0x85a682a6869498649564)) = box36647_5_gram164_run0 := by decide +kernel

private theorem box36647_5_gram164_run : box36647_5_gram163_left.bind (run row36647Orientation.signs 5 0x85a682a6869498649564) = box36647_5_gram164_run0 :=
  box36647_5_gram164_run0_eq

private def box36647_5_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram164_run0 0 0 5 6 (184029020196662) false).map Grid.toRows)
private def box36647_5_gram164_left : Option (Grid 11) := box36647_5_gram164_leftRows.map Grid.ofRows
private theorem box36647_5_gram164_left_eq : splitChild? row36647Orientation.signs box36647_5_gram164_run0 0 0 5 6 (184029020196662) false = box36647_5_gram164_left := by decide +kernel

private def box36647_5_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram164_run0 0 0 5 6 (184029020196662) true).map Grid.toRows)
private def box36647_5_gram164_right : Option (Grid 11) := box36647_5_gram164_rightRows.map Grid.ofRows
private theorem box36647_5_gram164_right_eq : splitChild? row36647Orientation.signs box36647_5_gram164_run0 0 0 5 6 (184029020196662) true = box36647_5_gram164_right := by decide +kernel

private def box36647_5_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram164_left.bind (run row36647Orientation.signs 8 0x637285a676a586a4a9645062a752605243a821a5a465a265))).map Grid.toRows)
private def box36647_5_gram165_run0 : Option (Grid 11) := box36647_5_gram165_run0Rows.map Grid.ofRows
private theorem box36647_5_gram165_run0_eq : (box36647_5_gram164_left.bind (run row36647Orientation.signs 8 0x637285a676a586a4a9645062a752605243a821a5a465a265)) = box36647_5_gram165_run0 := by decide +kernel

private def box36647_5_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram165_run0.bind (run row36647Orientation.signs 4 0x637285a676a586a4))).map Grid.toRows)
private def box36647_5_gram165_run8 : Option (Grid 11) := box36647_5_gram165_run8Rows.map Grid.ofRows
private theorem box36647_5_gram165_run8_eq : (box36647_5_gram165_run0.bind (run row36647Orientation.signs 4 0x637285a676a586a4)) = box36647_5_gram165_run8 := by decide +kernel

private theorem box36647_5_gram165_run : box36647_5_gram164_left.bind (run row36647Orientation.signs 12 0x637285a676a586a4a9645062a752605243a821a5a465a265) = box36647_5_gram165_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x637285a676a586a4a9645062a752605243a821a5a465a265 box36647_5_gram165_run0_eq (box36647_5_gram165_run8_eq)

private def box36647_5_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram165_run8 0 0 4 5 (5278362381397) false).map Grid.toRows)
private def box36647_5_gram165_left : Option (Grid 11) := box36647_5_gram165_leftRows.map Grid.ofRows
private theorem box36647_5_gram165_left_eq : splitChild? row36647Orientation.signs box36647_5_gram165_run8 0 0 4 5 (5278362381397) false = box36647_5_gram165_left := by decide +kernel

private def box36647_5_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram165_run8 0 0 4 5 (5278362381397) true).map Grid.toRows)
private def box36647_5_gram165_right : Option (Grid 11) := box36647_5_gram165_rightRows.map Grid.ofRows
private theorem box36647_5_gram165_right_eq : splitChild? row36647Orientation.signs box36647_5_gram165_run8 0 0 4 5 (5278362381397) true = box36647_5_gram165_right := by decide +kernel

private def box36647_5_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram165_left.bind (run row36647Orientation.signs 8 0xa210a098a9649854215490548054a08350624052a361316085a63176a465426580656194638495648654915471546154a06260525041))).map Grid.toRows)
private def box36647_5_gram166_run0 : Option (Grid 11) := box36647_5_gram166_run0Rows.map Grid.ofRows
private theorem box36647_5_gram166_run0_eq : (box36647_5_gram165_left.bind (run row36647Orientation.signs 8 0xa210a098a9649854215490548054a08350624052a361316085a63176a465426580656194638495648654915471546154a06260525041)) = box36647_5_gram166_run0 := by decide +kernel

private def box36647_5_gram166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram166_run0.bind (run row36647Orientation.signs 8 0xa210a098a9649854215490548054a08350624052a361316085a63176a4654265806561946384))).map Grid.toRows)
private def box36647_5_gram166_run8 : Option (Grid 11) := box36647_5_gram166_run8Rows.map Grid.ofRows
private theorem box36647_5_gram166_run8_eq : (box36647_5_gram166_run0.bind (run row36647Orientation.signs 8 0xa210a098a9649854215490548054a08350624052a361316085a63176a4654265806561946384)) = box36647_5_gram166_run8 := by decide +kernel

private def box36647_5_gram166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram166_run8.bind (run row36647Orientation.signs 8 0xa210a098a9649854215490548054a08350624052a361))).map Grid.toRows)
private def box36647_5_gram166_run16 : Option (Grid 11) := box36647_5_gram166_run16Rows.map Grid.ofRows
private theorem box36647_5_gram166_run16_eq : (box36647_5_gram166_run8.bind (run row36647Orientation.signs 8 0xa210a098a9649854215490548054a08350624052a361)) = box36647_5_gram166_run16 := by decide +kernel

private def box36647_5_gram166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram166_run16.bind (run row36647Orientation.signs 3 0xa210a098a964))).map Grid.toRows)
private def box36647_5_gram166_run24 : Option (Grid 11) := box36647_5_gram166_run24Rows.map Grid.ofRows
private theorem box36647_5_gram166_run24_eq : (box36647_5_gram166_run16.bind (run row36647Orientation.signs 3 0xa210a098a964)) = box36647_5_gram166_run24 := by decide +kernel

private theorem box36647_5_gram166_run : box36647_5_gram165_left.bind (run row36647Orientation.signs 27 0xa210a098a9649854215490548054a08350624052a361316085a63176a465426580656194638495648654915471546154a06260525041) = box36647_5_gram166_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0xa210a098a9649854215490548054a08350624052a361316085a63176a465426580656194638495648654915471546154a06260525041 box36647_5_gram166_run0_eq (run_from_eq row36647Orientation.signs 8 11 0xa210a098a9649854215490548054a08350624052a361316085a63176a4654265806561946384 box36647_5_gram166_run8_eq (run_from_eq row36647Orientation.signs 8 3 0xa210a098a9649854215490548054a08350624052a361 box36647_5_gram166_run16_eq (box36647_5_gram166_run24_eq)))

def box36647_5_gram166 : Tree 11 := .close 27 0xa210a098a9649854215490548054a08350624052a361316085a63176a465426580656194638495648654915471546154a06260525041
private theorem box36647_5_gram166_checked : box36647_5_gram166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram165_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram166_run (by decide +kernel)

private def box36647_5_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram165_right.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a342a3614051502131203210809561946384985486549154215490546152312085a9426521656194956498549154a0624251))).map Grid.toRows)
private def box36647_5_gram167_run0 : Option (Grid 11) := box36647_5_gram167_run0Rows.map Grid.ofRows
private theorem box36647_5_gram167_run0_eq : (box36647_5_gram165_right.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a342a3614051502131203210809561946384985486549154215490546152312085a9426521656194956498549154a0624251)) = box36647_5_gram167_run0 := by decide +kernel

private def box36647_5_gram167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram167_run0.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a342a3614051502131203210809561946384985486549154215490546152312085a9))).map Grid.toRows)
private def box36647_5_gram167_run8 : Option (Grid 11) := box36647_5_gram167_run8Rows.map Grid.ofRows
private theorem box36647_5_gram167_run8_eq : (box36647_5_gram167_run0.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a342a3614051502131203210809561946384985486549154215490546152312085a9)) = box36647_5_gram167_run8 := by decide +kernel

private def box36647_5_gram167_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram167_run8.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a342a3614051502131203210809561946384))).map Grid.toRows)
private def box36647_5_gram167_run16 : Option (Grid 11) := box36647_5_gram167_run16Rows.map Grid.ofRows
private theorem box36647_5_gram167_run16_eq : (box36647_5_gram167_run8.bind (run row36647Orientation.signs 8 0xa210a09890548054a083a342a3614051502131203210809561946384)) = box36647_5_gram167_run16 := by decide +kernel

private def box36647_5_gram167_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram167_run16.bind (run row36647Orientation.signs 6 0xa210a09890548054a083a342))).map Grid.toRows)
private def box36647_5_gram167_run24 : Option (Grid 11) := box36647_5_gram167_run24Rows.map Grid.ofRows
private theorem box36647_5_gram167_run24_eq : (box36647_5_gram167_run16.bind (run row36647Orientation.signs 6 0xa210a09890548054a083a342)) = box36647_5_gram167_run24 := by decide +kernel

private theorem box36647_5_gram167_run : box36647_5_gram165_right.bind (run row36647Orientation.signs 30 0xa210a09890548054a083a342a3614051502131203210809561946384985486549154215490546152312085a9426521656194956498549154a0624251) = box36647_5_gram167_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0xa210a09890548054a083a342a3614051502131203210809561946384985486549154215490546152312085a9426521656194956498549154a0624251 box36647_5_gram167_run0_eq (run_from_eq row36647Orientation.signs 8 14 0xa210a09890548054a083a342a3614051502131203210809561946384985486549154215490546152312085a9 box36647_5_gram167_run8_eq (run_from_eq row36647Orientation.signs 8 6 0xa210a09890548054a083a342a3614051502131203210809561946384 box36647_5_gram167_run16_eq (box36647_5_gram167_run24_eq)))

def box36647_5_gram167 : Tree 11 := .close 30 0xa210a09890548054a083a342a3614051502131203210809561946384985486549154215490546152312085a9426521656194956498549154a0624251
private theorem box36647_5_gram167_checked : box36647_5_gram167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram165_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram167_run (by decide +kernel)

def box36647_5_gram165 : Tree 11 := .split 12 0x637285a676a586a4a9645062a752605243a821a5a465a265 4 5 (5278362381397) box36647_5_gram166 box36647_5_gram167
private theorem box36647_5_gram165_checked : box36647_5_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram164_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram165_run box36647_5_gram165_left_eq box36647_5_gram165_right_eq box36647_5_gram166_checked box36647_5_gram167_checked

private def box36647_5_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram164_right.bind (run row36647Orientation.signs 8 0x85a921a5a9649854a465a265956450626052))).map Grid.toRows)
private def box36647_5_gram168_run0 : Option (Grid 11) := box36647_5_gram168_run0Rows.map Grid.ofRows
private theorem box36647_5_gram168_run0_eq : (box36647_5_gram164_right.bind (run row36647Orientation.signs 8 0x85a921a5a9649854a465a265956450626052)) = box36647_5_gram168_run0 := by decide +kernel

private def box36647_5_gram168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram168_run0.bind (run row36647Orientation.signs 1 0x85a9))).map Grid.toRows)
private def box36647_5_gram168_run8 : Option (Grid 11) := box36647_5_gram168_run8Rows.map Grid.ofRows
private theorem box36647_5_gram168_run8_eq : (box36647_5_gram168_run0.bind (run row36647Orientation.signs 1 0x85a9)) = box36647_5_gram168_run8 := by decide +kernel

private theorem box36647_5_gram168_run : box36647_5_gram164_right.bind (run row36647Orientation.signs 9 0x85a921a5a9649854a465a265956450626052) = box36647_5_gram168_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x85a921a5a9649854a465a265956450626052 box36647_5_gram168_run0_eq (box36647_5_gram168_run8_eq)

private def box36647_5_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram168_run8 0 0 4 5 (5278362381397) false).map Grid.toRows)
private def box36647_5_gram168_left : Option (Grid 11) := box36647_5_gram168_leftRows.map Grid.ofRows
private theorem box36647_5_gram168_left_eq : splitChild? row36647Orientation.signs box36647_5_gram168_run8 0 0 4 5 (5278362381397) false = box36647_5_gram168_left := by decide +kernel

private def box36647_5_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram168_run8 0 0 4 5 (5278362381397) true).map Grid.toRows)
private def box36647_5_gram168_right : Option (Grid 11) := box36647_5_gram168_rightRows.map Grid.ofRows
private theorem box36647_5_gram168_right_eq : splitChild? row36647Orientation.signs box36647_5_gram168_run8 0 0 4 5 (5278362381397) true = box36647_5_gram168_right := by decide +kernel

private def box36647_5_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram168_left.bind (run row36647Orientation.signs 8 0xa4828210421082a9809542658194956498549154815490545062605240515041))).map Grid.toRows)
private def box36647_5_gram169_run0 : Option (Grid 11) := box36647_5_gram169_run0Rows.map Grid.ofRows
private theorem box36647_5_gram169_run0_eq : (box36647_5_gram168_left.bind (run row36647Orientation.signs 8 0xa4828210421082a9809542658194956498549154815490545062605240515041)) = box36647_5_gram169_run0 := by decide +kernel

private def box36647_5_gram169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram169_run0.bind (run row36647Orientation.signs 8 0xa4828210421082a98095426581949564))).map Grid.toRows)
private def box36647_5_gram169_run8 : Option (Grid 11) := box36647_5_gram169_run8Rows.map Grid.ofRows
private theorem box36647_5_gram169_run8_eq : (box36647_5_gram169_run0.bind (run row36647Orientation.signs 8 0xa4828210421082a98095426581949564)) = box36647_5_gram169_run8 := by decide +kernel

private theorem box36647_5_gram169_run : box36647_5_gram168_left.bind (run row36647Orientation.signs 16 0xa4828210421082a9809542658194956498549154815490545062605240515041) = box36647_5_gram169_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0xa4828210421082a9809542658194956498549154815490545062605240515041 box36647_5_gram169_run0_eq (box36647_5_gram169_run8_eq)

def box36647_5_gram169 : Tree 11 := .close 16 0xa4828210421082a9809542658194956498549154815490545062605240515041
private theorem box36647_5_gram169_checked : box36647_5_gram169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram168_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram169_run (by decide +kernel)

private def box36647_5_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram168_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a942968195809598549254905185a942969564925491544251))).map Grid.toRows)
private def box36647_5_gram170_run0 : Option (Grid 11) := box36647_5_gram170_run0Rows.map Grid.ofRows
private theorem box36647_5_gram170_run0_eq : (box36647_5_gram168_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a942968195809598549254905185a942969564925491544251)) = box36647_5_gram170_run0 := by decide +kernel

private def box36647_5_gram170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram170_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821082a94296819580959854))).map Grid.toRows)
private def box36647_5_gram170_run8 : Option (Grid 11) := box36647_5_gram170_run8Rows.map Grid.ofRows
private theorem box36647_5_gram170_run8_eq : (box36647_5_gram170_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821082a94296819580959854)) = box36647_5_gram170_run8 := by decide +kernel

private def box36647_5_gram170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram170_run8.bind (run row36647Orientation.signs 2 0x10525042))).map Grid.toRows)
private def box36647_5_gram170_run16 : Option (Grid 11) := box36647_5_gram170_run16Rows.map Grid.ofRows
private theorem box36647_5_gram170_run16_eq : (box36647_5_gram170_run8.bind (run row36647Orientation.signs 2 0x10525042)) = box36647_5_gram170_run16 := by decide +kernel

private theorem box36647_5_gram170_run : box36647_5_gram168_right.bind (run row36647Orientation.signs 18 0x1052504240818120821082a942968195809598549254905185a942969564925491544251) = box36647_5_gram170_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x1052504240818120821082a942968195809598549254905185a942969564925491544251 box36647_5_gram170_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x1052504240818120821082a94296819580959854 box36647_5_gram170_run8_eq (box36647_5_gram170_run16_eq))

def box36647_5_gram170 : Tree 11 := .close 18 0x1052504240818120821082a942968195809598549254905185a942969564925491544251
private theorem box36647_5_gram170_checked : box36647_5_gram170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram168_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram170_run (by decide +kernel)

def box36647_5_gram168 : Tree 11 := .split 9 0x85a921a5a9649854a465a265956450626052 4 5 (5278362381397) box36647_5_gram169 box36647_5_gram170
private theorem box36647_5_gram168_checked : box36647_5_gram168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram164_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram168_run box36647_5_gram168_left_eq box36647_5_gram168_right_eq box36647_5_gram169_checked box36647_5_gram170_checked

def box36647_5_gram164 : Tree 11 := .split 5 0x85a682a6869498649564 5 6 (184029020196662) box36647_5_gram165 box36647_5_gram168
private theorem box36647_5_gram164_checked : box36647_5_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram163_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram164_run box36647_5_gram164_left_eq box36647_5_gram164_right_eq box36647_5_gram165_checked box36647_5_gram168_checked

private def box36647_5_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram163_right.bind (run row36647Orientation.signs 4 0x986482a686a4a465))).map Grid.toRows)
private def box36647_5_gram171_run0 : Option (Grid 11) := box36647_5_gram171_run0Rows.map Grid.ofRows
private theorem box36647_5_gram171_run0_eq : (box36647_5_gram163_right.bind (run row36647Orientation.signs 4 0x986482a686a4a465)) = box36647_5_gram171_run0 := by decide +kernel

private theorem box36647_5_gram171_run : box36647_5_gram163_right.bind (run row36647Orientation.signs 4 0x986482a686a4a465) = box36647_5_gram171_run0 :=
  box36647_5_gram171_run0_eq

private def box36647_5_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram171_run0 0 0 5 6 (184029020196662) false).map Grid.toRows)
private def box36647_5_gram171_left : Option (Grid 11) := box36647_5_gram171_leftRows.map Grid.ofRows
private theorem box36647_5_gram171_left_eq : splitChild? row36647Orientation.signs box36647_5_gram171_run0 0 0 5 6 (184029020196662) false = box36647_5_gram171_left := by decide +kernel

private def box36647_5_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram171_run0 0 0 5 6 (184029020196662) true).map Grid.toRows)
private def box36647_5_gram171_right : Option (Grid 11) := box36647_5_gram171_rightRows.map Grid.ofRows
private theorem box36647_5_gram171_right_eq : splitChild? row36647Orientation.signs box36647_5_gram171_run0 0 0 5 6 (184029020196662) true = box36647_5_gram171_right := by decide +kernel

private def box36647_5_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram171_left.bind (run row36647Orientation.signs 7 0x85a686a4a96421a5a465a2654265))).map Grid.toRows)
private def box36647_5_gram172_run0 : Option (Grid 11) := box36647_5_gram172_run0Rows.map Grid.ofRows
private theorem box36647_5_gram172_run0_eq : (box36647_5_gram171_left.bind (run row36647Orientation.signs 7 0x85a686a4a96421a5a465a2654265)) = box36647_5_gram172_run0 := by decide +kernel

private theorem box36647_5_gram172_run : box36647_5_gram171_left.bind (run row36647Orientation.signs 7 0x85a686a4a96421a5a465a2654265) = box36647_5_gram172_run0 :=
  box36647_5_gram172_run0_eq

private def box36647_5_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram172_run0 0 0 4 5 (5278362381397) false).map Grid.toRows)
private def box36647_5_gram172_left : Option (Grid 11) := box36647_5_gram172_leftRows.map Grid.ofRows
private theorem box36647_5_gram172_left_eq : splitChild? row36647Orientation.signs box36647_5_gram172_run0 0 0 4 5 (5278362381397) false = box36647_5_gram172_left := by decide +kernel

private def box36647_5_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram172_run0 0 0 4 5 (5278362381397) true).map Grid.toRows)
private def box36647_5_gram172_right : Option (Grid 11) := box36647_5_gram172_rightRows.map Grid.ofRows
private theorem box36647_5_gram172_right_eq : splitChild? row36647Orientation.signs box36647_5_gram172_run0 0 0 4 5 (5278362381397) true = box36647_5_gram172_right := by decide +kernel

private def box36647_5_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram172_left.bind (run row36647Orientation.signs 8 0x40959085408598549054805440525042421085a94265806595646052405242515041))).map Grid.toRows)
private def box36647_5_gram173_run0 : Option (Grid 11) := box36647_5_gram173_run0Rows.map Grid.ofRows
private theorem box36647_5_gram173_run0_eq : (box36647_5_gram172_left.bind (run row36647Orientation.signs 8 0x40959085408598549054805440525042421085a94265806595646052405242515041)) = box36647_5_gram173_run0 := by decide +kernel

private def box36647_5_gram173_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram173_run0.bind (run row36647Orientation.signs 8 0x409590854085985490548054405250424210))).map Grid.toRows)
private def box36647_5_gram173_run8 : Option (Grid 11) := box36647_5_gram173_run8Rows.map Grid.ofRows
private theorem box36647_5_gram173_run8_eq : (box36647_5_gram173_run0.bind (run row36647Orientation.signs 8 0x409590854085985490548054405250424210)) = box36647_5_gram173_run8 := by decide +kernel

private def box36647_5_gram173_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram173_run8.bind (run row36647Orientation.signs 1 0x4095))).map Grid.toRows)
private def box36647_5_gram173_run16 : Option (Grid 11) := box36647_5_gram173_run16Rows.map Grid.ofRows
private theorem box36647_5_gram173_run16_eq : (box36647_5_gram173_run8.bind (run row36647Orientation.signs 1 0x4095)) = box36647_5_gram173_run16 := by decide +kernel

private theorem box36647_5_gram173_run : box36647_5_gram172_left.bind (run row36647Orientation.signs 17 0x40959085408598549054805440525042421085a94265806595646052405242515041) = box36647_5_gram173_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x40959085408598549054805440525042421085a94265806595646052405242515041 box36647_5_gram173_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x409590854085985490548054405250424210 box36647_5_gram173_run8_eq (box36647_5_gram173_run16_eq))

def box36647_5_gram173 : Tree 11 := .close 17 0x40959085408598549054805440525042421085a94265806595646052405242515041
private theorem box36647_5_gram173_checked : box36647_5_gram173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram172_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram173_run (by decide +kernel)

private def box36647_5_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram172_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_5_gram174_run0 : Option (Grid 11) := box36647_5_gram174_run0Rows.map Grid.ofRows
private theorem box36647_5_gram174_run0_eq : (box36647_5_gram172_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_5_gram174_run0 := by decide +kernel

private theorem box36647_5_gram174_run : box36647_5_gram172_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_5_gram174_run0 :=
  box36647_5_gram174_run0_eq

def box36647_5_gram174 : Tree 11 := .close 2 0x65424251
private theorem box36647_5_gram174_checked : box36647_5_gram174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram172_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram174_run (by decide +kernel)

def box36647_5_gram172 : Tree 11 := .split 7 0x85a686a4a96421a5a465a2654265 4 5 (5278362381397) box36647_5_gram173 box36647_5_gram174
private theorem box36647_5_gram172_checked : box36647_5_gram172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram171_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram172_run box36647_5_gram172_left_eq box36647_5_gram172_right_eq box36647_5_gram173_checked box36647_5_gram174_checked

private def box36647_5_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram171_right.bind (run row36647Orientation.signs 8 0x80956384985486549054405185a976a521a586a4a964985463725062a752605243a885a67495a765a465a26542659564506276526052))).map Grid.toRows)
private def box36647_5_gram175_run0 : Option (Grid 11) := box36647_5_gram175_run0Rows.map Grid.ofRows
private theorem box36647_5_gram175_run0_eq : (box36647_5_gram171_right.bind (run row36647Orientation.signs 8 0x80956384985486549054405185a976a521a586a4a964985463725062a752605243a885a67495a765a465a26542659564506276526052)) = box36647_5_gram175_run0 := by decide +kernel

private def box36647_5_gram175_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram175_run0.bind (run row36647Orientation.signs 8 0x80956384985486549054405185a976a521a586a4a964985463725062a752605243a885a67495))).map Grid.toRows)
private def box36647_5_gram175_run8 : Option (Grid 11) := box36647_5_gram175_run8Rows.map Grid.ofRows
private theorem box36647_5_gram175_run8_eq : (box36647_5_gram175_run0.bind (run row36647Orientation.signs 8 0x80956384985486549054405185a976a521a586a4a964985463725062a752605243a885a67495)) = box36647_5_gram175_run8 := by decide +kernel

private def box36647_5_gram175_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram175_run8.bind (run row36647Orientation.signs 8 0x80956384985486549054405185a976a521a586a4a964))).map Grid.toRows)
private def box36647_5_gram175_run16 : Option (Grid 11) := box36647_5_gram175_run16Rows.map Grid.ofRows
private theorem box36647_5_gram175_run16_eq : (box36647_5_gram175_run8.bind (run row36647Orientation.signs 8 0x80956384985486549054405185a976a521a586a4a964)) = box36647_5_gram175_run16 := by decide +kernel

private def box36647_5_gram175_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram175_run16.bind (run row36647Orientation.signs 3 0x809563849854))).map Grid.toRows)
private def box36647_5_gram175_run24 : Option (Grid 11) := box36647_5_gram175_run24Rows.map Grid.ofRows
private theorem box36647_5_gram175_run24_eq : (box36647_5_gram175_run16.bind (run row36647Orientation.signs 3 0x809563849854)) = box36647_5_gram175_run24 := by decide +kernel

private theorem box36647_5_gram175_run : box36647_5_gram171_right.bind (run row36647Orientation.signs 27 0x80956384985486549054405185a976a521a586a4a964985463725062a752605243a885a67495a765a465a26542659564506276526052) = box36647_5_gram175_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x80956384985486549054405185a976a521a586a4a964985463725062a752605243a885a67495a765a465a26542659564506276526052 box36647_5_gram175_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x80956384985486549054405185a976a521a586a4a964985463725062a752605243a885a67495 box36647_5_gram175_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x80956384985486549054405185a976a521a586a4a964 box36647_5_gram175_run16_eq (box36647_5_gram175_run24_eq)))

private def box36647_5_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram175_run24 0 0 4 5 (5278362381397) false).map Grid.toRows)
private def box36647_5_gram175_left : Option (Grid 11) := box36647_5_gram175_leftRows.map Grid.ofRows
private theorem box36647_5_gram175_left_eq : splitChild? row36647Orientation.signs box36647_5_gram175_run24 0 0 4 5 (5278362381397) false = box36647_5_gram175_left := by decide +kernel

private def box36647_5_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram175_run24 0 0 4 5 (5278362381397) true).map Grid.toRows)
private def box36647_5_gram175_right : Option (Grid 11) := box36647_5_gram175_rightRows.map Grid.ofRows
private theorem box36647_5_gram175_right_eq : splitChild? row36647Orientation.signs box36647_5_gram175_run24 0 0 4 5 (5278362381397) true = box36647_5_gram175_right := by decide +kernel

private def box36647_5_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram175_left.bind (run row36647Orientation.signs 8 0x7082874287328032703232a13280327031608210421082a931768095a1756194638495649854865491548154715490547063506260524052745142515041))).map Grid.toRows)
private def box36647_5_gram176_run0 : Option (Grid 11) := box36647_5_gram176_run0Rows.map Grid.ofRows
private theorem box36647_5_gram176_run0_eq : (box36647_5_gram175_left.bind (run row36647Orientation.signs 8 0x7082874287328032703232a13280327031608210421082a931768095a1756194638495649854865491548154715490547063506260524052745142515041)) = box36647_5_gram176_run0 := by decide +kernel

private def box36647_5_gram176_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram176_run0.bind (run row36647Orientation.signs 8 0x7082874287328032703232a13280327031608210421082a931768095a17561946384956498548654915481547154))).map Grid.toRows)
private def box36647_5_gram176_run8 : Option (Grid 11) := box36647_5_gram176_run8Rows.map Grid.ofRows
private theorem box36647_5_gram176_run8_eq : (box36647_5_gram176_run0.bind (run row36647Orientation.signs 8 0x7082874287328032703232a13280327031608210421082a931768095a17561946384956498548654915481547154)) = box36647_5_gram176_run8 := by decide +kernel

private def box36647_5_gram176_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram176_run8.bind (run row36647Orientation.signs 8 0x7082874287328032703232a13280327031608210421082a931768095a175))).map Grid.toRows)
private def box36647_5_gram176_run16 : Option (Grid 11) := box36647_5_gram176_run16Rows.map Grid.ofRows
private theorem box36647_5_gram176_run16_eq : (box36647_5_gram176_run8.bind (run row36647Orientation.signs 8 0x7082874287328032703232a13280327031608210421082a931768095a175)) = box36647_5_gram176_run16 := by decide +kernel

private def box36647_5_gram176_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram176_run16.bind (run row36647Orientation.signs 7 0x7082874287328032703232a13280))).map Grid.toRows)
private def box36647_5_gram176_run24 : Option (Grid 11) := box36647_5_gram176_run24Rows.map Grid.ofRows
private theorem box36647_5_gram176_run24_eq : (box36647_5_gram176_run16.bind (run row36647Orientation.signs 7 0x7082874287328032703232a13280)) = box36647_5_gram176_run24 := by decide +kernel

private theorem box36647_5_gram176_run : box36647_5_gram175_left.bind (run row36647Orientation.signs 31 0x7082874287328032703232a13280327031608210421082a931768095a1756194638495649854865491548154715490547063506260524052745142515041) = box36647_5_gram176_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x7082874287328032703232a13280327031608210421082a931768095a1756194638495649854865491548154715490547063506260524052745142515041 box36647_5_gram176_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x7082874287328032703232a13280327031608210421082a931768095a17561946384956498548654915481547154 box36647_5_gram176_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x7082874287328032703232a13280327031608210421082a931768095a175 box36647_5_gram176_run16_eq (box36647_5_gram176_run24_eq)))

def box36647_5_gram176 : Tree 11 := .close 31 0x7082874287328032703232a13280327031608210421082a931768095a1756194638495649854865491548154715490547063506260524052745142515041
private theorem box36647_5_gram176_checked : box36647_5_gram176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram175_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram176_run (by decide +kernel)

private def box36647_5_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram175_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a981a942969276a175a9649854925472549154715480547462645250424251))).map Grid.toRows)
private def box36647_5_gram177_run0 : Option (Grid 11) := box36647_5_gram177_run0Rows.map Grid.ofRows
private theorem box36647_5_gram177_run0_eq : (box36647_5_gram175_right.bind (run row36647Orientation.signs 8 0x1052504240818120821082a981a942969276a175a9649854925472549154715480547462645250424251)) = box36647_5_gram177_run0 := by decide +kernel

private def box36647_5_gram177_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram177_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821082a981a942969276a175a96498549254))).map Grid.toRows)
private def box36647_5_gram177_run8 : Option (Grid 11) := box36647_5_gram177_run8Rows.map Grid.ofRows
private theorem box36647_5_gram177_run8_eq : (box36647_5_gram177_run0.bind (run row36647Orientation.signs 8 0x1052504240818120821082a981a942969276a175a96498549254)) = box36647_5_gram177_run8 := by decide +kernel

private def box36647_5_gram177_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram177_run8.bind (run row36647Orientation.signs 5 0x10525042408181208210))).map Grid.toRows)
private def box36647_5_gram177_run16 : Option (Grid 11) := box36647_5_gram177_run16Rows.map Grid.ofRows
private theorem box36647_5_gram177_run16_eq : (box36647_5_gram177_run8.bind (run row36647Orientation.signs 5 0x10525042408181208210)) = box36647_5_gram177_run16 := by decide +kernel

private theorem box36647_5_gram177_run : box36647_5_gram175_right.bind (run row36647Orientation.signs 21 0x1052504240818120821082a981a942969276a175a9649854925472549154715480547462645250424251) = box36647_5_gram177_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x1052504240818120821082a981a942969276a175a9649854925472549154715480547462645250424251 box36647_5_gram177_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x1052504240818120821082a981a942969276a175a96498549254 box36647_5_gram177_run8_eq (box36647_5_gram177_run16_eq))

def box36647_5_gram177 : Tree 11 := .close 21 0x1052504240818120821082a981a942969276a175a9649854925472549154715480547462645250424251
private theorem box36647_5_gram177_checked : box36647_5_gram177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram175_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram177_run (by decide +kernel)

def box36647_5_gram175 : Tree 11 := .split 27 0x80956384985486549054405185a976a521a586a4a964985463725062a752605243a885a67495a765a465a26542659564506276526052 4 5 (5278362381397) box36647_5_gram176 box36647_5_gram177
private theorem box36647_5_gram175_checked : box36647_5_gram175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram171_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram175_run box36647_5_gram175_left_eq box36647_5_gram175_right_eq box36647_5_gram176_checked box36647_5_gram177_checked

def box36647_5_gram171 : Tree 11 := .split 4 0x986482a686a4a465 5 6 (184029020196662) box36647_5_gram172 box36647_5_gram175
private theorem box36647_5_gram171_checked : box36647_5_gram171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram163_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram171_run box36647_5_gram171_left_eq box36647_5_gram171_right_eq box36647_5_gram172_checked box36647_5_gram175_checked

def box36647_5_gram163 : Tree 11 := .split 3 0x42a6a465a265 4 6 (-158493211937339) box36647_5_gram164 box36647_5_gram171
private theorem box36647_5_gram163_checked : box36647_5_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram155_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram163_run box36647_5_gram163_left_eq box36647_5_gram163_right_eq box36647_5_gram164_checked box36647_5_gram171_checked

def box36647_5_gram155 : Tree 11 := .split 0 0x0 5 6 (171261116067000) box36647_5_gram156 box36647_5_gram163
theorem box36647_5_gram155_checked : box36647_5_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram131_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram155_run box36647_5_gram155_left_eq box36647_5_gram155_right_eq box36647_5_gram156_checked box36647_5_gram163_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
