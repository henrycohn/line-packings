module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

/-! # Gram checks for row 30498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram49_left.bind (run row30498Orientation.signs 6 0x215050a2a08282a576a2a072))).map Grid.toRows)
private def box30498_12_gram50_run0 : Option (Grid 12) := box30498_12_gram50_run0Rows.map Grid.ofRows
private theorem box30498_12_gram50_run0_eq : (box30498_12_gram49_left.bind (run row30498Orientation.signs 6 0x215050a2a08282a576a2a072)) = box30498_12_gram50_run0 := by decide +kernel

private theorem box30498_12_gram50_run : box30498_12_gram49_left.bind (run row30498Orientation.signs 6 0x215050a2a08282a576a2a072) = box30498_12_gram50_run0 :=
  box30498_12_gram50_run0_eq

private def box30498_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram50_run0 0 0 5 10 (70971604988718) false).map Grid.toRows)
private def box30498_12_gram50_left : Option (Grid 12) := box30498_12_gram50_leftRows.map Grid.ofRows
private theorem box30498_12_gram50_left_eq : splitChild? row30498Orientation.signs box30498_12_gram50_run0 0 0 5 10 (70971604988718) false = box30498_12_gram50_left := by decide +kernel

private def box30498_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram50_run0 0 0 5 10 (70971604988718) true).map Grid.toRows)
private def box30498_12_gram50_right : Option (Grid 12) := box30498_12_gram50_rightRows.map Grid.ofRows
private theorem box30498_12_gram50_right_eq : splitChild? row30498Orientation.signs box30498_12_gram50_run0 0 0 5 10 (70971604988718) true = box30498_12_gram50_right := by decide +kernel

private def box30498_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram50_left.bind (run row30498Orientation.signs 10 0x74a554712150712070a2b7627562b26565a250a2))).map Grid.toRows)
private def box30498_12_gram51_run0 : Option (Grid 12) := box30498_12_gram51_run0Rows.map Grid.ofRows
private theorem box30498_12_gram51_run0_eq : (box30498_12_gram50_left.bind (run row30498Orientation.signs 10 0x74a554712150712070a2b7627562b26565a250a2)) = box30498_12_gram51_run0 := by decide +kernel

private theorem box30498_12_gram51_run : box30498_12_gram50_left.bind (run row30498Orientation.signs 10 0x74a554712150712070a2b7627562b26565a250a2) = box30498_12_gram51_run0 :=
  box30498_12_gram51_run0_eq

private def box30498_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram51_run0 0 0 2 10 (-87463589881359) false).map Grid.toRows)
private def box30498_12_gram51_left : Option (Grid 12) := box30498_12_gram51_leftRows.map Grid.ofRows
private theorem box30498_12_gram51_left_eq : splitChild? row30498Orientation.signs box30498_12_gram51_run0 0 0 2 10 (-87463589881359) false = box30498_12_gram51_left := by decide +kernel

private def box30498_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram51_run0 0 0 2 10 (-87463589881359) true).map Grid.toRows)
private def box30498_12_gram51_right : Option (Grid 12) := box30498_12_gram51_rightRows.map Grid.ofRows
private theorem box30498_12_gram51_right_eq : splitChild? row30498Orientation.signs box30498_12_gram51_run0 0 0 2 10 (-87463589881359) true = box30498_12_gram51_right := by decide +kernel

private def box30498_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram51_left.bind (run row30498Orientation.signs 24 0x504154b7b49774a540a5b7959574756254714051712095b754b7b49774a5b76576a275a265a270a250a2a082a0725471))).map Grid.toRows)
private def box30498_12_gram52_run0 : Option (Grid 12) := box30498_12_gram52_run0Rows.map Grid.ofRows
private theorem box30498_12_gram52_run0_eq : (box30498_12_gram51_left.bind (run row30498Orientation.signs 24 0x504154b7b49774a540a5b7959574756254714051712095b754b7b49774a5b76576a275a265a270a250a2a082a0725471)) = box30498_12_gram52_run0 := by decide +kernel

private theorem box30498_12_gram52_run : box30498_12_gram51_left.bind (run row30498Orientation.signs 24 0x504154b7b49774a540a5b7959574756254714051712095b754b7b49774a5b76576a275a265a270a250a2a082a0725471) = box30498_12_gram52_run0 :=
  box30498_12_gram52_run0_eq

def box30498_12_gram52 : Tree 12 := .close 24 0x504154b7b49774a540a5b7959574756254714051712095b754b7b49774a5b76576a275a265a270a250a2a082a0725471
private theorem box30498_12_gram52_checked : box30498_12_gram52.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram52_run (by decide +kernel)

private def box30498_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram51_right.bind (run row30498Orientation.signs 32 0xb97595a4b794b7545471712095b7b49797a574a571a5a975b475a1b4a954a15470a2a082b76275625471712095b754b7b49774a582a5ba75a975b475b175b765b26576a275a265a270a25471))).map Grid.toRows)
private def box30498_12_gram53_run0 : Option (Grid 12) := box30498_12_gram53_run0Rows.map Grid.ofRows
private theorem box30498_12_gram53_run0_eq : (box30498_12_gram51_right.bind (run row30498Orientation.signs 32 0xb97595a4b794b7545471712095b7b49797a574a571a5a975b475a1b4a954a15470a2a082b76275625471712095b754b7b49774a582a5ba75a975b475b175b765b26576a275a265a270a25471)) = box30498_12_gram53_run0 := by decide +kernel

private def box30498_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram53_run0.bind (run row30498Orientation.signs 6 0xb97595a4b794b75454717120))).map Grid.toRows)
private def box30498_12_gram53_run32 : Option (Grid 12) := box30498_12_gram53_run32Rows.map Grid.ofRows
private theorem box30498_12_gram53_run32_eq : (box30498_12_gram53_run0.bind (run row30498Orientation.signs 6 0xb97595a4b794b75454717120)) = box30498_12_gram53_run32 := by decide +kernel

private theorem box30498_12_gram53_run : box30498_12_gram51_right.bind (run row30498Orientation.signs 38 0xb97595a4b794b7545471712095b7b49797a574a571a5a975b475a1b4a954a15470a2a082b76275625471712095b754b7b49774a582a5ba75a975b475b175b765b26576a275a265a270a25471) = box30498_12_gram53_run32 :=
  run_from_eq row30498Orientation.signs 32 6 0xb97595a4b794b7545471712095b7b49797a574a571a5a975b475a1b4a954a15470a2a082b76275625471712095b754b7b49774a582a5ba75a975b475b175b765b26576a275a265a270a25471 box30498_12_gram53_run0_eq (box30498_12_gram53_run32_eq)

def box30498_12_gram53 : Tree 12 := .close 38 0xb97595a4b794b7545471712095b7b49797a574a571a5a975b475a1b4a954a15470a2a082b76275625471712095b754b7b49774a582a5ba75a975b475b175b765b26576a275a265a270a25471
private theorem box30498_12_gram53_checked : box30498_12_gram53.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram53_run (by decide +kernel)

def box30498_12_gram51 : Tree 12 := .split 10 0x74a554712150712070a2b7627562b26565a250a2 2 10 (-87463589881359) box30498_12_gram52 box30498_12_gram53
private theorem box30498_12_gram51_checked : box30498_12_gram51.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram51_run box30498_12_gram51_left_eq box30498_12_gram51_right_eq box30498_12_gram52_checked box30498_12_gram53_checked

private def box30498_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram50_right.bind (run row30498Orientation.signs 23 0x5471712074a521a5a1545471712074a521a5a175a1545471712095b770a2a082b7627562b7a5b2a582a5b26565a2))).map Grid.toRows)
private def box30498_12_gram54_run0 : Option (Grid 12) := box30498_12_gram54_run0Rows.map Grid.ofRows
private theorem box30498_12_gram54_run0_eq : (box30498_12_gram50_right.bind (run row30498Orientation.signs 23 0x5471712074a521a5a1545471712074a521a5a175a1545471712095b770a2a082b7627562b7a5b2a582a5b26565a2)) = box30498_12_gram54_run0 := by decide +kernel

private theorem box30498_12_gram54_run : box30498_12_gram50_right.bind (run row30498Orientation.signs 23 0x5471712074a521a5a1545471712074a521a5a175a1545471712095b770a2a082b7627562b7a5b2a582a5b26565a2) = box30498_12_gram54_run0 :=
  box30498_12_gram54_run0_eq

private def box30498_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram54_run0 0 0 2 10 (-87463589881359) false).map Grid.toRows)
private def box30498_12_gram54_left : Option (Grid 12) := box30498_12_gram54_leftRows.map Grid.ofRows
private theorem box30498_12_gram54_left_eq : splitChild? row30498Orientation.signs box30498_12_gram54_run0 0 0 2 10 (-87463589881359) false = box30498_12_gram54_left := by decide +kernel

private def box30498_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram54_run0 0 0 2 10 (-87463589881359) true).map Grid.toRows)
private def box30498_12_gram54_right : Option (Grid 12) := box30498_12_gram54_rightRows.map Grid.ofRows
private theorem box30498_12_gram54_right_eq : splitChild? row30498Orientation.signs box30498_12_gram54_run0 0 0 2 10 (-87463589881359) true = box30498_12_gram54_right := by decide +kernel

private def box30498_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram54_left.bind (run row30498Orientation.signs 32 0x10a5a1b450a4547140515041b497549797a574a571a540a5b475b175a1b471b4a194a95450a2a082ba62b762756254714051712095b754b791b7b49774a582a5a975b475b175b765b26576a275a265a270a2a082a072))).map Grid.toRows)
private def box30498_12_gram55_run0 : Option (Grid 12) := box30498_12_gram55_run0Rows.map Grid.ofRows
private theorem box30498_12_gram55_run0_eq : (box30498_12_gram54_left.bind (run row30498Orientation.signs 32 0x10a5a1b450a4547140515041b497549797a574a571a540a5b475b175a1b471b4a194a95450a2a082ba62b762756254714051712095b754b791b7b49774a582a5a975b475b175b765b26576a275a265a270a2a082a072)) = box30498_12_gram55_run0 := by decide +kernel

private def box30498_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram55_run0.bind (run row30498Orientation.signs 11 0x10a5a1b450a4547140515041b497549797a574a571a5))).map Grid.toRows)
private def box30498_12_gram55_run32 : Option (Grid 12) := box30498_12_gram55_run32Rows.map Grid.ofRows
private theorem box30498_12_gram55_run32_eq : (box30498_12_gram55_run0.bind (run row30498Orientation.signs 11 0x10a5a1b450a4547140515041b497549797a574a571a5)) = box30498_12_gram55_run32 := by decide +kernel

private theorem box30498_12_gram55_run : box30498_12_gram54_left.bind (run row30498Orientation.signs 43 0x10a5a1b450a4547140515041b497549797a574a571a540a5b475b175a1b471b4a194a95450a2a082ba62b762756254714051712095b754b791b7b49774a582a5a975b475b175b765b26576a275a265a270a2a082a072) = box30498_12_gram55_run32 :=
  run_from_eq row30498Orientation.signs 32 11 0x10a5a1b450a4547140515041b497549797a574a571a540a5b475b175a1b471b4a194a95450a2a082ba62b762756254714051712095b754b791b7b49774a582a5a975b475b175b765b26576a275a265a270a2a082a072 box30498_12_gram55_run0_eq (box30498_12_gram55_run32_eq)

def box30498_12_gram55 : Tree 12 := .close 43 0x10a5a1b450a4547140515041b497549797a574a571a540a5b475b175a1b471b4a194a95450a2a082ba62b762756254714051712095b754b791b7b49774a582a5a975b475b175b765b26576a275a265a270a2a082a072
private theorem box30498_12_gram55_checked : box30498_12_gram55.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram55_run (by decide +kernel)

private def box30498_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram54_right.bind (run row30498Orientation.signs 32 0xa042405142a050a854b7b49774a542a540a5b79595a4a954a054807350a154714251405195b7549797a574a571a521a540a5a975b475a1b4a954a154547195b7b497549774a5ba75a975b475b175a17571b4b76275625471712095b754b7b49774a5b475b175b765b26587a276a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_12_gram56_run0 : Option (Grid 12) := box30498_12_gram56_run0Rows.map Grid.ofRows
private theorem box30498_12_gram56_run0_eq : (box30498_12_gram54_right.bind (run row30498Orientation.signs 32 0xa042405142a050a854b7b49774a542a540a5b79595a4a954a054807350a154714251405195b7549797a574a571a521a540a5a975b475a1b4a954a154547195b7b497549774a5ba75a975b475b175a17571b4b76275625471712095b754b7b49774a5b475b175b765b26587a276a275a265a270a250a2a072)) = box30498_12_gram56_run0 := by decide +kernel

private def box30498_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram56_run0.bind (run row30498Orientation.signs 28 0xa042405142a050a854b7b49774a542a540a5b79595a4a954a054807350a154714251405195b7549797a574a571a521a540a5a975b475a1b4))).map Grid.toRows)
private def box30498_12_gram56_run32 : Option (Grid 12) := box30498_12_gram56_run32Rows.map Grid.ofRows
private theorem box30498_12_gram56_run32_eq : (box30498_12_gram56_run0.bind (run row30498Orientation.signs 28 0xa042405142a050a854b7b49774a542a540a5b79595a4a954a054807350a154714251405195b7549797a574a571a521a540a5a975b475a1b4)) = box30498_12_gram56_run32 := by decide +kernel

private theorem box30498_12_gram56_run : box30498_12_gram54_right.bind (run row30498Orientation.signs 60 0xa042405142a050a854b7b49774a542a540a5b79595a4a954a054807350a154714251405195b7549797a574a571a521a540a5a975b475a1b4a954a154547195b7b497549774a5ba75a975b475b175a17571b4b76275625471712095b754b7b49774a5b475b175b765b26587a276a275a265a270a250a2a072) = box30498_12_gram56_run32 :=
  run_from_eq row30498Orientation.signs 32 28 0xa042405142a050a854b7b49774a542a540a5b79595a4a954a054807350a154714251405195b7549797a574a571a521a540a5a975b475a1b4a954a154547195b7b497549774a5ba75a975b475b175a17571b4b76275625471712095b754b7b49774a5b475b175b765b26587a276a275a265a270a250a2a072 box30498_12_gram56_run0_eq (box30498_12_gram56_run32_eq)

def box30498_12_gram56 : Tree 12 := .close 60 0xa042405142a050a854b7b49774a542a540a5b79595a4a954a054807350a154714251405195b7549797a574a571a521a540a5a975b475a1b4a954a154547195b7b497549774a5ba75a975b475b175a17571b4b76275625471712095b754b7b49774a5b475b175b765b26587a276a275a265a270a250a2a072
private theorem box30498_12_gram56_checked : box30498_12_gram56.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram56_run (by decide +kernel)

def box30498_12_gram54 : Tree 12 := .split 23 0x5471712074a521a5a1545471712074a521a5a175a1545471712095b770a2a082b7627562b7a5b2a582a5b26565a2 2 10 (-87463589881359) box30498_12_gram55 box30498_12_gram56
private theorem box30498_12_gram54_checked : box30498_12_gram54.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram54_run box30498_12_gram54_left_eq box30498_12_gram54_right_eq box30498_12_gram55_checked box30498_12_gram56_checked

def box30498_12_gram50 : Tree 12 := .split 6 0x215050a2a08282a576a2a072 5 10 (70971604988718) box30498_12_gram51 box30498_12_gram54
theorem box30498_12_gram50_checked : box30498_12_gram50.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram50_run box30498_12_gram50_left_eq box30498_12_gram50_right_eq box30498_12_gram51_checked box30498_12_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
