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
private def box36647_14_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram519_left.bind (run row36647Orientation.signs 4 0x42a69154a4515041))).map Grid.toRows)
private def box36647_14_gram520_run0 : Option (Grid 11) := box36647_14_gram520_run0Rows.map Grid.ofRows
private theorem box36647_14_gram520_run0_eq : (box36647_14_gram519_left.bind (run row36647Orientation.signs 4 0x42a69154a4515041)) = box36647_14_gram520_run0 := by decide +kernel

private theorem box36647_14_gram520_run : box36647_14_gram519_left.bind (run row36647Orientation.signs 4 0x42a69154a4515041) = box36647_14_gram520_run0 :=
  box36647_14_gram520_run0_eq

private def box36647_14_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram520_run0 0 0 4 6 (-188337404563329) false).map Grid.toRows)
private def box36647_14_gram520_left : Option (Grid 11) := box36647_14_gram520_leftRows.map Grid.ofRows
private theorem box36647_14_gram520_left_eq : splitChild? row36647Orientation.signs box36647_14_gram520_run0 0 0 4 6 (-188337404563329) false = box36647_14_gram520_left := by decide +kernel

private def box36647_14_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram520_run0 0 0 4 6 (-188337404563329) true).map Grid.toRows)
private def box36647_14_gram520_right : Option (Grid 11) := box36647_14_gram520_rightRows.map Grid.ofRows
private theorem box36647_14_gram520_right_eq : splitChild? row36647Orientation.signs box36647_14_gram520_run0 0 0 4 6 (-188337404563329) true = box36647_14_gram520_right := by decide +kernel

private def box36647_14_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram520_left.bind (run row36647Orientation.signs 8 0x9854904185a64051a96450626052a46586949564))).map Grid.toRows)
private def box36647_14_gram521_run0 : Option (Grid 11) := box36647_14_gram521_run0Rows.map Grid.ofRows
private theorem box36647_14_gram521_run0_eq : (box36647_14_gram520_left.bind (run row36647Orientation.signs 8 0x9854904185a64051a96450626052a46586949564)) = box36647_14_gram521_run0 := by decide +kernel

private def box36647_14_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram521_run0.bind (run row36647Orientation.signs 2 0x98549041))).map Grid.toRows)
private def box36647_14_gram521_run8 : Option (Grid 11) := box36647_14_gram521_run8Rows.map Grid.ofRows
private theorem box36647_14_gram521_run8_eq : (box36647_14_gram521_run0.bind (run row36647Orientation.signs 2 0x98549041)) = box36647_14_gram521_run8 := by decide +kernel

private theorem box36647_14_gram521_run : box36647_14_gram520_left.bind (run row36647Orientation.signs 10 0x9854904185a64051a96450626052a46586949564) = box36647_14_gram521_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x9854904185a64051a96450626052a46586949564 box36647_14_gram521_run0_eq (box36647_14_gram521_run8_eq)

private def box36647_14_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram521_run8 0 0 5 6 (163498258252306) false).map Grid.toRows)
private def box36647_14_gram521_left : Option (Grid 11) := box36647_14_gram521_leftRows.map Grid.ofRows
private theorem box36647_14_gram521_left_eq : splitChild? row36647Orientation.signs box36647_14_gram521_run8 0 0 5 6 (163498258252306) false = box36647_14_gram521_left := by decide +kernel

private def box36647_14_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram521_run8 0 0 5 6 (163498258252306) true).map Grid.toRows)
private def box36647_14_gram521_right : Option (Grid 11) := box36647_14_gram521_rightRows.map Grid.ofRows
private theorem box36647_14_gram521_right_eq : splitChild? row36647Orientation.signs box36647_14_gram521_run8 0 0 5 6 (163498258252306) true = box36647_14_gram521_right := by decide +kernel

private def box36647_14_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram521_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a680658654867250626052a061506182a943a885a6a465a26542656154))).map Grid.toRows)
private def box36647_14_gram522_run0 : Option (Grid 11) := box36647_14_gram522_run0Rows.map Grid.ofRows
private theorem box36647_14_gram522_run0_eq : (box36647_14_gram521_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a680658654867250626052a061506182a943a885a6a465a26542656154)) = box36647_14_gram522_run0 := by decide +kernel

private def box36647_14_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram522_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a680658654867250626052a061))).map Grid.toRows)
private def box36647_14_gram522_run8 : Option (Grid 11) := box36647_14_gram522_run8Rows.map Grid.ofRows
private theorem box36647_14_gram522_run8_eq : (box36647_14_gram522_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a680658654867250626052a061)) = box36647_14_gram522_run8 := by decide +kernel

private def box36647_14_gram522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram522_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_14_gram522_run16 : Option (Grid 11) := box36647_14_gram522_run16Rows.map Grid.ofRows
private theorem box36647_14_gram522_run16_eq : (box36647_14_gram522_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6)) = box36647_14_gram522_run16 := by decide +kernel

private def box36647_14_gram522_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram522_run16.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_14_gram522_run24 : Option (Grid 11) := box36647_14_gram522_run24Rows.map Grid.ofRows
private theorem box36647_14_gram522_run24_eq : (box36647_14_gram522_run16.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_14_gram522_run24 := by decide +kernel

private theorem box36647_14_gram522_run : box36647_14_gram521_left.bind (run row36647Orientation.signs 27 0x85a6865485a6865485a6865485a6865485a6865485a6865485a680658654867250626052a061506182a943a885a6a465a26542656154) = box36647_14_gram522_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x85a6865485a6865485a6865485a6865485a6865485a6865485a680658654867250626052a061506182a943a885a6a465a26542656154 box36647_14_gram522_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x85a6865485a6865485a6865485a6865485a6865485a6865485a680658654867250626052a061 box36647_14_gram522_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a6865485a6865485a6865485a6 box36647_14_gram522_run16_eq (box36647_14_gram522_run24_eq)))

private def box36647_14_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram522_run24 0 0 4 5 (9576976887510) false).map Grid.toRows)
private def box36647_14_gram522_left : Option (Grid 11) := box36647_14_gram522_leftRows.map Grid.ofRows
private theorem box36647_14_gram522_left_eq : splitChild? row36647Orientation.signs box36647_14_gram522_run24 0 0 4 5 (9576976887510) false = box36647_14_gram522_left := by decide +kernel

private def box36647_14_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram522_run24 0 0 4 5 (9576976887510) true).map Grid.toRows)
private def box36647_14_gram522_right : Option (Grid 11) := box36647_14_gram522_rightRows.map Grid.ofRows
private theorem box36647_14_gram522_right_eq : splitChild? row36647Orientation.signs box36647_14_gram522_run24 0 0 4 5 (9576976887510) true = box36647_14_gram522_right := by decide +kernel

private def box36647_14_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram522_left.bind (run row36647Orientation.signs 8 0x31828142813221a032803270821082a9a09892a6a986927676858065706550849854865481543154215490548054a0625062605240515041))).map Grid.toRows)
private def box36647_14_gram523_run0 : Option (Grid 11) := box36647_14_gram523_run0Rows.map Grid.ofRows
private theorem box36647_14_gram523_run0_eq : (box36647_14_gram522_left.bind (run row36647Orientation.signs 8 0x31828142813221a032803270821082a9a09892a6a986927676858065706550849854865481543154215490548054a0625062605240515041)) = box36647_14_gram523_run0 := by decide +kernel

private def box36647_14_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram523_run0.bind (run row36647Orientation.signs 8 0x31828142813221a032803270821082a9a09892a6a986927676858065706550849854865481543154))).map Grid.toRows)
private def box36647_14_gram523_run8 : Option (Grid 11) := box36647_14_gram523_run8Rows.map Grid.ofRows
private theorem box36647_14_gram523_run8_eq : (box36647_14_gram523_run0.bind (run row36647Orientation.signs 8 0x31828142813221a032803270821082a9a09892a6a986927676858065706550849854865481543154)) = box36647_14_gram523_run8 := by decide +kernel

private def box36647_14_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram523_run8.bind (run row36647Orientation.signs 8 0x31828142813221a032803270821082a9a09892a6a9869276))).map Grid.toRows)
private def box36647_14_gram523_run16 : Option (Grid 11) := box36647_14_gram523_run16Rows.map Grid.ofRows
private theorem box36647_14_gram523_run16_eq : (box36647_14_gram523_run8.bind (run row36647Orientation.signs 8 0x31828142813221a032803270821082a9a09892a6a9869276)) = box36647_14_gram523_run16 := by decide +kernel

private def box36647_14_gram523_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram523_run16.bind (run row36647Orientation.signs 4 0x31828142813221a0))).map Grid.toRows)
private def box36647_14_gram523_run24 : Option (Grid 11) := box36647_14_gram523_run24Rows.map Grid.ofRows
private theorem box36647_14_gram523_run24_eq : (box36647_14_gram523_run16.bind (run row36647Orientation.signs 4 0x31828142813221a0)) = box36647_14_gram523_run24 := by decide +kernel

private theorem box36647_14_gram523_run : box36647_14_gram522_left.bind (run row36647Orientation.signs 28 0x31828142813221a032803270821082a9a09892a6a986927676858065706550849854865481543154215490548054a0625062605240515041) = box36647_14_gram523_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x31828142813221a032803270821082a9a09892a6a986927676858065706550849854865481543154215490548054a0625062605240515041 box36647_14_gram523_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x31828142813221a032803270821082a9a09892a6a986927676858065706550849854865481543154 box36647_14_gram523_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x31828142813221a032803270821082a9a09892a6a9869276 box36647_14_gram523_run16_eq (box36647_14_gram523_run24_eq)))

def box36647_14_gram523 : Tree 11 := .close 28 0x31828142813221a032803270821082a9a09892a6a986927676858065706550849854865481543154215490548054a0625062605240515041
private theorem box36647_14_gram523_checked : box36647_14_gram523.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram522_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram523_run (by decide +kernel)

private def box36647_14_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram522_right.bind (run row36647Orientation.signs 8 0x6542425121a0a098a98621659854a083a342904121a6619491544382a062821082a981a621a6a98642656194956498549154815461548054))).map Grid.toRows)
private def box36647_14_gram524_run0 : Option (Grid 11) := box36647_14_gram524_run0Rows.map Grid.ofRows
private theorem box36647_14_gram524_run0_eq : (box36647_14_gram522_right.bind (run row36647Orientation.signs 8 0x6542425121a0a098a98621659854a083a342904121a6619491544382a062821082a981a621a6a98642656194956498549154815461548054)) = box36647_14_gram524_run0 := by decide +kernel

private def box36647_14_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram524_run0.bind (run row36647Orientation.signs 8 0x6542425121a0a098a98621659854a083a342904121a6619491544382a062821082a981a621a6a986))).map Grid.toRows)
private def box36647_14_gram524_run8 : Option (Grid 11) := box36647_14_gram524_run8Rows.map Grid.ofRows
private theorem box36647_14_gram524_run8_eq : (box36647_14_gram524_run0.bind (run row36647Orientation.signs 8 0x6542425121a0a098a98621659854a083a342904121a6619491544382a062821082a981a621a6a986)) = box36647_14_gram524_run8 := by decide +kernel

private def box36647_14_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram524_run8.bind (run row36647Orientation.signs 8 0x6542425121a0a098a98621659854a083a342904121a66194))).map Grid.toRows)
private def box36647_14_gram524_run16 : Option (Grid 11) := box36647_14_gram524_run16Rows.map Grid.ofRows
private theorem box36647_14_gram524_run16_eq : (box36647_14_gram524_run8.bind (run row36647Orientation.signs 8 0x6542425121a0a098a98621659854a083a342904121a66194)) = box36647_14_gram524_run16 := by decide +kernel

private def box36647_14_gram524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram524_run16.bind (run row36647Orientation.signs 4 0x6542425121a0a098))).map Grid.toRows)
private def box36647_14_gram524_run24 : Option (Grid 11) := box36647_14_gram524_run24Rows.map Grid.ofRows
private theorem box36647_14_gram524_run24_eq : (box36647_14_gram524_run16.bind (run row36647Orientation.signs 4 0x6542425121a0a098)) = box36647_14_gram524_run24 := by decide +kernel

private theorem box36647_14_gram524_run : box36647_14_gram522_right.bind (run row36647Orientation.signs 28 0x6542425121a0a098a98621659854a083a342904121a6619491544382a062821082a981a621a6a98642656194956498549154815461548054) = box36647_14_gram524_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x6542425121a0a098a98621659854a083a342904121a6619491544382a062821082a981a621a6a98642656194956498549154815461548054 box36647_14_gram524_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x6542425121a0a098a98621659854a083a342904121a6619491544382a062821082a981a621a6a986 box36647_14_gram524_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x6542425121a0a098a98621659854a083a342904121a66194 box36647_14_gram524_run16_eq (box36647_14_gram524_run24_eq)))

def box36647_14_gram524 : Tree 11 := .close 28 0x6542425121a0a098a98621659854a083a342904121a6619491544382a062821082a981a621a6a98642656194956498549154815461548054
private theorem box36647_14_gram524_checked : box36647_14_gram524.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram522_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram524_run (by decide +kernel)

def box36647_14_gram522 : Tree 11 := .split 27 0x85a6865485a6865485a6865485a6865485a6865485a6865485a680658654867250626052a061506182a943a885a6a465a26542656154 4 5 (9576976887510) box36647_14_gram523 box36647_14_gram524
private theorem box36647_14_gram522_checked : box36647_14_gram522.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram521_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram522_run box36647_14_gram522_left_eq box36647_14_gram522_right_eq box36647_14_gram523_checked box36647_14_gram524_checked

private def box36647_14_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram521_right.bind (run row36647Orientation.signs 8 0x405182a985a674964296927676a5a964985486725062a752605282a985a692a686a58095a765a4657465a2654265956450626052))).map Grid.toRows)
private def box36647_14_gram525_run0 : Option (Grid 11) := box36647_14_gram525_run0Rows.map Grid.ofRows
private theorem box36647_14_gram525_run0_eq : (box36647_14_gram521_right.bind (run row36647Orientation.signs 8 0x405182a985a674964296927676a5a964985486725062a752605282a985a692a686a58095a765a4657465a2654265956450626052)) = box36647_14_gram525_run0 := by decide +kernel

private def box36647_14_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram525_run0.bind (run row36647Orientation.signs 8 0x405182a985a674964296927676a5a964985486725062a752605282a985a692a686a58095))).map Grid.toRows)
private def box36647_14_gram525_run8 : Option (Grid 11) := box36647_14_gram525_run8Rows.map Grid.ofRows
private theorem box36647_14_gram525_run8_eq : (box36647_14_gram525_run0.bind (run row36647Orientation.signs 8 0x405182a985a674964296927676a5a964985486725062a752605282a985a692a686a58095)) = box36647_14_gram525_run8 := by decide +kernel

private def box36647_14_gram525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram525_run8.bind (run row36647Orientation.signs 8 0x405182a985a674964296927676a5a96498548672))).map Grid.toRows)
private def box36647_14_gram525_run16 : Option (Grid 11) := box36647_14_gram525_run16Rows.map Grid.ofRows
private theorem box36647_14_gram525_run16_eq : (box36647_14_gram525_run8.bind (run row36647Orientation.signs 8 0x405182a985a674964296927676a5a96498548672)) = box36647_14_gram525_run16 := by decide +kernel

private def box36647_14_gram525_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram525_run16.bind (run row36647Orientation.signs 2 0x405182a9))).map Grid.toRows)
private def box36647_14_gram525_run24 : Option (Grid 11) := box36647_14_gram525_run24Rows.map Grid.ofRows
private theorem box36647_14_gram525_run24_eq : (box36647_14_gram525_run16.bind (run row36647Orientation.signs 2 0x405182a9)) = box36647_14_gram525_run24 := by decide +kernel

private theorem box36647_14_gram525_run : box36647_14_gram521_right.bind (run row36647Orientation.signs 26 0x405182a985a674964296927676a5a964985486725062a752605282a985a692a686a58095a765a4657465a2654265956450626052) = box36647_14_gram525_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x405182a985a674964296927676a5a964985486725062a752605282a985a692a686a58095a765a4657465a2654265956450626052 box36647_14_gram525_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x405182a985a674964296927676a5a964985486725062a752605282a985a692a686a58095 box36647_14_gram525_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x405182a985a674964296927676a5a96498548672 box36647_14_gram525_run16_eq (box36647_14_gram525_run24_eq)))

private def box36647_14_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram525_run24 0 0 4 5 (9576976887510) false).map Grid.toRows)
private def box36647_14_gram525_left : Option (Grid 11) := box36647_14_gram525_leftRows.map Grid.ofRows
private theorem box36647_14_gram525_left_eq : splitChild? row36647Orientation.signs box36647_14_gram525_run24 0 0 4 5 (9576976887510) false = box36647_14_gram525_left := by decide +kernel

private def box36647_14_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram525_run24 0 0 4 5 (9576976887510) true).map Grid.toRows)
private def box36647_14_gram525_right : Option (Grid 11) := box36647_14_gram525_rightRows.map Grid.ofRows
private theorem box36647_14_gram525_right_eq : splitChild? row36647Orientation.signs box36647_14_gram525_run24 0 0 4 5 (9576976887510) true = box36647_14_gram525_right := by decide +kernel

private def box36647_14_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram525_left.bind (run row36647Orientation.signs 8 0x72a0a720a0988095a9649854a0626052a06170619041509885a6a465619495649854865476549154715490546052745140515041))).map Grid.toRows)
private def box36647_14_gram526_run0 : Option (Grid 11) := box36647_14_gram526_run0Rows.map Grid.ofRows
private theorem box36647_14_gram526_run0_eq : (box36647_14_gram525_left.bind (run row36647Orientation.signs 8 0x72a0a720a0988095a9649854a0626052a06170619041509885a6a465619495649854865476549154715490546052745140515041)) = box36647_14_gram526_run0 := by decide +kernel

private def box36647_14_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram526_run0.bind (run row36647Orientation.signs 8 0x72a0a720a0988095a9649854a0626052a06170619041509885a6a4656194956498548654))).map Grid.toRows)
private def box36647_14_gram526_run8 : Option (Grid 11) := box36647_14_gram526_run8Rows.map Grid.ofRows
private theorem box36647_14_gram526_run8_eq : (box36647_14_gram526_run0.bind (run row36647Orientation.signs 8 0x72a0a720a0988095a9649854a0626052a06170619041509885a6a4656194956498548654)) = box36647_14_gram526_run8 := by decide +kernel

private def box36647_14_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram526_run8.bind (run row36647Orientation.signs 8 0x72a0a720a0988095a9649854a0626052a0617061))).map Grid.toRows)
private def box36647_14_gram526_run16 : Option (Grid 11) := box36647_14_gram526_run16Rows.map Grid.ofRows
private theorem box36647_14_gram526_run16_eq : (box36647_14_gram526_run8.bind (run row36647Orientation.signs 8 0x72a0a720a0988095a9649854a0626052a0617061)) = box36647_14_gram526_run16 := by decide +kernel

private def box36647_14_gram526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram526_run16.bind (run row36647Orientation.signs 2 0x72a0a720))).map Grid.toRows)
private def box36647_14_gram526_run24 : Option (Grid 11) := box36647_14_gram526_run24Rows.map Grid.ofRows
private theorem box36647_14_gram526_run24_eq : (box36647_14_gram526_run16.bind (run row36647Orientation.signs 2 0x72a0a720)) = box36647_14_gram526_run24 := by decide +kernel

private theorem box36647_14_gram526_run : box36647_14_gram525_left.bind (run row36647Orientation.signs 26 0x72a0a720a0988095a9649854a0626052a06170619041509885a6a465619495649854865476549154715490546052745140515041) = box36647_14_gram526_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x72a0a720a0988095a9649854a0626052a06170619041509885a6a465619495649854865476549154715490546052745140515041 box36647_14_gram526_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x72a0a720a0988095a9649854a0626052a06170619041509885a6a4656194956498548654 box36647_14_gram526_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x72a0a720a0988095a9649854a0626052a0617061 box36647_14_gram526_run16_eq (box36647_14_gram526_run24_eq)))

def box36647_14_gram526 : Tree 11 := .close 26 0x72a0a720a0988095a9649854a0626052a06170619041509885a6a465619495649854865476549154715490546052745140515041
private theorem box36647_14_gram526_checked : box36647_14_gram526.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram525_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram526_run (by decide +kernel)

private def box36647_14_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram525_right.bind (run row36647Orientation.signs 8 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a964985476549254915471548072a06287427061821082a985a681a642962176a4657465426571656194956498549254915481546154905480548672))).map Grid.toRows)
private def box36647_14_gram527_run0 : Option (Grid 11) := box36647_14_gram527_run0Rows.map Grid.ofRows
private theorem box36647_14_gram527_run0_eq : (box36647_14_gram525_right.bind (run row36647Orientation.signs 8 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a964985476549254915471548072a06287427061821082a985a681a642962176a4657465426571656194956498549254915481546154905480548672)) = box36647_14_gram527_run0 := by decide +kernel

private def box36647_14_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram527_run0.bind (run row36647Orientation.signs 8 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a964985476549254915471548072a06287427061821082a985a681a642962176a46574654265716561949564))).map Grid.toRows)
private def box36647_14_gram527_run8 : Option (Grid 11) := box36647_14_gram527_run8Rows.map Grid.ofRows
private theorem box36647_14_gram527_run8_eq : (box36647_14_gram527_run0.bind (run row36647Orientation.signs 8 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a964985476549254915471548072a06287427061821082a985a681a642962176a46574654265716561949564)) = box36647_14_gram527_run8 := by decide +kernel

private def box36647_14_gram527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram527_run8.bind (run row36647Orientation.signs 8 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a964985476549254915471548072a06287427061821082a985a681a6))).map Grid.toRows)
private def box36647_14_gram527_run16 : Option (Grid 11) := box36647_14_gram527_run16Rows.map Grid.ofRows
private theorem box36647_14_gram527_run16_eq : (box36647_14_gram527_run8.bind (run row36647Orientation.signs 8 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a964985476549254915471548072a06287427061821082a985a681a6)) = box36647_14_gram527_run16 := by decide +kernel

private def box36647_14_gram527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram527_run16.bind (run row36647Orientation.signs 8 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a96498547654925491547154))).map Grid.toRows)
private def box36647_14_gram527_run24 : Option (Grid 11) := box36647_14_gram527_run24Rows.map Grid.ofRows
private theorem box36647_14_gram527_run24_eq : (box36647_14_gram527_run16.bind (run row36647Orientation.signs 8 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a96498547654925491547154)) = box36647_14_gram527_run24 := by decide +kernel

private def box36647_14_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram527_run24.bind (run row36647Orientation.signs 8 0x821082a981a921a980a9a098a9828072a961a0617061821082a9))).map Grid.toRows)
private def box36647_14_gram527_run32 : Option (Grid 11) := box36647_14_gram527_run32Rows.map Grid.ofRows
private theorem box36647_14_gram527_run32_eq : (box36647_14_gram527_run24.bind (run row36647Orientation.signs 8 0x821082a981a921a980a9a098a9828072a961a0617061821082a9)) = box36647_14_gram527_run32 := by decide +kernel

private def box36647_14_gram527_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram527_run32.bind (run row36647Orientation.signs 5 0x821082a981a921a980a9))).map Grid.toRows)
private def box36647_14_gram527_run40 : Option (Grid 11) := box36647_14_gram527_run40Rows.map Grid.ofRows
private theorem box36647_14_gram527_run40_eq : (box36647_14_gram527_run32.bind (run row36647Orientation.signs 5 0x821082a981a921a980a9)) = box36647_14_gram527_run40 := by decide +kernel

private theorem box36647_14_gram527_run : box36647_14_gram525_right.bind (run row36647Orientation.signs 45 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a964985476549254915471548072a06287427061821082a985a681a642962176a4657465426571656194956498549254915481546154905480548672) = box36647_14_gram527_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a964985476549254915471548072a06287427061821082a985a681a642962176a4657465426571656194956498549254915481546154905480548672 box36647_14_gram527_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a964985476549254915471548072a06287427061821082a985a681a642962176a46574654265716561949564 box36647_14_gram527_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a964985476549254915471548072a06287427061821082a985a681a6 box36647_14_gram527_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a96498547654925491547154 box36647_14_gram527_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x821082a981a921a980a9a098a9828072a961a0617061821082a9 box36647_14_gram527_run32_eq (box36647_14_gram527_run40_eq)))))

def box36647_14_gram527 : Tree 11 := .close 45 0x821082a981a921a980a9a098a9828072a961a0617061821082a921766194a964985476549254915471548072a06287427061821082a985a681a642962176a4657465426571656194956498549254915481546154905480548672
private theorem box36647_14_gram527_checked : box36647_14_gram527.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram525_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram527_run (by decide +kernel)

def box36647_14_gram525 : Tree 11 := .split 26 0x405182a985a674964296927676a5a964985486725062a752605282a985a692a686a58095a765a4657465a2654265956450626052 4 5 (9576976887510) box36647_14_gram526 box36647_14_gram527
private theorem box36647_14_gram525_checked : box36647_14_gram525.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram521_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram525_run box36647_14_gram525_left_eq box36647_14_gram525_right_eq box36647_14_gram526_checked box36647_14_gram527_checked

def box36647_14_gram521 : Tree 11 := .split 10 0x9854904185a64051a96450626052a46586949564 5 6 (163498258252306) box36647_14_gram522 box36647_14_gram525
private theorem box36647_14_gram521_checked : box36647_14_gram521.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram520_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram521_run box36647_14_gram521_left_eq box36647_14_gram521_right_eq box36647_14_gram522_checked box36647_14_gram525_checked

private theorem box36647_14_gram528_run : box36647_14_gram520_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram520_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram520_right

private def box36647_14_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram520_right 0 0 5 6 (163498258252306) false).map Grid.toRows)
private def box36647_14_gram528_left : Option (Grid 11) := box36647_14_gram528_leftRows.map Grid.ofRows
private theorem box36647_14_gram528_left_eq : splitChild? row36647Orientation.signs box36647_14_gram520_right 0 0 5 6 (163498258252306) false = box36647_14_gram528_left := by decide +kernel

private def box36647_14_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram520_right 0 0 5 6 (163498258252306) true).map Grid.toRows)
private def box36647_14_gram528_right : Option (Grid 11) := box36647_14_gram528_rightRows.map Grid.ofRows
private theorem box36647_14_gram528_right_eq : splitChild? row36647Orientation.signs box36647_14_gram520_right 0 0 5 6 (163498258252306) true = box36647_14_gram528_right := by decide +kernel

private def box36647_14_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram528_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686a4a465a2654265956450626052))).map Grid.toRows)
private def box36647_14_gram529_run0 : Option (Grid 11) := box36647_14_gram529_run0Rows.map Grid.ofRows
private theorem box36647_14_gram529_run0_eq : (box36647_14_gram528_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686a4a465a2654265956450626052)) = box36647_14_gram529_run0 := by decide +kernel

private def box36647_14_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram529_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_14_gram529_run8 : Option (Grid 11) := box36647_14_gram529_run8Rows.map Grid.ofRows
private theorem box36647_14_gram529_run8_eq : (box36647_14_gram529_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654)) = box36647_14_gram529_run8 := by decide +kernel

private def box36647_14_gram529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram529_run8.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_14_gram529_run16 : Option (Grid 11) := box36647_14_gram529_run16Rows.map Grid.ofRows
private theorem box36647_14_gram529_run16_eq : (box36647_14_gram529_run8.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_14_gram529_run16 := by decide +kernel

private theorem box36647_14_gram529_run : box36647_14_gram528_left.bind (run row36647Orientation.signs 18 0x85a6865485a6865485a6865485a6865485a6865485a686a4a465a2654265956450626052) = box36647_14_gram529_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a6865485a6865485a6865485a686a4a465a2654265956450626052 box36647_14_gram529_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865485a68654 box36647_14_gram529_run8_eq (box36647_14_gram529_run16_eq))

private def box36647_14_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram529_run16 0 0 4 5 (9576976887510) false).map Grid.toRows)
private def box36647_14_gram529_left : Option (Grid 11) := box36647_14_gram529_leftRows.map Grid.ofRows
private theorem box36647_14_gram529_left_eq : splitChild? row36647Orientation.signs box36647_14_gram529_run16 0 0 4 5 (9576976887510) false = box36647_14_gram529_left := by decide +kernel

private def box36647_14_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram529_run16 0 0 4 5 (9576976887510) true).map Grid.toRows)
private def box36647_14_gram529_right : Option (Grid 11) := box36647_14_gram529_rightRows.map Grid.ofRows
private theorem box36647_14_gram529_right_eq : splitChild? row36647Orientation.signs box36647_14_gram529_run16 0 0 4 5 (9576976887510) true = box36647_14_gram529_right := by decide +kernel

private def box36647_14_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram529_left.bind (run row36647Orientation.signs 8 0x84a2a48282104265806582548154215460525041))).map Grid.toRows)
private def box36647_14_gram530_run0 : Option (Grid 11) := box36647_14_gram530_run0Rows.map Grid.ofRows
private theorem box36647_14_gram530_run0_eq : (box36647_14_gram529_left.bind (run row36647Orientation.signs 8 0x84a2a48282104265806582548154215460525041)) = box36647_14_gram530_run0 := by decide +kernel

private def box36647_14_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram530_run0.bind (run row36647Orientation.signs 2 0x84a2a482))).map Grid.toRows)
private def box36647_14_gram530_run8 : Option (Grid 11) := box36647_14_gram530_run8Rows.map Grid.ofRows
private theorem box36647_14_gram530_run8_eq : (box36647_14_gram530_run0.bind (run row36647Orientation.signs 2 0x84a2a482)) = box36647_14_gram530_run8 := by decide +kernel

private theorem box36647_14_gram530_run : box36647_14_gram529_left.bind (run row36647Orientation.signs 10 0x84a2a48282104265806582548154215460525041) = box36647_14_gram530_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x84a2a48282104265806582548154215460525041 box36647_14_gram530_run0_eq (box36647_14_gram530_run8_eq)

def box36647_14_gram530 : Tree 11 := .close 10 0x84a2a48282104265806582548154215460525041
private theorem box36647_14_gram530_checked : box36647_14_gram530.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram529_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram530_run (by decide +kernel)

private def box36647_14_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram529_right.bind (run row36647Orientation.signs 8 0x509885a680969586908686a598549054506286526052405285429041821085a681a6508686a5806561949154815485424051821085a642652165806561949564865482549154815461542154506260525041))).map Grid.toRows)
private def box36647_14_gram531_run0 : Option (Grid 11) := box36647_14_gram531_run0Rows.map Grid.ofRows
private theorem box36647_14_gram531_run0_eq : (box36647_14_gram529_right.bind (run row36647Orientation.signs 8 0x509885a680969586908686a598549054506286526052405285429041821085a681a6508686a5806561949154815485424051821085a642652165806561949564865482549154815461542154506260525041)) = box36647_14_gram531_run0 := by decide +kernel

private def box36647_14_gram531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram531_run0.bind (run row36647Orientation.signs 8 0x509885a680969586908686a598549054506286526052405285429041821085a681a6508686a5806561949154815485424051821085a6426521658065619495648654))).map Grid.toRows)
private def box36647_14_gram531_run8 : Option (Grid 11) := box36647_14_gram531_run8Rows.map Grid.ofRows
private theorem box36647_14_gram531_run8_eq : (box36647_14_gram531_run0.bind (run row36647Orientation.signs 8 0x509885a680969586908686a598549054506286526052405285429041821085a681a6508686a5806561949154815485424051821085a6426521658065619495648654)) = box36647_14_gram531_run8 := by decide +kernel

private def box36647_14_gram531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram531_run8.bind (run row36647Orientation.signs 8 0x509885a680969586908686a598549054506286526052405285429041821085a681a6508686a5806561949154815485424051))).map Grid.toRows)
private def box36647_14_gram531_run16 : Option (Grid 11) := box36647_14_gram531_run16Rows.map Grid.ofRows
private theorem box36647_14_gram531_run16_eq : (box36647_14_gram531_run8.bind (run row36647Orientation.signs 8 0x509885a680969586908686a598549054506286526052405285429041821085a681a6508686a5806561949154815485424051)) = box36647_14_gram531_run16 := by decide +kernel

private def box36647_14_gram531_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram531_run16.bind (run row36647Orientation.signs 8 0x509885a680969586908686a598549054506286526052405285429041821085a681a6))).map Grid.toRows)
private def box36647_14_gram531_run24 : Option (Grid 11) := box36647_14_gram531_run24Rows.map Grid.ofRows
private theorem box36647_14_gram531_run24_eq : (box36647_14_gram531_run16.bind (run row36647Orientation.signs 8 0x509885a680969586908686a598549054506286526052405285429041821085a681a6)) = box36647_14_gram531_run24 := by decide +kernel

private def box36647_14_gram531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram531_run24.bind (run row36647Orientation.signs 8 0x509885a680969586908686a5985490545062))).map Grid.toRows)
private def box36647_14_gram531_run32 : Option (Grid 11) := box36647_14_gram531_run32Rows.map Grid.ofRows
private theorem box36647_14_gram531_run32_eq : (box36647_14_gram531_run24.bind (run row36647Orientation.signs 8 0x509885a680969586908686a5985490545062)) = box36647_14_gram531_run32 := by decide +kernel

private def box36647_14_gram531_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram531_run32.bind (run row36647Orientation.signs 1 0x5098))).map Grid.toRows)
private def box36647_14_gram531_run40 : Option (Grid 11) := box36647_14_gram531_run40Rows.map Grid.ofRows
private theorem box36647_14_gram531_run40_eq : (box36647_14_gram531_run32.bind (run row36647Orientation.signs 1 0x5098)) = box36647_14_gram531_run40 := by decide +kernel

private theorem box36647_14_gram531_run : box36647_14_gram529_right.bind (run row36647Orientation.signs 41 0x509885a680969586908686a598549054506286526052405285429041821085a681a6508686a5806561949154815485424051821085a642652165806561949564865482549154815461542154506260525041) = box36647_14_gram531_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x509885a680969586908686a598549054506286526052405285429041821085a681a6508686a5806561949154815485424051821085a642652165806561949564865482549154815461542154506260525041 box36647_14_gram531_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x509885a680969586908686a598549054506286526052405285429041821085a681a6508686a5806561949154815485424051821085a6426521658065619495648654 box36647_14_gram531_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x509885a680969586908686a598549054506286526052405285429041821085a681a6508686a5806561949154815485424051 box36647_14_gram531_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x509885a680969586908686a598549054506286526052405285429041821085a681a6 box36647_14_gram531_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x509885a680969586908686a5985490545062 box36647_14_gram531_run32_eq (box36647_14_gram531_run40_eq)))))

def box36647_14_gram531 : Tree 11 := .close 41 0x509885a680969586908686a598549054506286526052405285429041821085a681a6508686a5806561949154815485424051821085a642652165806561949564865482549154815461542154506260525041
private theorem box36647_14_gram531_checked : box36647_14_gram531.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram529_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram531_run (by decide +kernel)

def box36647_14_gram529 : Tree 11 := .split 18 0x85a6865485a6865485a6865485a6865485a6865485a686a4a465a2654265956450626052 4 5 (9576976887510) box36647_14_gram530 box36647_14_gram531
private theorem box36647_14_gram529_checked : box36647_14_gram529.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram528_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram529_run box36647_14_gram529_left_eq box36647_14_gram529_right_eq box36647_14_gram530_checked box36647_14_gram531_checked

private def box36647_14_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram528_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a680958654904185a986a4a9649854405143a885a6a465a2654265956450626052))).map Grid.toRows)
private def box36647_14_gram532_run0 : Option (Grid 11) := box36647_14_gram532_run0Rows.map Grid.ofRows
private theorem box36647_14_gram532_run0_eq : (box36647_14_gram528_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a680958654904185a986a4a9649854405143a885a6a465a2654265956450626052)) = box36647_14_gram532_run0 := by decide +kernel

private def box36647_14_gram532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram532_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a680958654904185a986a4a96498544051))).map Grid.toRows)
private def box36647_14_gram532_run8 : Option (Grid 11) := box36647_14_gram532_run8Rows.map Grid.ofRows
private theorem box36647_14_gram532_run8_eq : (box36647_14_gram532_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a680958654904185a986a4a96498544051)) = box36647_14_gram532_run8 := by decide +kernel

private def box36647_14_gram532_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram532_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_14_gram532_run16 : Option (Grid 11) := box36647_14_gram532_run16Rows.map Grid.ofRows
private theorem box36647_14_gram532_run16_eq : (box36647_14_gram532_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_14_gram532_run16 := by decide +kernel

private theorem box36647_14_gram532_run : box36647_14_gram528_right.bind (run row36647Orientation.signs 23 0x85a6865485a6865485a6865485a680958654904185a986a4a9649854405143a885a6a465a2654265956450626052) = box36647_14_gram532_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a6865485a6865485a6865485a680958654904185a986a4a9649854405143a885a6a465a2654265956450626052 box36647_14_gram532_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a680958654904185a986a4a96498544051 box36647_14_gram532_run8_eq (box36647_14_gram532_run16_eq))

private def box36647_14_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram532_run16 0 0 4 5 (9576976887510) false).map Grid.toRows)
private def box36647_14_gram532_left : Option (Grid 11) := box36647_14_gram532_leftRows.map Grid.ofRows
private theorem box36647_14_gram532_left_eq : splitChild? row36647Orientation.signs box36647_14_gram532_run16 0 0 4 5 (9576976887510) false = box36647_14_gram532_left := by decide +kernel

private def box36647_14_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram532_run16 0 0 4 5 (9576976887510) true).map Grid.toRows)
private def box36647_14_gram532_right : Option (Grid 11) := box36647_14_gram532_rightRows.map Grid.ofRows
private theorem box36647_14_gram532_right_eq : splitChild? row36647Orientation.signs box36647_14_gram532_run16 0 0 4 5 (9576976887510) true = box36647_14_gram532_right := by decide +kernel

private def box36647_14_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram532_left.bind (run row36647Orientation.signs 8 0xa210a0988096a986908686a598542154605285429041821082a985a6426595648654915481542154805440515041))).map Grid.toRows)
private def box36647_14_gram533_run0 : Option (Grid 11) := box36647_14_gram533_run0Rows.map Grid.ofRows
private theorem box36647_14_gram533_run0_eq : (box36647_14_gram532_left.bind (run row36647Orientation.signs 8 0xa210a0988096a986908686a598542154605285429041821082a985a6426595648654915481542154805440515041)) = box36647_14_gram533_run0 := by decide +kernel

private def box36647_14_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram533_run0.bind (run row36647Orientation.signs 8 0xa210a0988096a986908686a598542154605285429041821082a985a64265))).map Grid.toRows)
private def box36647_14_gram533_run8 : Option (Grid 11) := box36647_14_gram533_run8Rows.map Grid.ofRows
private theorem box36647_14_gram533_run8_eq : (box36647_14_gram533_run0.bind (run row36647Orientation.signs 8 0xa210a0988096a986908686a598542154605285429041821082a985a64265)) = box36647_14_gram533_run8 := by decide +kernel

private def box36647_14_gram533_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram533_run8.bind (run row36647Orientation.signs 7 0xa210a0988096a986908686a59854))).map Grid.toRows)
private def box36647_14_gram533_run16 : Option (Grid 11) := box36647_14_gram533_run16Rows.map Grid.ofRows
private theorem box36647_14_gram533_run16_eq : (box36647_14_gram533_run8.bind (run row36647Orientation.signs 7 0xa210a0988096a986908686a59854)) = box36647_14_gram533_run16 := by decide +kernel

private theorem box36647_14_gram533_run : box36647_14_gram532_left.bind (run row36647Orientation.signs 23 0xa210a0988096a986908686a598542154605285429041821082a985a6426595648654915481542154805440515041) = box36647_14_gram533_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa210a0988096a986908686a598542154605285429041821082a985a6426595648654915481542154805440515041 box36647_14_gram533_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa210a0988096a986908686a598542154605285429041821082a985a64265 box36647_14_gram533_run8_eq (box36647_14_gram533_run16_eq))

def box36647_14_gram533 : Tree 11 := .close 23 0xa210a0988096a986908686a598542154605285429041821082a985a6426595648654915481542154805440515041
private theorem box36647_14_gram533_checked : box36647_14_gram533.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram532_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram533_run (by decide +kernel)

private def box36647_14_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram532_right.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a96498548654925491547154805450626052405185a621a6a465746542656194956486546354915481546154a062506260525041))).map Grid.toRows)
private def box36647_14_gram534_run0 : Option (Grid 11) := box36647_14_gram534_run0Rows.map Grid.ofRows
private theorem box36647_14_gram534_run0_eq : (box36647_14_gram532_right.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a96498548654925491547154805450626052405185a621a6a465746542656194956486546354915481546154a062506260525041)) = box36647_14_gram534_run0 := by decide +kernel

private def box36647_14_gram534_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram534_run0.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a96498548654925491547154805450626052405185a621a6a46574654265619495648654))).map Grid.toRows)
private def box36647_14_gram534_run8 : Option (Grid 11) := box36647_14_gram534_run8Rows.map Grid.ofRows
private theorem box36647_14_gram534_run8_eq : (box36647_14_gram534_run0.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a96498548654925491547154805450626052405185a621a6a46574654265619495648654)) = box36647_14_gram534_run8 := by decide +kernel

private def box36647_14_gram534_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram534_run8.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a964985486549254915471548054506260524051))).map Grid.toRows)
private def box36647_14_gram534_run16 : Option (Grid 11) := box36647_14_gram534_run16Rows.map Grid.ofRows
private theorem box36647_14_gram534_run16_eq : (box36647_14_gram534_run8.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a964985486549254915471548054506260524051)) = box36647_14_gram534_run16 := by decide +kernel

private def box36647_14_gram534_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram534_run16.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a9649854))).map Grid.toRows)
private def box36647_14_gram534_run24 : Option (Grid 11) := box36647_14_gram534_run24Rows.map Grid.ofRows
private theorem box36647_14_gram534_run24_eq : (box36647_14_gram534_run16.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a9649854)) = box36647_14_gram534_run24 := by decide +kernel

private def box36647_14_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram534_run24.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061))).map Grid.toRows)
private def box36647_14_gram534_run32 : Option (Grid 11) := box36647_14_gram534_run32Rows.map Grid.ofRows
private theorem box36647_14_gram534_run32_eq : (box36647_14_gram534_run24.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061)) = box36647_14_gram534_run32 := by decide +kernel

private def box36647_14_gram534_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram534_run32.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a5638486548154))).map Grid.toRows)
private def box36647_14_gram534_run40 : Option (Grid 11) := box36647_14_gram534_run40Rows.map Grid.ofRows
private theorem box36647_14_gram534_run40_eq : (box36647_14_gram534_run32.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a5638486548154)) = box36647_14_gram534_run40 := by decide +kernel

private def box36647_14_gram534_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram534_run40.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a061405190413270))).map Grid.toRows)
private def box36647_14_gram534_run48 : Option (Grid 11) := box36647_14_gram534_run48Rows.map Grid.ofRows
private theorem box36647_14_gram534_run48_eq : (box36647_14_gram534_run40.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a061405190413270)) = box36647_14_gram534_run48 := by decide +kernel

private def box36647_14_gram534_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram534_run48.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a6))).map Grid.toRows)
private def box36647_14_gram534_run56 : Option (Grid 11) := box36647_14_gram534_run56Rows.map Grid.ofRows
private theorem box36647_14_gram534_run56_eq : (box36647_14_gram534_run48.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a6)) = box36647_14_gram534_run56 := by decide +kernel

private def box36647_14_gram534_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram534_run56.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a563849854))).map Grid.toRows)
private def box36647_14_gram534_run64 : Option (Grid 11) := box36647_14_gram534_run64Rows.map Grid.ofRows
private theorem box36647_14_gram534_run64_eq : (box36647_14_gram534_run56.bind (run row36647Orientation.signs 8 0x504140315021402121a03160a098a98686a563849854)) = box36647_14_gram534_run64 := by decide +kernel

private def box36647_14_gram534_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram534_run64.bind (run row36647Orientation.signs 3 0x504140315021))).map Grid.toRows)
private def box36647_14_gram534_run72 : Option (Grid 11) := box36647_14_gram534_run72Rows.map Grid.ofRows
private theorem box36647_14_gram534_run72_eq : (box36647_14_gram534_run64.bind (run row36647Orientation.signs 3 0x504140315021)) = box36647_14_gram534_run72 := by decide +kernel

private theorem box36647_14_gram534_run : box36647_14_gram532_right.bind (run row36647Orientation.signs 75 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a96498548654925491547154805450626052405185a621a6a465746542656194956486546354915481546154a062506260525041) = box36647_14_gram534_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a96498548654925491547154805450626052405185a621a6a465746542656194956486546354915481546154a062506260525041 box36647_14_gram534_run0_eq (run_from_eq row36647Orientation.signs 8 59 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a96498548654925491547154805450626052405185a621a6a46574654265619495648654 box36647_14_gram534_run8_eq (run_from_eq row36647Orientation.signs 8 51 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a964985486549254915471548054506260524051 box36647_14_gram534_run16_eq (run_from_eq row36647Orientation.signs 8 43 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a9649854 box36647_14_gram534_run24_eq (run_from_eq row36647Orientation.signs 8 35 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061 box36647_14_gram534_run32_eq (run_from_eq row36647Orientation.signs 8 27 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a5638486548154 box36647_14_gram534_run40_eq (run_from_eq row36647Orientation.signs 8 19 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a061405190413270 box36647_14_gram534_run48_eq (run_from_eq row36647Orientation.signs 8 11 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a6 box36647_14_gram534_run56_eq (run_from_eq row36647Orientation.signs 8 3 0x504140315021402121a03160a098a98686a563849854 box36647_14_gram534_run64_eq (box36647_14_gram534_run72_eq)))))))))

def box36647_14_gram534 : Tree 11 := .close 75 0x504140315021402121a03160a098a98686a56384985463548054a08385425342823043a885a686a58542a34232a1a0614051904132703160821085a681a686a563848654815431548054438250626052854270615061821082a985a681a621656194a96498548654925491547154805450626052405185a621a6a465746542656194956486546354915481546154a062506260525041
private theorem box36647_14_gram534_checked : box36647_14_gram534.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram532_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram534_run (by decide +kernel)

def box36647_14_gram532 : Tree 11 := .split 23 0x85a6865485a6865485a6865485a680958654904185a986a4a9649854405143a885a6a465a2654265956450626052 4 5 (9576976887510) box36647_14_gram533 box36647_14_gram534
private theorem box36647_14_gram532_checked : box36647_14_gram532.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram528_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram532_run box36647_14_gram532_left_eq box36647_14_gram532_right_eq box36647_14_gram533_checked box36647_14_gram534_checked

def box36647_14_gram528 : Tree 11 := .split 0 0x0 5 6 (163498258252306) box36647_14_gram529 box36647_14_gram532
private theorem box36647_14_gram528_checked : box36647_14_gram528.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram520_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram528_run box36647_14_gram528_left_eq box36647_14_gram528_right_eq box36647_14_gram529_checked box36647_14_gram532_checked

def box36647_14_gram520 : Tree 11 := .split 4 0x42a69154a4515041 4 6 (-188337404563329) box36647_14_gram521 box36647_14_gram528
theorem box36647_14_gram520_checked : box36647_14_gram520.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram519_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram520_run box36647_14_gram520_left_eq box36647_14_gram520_right_eq box36647_14_gram521_checked box36647_14_gram528_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
