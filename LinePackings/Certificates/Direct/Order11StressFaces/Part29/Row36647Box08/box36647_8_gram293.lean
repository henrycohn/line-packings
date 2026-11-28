module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram143_right.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_8_gram293_run0 : Option (Grid 11) := box36647_8_gram293_run0Rows.map Grid.ofRows
private theorem box36647_8_gram293_run0_eq : (box36647_8_gram143_right.bind (run row36647Orientation.signs 1 0x6194)) = box36647_8_gram293_run0 := by decide +kernel

private theorem box36647_8_gram293_run : box36647_8_gram143_right.bind (run row36647Orientation.signs 1 0x6194) = box36647_8_gram293_run0 :=
  box36647_8_gram293_run0_eq

private def box36647_8_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram293_run0 0 0 5 6 (147595126341609) false).map Grid.toRows)
private def box36647_8_gram293_left : Option (Grid 11) := box36647_8_gram293_leftRows.map Grid.ofRows
private theorem box36647_8_gram293_left_eq : splitChild? row36647Orientation.signs box36647_8_gram293_run0 0 0 5 6 (147595126341609) false = box36647_8_gram293_left := by decide +kernel

private def box36647_8_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram293_run0 0 0 5 6 (147595126341609) true).map Grid.toRows)
private def box36647_8_gram293_right : Option (Grid 11) := box36647_8_gram293_rightRows.map Grid.ofRows
private theorem box36647_8_gram293_right_eq : splitChild? row36647Orientation.signs box36647_8_gram293_run0 0 0 5 6 (147595126341609) true = box36647_8_gram293_right := by decide +kernel

private def box36647_8_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram293_left.bind (run row36647Orientation.signs 5 0x21a6615242a621a5a265))).map Grid.toRows)
private def box36647_8_gram294_run0 : Option (Grid 11) := box36647_8_gram294_run0Rows.map Grid.ofRows
private theorem box36647_8_gram294_run0_eq : (box36647_8_gram293_left.bind (run row36647Orientation.signs 5 0x21a6615242a621a5a265)) = box36647_8_gram294_run0 := by decide +kernel

private theorem box36647_8_gram294_run : box36647_8_gram293_left.bind (run row36647Orientation.signs 5 0x21a6615242a621a5a265) = box36647_8_gram294_run0 :=
  box36647_8_gram294_run0_eq

private def box36647_8_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram294_run0 0 0 4 5 (21366643384856) false).map Grid.toRows)
private def box36647_8_gram294_left : Option (Grid 11) := box36647_8_gram294_leftRows.map Grid.ofRows
private theorem box36647_8_gram294_left_eq : splitChild? row36647Orientation.signs box36647_8_gram294_run0 0 0 4 5 (21366643384856) false = box36647_8_gram294_left := by decide +kernel

private def box36647_8_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram294_run0 0 0 4 5 (21366643384856) true).map Grid.toRows)
private def box36647_8_gram294_right : Option (Grid 11) := box36647_8_gram294_rightRows.map Grid.ofRows
private theorem box36647_8_gram294_right_eq : splitChild? row36647Orientation.signs box36647_8_gram294_run0 0 0 4 5 (21366643384856) true = box36647_8_gram294_right := by decide +kernel

private def box36647_8_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram294_left.bind (run row36647Orientation.signs 6 0x615221a66152619491544251))).map Grid.toRows)
private def box36647_8_gram295_run0 : Option (Grid 11) := box36647_8_gram295_run0Rows.map Grid.ofRows
private theorem box36647_8_gram295_run0_eq : (box36647_8_gram294_left.bind (run row36647Orientation.signs 6 0x615221a66152619491544251)) = box36647_8_gram295_run0 := by decide +kernel

private theorem box36647_8_gram295_run : box36647_8_gram294_left.bind (run row36647Orientation.signs 6 0x615221a66152619491544251) = box36647_8_gram295_run0 :=
  box36647_8_gram295_run0_eq

private def box36647_8_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram295_run0 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram295_left : Option (Grid 11) := box36647_8_gram295_leftRows.map Grid.ofRows
private theorem box36647_8_gram295_left_eq : splitChild? row36647Orientation.signs box36647_8_gram295_run0 0 0 4 6 (-122349429750259) false = box36647_8_gram295_left := by decide +kernel

private def box36647_8_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram295_run0 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram295_right : Option (Grid 11) := box36647_8_gram295_rightRows.map Grid.ofRows
private theorem box36647_8_gram295_right_eq : splitChild? row36647Orientation.signs box36647_8_gram295_run0 0 0 4 6 (-122349429750259) true = box36647_8_gram295_right := by decide +kernel

private def box36647_8_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram295_left.bind (run row36647Orientation.signs 7 0x819498649164615221a661949164))).map Grid.toRows)
private def box36647_8_gram296_run0 : Option (Grid 11) := box36647_8_gram296_run0Rows.map Grid.ofRows
private theorem box36647_8_gram296_run0_eq : (box36647_8_gram295_left.bind (run row36647Orientation.signs 7 0x819498649164615221a661949164)) = box36647_8_gram296_run0 := by decide +kernel

private theorem box36647_8_gram296_run : box36647_8_gram295_left.bind (run row36647Orientation.signs 7 0x819498649164615221a661949164) = box36647_8_gram296_run0 :=
  box36647_8_gram296_run0_eq

private def box36647_8_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram296_run0 0 0 5 6 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram296_left : Option (Grid 11) := box36647_8_gram296_leftRows.map Grid.ofRows
private theorem box36647_8_gram296_left_eq : splitChild? row36647Orientation.signs box36647_8_gram296_run0 0 0 5 6 (122349429750258) false = box36647_8_gram296_left := by decide +kernel

private def box36647_8_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram296_run0 0 0 5 6 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram296_right : Option (Grid 11) := box36647_8_gram296_rightRows.map Grid.ofRows
private theorem box36647_8_gram296_right_eq : splitChild? row36647Orientation.signs box36647_8_gram296_run0 0 0 5 6 (122349429750258) true = box36647_8_gram296_right := by decide +kernel

private def box36647_8_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram296_left.bind (run row36647Orientation.signs 8 0x904143104210a08480614061605250616041406160419864605286a150614051502182a5a465a265a16521658564916481646152))).map Grid.toRows)
private def box36647_8_gram297_run0 : Option (Grid 11) := box36647_8_gram297_run0Rows.map Grid.ofRows
private theorem box36647_8_gram297_run0_eq : (box36647_8_gram296_left.bind (run row36647Orientation.signs 8 0x904143104210a08480614061605250616041406160419864605286a150614051502182a5a465a265a16521658564916481646152)) = box36647_8_gram297_run0 := by decide +kernel

private def box36647_8_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram297_run0.bind (run row36647Orientation.signs 8 0x904143104210a08480614061605250616041406160419864605286a150614051502182a5))).map Grid.toRows)
private def box36647_8_gram297_run8 : Option (Grid 11) := box36647_8_gram297_run8Rows.map Grid.ofRows
private theorem box36647_8_gram297_run8_eq : (box36647_8_gram297_run0.bind (run row36647Orientation.signs 8 0x904143104210a08480614061605250616041406160419864605286a150614051502182a5)) = box36647_8_gram297_run8 := by decide +kernel

private def box36647_8_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram297_run8.bind (run row36647Orientation.signs 8 0x904143104210a084806140616052506160414061))).map Grid.toRows)
private def box36647_8_gram297_run16 : Option (Grid 11) := box36647_8_gram297_run16Rows.map Grid.ofRows
private theorem box36647_8_gram297_run16_eq : (box36647_8_gram297_run8.bind (run row36647Orientation.signs 8 0x904143104210a084806140616052506160414061)) = box36647_8_gram297_run16 := by decide +kernel

private def box36647_8_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram297_run16.bind (run row36647Orientation.signs 2 0x90414310))).map Grid.toRows)
private def box36647_8_gram297_run24 : Option (Grid 11) := box36647_8_gram297_run24Rows.map Grid.ofRows
private theorem box36647_8_gram297_run24_eq : (box36647_8_gram297_run16.bind (run row36647Orientation.signs 2 0x90414310)) = box36647_8_gram297_run24 := by decide +kernel

private theorem box36647_8_gram297_run : box36647_8_gram296_left.bind (run row36647Orientation.signs 26 0x904143104210a08480614061605250616041406160419864605286a150614051502182a5a465a265a16521658564916481646152) = box36647_8_gram297_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x904143104210a08480614061605250616041406160419864605286a150614051502182a5a465a265a16521658564916481646152 box36647_8_gram297_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x904143104210a08480614061605250616041406160419864605286a150614051502182a5 box36647_8_gram297_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x904143104210a084806140616052506160414061 box36647_8_gram297_run16_eq (box36647_8_gram297_run24_eq)))

private def box36647_8_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram297_run24 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram297_left : Option (Grid 11) := box36647_8_gram297_leftRows.map Grid.ofRows
private theorem box36647_8_gram297_left_eq : splitChild? row36647Orientation.signs box36647_8_gram297_run24 0 0 4 5 (8743795089181) false = box36647_8_gram297_left := by decide +kernel

private def box36647_8_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram297_run24 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram297_right : Option (Grid 11) := box36647_8_gram297_rightRows.map Grid.ofRows
private theorem box36647_8_gram297_right_eq : splitChild? row36647Orientation.signs box36647_8_gram297_run24 0 0 4 5 (8743795089181) true = box36647_8_gram297_right := by decide +kernel

private def box36647_8_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram297_left.bind (run row36647Orientation.signs 8 0x7083874282303210314082a980a943a87492a062a098a9649254a46542659564))).map Grid.toRows)
private def box36647_8_gram298_run0 : Option (Grid 11) := box36647_8_gram298_run0Rows.map Grid.ofRows
private theorem box36647_8_gram298_run0_eq : (box36647_8_gram297_left.bind (run row36647Orientation.signs 8 0x7083874282303210314082a980a943a87492a062a098a9649254a46542659564)) = box36647_8_gram298_run0 := by decide +kernel

private def box36647_8_gram298_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram298_run0.bind (run row36647Orientation.signs 8 0x7083874282303210314082a980a943a8))).map Grid.toRows)
private def box36647_8_gram298_run8 : Option (Grid 11) := box36647_8_gram298_run8Rows.map Grid.ofRows
private theorem box36647_8_gram298_run8_eq : (box36647_8_gram298_run0.bind (run row36647Orientation.signs 8 0x7083874282303210314082a980a943a8)) = box36647_8_gram298_run8 := by decide +kernel

private theorem box36647_8_gram298_run : box36647_8_gram297_left.bind (run row36647Orientation.signs 16 0x7083874282303210314082a980a943a87492a062a098a9649254a46542659564) = box36647_8_gram298_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x7083874282303210314082a980a943a87492a062a098a9649254a46542659564 box36647_8_gram298_run0_eq (box36647_8_gram298_run8_eq)

private def box36647_8_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram298_run8 0 0 4 6 (-134972278045934) false).map Grid.toRows)
private def box36647_8_gram298_left : Option (Grid 11) := box36647_8_gram298_leftRows.map Grid.ofRows
private theorem box36647_8_gram298_left_eq : splitChild? row36647Orientation.signs box36647_8_gram298_run8 0 0 4 6 (-134972278045934) false = box36647_8_gram298_left := by decide +kernel

private def box36647_8_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram298_run8 0 0 4 6 (-134972278045934) true).map Grid.toRows)
private def box36647_8_gram298_right : Option (Grid 11) := box36647_8_gram298_rightRows.map Grid.ofRows
private theorem box36647_8_gram298_right_eq : splitChild? row36647Orientation.signs box36647_8_gram298_run8 0 0 4 6 (-134972278045934) true = box36647_8_gram298_right := by decide +kernel

private def box36647_8_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram298_left.bind (run row36647Orientation.signs 8 0x9075507470838073506287426041829082a980a974956194a96498649564))).map Grid.toRows)
private def box36647_8_gram299_run0 : Option (Grid 11) := box36647_8_gram299_run0Rows.map Grid.ofRows
private theorem box36647_8_gram299_run0_eq : (box36647_8_gram298_left.bind (run row36647Orientation.signs 8 0x9075507470838073506287426041829082a980a974956194a96498649564)) = box36647_8_gram299_run0 := by decide +kernel

private def box36647_8_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram299_run0.bind (run row36647Orientation.signs 7 0x9075507470838073506287426041))).map Grid.toRows)
private def box36647_8_gram299_run8 : Option (Grid 11) := box36647_8_gram299_run8Rows.map Grid.ofRows
private theorem box36647_8_gram299_run8_eq : (box36647_8_gram299_run0.bind (run row36647Orientation.signs 7 0x9075507470838073506287426041)) = box36647_8_gram299_run8 := by decide +kernel

private theorem box36647_8_gram299_run : box36647_8_gram298_left.bind (run row36647Orientation.signs 15 0x9075507470838073506287426041829082a980a974956194a96498649564) = box36647_8_gram299_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x9075507470838073506287426041829082a980a974956194a96498649564 box36647_8_gram299_run0_eq (box36647_8_gram299_run8_eq)

def box36647_8_gram299 : Tree 11 := .close 15 0x9075507470838073506287426041829082a980a974956194a96498649564
private theorem box36647_8_gram299_checked : box36647_8_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram298_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram299_run (by decide +kernel)

private def box36647_8_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram298_right.bind (run row36647Orientation.signs 8 0xa73232a1a38181a031a0a790a39093703270a960a75080a990a8a09870959075a265a165a0656194a96498649564816450626052654250616041))).map Grid.toRows)
private def box36647_8_gram300_run0 : Option (Grid 11) := box36647_8_gram300_run0Rows.map Grid.ofRows
private theorem box36647_8_gram300_run0_eq : (box36647_8_gram298_right.bind (run row36647Orientation.signs 8 0xa73232a1a38181a031a0a790a39093703270a960a75080a990a8a09870959075a265a165a0656194a96498649564816450626052654250616041)) = box36647_8_gram300_run0 := by decide +kernel

private def box36647_8_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram300_run0.bind (run row36647Orientation.signs 8 0xa73232a1a38181a031a0a790a39093703270a960a75080a990a8a09870959075a265a165a0656194a964))).map Grid.toRows)
private def box36647_8_gram300_run8 : Option (Grid 11) := box36647_8_gram300_run8Rows.map Grid.ofRows
private theorem box36647_8_gram300_run8_eq : (box36647_8_gram300_run0.bind (run row36647Orientation.signs 8 0xa73232a1a38181a031a0a790a39093703270a960a75080a990a8a09870959075a265a165a0656194a964)) = box36647_8_gram300_run8 := by decide +kernel

private def box36647_8_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram300_run8.bind (run row36647Orientation.signs 8 0xa73232a1a38181a031a0a790a39093703270a960a75080a990a8))).map Grid.toRows)
private def box36647_8_gram300_run16 : Option (Grid 11) := box36647_8_gram300_run16Rows.map Grid.ofRows
private theorem box36647_8_gram300_run16_eq : (box36647_8_gram300_run8.bind (run row36647Orientation.signs 8 0xa73232a1a38181a031a0a790a39093703270a960a75080a990a8)) = box36647_8_gram300_run16 := by decide +kernel

private def box36647_8_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram300_run16.bind (run row36647Orientation.signs 5 0xa73232a1a38181a031a0))).map Grid.toRows)
private def box36647_8_gram300_run24 : Option (Grid 11) := box36647_8_gram300_run24Rows.map Grid.ofRows
private theorem box36647_8_gram300_run24_eq : (box36647_8_gram300_run16.bind (run row36647Orientation.signs 5 0xa73232a1a38181a031a0)) = box36647_8_gram300_run24 := by decide +kernel

private theorem box36647_8_gram300_run : box36647_8_gram298_right.bind (run row36647Orientation.signs 29 0xa73232a1a38181a031a0a790a39093703270a960a75080a990a8a09870959075a265a165a0656194a96498649564816450626052654250616041) = box36647_8_gram300_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0xa73232a1a38181a031a0a790a39093703270a960a75080a990a8a09870959075a265a165a0656194a96498649564816450626052654250616041 box36647_8_gram300_run0_eq (run_from_eq row36647Orientation.signs 8 13 0xa73232a1a38181a031a0a790a39093703270a960a75080a990a8a09870959075a265a165a0656194a964 box36647_8_gram300_run8_eq (run_from_eq row36647Orientation.signs 8 5 0xa73232a1a38181a031a0a790a39093703270a960a75080a990a8 box36647_8_gram300_run16_eq (box36647_8_gram300_run24_eq)))

def box36647_8_gram300 : Tree 11 := .close 29 0xa73232a1a38181a031a0a790a39093703270a960a75080a990a8a09870959075a265a165a0656194a96498649564816450626052654250616041
private theorem box36647_8_gram300_checked : box36647_8_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram298_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram300_run (by decide +kernel)

def box36647_8_gram298 : Tree 11 := .split 16 0x7083874282303210314082a980a943a87492a062a098a9649254a46542659564 4 6 (-134972278045934) box36647_8_gram299 box36647_8_gram300
private theorem box36647_8_gram298_checked : box36647_8_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram297_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram298_run box36647_8_gram298_left_eq box36647_8_gram298_right_eq box36647_8_gram299_checked box36647_8_gram300_checked

private def box36647_8_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram297_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_8_gram301_run0 : Option (Grid 11) := box36647_8_gram301_run0Rows.map Grid.ofRows
private theorem box36647_8_gram301_run0_eq : (box36647_8_gram297_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_8_gram301_run0 := by decide +kernel

private theorem box36647_8_gram301_run : box36647_8_gram297_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_8_gram301_run0 :=
  box36647_8_gram301_run0_eq

def box36647_8_gram301 : Tree 11 := .close 2 0x65424251
private theorem box36647_8_gram301_checked : box36647_8_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram297_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram301_run (by decide +kernel)

def box36647_8_gram297 : Tree 11 := .split 26 0x904143104210a08480614061605250616041406160419864605286a150614051502182a5a465a265a16521658564916481646152 4 5 (8743795089181) box36647_8_gram298 box36647_8_gram301
private theorem box36647_8_gram297_checked : box36647_8_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram296_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram297_run box36647_8_gram297_left_eq box36647_8_gram297_right_eq box36647_8_gram298_checked box36647_8_gram301_checked

private def box36647_8_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram296_right.bind (run row36647Orientation.signs 8 0xa120a210a0989086a165a0656194a084a9649864645260528061506190416041215042105062605286a15061406160414065916481646152605250615021a465a265426521656152))).map Grid.toRows)
private def box36647_8_gram302_run0 : Option (Grid 11) := box36647_8_gram302_run0Rows.map Grid.ofRows
private theorem box36647_8_gram302_run0_eq : (box36647_8_gram296_right.bind (run row36647Orientation.signs 8 0xa120a210a0989086a165a0656194a084a9649864645260528061506190416041215042105062605286a15061406160414065916481646152605250615021a465a265426521656152)) = box36647_8_gram302_run0 := by decide +kernel

private def box36647_8_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram302_run0.bind (run row36647Orientation.signs 8 0xa120a210a0989086a165a0656194a084a9649864645260528061506190416041215042105062605286a15061406160414065916481646152))).map Grid.toRows)
private def box36647_8_gram302_run8 : Option (Grid 11) := box36647_8_gram302_run8Rows.map Grid.ofRows
private theorem box36647_8_gram302_run8_eq : (box36647_8_gram302_run0.bind (run row36647Orientation.signs 8 0xa120a210a0989086a165a0656194a084a9649864645260528061506190416041215042105062605286a15061406160414065916481646152)) = box36647_8_gram302_run8 := by decide +kernel

private def box36647_8_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram302_run8.bind (run row36647Orientation.signs 8 0xa120a210a0989086a165a0656194a084a96498646452605280615061904160412150421050626052))).map Grid.toRows)
private def box36647_8_gram302_run16 : Option (Grid 11) := box36647_8_gram302_run16Rows.map Grid.ofRows
private theorem box36647_8_gram302_run16_eq : (box36647_8_gram302_run8.bind (run row36647Orientation.signs 8 0xa120a210a0989086a165a0656194a084a96498646452605280615061904160412150421050626052)) = box36647_8_gram302_run16 := by decide +kernel

private def box36647_8_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram302_run16.bind (run row36647Orientation.signs 8 0xa120a210a0989086a165a0656194a084a964986464526052))).map Grid.toRows)
private def box36647_8_gram302_run24 : Option (Grid 11) := box36647_8_gram302_run24Rows.map Grid.ofRows
private theorem box36647_8_gram302_run24_eq : (box36647_8_gram302_run16.bind (run row36647Orientation.signs 8 0xa120a210a0989086a165a0656194a084a964986464526052)) = box36647_8_gram302_run24 := by decide +kernel

private def box36647_8_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram302_run24.bind (run row36647Orientation.signs 4 0xa120a210a0989086))).map Grid.toRows)
private def box36647_8_gram302_run32 : Option (Grid 11) := box36647_8_gram302_run32Rows.map Grid.ofRows
private theorem box36647_8_gram302_run32_eq : (box36647_8_gram302_run24.bind (run row36647Orientation.signs 4 0xa120a210a0989086)) = box36647_8_gram302_run32 := by decide +kernel

private theorem box36647_8_gram302_run : box36647_8_gram296_right.bind (run row36647Orientation.signs 36 0xa120a210a0989086a165a0656194a084a9649864645260528061506190416041215042105062605286a15061406160414065916481646152605250615021a465a265426521656152) = box36647_8_gram302_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa120a210a0989086a165a0656194a084a9649864645260528061506190416041215042105062605286a15061406160414065916481646152605250615021a465a265426521656152 box36647_8_gram302_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa120a210a0989086a165a0656194a084a9649864645260528061506190416041215042105062605286a15061406160414065916481646152 box36647_8_gram302_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a210a0989086a165a0656194a084a96498646452605280615061904160412150421050626052 box36647_8_gram302_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a210a0989086a165a0656194a084a964986464526052 box36647_8_gram302_run24_eq (box36647_8_gram302_run32_eq))))

def box36647_8_gram302 : Tree 11 := .close 36 0xa120a210a0989086a165a0656194a084a9649864645260528061506190416041215042105062605286a15061406160414065916481646152605250615021a465a265426521656152
private theorem box36647_8_gram302_checked : box36647_8_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram296_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram302_run (by decide +kernel)

def box36647_8_gram296 : Tree 11 := .split 7 0x819498649164615221a661949164 5 6 (122349429750258) box36647_8_gram297 box36647_8_gram302
private theorem box36647_8_gram296_checked : box36647_8_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram295_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram296_run box36647_8_gram296_left_eq box36647_8_gram296_right_eq box36647_8_gram297_checked box36647_8_gram302_checked

private def box36647_8_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram295_right.bind (run row36647Orientation.signs 4 0x615221a661949164))).map Grid.toRows)
private def box36647_8_gram303_run0 : Option (Grid 11) := box36647_8_gram303_run0Rows.map Grid.ofRows
private theorem box36647_8_gram303_run0_eq : (box36647_8_gram295_right.bind (run row36647Orientation.signs 4 0x615221a661949164)) = box36647_8_gram303_run0 := by decide +kernel

private theorem box36647_8_gram303_run : box36647_8_gram295_right.bind (run row36647Orientation.signs 4 0x615221a661949164) = box36647_8_gram303_run0 :=
  box36647_8_gram303_run0_eq

private def box36647_8_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram303_run0 0 0 5 6 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram303_left : Option (Grid 11) := box36647_8_gram303_leftRows.map Grid.ofRows
private theorem box36647_8_gram303_left_eq : splitChild? row36647Orientation.signs box36647_8_gram303_run0 0 0 5 6 (122349429750258) false = box36647_8_gram303_left := by decide +kernel

private def box36647_8_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram303_run0 0 0 5 6 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram303_right : Option (Grid 11) := box36647_8_gram303_rightRows.map Grid.ofRows
private theorem box36647_8_gram303_right_eq : splitChild? row36647Orientation.signs box36647_8_gram303_run0 0 0 5 6 (122349429750258) true = box36647_8_gram303_right := by decide +kernel

private def box36647_8_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram303_left.bind (run row36647Orientation.signs 8 0x605454625062605265425061604142104065605460525042506140515021426521656152))).map Grid.toRows)
private def box36647_8_gram304_run0 : Option (Grid 11) := box36647_8_gram304_run0Rows.map Grid.ofRows
private theorem box36647_8_gram304_run0_eq : (box36647_8_gram303_left.bind (run row36647Orientation.signs 8 0x605454625062605265425061604142104065605460525042506140515021426521656152)) = box36647_8_gram304_run0 := by decide +kernel

private def box36647_8_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram304_run0.bind (run row36647Orientation.signs 8 0x6054546250626052654250616041421040656054))).map Grid.toRows)
private def box36647_8_gram304_run8 : Option (Grid 11) := box36647_8_gram304_run8Rows.map Grid.ofRows
private theorem box36647_8_gram304_run8_eq : (box36647_8_gram304_run0.bind (run row36647Orientation.signs 8 0x6054546250626052654250616041421040656054)) = box36647_8_gram304_run8 := by decide +kernel

private def box36647_8_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram304_run8.bind (run row36647Orientation.signs 2 0x60545462))).map Grid.toRows)
private def box36647_8_gram304_run16 : Option (Grid 11) := box36647_8_gram304_run16Rows.map Grid.ofRows
private theorem box36647_8_gram304_run16_eq : (box36647_8_gram304_run8.bind (run row36647Orientation.signs 2 0x60545462)) = box36647_8_gram304_run16 := by decide +kernel

private theorem box36647_8_gram304_run : box36647_8_gram303_left.bind (run row36647Orientation.signs 18 0x605454625062605265425061604142104065605460525042506140515021426521656152) = box36647_8_gram304_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x605454625062605265425061604142104065605460525042506140515021426521656152 box36647_8_gram304_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6054546250626052654250616041421040656054 box36647_8_gram304_run8_eq (box36647_8_gram304_run16_eq))

def box36647_8_gram304 : Tree 11 := .close 18 0x605454625062605265425061604142104065605460525042506140515021426521656152
private theorem box36647_8_gram304_checked : box36647_8_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram303_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram304_run (by decide +kernel)

private def box36647_8_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram303_right.bind (run row36647Orientation.signs 8 0x60525061604140655062615260525061))).map Grid.toRows)
private def box36647_8_gram305_run0 : Option (Grid 11) := box36647_8_gram305_run0Rows.map Grid.ofRows
private theorem box36647_8_gram305_run0_eq : (box36647_8_gram303_right.bind (run row36647Orientation.signs 8 0x60525061604140655062615260525061)) = box36647_8_gram305_run0 := by decide +kernel

private theorem box36647_8_gram305_run : box36647_8_gram303_right.bind (run row36647Orientation.signs 8 0x60525061604140655062615260525061) = box36647_8_gram305_run0 :=
  box36647_8_gram305_run0_eq

def box36647_8_gram305 : Tree 11 := .close 8 0x60525061604140655062615260525061
private theorem box36647_8_gram305_checked : box36647_8_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram303_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram305_run (by decide +kernel)

def box36647_8_gram303 : Tree 11 := .split 4 0x615221a661949164 5 6 (122349429750258) box36647_8_gram304 box36647_8_gram305
private theorem box36647_8_gram303_checked : box36647_8_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram295_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram303_run box36647_8_gram303_left_eq box36647_8_gram303_right_eq box36647_8_gram304_checked box36647_8_gram305_checked

def box36647_8_gram295 : Tree 11 := .split 6 0x615221a66152619491544251 4 6 (-122349429750259) box36647_8_gram296 box36647_8_gram303
private theorem box36647_8_gram295_checked : box36647_8_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram294_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram295_run box36647_8_gram295_left_eq box36647_8_gram295_right_eq box36647_8_gram296_checked box36647_8_gram303_checked

private def box36647_8_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram294_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464526152425142a621a661949564915464524251))).map Grid.toRows)
private def box36647_8_gram306_run0 : Option (Grid 11) := box36647_8_gram306_run0Rows.map Grid.ofRows
private theorem box36647_8_gram306_run0_eq : (box36647_8_gram294_right.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464526152425142a621a661949564915464524251)) = box36647_8_gram306_run0 := by decide +kernel

private def box36647_8_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram306_run0.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464526152))).map Grid.toRows)
private def box36647_8_gram306_run8 : Option (Grid 11) := box36647_8_gram306_run8Rows.map Grid.ofRows
private theorem box36647_8_gram306_run8_eq : (box36647_8_gram306_run0.bind (run row36647Orientation.signs 8 0x6542425121a642656194915464526152)) = box36647_8_gram306_run8 := by decide +kernel

private theorem box36647_8_gram306_run : box36647_8_gram294_right.bind (run row36647Orientation.signs 16 0x6542425121a642656194915464526152425142a621a661949564915464524251) = box36647_8_gram306_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x6542425121a642656194915464526152425142a621a661949564915464524251 box36647_8_gram306_run0_eq (box36647_8_gram306_run8_eq)

def box36647_8_gram306 : Tree 11 := .close 16 0x6542425121a642656194915464526152425142a621a661949564915464524251
private theorem box36647_8_gram306_checked : box36647_8_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram294_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram306_run (by decide +kernel)

def box36647_8_gram294 : Tree 11 := .split 5 0x21a6615242a621a5a265 4 5 (21366643384856) box36647_8_gram295 box36647_8_gram306
private theorem box36647_8_gram294_checked : box36647_8_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram293_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram294_run box36647_8_gram294_left_eq box36647_8_gram294_right_eq box36647_8_gram295_checked box36647_8_gram306_checked

private def box36647_8_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram293_right.bind (run row36647Orientation.signs 4 0x927621a5a2657652))).map Grid.toRows)
private def box36647_8_gram307_run0 : Option (Grid 11) := box36647_8_gram307_run0Rows.map Grid.ofRows
private theorem box36647_8_gram307_run0_eq : (box36647_8_gram293_right.bind (run row36647Orientation.signs 4 0x927621a5a2657652)) = box36647_8_gram307_run0 := by decide +kernel

private theorem box36647_8_gram307_run : box36647_8_gram293_right.bind (run row36647Orientation.signs 4 0x927621a5a2657652) = box36647_8_gram307_run0 :=
  box36647_8_gram307_run0_eq

private def box36647_8_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram307_run0 0 0 4 5 (21366643384856) false).map Grid.toRows)
private def box36647_8_gram307_left : Option (Grid 11) := box36647_8_gram307_leftRows.map Grid.ofRows
private theorem box36647_8_gram307_left_eq : splitChild? row36647Orientation.signs box36647_8_gram307_run0 0 0 4 5 (21366643384856) false = box36647_8_gram307_left := by decide +kernel

private def box36647_8_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram307_run0 0 0 4 5 (21366643384856) true).map Grid.toRows)
private def box36647_8_gram307_right : Option (Grid 11) := box36647_8_gram307_rightRows.map Grid.ofRows
private theorem box36647_8_gram307_right_eq : splitChild? row36647Orientation.signs box36647_8_gram307_run0 0 0 4 5 (21366643384856) true = box36647_8_gram307_right := by decide +kernel

private def box36647_8_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram307_left.bind (run row36647Orientation.signs 8 0x90416052405191545062a45142515041))).map Grid.toRows)
private def box36647_8_gram308_run0 : Option (Grid 11) := box36647_8_gram308_run0Rows.map Grid.ofRows
private theorem box36647_8_gram308_run0_eq : (box36647_8_gram307_left.bind (run row36647Orientation.signs 8 0x90416052405191545062a45142515041)) = box36647_8_gram308_run0 := by decide +kernel

private theorem box36647_8_gram308_run : box36647_8_gram307_left.bind (run row36647Orientation.signs 8 0x90416052405191545062a45142515041) = box36647_8_gram308_run0 :=
  box36647_8_gram308_run0_eq

private def box36647_8_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram308_run0 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram308_left : Option (Grid 11) := box36647_8_gram308_leftRows.map Grid.ofRows
private theorem box36647_8_gram308_left_eq : splitChild? row36647Orientation.signs box36647_8_gram308_run0 0 0 4 6 (-122349429750259) false = box36647_8_gram308_left := by decide +kernel

private def box36647_8_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram308_run0 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram308_right : Option (Grid 11) := box36647_8_gram308_rightRows.map Grid.ofRows
private theorem box36647_8_gram308_right_eq : splitChild? row36647Orientation.signs box36647_8_gram308_run0 0 0 4 6 (-122349429750259) true = box36647_8_gram308_right := by decide +kernel

private def box36647_8_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram308_left.bind (run row36647Orientation.signs 2 0x42a6a465))).map Grid.toRows)
private def box36647_8_gram309_run0 : Option (Grid 11) := box36647_8_gram309_run0Rows.map Grid.ofRows
private theorem box36647_8_gram309_run0_eq : (box36647_8_gram308_left.bind (run row36647Orientation.signs 2 0x42a6a465)) = box36647_8_gram309_run0 := by decide +kernel

private theorem box36647_8_gram309_run : box36647_8_gram308_left.bind (run row36647Orientation.signs 2 0x42a6a465) = box36647_8_gram309_run0 :=
  box36647_8_gram309_run0_eq

private def box36647_8_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram309_run0 0 0 5 6 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram309_left : Option (Grid 11) := box36647_8_gram309_leftRows.map Grid.ofRows
private theorem box36647_8_gram309_left_eq : splitChild? row36647Orientation.signs box36647_8_gram309_run0 0 0 5 6 (172840822932959) false = box36647_8_gram309_left := by decide +kernel

private def box36647_8_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram309_run0 0 0 5 6 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram309_right : Option (Grid 11) := box36647_8_gram309_rightRows.map Grid.ofRows
private theorem box36647_8_gram309_right_eq : splitChild? row36647Orientation.signs box36647_8_gram309_run0 0 0 5 6 (172840822932959) true = box36647_8_gram309_right := by decide +kernel

private def box36647_8_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram309_left.bind (run row36647Orientation.signs 2 0x42655062))).map Grid.toRows)
private def box36647_8_gram310_run0 : Option (Grid 11) := box36647_8_gram310_run0Rows.map Grid.ofRows
private theorem box36647_8_gram310_run0_eq : (box36647_8_gram309_left.bind (run row36647Orientation.signs 2 0x42655062)) = box36647_8_gram310_run0 := by decide +kernel

private theorem box36647_8_gram310_run : box36647_8_gram309_left.bind (run row36647Orientation.signs 2 0x42655062) = box36647_8_gram310_run0 :=
  box36647_8_gram310_run0_eq

private def box36647_8_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram310_run0 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram310_left : Option (Grid 11) := box36647_8_gram310_leftRows.map Grid.ofRows
private theorem box36647_8_gram310_left_eq : splitChild? row36647Orientation.signs box36647_8_gram310_run0 0 0 4 5 (8743795089181) false = box36647_8_gram310_left := by decide +kernel

private def box36647_8_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram310_run0 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram310_right : Option (Grid 11) := box36647_8_gram310_rightRows.map Grid.ofRows
private theorem box36647_8_gram310_right_eq : splitChild? row36647Orientation.signs box36647_8_gram310_run0 0 0 4 5 (8743795089181) true = box36647_8_gram310_right := by decide +kernel

private def box36647_8_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram310_left.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a964986490546452406142108096a46586a461949864956460546452615260524052504290414210a465426591542154a05240525041))).map Grid.toRows)
private def box36647_8_gram311_run0 : Option (Grid 11) := box36647_8_gram311_run0Rows.map Grid.ofRows
private theorem box36647_8_gram311_run0_eq : (box36647_8_gram310_left.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a964986490546452406142108096a46586a461949864956460546452615260524052504290414210a465426591542154a05240525041)) = box36647_8_gram311_run0 := by decide +kernel

private def box36647_8_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram311_run0.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a964986490546452406142108096a46586a46194986495646054645261526052405250429041))).map Grid.toRows)
private def box36647_8_gram311_run8 : Option (Grid 11) := box36647_8_gram311_run8Rows.map Grid.ofRows
private theorem box36647_8_gram311_run8_eq : (box36647_8_gram311_run0.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a964986490546452406142108096a46586a46194986495646054645261526052405250429041)) = box36647_8_gram311_run8 := by decide +kernel

private def box36647_8_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram311_run8.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a964986490546452406142108096a46586a461949864))).map Grid.toRows)
private def box36647_8_gram311_run16 : Option (Grid 11) := box36647_8_gram311_run16Rows.map Grid.ofRows
private theorem box36647_8_gram311_run16_eq : (box36647_8_gram311_run8.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a964986490546452406142108096a46586a461949864)) = box36647_8_gram311_run16 := by decide +kernel

private def box36647_8_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram311_run16.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a96498649054))).map Grid.toRows)
private def box36647_8_gram311_run24 : Option (Grid 11) := box36647_8_gram311_run24Rows.map Grid.ofRows
private theorem box36647_8_gram311_run24_eq : (box36647_8_gram311_run16.bind (run row36647Orientation.signs 8 0x65a0a098809686a4a084a96498649054)) = box36647_8_gram311_run24 := by decide +kernel

private theorem box36647_8_gram311_run : box36647_8_gram310_left.bind (run row36647Orientation.signs 32 0x65a0a098809686a4a084a964986490546452406142108096a46586a461949864956460546452615260524052504290414210a465426591542154a05240525041) = box36647_8_gram311_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x65a0a098809686a4a084a964986490546452406142108096a46586a461949864956460546452615260524052504290414210a465426591542154a05240525041 box36647_8_gram311_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x65a0a098809686a4a084a964986490546452406142108096a46586a46194986495646054645261526052405250429041 box36647_8_gram311_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x65a0a098809686a4a084a964986490546452406142108096a46586a461949864 box36647_8_gram311_run16_eq (box36647_8_gram311_run24_eq)))

def box36647_8_gram311 : Tree 11 := .close 32 0x65a0a098809686a4a084a964986490546452406142108096a46586a461949864956460546452615260524052504290414210a465426591542154a05240525041
private theorem box36647_8_gram311_checked : box36647_8_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram310_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram311_run (by decide +kernel)

private def box36647_8_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram310_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_8_gram312_run0 : Option (Grid 11) := box36647_8_gram312_run0Rows.map Grid.ofRows
private theorem box36647_8_gram312_run0_eq : (box36647_8_gram310_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_8_gram312_run0 := by decide +kernel

private theorem box36647_8_gram312_run : box36647_8_gram310_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_8_gram312_run0 :=
  box36647_8_gram312_run0_eq

def box36647_8_gram312 : Tree 11 := .close 2 0x65424251
private theorem box36647_8_gram312_checked : box36647_8_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram310_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram312_run (by decide +kernel)

def box36647_8_gram310 : Tree 11 := .split 2 0x42655062 4 5 (8743795089181) box36647_8_gram311 box36647_8_gram312
private theorem box36647_8_gram310_checked : box36647_8_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram309_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram310_run box36647_8_gram310_left_eq box36647_8_gram310_right_eq box36647_8_gram311_checked box36647_8_gram312_checked

private def box36647_8_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram309_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_8_gram313_run0 : Option (Grid 11) := box36647_8_gram313_run0Rows.map Grid.ofRows
private theorem box36647_8_gram313_run0_eq : (box36647_8_gram309_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_8_gram313_run0 := by decide +kernel

private theorem box36647_8_gram313_run : box36647_8_gram309_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_8_gram313_run0 :=
  box36647_8_gram313_run0_eq

private def box36647_8_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram313_run0 0 0 5 6 (185463671228634) false).map Grid.toRows)
private def box36647_8_gram313_left : Option (Grid 11) := box36647_8_gram313_leftRows.map Grid.ofRows
private theorem box36647_8_gram313_left_eq : splitChild? row36647Orientation.signs box36647_8_gram313_run0 0 0 5 6 (185463671228634) false = box36647_8_gram313_left := by decide +kernel

private def box36647_8_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram313_run0 0 0 5 6 (185463671228634) true).map Grid.toRows)
private def box36647_8_gram313_right : Option (Grid 11) := box36647_8_gram313_rightRows.map Grid.ofRows
private theorem box36647_8_gram313_right_eq : splitChild? row36647Orientation.signs box36647_8_gram313_run0 0 0 5 6 (185463671228634) true = box36647_8_gram313_right := by decide +kernel

private def box36647_8_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram313_left.bind (run row36647Orientation.signs 7 0x5062986486a421a5a465a2654265))).map Grid.toRows)
private def box36647_8_gram314_run0 : Option (Grid 11) := box36647_8_gram314_run0Rows.map Grid.ofRows
private theorem box36647_8_gram314_run0_eq : (box36647_8_gram313_left.bind (run row36647Orientation.signs 7 0x5062986486a421a5a465a2654265)) = box36647_8_gram314_run0 := by decide +kernel

private theorem box36647_8_gram314_run : box36647_8_gram313_left.bind (run row36647Orientation.signs 7 0x5062986486a421a5a465a2654265) = box36647_8_gram314_run0 :=
  box36647_8_gram314_run0_eq

private def box36647_8_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram314_run0 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram314_left : Option (Grid 11) := box36647_8_gram314_leftRows.map Grid.ofRows
private theorem box36647_8_gram314_left_eq : splitChild? row36647Orientation.signs box36647_8_gram314_run0 0 0 4 5 (8743795089181) false = box36647_8_gram314_left := by decide +kernel

private def box36647_8_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram314_run0 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram314_right : Option (Grid 11) := box36647_8_gram314_rightRows.map Grid.ofRows
private theorem box36647_8_gram314_right_eq : splitChild? row36647Orientation.signs box36647_8_gram314_run0 0 0 4 5 (8743795089181) true = box36647_8_gram314_right := by decide +kernel

private def box36647_8_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram314_left.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a96498649154905460546452a05260524052504242108096a465426590546052405242515041))).map Grid.toRows)
private def box36647_8_gram315_run0 : Option (Grid 11) := box36647_8_gram315_run0Rows.map Grid.ofRows
private theorem box36647_8_gram315_run0_eq : (box36647_8_gram314_left.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a96498649154905460546452a05260524052504242108096a465426590546052405242515041)) = box36647_8_gram315_run0 := by decide +kernel

private def box36647_8_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram315_run0.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a96498649154905460546452a0526052405250424210))).map Grid.toRows)
private def box36647_8_gram315_run8 : Option (Grid 11) := box36647_8_gram315_run8Rows.map Grid.ofRows
private theorem box36647_8_gram315_run8_eq : (box36647_8_gram315_run0.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a96498649154905460546452a0526052405250424210)) = box36647_8_gram315_run8 := by decide +kernel

private def box36647_8_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram315_run8.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a96498649154))).map Grid.toRows)
private def box36647_8_gram315_run16 : Option (Grid 11) := box36647_8_gram315_run16Rows.map Grid.ofRows
private theorem box36647_8_gram315_run16_eq : (box36647_8_gram315_run8.bind (run row36647Orientation.signs 8 0x941090a840a88096a06586a4a084a96498649154)) = box36647_8_gram315_run16 := by decide +kernel

private def box36647_8_gram315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram315_run16.bind (run row36647Orientation.signs 2 0x941090a8))).map Grid.toRows)
private def box36647_8_gram315_run24 : Option (Grid 11) := box36647_8_gram315_run24Rows.map Grid.ofRows
private theorem box36647_8_gram315_run24_eq : (box36647_8_gram315_run16.bind (run row36647Orientation.signs 2 0x941090a8)) = box36647_8_gram315_run24 := by decide +kernel

private theorem box36647_8_gram315_run : box36647_8_gram314_left.bind (run row36647Orientation.signs 26 0x941090a840a88096a06586a4a084a96498649154905460546452a05260524052504242108096a465426590546052405242515041) = box36647_8_gram315_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x941090a840a88096a06586a4a084a96498649154905460546452a05260524052504242108096a465426590546052405242515041 box36647_8_gram315_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x941090a840a88096a06586a4a084a96498649154905460546452a0526052405250424210 box36647_8_gram315_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x941090a840a88096a06586a4a084a96498649154 box36647_8_gram315_run16_eq (box36647_8_gram315_run24_eq)))

def box36647_8_gram315 : Tree 11 := .close 26 0x941090a840a88096a06586a4a084a96498649154905460546452a05260524052504242108096a465426590546052405242515041
private theorem box36647_8_gram315_checked : box36647_8_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram314_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram315_run (by decide +kernel)

private def box36647_8_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram314_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_8_gram316_run0 : Option (Grid 11) := box36647_8_gram316_run0Rows.map Grid.ofRows
private theorem box36647_8_gram316_run0_eq : (box36647_8_gram314_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_8_gram316_run0 := by decide +kernel

private theorem box36647_8_gram316_run : box36647_8_gram314_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_8_gram316_run0 :=
  box36647_8_gram316_run0_eq

def box36647_8_gram316 : Tree 11 := .close 2 0x65424251
private theorem box36647_8_gram316_checked : box36647_8_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram314_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram316_run (by decide +kernel)

def box36647_8_gram314 : Tree 11 := .split 7 0x5062986486a421a5a465a2654265 4 5 (8743795089181) box36647_8_gram315 box36647_8_gram316
private theorem box36647_8_gram314_checked : box36647_8_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram313_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram314_run box36647_8_gram314_left_eq box36647_8_gram314_right_eq box36647_8_gram315_checked box36647_8_gram316_checked

private def box36647_8_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram313_right.bind (run row36647Orientation.signs 8 0x637232709864506261527041957676a521a5a17586a471a2a7527495a765a465a2654265))).map Grid.toRows)
private def box36647_8_gram317_run0 : Option (Grid 11) := box36647_8_gram317_run0Rows.map Grid.ofRows
private theorem box36647_8_gram317_run0_eq : (box36647_8_gram313_right.bind (run row36647Orientation.signs 8 0x637232709864506261527041957676a521a5a17586a471a2a7527495a765a465a2654265)) = box36647_8_gram317_run0 := by decide +kernel

private def box36647_8_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram317_run0.bind (run row36647Orientation.signs 8 0x637232709864506261527041957676a521a5a175))).map Grid.toRows)
private def box36647_8_gram317_run8 : Option (Grid 11) := box36647_8_gram317_run8Rows.map Grid.ofRows
private theorem box36647_8_gram317_run8_eq : (box36647_8_gram317_run0.bind (run row36647Orientation.signs 8 0x637232709864506261527041957676a521a5a175)) = box36647_8_gram317_run8 := by decide +kernel

private def box36647_8_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram317_run8.bind (run row36647Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box36647_8_gram317_run16 : Option (Grid 11) := box36647_8_gram317_run16Rows.map Grid.ofRows
private theorem box36647_8_gram317_run16_eq : (box36647_8_gram317_run8.bind (run row36647Orientation.signs 2 0x63723270)) = box36647_8_gram317_run16 := by decide +kernel

private theorem box36647_8_gram317_run : box36647_8_gram313_right.bind (run row36647Orientation.signs 18 0x637232709864506261527041957676a521a5a17586a471a2a7527495a765a465a2654265) = box36647_8_gram317_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x637232709864506261527041957676a521a5a17586a471a2a7527495a765a465a2654265 box36647_8_gram317_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x637232709864506261527041957676a521a5a175 box36647_8_gram317_run8_eq (box36647_8_gram317_run16_eq))

private def box36647_8_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram317_run16 0 0 4 5 (8743795089181) false).map Grid.toRows)
private def box36647_8_gram317_left : Option (Grid 11) := box36647_8_gram317_leftRows.map Grid.ofRows
private theorem box36647_8_gram317_left_eq : splitChild? row36647Orientation.signs box36647_8_gram317_run16 0 0 4 5 (8743795089181) false = box36647_8_gram317_left := by decide +kernel

private def box36647_8_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram317_run16 0 0 4 5 (8743795089181) true).map Grid.toRows)
private def box36647_8_gram317_right : Option (Grid 11) := box36647_8_gram317_rightRows.map Grid.ofRows
private theorem box36647_8_gram317_right_eq : splitChild? row36647Orientation.signs box36647_8_gram317_run16 0 0 4 5 (8743795089181) true = box36647_8_gram317_right := by decide +kernel

private def box36647_8_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram317_left.bind (run row36647Orientation.signs 8 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a06586a4a0849054a0526052405250427061a321421080963176a46542656194956491542154905450626052405242515041))).map Grid.toRows)
private def box36647_8_gram318_run0 : Option (Grid 11) := box36647_8_gram318_run0Rows.map Grid.ofRows
private theorem box36647_8_gram318_run0_eq : (box36647_8_gram317_left.bind (run row36647Orientation.signs 8 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a06586a4a0849054a0526052405250427061a321421080963176a46542656194956491542154905450626052405242515041)) = box36647_8_gram318_run0 := by decide +kernel

private def box36647_8_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram318_run0.bind (run row36647Orientation.signs 8 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a06586a4a0849054a0526052405250427061a321421080963176a465426561949564))).map Grid.toRows)
private def box36647_8_gram318_run8 : Option (Grid 11) := box36647_8_gram318_run8Rows.map Grid.ofRows
private theorem box36647_8_gram318_run8_eq : (box36647_8_gram318_run0.bind (run row36647Orientation.signs 8 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a06586a4a0849054a0526052405250427061a321421080963176a465426561949564)) = box36647_8_gram318_run8 := by decide +kernel

private def box36647_8_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram318_run8.bind (run row36647Orientation.signs 8 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a06586a4a0849054a0526052405250427061))).map Grid.toRows)
private def box36647_8_gram318_run16 : Option (Grid 11) := box36647_8_gram318_run16Rows.map Grid.ofRows
private theorem box36647_8_gram318_run16_eq : (box36647_8_gram318_run8.bind (run row36647Orientation.signs 8 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a06586a4a0849054a0526052405250427061)) = box36647_8_gram318_run16 := by decide +kernel

private def box36647_8_gram318_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram318_run16.bind (run row36647Orientation.signs 8 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a065))).map Grid.toRows)
private def box36647_8_gram318_run24 : Option (Grid 11) := box36647_8_gram318_run24Rows.map Grid.ofRows
private theorem box36647_8_gram318_run24_eq : (box36647_8_gram318_run16.bind (run row36647Orientation.signs 8 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a065)) = box36647_8_gram318_run24 := by decide +kernel

private def box36647_8_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram318_run24.bind (run row36647Orientation.signs 8 0x60a5a0836052a342504232a15041a321))).map Grid.toRows)
private def box36647_8_gram318_run32 : Option (Grid 11) := box36647_8_gram318_run32Rows.map Grid.ofRows
private theorem box36647_8_gram318_run32_eq : (box36647_8_gram318_run24.bind (run row36647Orientation.signs 8 0x60a5a0836052a342504232a15041a321)) = box36647_8_gram318_run32 := by decide +kernel

private theorem box36647_8_gram318_run : box36647_8_gram317_left.bind (run row36647Orientation.signs 40 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a06586a4a0849054a0526052405250427061a321421080963176a46542656194956491542154905450626052405242515041) = box36647_8_gram318_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a06586a4a0849054a0526052405250427061a321421080963176a46542656194956491542154905450626052405242515041 box36647_8_gram318_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a06586a4a0849054a0526052405250427061a321421080963176a465426561949564 box36647_8_gram318_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a06586a4a0849054a0526052405250427061 box36647_8_gram318_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a065 box36647_8_gram318_run24_eq (box36647_8_gram318_run32_eq))))

def box36647_8_gram318 : Tree 11 := .close 40 0x60a5a0836052a342504232a15041a321327031404310421043a840a88096a06586a4a0849054a0526052405250427061a321421080963176a46542656194956491542154905450626052405242515041
private theorem box36647_8_gram318_checked : box36647_8_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram317_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram318_run (by decide +kernel)

private def box36647_8_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram317_right.bind (run row36647Orientation.signs 4 0x6254546265424251))).map Grid.toRows)
private def box36647_8_gram319_run0 : Option (Grid 11) := box36647_8_gram319_run0Rows.map Grid.ofRows
private theorem box36647_8_gram319_run0_eq : (box36647_8_gram317_right.bind (run row36647Orientation.signs 4 0x6254546265424251)) = box36647_8_gram319_run0 := by decide +kernel

private theorem box36647_8_gram319_run : box36647_8_gram317_right.bind (run row36647Orientation.signs 4 0x6254546265424251) = box36647_8_gram319_run0 :=
  box36647_8_gram319_run0_eq

def box36647_8_gram319 : Tree 11 := .close 4 0x6254546265424251
private theorem box36647_8_gram319_checked : box36647_8_gram319.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram317_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram319_run (by decide +kernel)

def box36647_8_gram317 : Tree 11 := .split 18 0x637232709864506261527041957676a521a5a17586a471a2a7527495a765a465a2654265 4 5 (8743795089181) box36647_8_gram318 box36647_8_gram319
private theorem box36647_8_gram317_checked : box36647_8_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram313_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram317_run box36647_8_gram317_left_eq box36647_8_gram317_right_eq box36647_8_gram318_checked box36647_8_gram319_checked

def box36647_8_gram313 : Tree 11 := .split 1 0x9564 5 6 (185463671228634) box36647_8_gram314 box36647_8_gram317
private theorem box36647_8_gram313_checked : box36647_8_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram309_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram313_run box36647_8_gram313_left_eq box36647_8_gram313_right_eq box36647_8_gram314_checked box36647_8_gram317_checked

def box36647_8_gram309 : Tree 11 := .split 2 0x42a6a465 5 6 (172840822932959) box36647_8_gram310 box36647_8_gram313
private theorem box36647_8_gram309_checked : box36647_8_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram308_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram309_run box36647_8_gram309_left_eq box36647_8_gram309_right_eq box36647_8_gram310_checked box36647_8_gram313_checked

private def box36647_8_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram308_right.bind (run row36647Orientation.signs 5 0x2154426542a6a4656194))).map Grid.toRows)
private def box36647_8_gram320_run0 : Option (Grid 11) := box36647_8_gram320_run0Rows.map Grid.ofRows
private theorem box36647_8_gram320_run0_eq : (box36647_8_gram308_right.bind (run row36647Orientation.signs 5 0x2154426542a6a4656194)) = box36647_8_gram320_run0 := by decide +kernel

private theorem box36647_8_gram320_run : box36647_8_gram308_right.bind (run row36647Orientation.signs 5 0x2154426542a6a4656194) = box36647_8_gram320_run0 :=
  box36647_8_gram320_run0_eq

private def box36647_8_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram320_run0 0 0 5 6 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram320_left : Option (Grid 11) := box36647_8_gram320_leftRows.map Grid.ofRows
private theorem box36647_8_gram320_left_eq : splitChild? row36647Orientation.signs box36647_8_gram320_run0 0 0 5 6 (172840822932959) false = box36647_8_gram320_left := by decide +kernel

private def box36647_8_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram320_run0 0 0 5 6 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram320_right : Option (Grid 11) := box36647_8_gram320_rightRows.map Grid.ofRows
private theorem box36647_8_gram320_right_eq : splitChild? row36647Orientation.signs box36647_8_gram320_run0 0 0 5 6 (172840822932959) true = box36647_8_gram320_right := by decide +kernel

private def box36647_8_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram320_left.bind (run row36647Orientation.signs 8 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a06150619051604121504210a465406586a461949564916460546452615260525042405121a6a465a2654265619491645062645261526052))).map Grid.toRows)
private def box36647_8_gram321_run0 : Option (Grid 11) := box36647_8_gram321_run0Rows.map Grid.ofRows
private theorem box36647_8_gram321_run0_eq : (box36647_8_gram320_left.bind (run row36647Orientation.signs 8 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a06150619051604121504210a465406586a461949564916460546452615260525042405121a6a465a2654265619491645062645261526052)) = box36647_8_gram321_run0 := by decide +kernel

private def box36647_8_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram321_run0.bind (run row36647Orientation.signs 8 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a06150619051604121504210a465406586a461949564916460546452615260525042405121a6a465))).map Grid.toRows)
private def box36647_8_gram321_run8 : Option (Grid 11) := box36647_8_gram321_run8Rows.map Grid.ofRows
private theorem box36647_8_gram321_run8_eq : (box36647_8_gram321_run0.bind (run row36647Orientation.signs 8 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a06150619051604121504210a465406586a461949564916460546452615260525042405121a6a465)) = box36647_8_gram321_run8 := by decide +kernel

private def box36647_8_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram321_run8.bind (run row36647Orientation.signs 8 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a06150619051604121504210a465406586a4619495649164))).map Grid.toRows)
private def box36647_8_gram321_run16 : Option (Grid 11) := box36647_8_gram321_run16Rows.map Grid.ofRows
private theorem box36647_8_gram321_run16_eq : (box36647_8_gram321_run8.bind (run row36647Orientation.signs 8 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a06150619051604121504210a465406586a4619495649164)) = box36647_8_gram321_run16 := by decide +kernel

private def box36647_8_gram321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram321_run16.bind (run row36647Orientation.signs 8 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a061506190516041))).map Grid.toRows)
private def box36647_8_gram321_run24 : Option (Grid 11) := box36647_8_gram321_run24Rows.map Grid.ofRows
private theorem box36647_8_gram321_run24_eq : (box36647_8_gram321_run16.bind (run row36647Orientation.signs 8 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a061506190516041)) = box36647_8_gram321_run24 := by decide +kernel

private def box36647_8_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram321_run24.bind (run row36647Orientation.signs 8 0x951090a88096a06586a4a9649864956491649054a062))).map Grid.toRows)
private def box36647_8_gram321_run32 : Option (Grid 11) := box36647_8_gram321_run32Rows.map Grid.ofRows
private theorem box36647_8_gram321_run32_eq : (box36647_8_gram321_run24.bind (run row36647Orientation.signs 8 0x951090a88096a06586a4a9649864956491649054a062)) = box36647_8_gram321_run32 := by decide +kernel

private def box36647_8_gram321_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram321_run32.bind (run row36647Orientation.signs 3 0x951090a88096))).map Grid.toRows)
private def box36647_8_gram321_run40 : Option (Grid 11) := box36647_8_gram321_run40Rows.map Grid.ofRows
private theorem box36647_8_gram321_run40_eq : (box36647_8_gram321_run32.bind (run row36647Orientation.signs 3 0x951090a88096)) = box36647_8_gram321_run40 := by decide +kernel

private theorem box36647_8_gram321_run : box36647_8_gram320_left.bind (run row36647Orientation.signs 43 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a06150619051604121504210a465406586a461949564916460546452615260525042405121a6a465a2654265619491645062645261526052) = box36647_8_gram321_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a06150619051604121504210a465406586a461949564916460546452615260525042405121a6a465a2654265619491645062645261526052 box36647_8_gram321_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a06150619051604121504210a465406586a461949564916460546452615260525042405121a6a465 box36647_8_gram321_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a06150619051604121504210a465406586a4619495649164 box36647_8_gram321_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a061506190516041 box36647_8_gram321_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x951090a88096a06586a4a9649864956491649054a062 box36647_8_gram321_run32_eq (box36647_8_gram321_run40_eq)))))

def box36647_8_gram321 : Tree 11 := .close 43 0x951090a88096a06586a4a9649864956491649054a0625062645261526052a06150619051604121504210a465406586a461949564916460546452615260525042405121a6a465a2654265619491645062645261526052
private theorem box36647_8_gram321_checked : box36647_8_gram321.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram320_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram321_run (by decide +kernel)

private def box36647_8_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram320_right.bind (run row36647Orientation.signs 8 0x54624210405121505042405142655062))).map Grid.toRows)
private def box36647_8_gram322_run0 : Option (Grid 11) := box36647_8_gram322_run0Rows.map Grid.ofRows
private theorem box36647_8_gram322_run0_eq : (box36647_8_gram320_right.bind (run row36647Orientation.signs 8 0x54624210405121505042405142655062)) = box36647_8_gram322_run0 := by decide +kernel

private theorem box36647_8_gram322_run : box36647_8_gram320_right.bind (run row36647Orientation.signs 8 0x54624210405121505042405142655062) = box36647_8_gram322_run0 :=
  box36647_8_gram322_run0_eq

def box36647_8_gram322 : Tree 11 := .close 8 0x54624210405121505042405142655062
private theorem box36647_8_gram322_checked : box36647_8_gram322.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram320_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram322_run (by decide +kernel)

def box36647_8_gram320 : Tree 11 := .split 5 0x2154426542a6a4656194 5 6 (172840822932959) box36647_8_gram321 box36647_8_gram322
private theorem box36647_8_gram320_checked : box36647_8_gram320.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram308_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram320_run box36647_8_gram320_left_eq box36647_8_gram320_right_eq box36647_8_gram321_checked box36647_8_gram322_checked

def box36647_8_gram308 : Tree 11 := .split 8 0x90416052405191545062a45142515041 4 6 (-122349429750259) box36647_8_gram309 box36647_8_gram320
private theorem box36647_8_gram308_checked : box36647_8_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram307_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram308_run box36647_8_gram308_left_eq box36647_8_gram308_right_eq box36647_8_gram309_checked box36647_8_gram320_checked

private def box36647_8_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram307_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_8_gram323_run0 : Option (Grid 11) := box36647_8_gram323_run0Rows.map Grid.ofRows
private theorem box36647_8_gram323_run0_eq : (box36647_8_gram307_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_8_gram323_run0 := by decide +kernel

private theorem box36647_8_gram323_run : box36647_8_gram307_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_8_gram323_run0 :=
  box36647_8_gram323_run0_eq

private def box36647_8_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram323_run0 0 0 4 6 (-122349429750259) false).map Grid.toRows)
private def box36647_8_gram323_left : Option (Grid 11) := box36647_8_gram323_leftRows.map Grid.ofRows
private theorem box36647_8_gram323_left_eq : splitChild? row36647Orientation.signs box36647_8_gram323_run0 0 0 4 6 (-122349429750259) false = box36647_8_gram323_left := by decide +kernel

private def box36647_8_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram323_run0 0 0 4 6 (-122349429750259) true).map Grid.toRows)
private def box36647_8_gram323_right : Option (Grid 11) := box36647_8_gram323_rightRows.map Grid.ofRows
private theorem box36647_8_gram323_right_eq : splitChild? row36647Orientation.signs box36647_8_gram323_run0 0 0 4 6 (-122349429750259) true = box36647_8_gram323_right := by decide +kernel

private def box36647_8_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram323_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_8_gram324_run0 : Option (Grid 11) := box36647_8_gram324_run0Rows.map Grid.ofRows
private theorem box36647_8_gram324_run0_eq : (box36647_8_gram323_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_8_gram324_run0 := by decide +kernel

private theorem box36647_8_gram324_run : box36647_8_gram323_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_8_gram324_run0 :=
  box36647_8_gram324_run0_eq

private def box36647_8_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram324_run0 0 0 5 6 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram324_left : Option (Grid 11) := box36647_8_gram324_leftRows.map Grid.ofRows
private theorem box36647_8_gram324_left_eq : splitChild? row36647Orientation.signs box36647_8_gram324_run0 0 0 5 6 (172840822932959) false = box36647_8_gram324_left := by decide +kernel

private def box36647_8_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram324_run0 0 0 5 6 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram324_right : Option (Grid 11) := box36647_8_gram324_rightRows.map Grid.ofRows
private theorem box36647_8_gram324_right_eq : splitChild? row36647Orientation.signs box36647_8_gram324_run0 0 0 5 6 (172840822932959) true = box36647_8_gram324_right := by decide +kernel

private def box36647_8_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram324_left.bind (run row36647Orientation.signs 8 0x625454626542425142a621a6a465a2656152))).map Grid.toRows)
private def box36647_8_gram325_run0 : Option (Grid 11) := box36647_8_gram325_run0Rows.map Grid.ofRows
private theorem box36647_8_gram325_run0_eq : (box36647_8_gram324_left.bind (run row36647Orientation.signs 8 0x625454626542425142a621a6a465a2656152)) = box36647_8_gram325_run0 := by decide +kernel

private def box36647_8_gram325_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram325_run0.bind (run row36647Orientation.signs 1 0x6254))).map Grid.toRows)
private def box36647_8_gram325_run8 : Option (Grid 11) := box36647_8_gram325_run8Rows.map Grid.ofRows
private theorem box36647_8_gram325_run8_eq : (box36647_8_gram325_run0.bind (run row36647Orientation.signs 1 0x6254)) = box36647_8_gram325_run8 := by decide +kernel

private theorem box36647_8_gram325_run : box36647_8_gram324_left.bind (run row36647Orientation.signs 9 0x625454626542425142a621a6a465a2656152) = box36647_8_gram325_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x625454626542425142a621a6a465a2656152 box36647_8_gram325_run0_eq (box36647_8_gram325_run8_eq)

def box36647_8_gram325 : Tree 11 := .close 9 0x625454626542425142a621a6a465a2656152
private theorem box36647_8_gram325_checked : box36647_8_gram325.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram324_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram325_run (by decide +kernel)

private def box36647_8_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram324_right.bind (run row36647Orientation.signs 8 0x4296927692649254645276424251429621769254615242514297217674626152425142969276217676a561949154a752615221a57495a2659564))).map Grid.toRows)
private def box36647_8_gram326_run0 : Option (Grid 11) := box36647_8_gram326_run0Rows.map Grid.ofRows
private theorem box36647_8_gram326_run0_eq : (box36647_8_gram324_right.bind (run row36647Orientation.signs 8 0x4296927692649254645276424251429621769254615242514297217674626152425142969276217676a561949154a752615221a57495a2659564)) = box36647_8_gram326_run0 := by decide +kernel

private def box36647_8_gram326_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram326_run0.bind (run row36647Orientation.signs 8 0x4296927692649254645276424251429621769254615242514297217674626152425142969276217676a5))).map Grid.toRows)
private def box36647_8_gram326_run8 : Option (Grid 11) := box36647_8_gram326_run8Rows.map Grid.ofRows
private theorem box36647_8_gram326_run8_eq : (box36647_8_gram326_run0.bind (run row36647Orientation.signs 8 0x4296927692649254645276424251429621769254615242514297217674626152425142969276217676a5)) = box36647_8_gram326_run8 := by decide +kernel

private def box36647_8_gram326_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram326_run8.bind (run row36647Orientation.signs 8 0x4296927692649254645276424251429621769254615242514297))).map Grid.toRows)
private def box36647_8_gram326_run16 : Option (Grid 11) := box36647_8_gram326_run16Rows.map Grid.ofRows
private theorem box36647_8_gram326_run16_eq : (box36647_8_gram326_run8.bind (run row36647Orientation.signs 8 0x4296927692649254645276424251429621769254615242514297)) = box36647_8_gram326_run16 := by decide +kernel

private def box36647_8_gram326_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram326_run16.bind (run row36647Orientation.signs 5 0x42969276926492546452))).map Grid.toRows)
private def box36647_8_gram326_run24 : Option (Grid 11) := box36647_8_gram326_run24Rows.map Grid.ofRows
private theorem box36647_8_gram326_run24_eq : (box36647_8_gram326_run16.bind (run row36647Orientation.signs 5 0x42969276926492546452)) = box36647_8_gram326_run24 := by decide +kernel

private theorem box36647_8_gram326_run : box36647_8_gram324_right.bind (run row36647Orientation.signs 29 0x4296927692649254645276424251429621769254615242514297217674626152425142969276217676a561949154a752615221a57495a2659564) = box36647_8_gram326_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x4296927692649254645276424251429621769254615242514297217674626152425142969276217676a561949154a752615221a57495a2659564 box36647_8_gram326_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x4296927692649254645276424251429621769254615242514297217674626152425142969276217676a5 box36647_8_gram326_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x4296927692649254645276424251429621769254615242514297 box36647_8_gram326_run16_eq (box36647_8_gram326_run24_eq)))

def box36647_8_gram326 : Tree 11 := .close 29 0x4296927692649254645276424251429621769254615242514297217674626152425142969276217676a561949154a752615221a57495a2659564
private theorem box36647_8_gram326_checked : box36647_8_gram326.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram324_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram326_run (by decide +kernel)

def box36647_8_gram324 : Tree 11 := .split 3 0x619491549564 5 6 (172840822932959) box36647_8_gram325 box36647_8_gram326
private theorem box36647_8_gram324_checked : box36647_8_gram324.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram323_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram324_run box36647_8_gram324_left_eq box36647_8_gram324_right_eq box36647_8_gram325_checked box36647_8_gram326_checked

private def box36647_8_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram323_right.bind (run row36647Orientation.signs 7 0x6542426565424296925442969564))).map Grid.toRows)
private def box36647_8_gram327_run0 : Option (Grid 11) := box36647_8_gram327_run0Rows.map Grid.ofRows
private theorem box36647_8_gram327_run0_eq : (box36647_8_gram323_right.bind (run row36647Orientation.signs 7 0x6542426565424296925442969564)) = box36647_8_gram327_run0 := by decide +kernel

private theorem box36647_8_gram327_run : box36647_8_gram323_right.bind (run row36647Orientation.signs 7 0x6542426565424296925442969564) = box36647_8_gram327_run0 :=
  box36647_8_gram327_run0_eq

def box36647_8_gram327 : Tree 11 := .close 7 0x6542426565424296925442969564
private theorem box36647_8_gram327_checked : box36647_8_gram327.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram323_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram327_run (by decide +kernel)

def box36647_8_gram323 : Tree 11 := .split 1 0x4251 4 6 (-122349429750259) box36647_8_gram324 box36647_8_gram327
private theorem box36647_8_gram323_checked : box36647_8_gram323.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram307_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram323_run box36647_8_gram323_left_eq box36647_8_gram323_right_eq box36647_8_gram324_checked box36647_8_gram327_checked

def box36647_8_gram307 : Tree 11 := .split 4 0x927621a5a2657652 4 5 (21366643384856) box36647_8_gram308 box36647_8_gram323
private theorem box36647_8_gram307_checked : box36647_8_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram293_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram307_run box36647_8_gram307_left_eq box36647_8_gram307_right_eq box36647_8_gram308_checked box36647_8_gram323_checked

def box36647_8_gram293 : Tree 11 := .split 1 0x6194 5 6 (147595126341609) box36647_8_gram294 box36647_8_gram307
theorem box36647_8_gram293_checked : box36647_8_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram143_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram293_run box36647_8_gram293_left_eq box36647_8_gram293_right_eq box36647_8_gram294_checked box36647_8_gram307_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
