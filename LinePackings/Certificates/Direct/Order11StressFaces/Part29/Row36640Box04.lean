module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36640 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36640_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36640Pattern row36640Cuts (195937194194333, 196367059260328)))).map Grid.toRows)
private def box36640_4_start : Option (Grid 11) := box36640_4_startRows.map Grid.ofRows
private theorem box36640_4_start_eq : (some (angleStart row36640Pattern row36640Cuts (195937194194333, 196367059260328))) = box36640_4_start := by decide +kernel

private def box36640_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_start.bind (run row36640Orientation.signs 5 0x9387a975879375a99387))).map Grid.toRows)
private def box36640_4_gram0_run0 : Option (Grid 11) := box36640_4_gram0_run0Rows.map Grid.ofRows
private theorem box36640_4_gram0_run0_eq : (box36640_4_start.bind (run row36640Orientation.signs 5 0x9387a975879375a99387)) = box36640_4_gram0_run0 := by decide +kernel

private theorem box36640_4_gram0_run : box36640_4_start.bind (run row36640Orientation.signs 5 0x9387a975879375a99387) = box36640_4_gram0_run0 :=
  box36640_4_gram0_run0_eq

private def box36640_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram0_run0 0 0 4 5 (100777516084620) false).map Grid.toRows)
private def box36640_4_gram0_left : Option (Grid 11) := box36640_4_gram0_leftRows.map Grid.ofRows
private theorem box36640_4_gram0_left_eq : splitChild? row36640Orientation.signs box36640_4_gram0_run0 0 0 4 5 (100777516084620) false = box36640_4_gram0_left := by decide +kernel

private def box36640_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram0_run0 0 0 4 5 (100777516084620) true).map Grid.toRows)
private def box36640_4_gram0_right : Option (Grid 11) := box36640_4_gram0_rightRows.map Grid.ofRows
private theorem box36640_4_gram0_right_eq : splitChild? row36640Orientation.signs box36640_4_gram0_run0 0 0 4 5 (100777516084620) true = box36640_4_gram0_right := by decide +kernel

private def box36640_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram0_left.bind (run row36640Orientation.signs 3 0x321021949154))).map Grid.toRows)
private def box36640_4_gram1_run0 : Option (Grid 11) := box36640_4_gram1_run0Rows.map Grid.ofRows
private theorem box36640_4_gram1_run0_eq : (box36640_4_gram0_left.bind (run row36640Orientation.signs 3 0x321021949154)) = box36640_4_gram1_run0 := by decide +kernel

private theorem box36640_4_gram1_run : box36640_4_gram0_left.bind (run row36640Orientation.signs 3 0x321021949154) = box36640_4_gram1_run0 :=
  box36640_4_gram1_run0_eq

private def box36640_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram1_run0 0 0 5 6 (100777516084620) false).map Grid.toRows)
private def box36640_4_gram1_left : Option (Grid 11) := box36640_4_gram1_leftRows.map Grid.ofRows
private theorem box36640_4_gram1_left_eq : splitChild? row36640Orientation.signs box36640_4_gram1_run0 0 0 5 6 (100777516084620) false = box36640_4_gram1_left := by decide +kernel

private def box36640_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram1_run0 0 0 5 6 (100777516084620) true).map Grid.toRows)
private def box36640_4_gram1_right : Option (Grid 11) := box36640_4_gram1_rightRows.map Grid.ofRows
private theorem box36640_4_gram1_right_eq : splitChild? row36640Orientation.signs box36640_4_gram1_run0 0 0 5 6 (100777516084620) true = box36640_4_gram1_right := by decide +kernel

private def box36640_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram1_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_4_gram2_run0 : Option (Grid 11) := box36640_4_gram2_run0Rows.map Grid.ofRows
private theorem box36640_4_gram2_run0_eq : (box36640_4_gram1_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_4_gram2_run0 := by decide +kernel

private theorem box36640_4_gram2_run : box36640_4_gram1_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_4_gram2_run0 :=
  box36640_4_gram2_run0_eq

private def box36640_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram2_run0 0 0 4 5 (52982744496766) false).map Grid.toRows)
private def box36640_4_gram2_left : Option (Grid 11) := box36640_4_gram2_leftRows.map Grid.ofRows
private theorem box36640_4_gram2_left_eq : splitChild? row36640Orientation.signs box36640_4_gram2_run0 0 0 4 5 (52982744496766) false = box36640_4_gram2_left := by decide +kernel

private def box36640_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram2_run0 0 0 4 5 (52982744496766) true).map Grid.toRows)
private def box36640_4_gram2_right : Option (Grid 11) := box36640_4_gram2_rightRows.map Grid.ofRows
private theorem box36640_4_gram2_right_eq : splitChild? row36640Orientation.signs box36640_4_gram2_run0 0 0 4 5 (52982744496766) true = box36640_4_gram2_right := by decide +kernel

private def box36640_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram2_left.bind (run row36640Orientation.signs 7 0x904131204051502121949154a452))).map Grid.toRows)
private def box36640_4_gram3_run0 : Option (Grid 11) := box36640_4_gram3_run0Rows.map Grid.ofRows
private theorem box36640_4_gram3_run0_eq : (box36640_4_gram2_left.bind (run row36640Orientation.signs 7 0x904131204051502121949154a452)) = box36640_4_gram3_run0 := by decide +kernel

private theorem box36640_4_gram3_run : box36640_4_gram2_left.bind (run row36640Orientation.signs 7 0x904131204051502121949154a452) = box36640_4_gram3_run0 :=
  box36640_4_gram3_run0_eq

private def box36640_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram3_run0 0 0 5 6 (52982744496766) false).map Grid.toRows)
private def box36640_4_gram3_left : Option (Grid 11) := box36640_4_gram3_leftRows.map Grid.ofRows
private theorem box36640_4_gram3_left_eq : splitChild? row36640Orientation.signs box36640_4_gram3_run0 0 0 5 6 (52982744496766) false = box36640_4_gram3_left := by decide +kernel

private def box36640_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram3_run0 0 0 5 6 (52982744496766) true).map Grid.toRows)
private def box36640_4_gram3_right : Option (Grid 11) := box36640_4_gram3_rightRows.map Grid.ofRows
private theorem box36640_4_gram3_right_eq : splitChild? row36640Orientation.signs box36640_4_gram3_run0 0 0 5 6 (52982744496766) true = box36640_4_gram3_right := by decide +kernel

private def box36640_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram3_left.bind (run row36640Orientation.signs 8 0xa710a09890a770838073a092809290a170a187a982a971a9a964a062a452a26560529651))).map Grid.toRows)
private def box36640_4_gram4_run0 : Option (Grid 11) := box36640_4_gram4_run0Rows.map Grid.ofRows
private theorem box36640_4_gram4_run0_eq : (box36640_4_gram3_left.bind (run row36640Orientation.signs 8 0xa710a09890a770838073a092809290a170a187a982a971a9a964a062a452a26560529651)) = box36640_4_gram4_run0 := by decide +kernel

private def box36640_4_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram4_run0.bind (run row36640Orientation.signs 8 0xa710a09890a770838073a092809290a170a187a9))).map Grid.toRows)
private def box36640_4_gram4_run8 : Option (Grid 11) := box36640_4_gram4_run8Rows.map Grid.ofRows
private theorem box36640_4_gram4_run8_eq : (box36640_4_gram4_run0.bind (run row36640Orientation.signs 8 0xa710a09890a770838073a092809290a170a187a9)) = box36640_4_gram4_run8 := by decide +kernel

private def box36640_4_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram4_run8.bind (run row36640Orientation.signs 2 0xa710a098))).map Grid.toRows)
private def box36640_4_gram4_run16 : Option (Grid 11) := box36640_4_gram4_run16Rows.map Grid.ofRows
private theorem box36640_4_gram4_run16_eq : (box36640_4_gram4_run8.bind (run row36640Orientation.signs 2 0xa710a098)) = box36640_4_gram4_run16 := by decide +kernel

private theorem box36640_4_gram4_run : box36640_4_gram3_left.bind (run row36640Orientation.signs 18 0xa710a09890a770838073a092809290a170a187a982a971a9a964a062a452a26560529651) = box36640_4_gram4_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0xa710a09890a770838073a092809290a170a187a982a971a9a964a062a452a26560529651 box36640_4_gram4_run0_eq (run_from_eq row36640Orientation.signs 8 2 0xa710a09890a770838073a092809290a170a187a9 box36640_4_gram4_run8_eq (box36640_4_gram4_run16_eq))

def box36640_4_gram4 : Tree 11 := .close 18 0xa710a09890a770838073a092809290a170a187a982a971a9a964a062a452a26560529651
private theorem box36640_4_gram4_checked : box36640_4_gram4.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box36640_4_gram4_run (by decide +kernel)

private theorem box36640_4_gram5_run : box36640_4_gram3_right.bind (run row36640Orientation.signs 0 0x0) = box36640_4_gram3_right :=
  run_from_zero row36640Orientation.signs 0 box36640_4_gram3_right

private def box36640_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram3_right 0 0 5 6 (76880130290693) false).map Grid.toRows)
private def box36640_4_gram5_left : Option (Grid 11) := box36640_4_gram5_leftRows.map Grid.ofRows
private theorem box36640_4_gram5_left_eq : splitChild? row36640Orientation.signs box36640_4_gram3_right 0 0 5 6 (76880130290693) false = box36640_4_gram5_left := by decide +kernel

private def box36640_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram3_right 0 0 5 6 (76880130290693) true).map Grid.toRows)
private def box36640_4_gram5_right : Option (Grid 11) := box36640_4_gram5_rightRows.map Grid.ofRows
private theorem box36640_4_gram5_right_eq : splitChild? row36640Orientation.signs box36640_4_gram3_right 0 0 5 6 (76880130290693) true = box36640_4_gram5_right := by decide +kernel

private def box36640_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram5_left.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a982a971a9a098a96490837083a09280929651904182a982a6a4656194a964965492545492a0514051502142a6a465a265216561529651))).map Grid.toRows)
private def box36640_4_gram6_run0 : Option (Grid 11) := box36640_4_gram6_run0Rows.map Grid.ofRows
private theorem box36640_4_gram6_run0_eq : (box36640_4_gram5_left.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a982a971a9a098a96490837083a09280929651904182a982a6a4656194a964965492545492a0514051502142a6a465a265216561529651)) = box36640_4_gram6_run0 := by decide +kernel

private def box36640_4_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram6_run0.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a982a971a9a098a96490837083a09280929651904182a982a6a4656194a964965492545492a051))).map Grid.toRows)
private def box36640_4_gram6_run8 : Option (Grid 11) := box36640_4_gram6_run8Rows.map Grid.ofRows
private theorem box36640_4_gram6_run8_eq : (box36640_4_gram6_run0.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a982a971a9a098a96490837083a09280929651904182a982a6a4656194a964965492545492a051)) = box36640_4_gram6_run8 := by decide +kernel

private def box36640_4_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram6_run8.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a982a971a9a098a96490837083a09280929651904182a9))).map Grid.toRows)
private def box36640_4_gram6_run16 : Option (Grid 11) := box36640_4_gram6_run16Rows.map Grid.ofRows
private theorem box36640_4_gram6_run16_eq : (box36640_4_gram6_run8.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a982a971a9a098a96490837083a09280929651904182a9)) = box36640_4_gram6_run16 := by decide +kernel

private def box36640_4_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram6_run16.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a982a971a9a098))).map Grid.toRows)
private def box36640_4_gram6_run24 : Option (Grid 11) := box36640_4_gram6_run24Rows.map Grid.ofRows
private theorem box36640_4_gram6_run24_eq : (box36640_4_gram6_run16.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a982a971a9a098)) = box36640_4_gram6_run24 := by decide +kernel

private def box36640_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram6_run24.bind (run row36640Orientation.signs 3 0x807380929842))).map Grid.toRows)
private def box36640_4_gram6_run32 : Option (Grid 11) := box36640_4_gram6_run32Rows.map Grid.ofRows
private theorem box36640_4_gram6_run32_eq : (box36640_4_gram6_run24.bind (run row36640Orientation.signs 3 0x807380929842)) = box36640_4_gram6_run32 := by decide +kernel

private theorem box36640_4_gram6_run : box36640_4_gram5_left.bind (run row36640Orientation.signs 35 0x80738092984270a1a76171a0829087a982a971a9a098a96490837083a09280929651904182a982a6a4656194a964965492545492a0514051502142a6a465a265216561529651) = box36640_4_gram6_run32 :=
  run_from_eq row36640Orientation.signs 8 27 0x80738092984270a1a76171a0829087a982a971a9a098a96490837083a09280929651904182a982a6a4656194a964965492545492a0514051502142a6a465a265216561529651 box36640_4_gram6_run0_eq (run_from_eq row36640Orientation.signs 8 19 0x80738092984270a1a76171a0829087a982a971a9a098a96490837083a09280929651904182a982a6a4656194a964965492545492a051 box36640_4_gram6_run8_eq (run_from_eq row36640Orientation.signs 8 11 0x80738092984270a1a76171a0829087a982a971a9a098a96490837083a09280929651904182a9 box36640_4_gram6_run16_eq (run_from_eq row36640Orientation.signs 8 3 0x80738092984270a1a76171a0829087a982a971a9a098 box36640_4_gram6_run24_eq (box36640_4_gram6_run32_eq))))

def box36640_4_gram6 : Tree 11 := .close 35 0x80738092984270a1a76171a0829087a982a971a9a098a96490837083a09280929651904182a982a6a4656194a964965492545492a0514051502142a6a465a265216561529651
private theorem box36640_4_gram6_checked : box36640_4_gram6.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box36640_4_gram6_run (by decide +kernel)

private def box36640_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram5_right.bind (run row36640Orientation.signs 8 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a16561942194a96496549254915487a35492a3928092a452a052a9429651405150218230321082a642a6a465a26521656152))).map Grid.toRows)
private def box36640_4_gram7_run0 : Option (Grid 11) := box36640_4_gram7_run0Rows.map Grid.ofRows
private theorem box36640_4_gram7_run0_eq : (box36640_4_gram5_right.bind (run row36640Orientation.signs 8 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a16561942194a96496549254915487a35492a3928092a452a052a9429651405150218230321082a642a6a465a26521656152)) = box36640_4_gram7_run0 := by decide +kernel

private def box36640_4_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram7_run0.bind (run row36640Orientation.signs 8 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a16561942194a96496549254915487a35492a3928092a452a052a942965140515021))).map Grid.toRows)
private def box36640_4_gram7_run8 : Option (Grid 11) := box36640_4_gram7_run8Rows.map Grid.ofRows
private theorem box36640_4_gram7_run8_eq : (box36640_4_gram7_run0.bind (run row36640Orientation.signs 8 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a16561942194a96496549254915487a35492a3928092a452a052a942965140515021)) = box36640_4_gram7_run8 := by decide +kernel

private def box36640_4_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram7_run8.bind (run row36640Orientation.signs 8 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a16561942194a96496549254915487a35492))).map Grid.toRows)
private def box36640_4_gram7_run16 : Option (Grid 11) := box36640_4_gram7_run16Rows.map Grid.ofRows
private theorem box36640_4_gram7_run16_eq : (box36640_4_gram7_run8.bind (run row36640Orientation.signs 8 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a16561942194a96496549254915487a35492)) = box36640_4_gram7_run16 := by decide +kernel

private def box36640_4_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram7_run16.bind (run row36640Orientation.signs 8 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a165))).map Grid.toRows)
private def box36640_4_gram7_run24 : Option (Grid 11) := box36640_4_gram7_run24Rows.map Grid.ofRows
private theorem box36640_4_gram7_run24_eq : (box36640_4_gram7_run16.bind (run row36640Orientation.signs 8 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a165)) = box36640_4_gram7_run24 := by decide +kernel

private def box36640_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram7_run24.bind (run row36640Orientation.signs 8 0x967171a071a9a09890a7a0837083a0928092a371a76190419021))).map Grid.toRows)
private def box36640_4_gram7_run32 : Option (Grid 11) := box36640_4_gram7_run32Rows.map Grid.ofRows
private theorem box36640_4_gram7_run32_eq : (box36640_4_gram7_run24.bind (run row36640Orientation.signs 8 0x967171a071a9a09890a7a0837083a0928092a371a76190419021)) = box36640_4_gram7_run32 := by decide +kernel

private def box36640_4_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram7_run32.bind (run row36640Orientation.signs 5 0x967171a071a9a09890a7))).map Grid.toRows)
private def box36640_4_gram7_run40 : Option (Grid 11) := box36640_4_gram7_run40Rows.map Grid.ofRows
private theorem box36640_4_gram7_run40_eq : (box36640_4_gram7_run32.bind (run row36640Orientation.signs 5 0x967171a071a9a09890a7)) = box36640_4_gram7_run40 := by decide +kernel

private theorem box36640_4_gram7_run : box36640_4_gram5_right.bind (run row36640Orientation.signs 45 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a16561942194a96496549254915487a35492a3928092a452a052a9429651405150218230321082a642a6a465a26521656152) = box36640_4_gram7_run40 :=
  run_from_eq row36640Orientation.signs 8 37 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a16561942194a96496549254915487a35492a3928092a452a052a9429651405150218230321082a642a6a465a26521656152 box36640_4_gram7_run0_eq (run_from_eq row36640Orientation.signs 8 29 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a16561942194a96496549254915487a35492a3928092a452a052a942965140515021 box36640_4_gram7_run8_eq (run_from_eq row36640Orientation.signs 8 21 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a16561942194a96496549254915487a35492 box36640_4_gram7_run16_eq (run_from_eq row36640Orientation.signs 8 13 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a165 box36640_4_gram7_run24_eq (run_from_eq row36640Orientation.signs 8 5 0x967171a071a9a09890a7a0837083a0928092a371a76190419021 box36640_4_gram7_run32_eq (box36640_4_gram7_run40_eq)))))

def box36640_4_gram7 : Tree 11 := .close 45 0x967171a071a9a09890a7a0837083a0928092a371a761904190218230312082a932a971a9a3989387a16561942194a96496549254915487a35492a3928092a452a052a9429651405150218230321082a642a6a465a26521656152
private theorem box36640_4_gram7_checked : box36640_4_gram7.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram7_run (by decide +kernel)

def box36640_4_gram5 : Tree 11 := .split 0 0x0 5 6 (76880130290693) box36640_4_gram6 box36640_4_gram7
private theorem box36640_4_gram5_checked : box36640_4_gram5.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box36640_4_gram5_run box36640_4_gram5_left_eq box36640_4_gram5_right_eq box36640_4_gram6_checked box36640_4_gram7_checked

def box36640_4_gram3 : Tree 11 := .split 7 0x904131204051502121949154a452 5 6 (52982744496766) box36640_4_gram4 box36640_4_gram5
private theorem box36640_4_gram3_checked : box36640_4_gram3.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram3_run box36640_4_gram3_left_eq box36640_4_gram3_right_eq box36640_4_gram4_checked box36640_4_gram5_checked

private def box36640_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram2_right.bind (run row36640Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36640_4_gram8_run0 : Option (Grid 11) := box36640_4_gram8_run0Rows.map Grid.ofRows
private theorem box36640_4_gram8_run0_eq : (box36640_4_gram2_right.bind (run row36640Orientation.signs 1 0x3120)) = box36640_4_gram8_run0 := by decide +kernel

private theorem box36640_4_gram8_run : box36640_4_gram2_right.bind (run row36640Orientation.signs 1 0x3120) = box36640_4_gram8_run0 :=
  box36640_4_gram8_run0_eq

private def box36640_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram8_run0 0 0 5 6 (52982744496766) false).map Grid.toRows)
private def box36640_4_gram8_left : Option (Grid 11) := box36640_4_gram8_leftRows.map Grid.ofRows
private theorem box36640_4_gram8_left_eq : splitChild? row36640Orientation.signs box36640_4_gram8_run0 0 0 5 6 (52982744496766) false = box36640_4_gram8_left := by decide +kernel

private def box36640_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram8_run0 0 0 5 6 (52982744496766) true).map Grid.toRows)
private def box36640_4_gram8_right : Option (Grid 11) := box36640_4_gram8_rightRows.map Grid.ofRows
private theorem box36640_4_gram8_right_eq : splitChild? row36640Orientation.signs box36640_4_gram8_run0 0 0 5 6 (52982744496766) true = box36640_4_gram8_right := by decide +kernel

private def box36640_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram8_left.bind (run row36640Orientation.signs 8 0xa0626052a26565a250213120321082a621a6a2659651))).map Grid.toRows)
private def box36640_4_gram9_run0 : Option (Grid 11) := box36640_4_gram9_run0Rows.map Grid.ofRows
private theorem box36640_4_gram9_run0_eq : (box36640_4_gram8_left.bind (run row36640Orientation.signs 8 0xa0626052a26565a250213120321082a621a6a2659651)) = box36640_4_gram9_run0 := by decide +kernel

private def box36640_4_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram9_run0.bind (run row36640Orientation.signs 3 0xa0626052a265))).map Grid.toRows)
private def box36640_4_gram9_run8 : Option (Grid 11) := box36640_4_gram9_run8Rows.map Grid.ofRows
private theorem box36640_4_gram9_run8_eq : (box36640_4_gram9_run0.bind (run row36640Orientation.signs 3 0xa0626052a265)) = box36640_4_gram9_run8 := by decide +kernel

private theorem box36640_4_gram9_run : box36640_4_gram8_left.bind (run row36640Orientation.signs 11 0xa0626052a26565a250213120321082a621a6a2659651) = box36640_4_gram9_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0xa0626052a26565a250213120321082a621a6a2659651 box36640_4_gram9_run0_eq (box36640_4_gram9_run8_eq)

private def box36640_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram9_run8 0 0 4 5 (76880130290693) false).map Grid.toRows)
private def box36640_4_gram9_left : Option (Grid 11) := box36640_4_gram9_leftRows.map Grid.ofRows
private theorem box36640_4_gram9_left_eq : splitChild? row36640Orientation.signs box36640_4_gram9_run8 0 0 4 5 (76880130290693) false = box36640_4_gram9_left := by decide +kernel

private def box36640_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram9_run8 0 0 4 5 (76880130290693) true).map Grid.toRows)
private def box36640_4_gram9_right : Option (Grid 11) := box36640_4_gram9_rightRows.map Grid.ofRows
private theorem box36640_4_gram9_right_eq : splitChild? row36640Orientation.signs box36640_4_gram9_run8 0 0 4 5 (76880130290693) true = box36640_4_gram9_right := by decide +kernel

private def box36640_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram9_left.bind (run row36640Orientation.signs 8 0x209890a7a08370838073a092809290a170a1a371904187a982a971a9a96496549154a45242514051))).map Grid.toRows)
private def box36640_4_gram10_run0 : Option (Grid 11) := box36640_4_gram10_run0Rows.map Grid.ofRows
private theorem box36640_4_gram10_run0_eq : (box36640_4_gram9_left.bind (run row36640Orientation.signs 8 0x209890a7a08370838073a092809290a170a1a371904187a982a971a9a96496549154a45242514051)) = box36640_4_gram10_run0 := by decide +kernel

private def box36640_4_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram10_run0.bind (run row36640Orientation.signs 8 0x209890a7a08370838073a092809290a170a1a371904187a9))).map Grid.toRows)
private def box36640_4_gram10_run8 : Option (Grid 11) := box36640_4_gram10_run8Rows.map Grid.ofRows
private theorem box36640_4_gram10_run8_eq : (box36640_4_gram10_run0.bind (run row36640Orientation.signs 8 0x209890a7a08370838073a092809290a170a1a371904187a9)) = box36640_4_gram10_run8 := by decide +kernel

private def box36640_4_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram10_run8.bind (run row36640Orientation.signs 4 0x209890a7a0837083))).map Grid.toRows)
private def box36640_4_gram10_run16 : Option (Grid 11) := box36640_4_gram10_run16Rows.map Grid.ofRows
private theorem box36640_4_gram10_run16_eq : (box36640_4_gram10_run8.bind (run row36640Orientation.signs 4 0x209890a7a0837083)) = box36640_4_gram10_run16 := by decide +kernel

private theorem box36640_4_gram10_run : box36640_4_gram9_left.bind (run row36640Orientation.signs 20 0x209890a7a08370838073a092809290a170a1a371904187a982a971a9a96496549154a45242514051) = box36640_4_gram10_run16 :=
  run_from_eq row36640Orientation.signs 8 12 0x209890a7a08370838073a092809290a170a1a371904187a982a971a9a96496549154a45242514051 box36640_4_gram10_run0_eq (run_from_eq row36640Orientation.signs 8 4 0x209890a7a08370838073a092809290a170a1a371904187a9 box36640_4_gram10_run8_eq (box36640_4_gram10_run16_eq))

def box36640_4_gram10 : Tree 11 := .close 20 0x209890a7a08370838073a092809290a170a1a371904187a982a971a9a96496549154a45242514051
private theorem box36640_4_gram10_checked : box36640_4_gram10.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box36640_4_gram10_run (by decide +kernel)

private def box36640_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram9_right.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a193a190a170a1a371a961a0519051502171303120321082a971a9a39821a67496a16571946194a96496549154a4524251))).map Grid.toRows)
private def box36640_4_gram11_run0 : Option (Grid 11) := box36640_4_gram11_run0Rows.map Grid.ofRows
private theorem box36640_4_gram11_run0_eq : (box36640_4_gram9_right.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a193a190a170a1a371a961a0519051502171303120321082a971a9a39821a67496a16571946194a96496549154a4524251)) = box36640_4_gram11_run0 := by decide +kernel

private def box36640_4_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram11_run0.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a193a190a170a1a371a961a0519051502171303120321082a971a9a39821a67496))).map Grid.toRows)
private def box36640_4_gram11_run8 : Option (Grid 11) := box36640_4_gram11_run8Rows.map Grid.ofRows
private theorem box36640_4_gram11_run8_eq : (box36640_4_gram11_run0.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a193a190a170a1a371a961a0519051502171303120321082a971a9a39821a67496)) = box36640_4_gram11_run8 := by decide +kernel

private def box36640_4_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram11_run8.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a193a190a170a1a371a961a05190515021))).map Grid.toRows)
private def box36640_4_gram11_run16 : Option (Grid 11) := box36640_4_gram11_run16Rows.map Grid.ofRows
private theorem box36640_4_gram11_run16_eq : (box36640_4_gram11_run8.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a193a190a170a1a371a961a05190515021)) = box36640_4_gram11_run16 := by decide +kernel

private def box36640_4_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram11_run16.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a1))).map Grid.toRows)
private def box36640_4_gram11_run24 : Option (Grid 11) := box36640_4_gram11_run24Rows.map Grid.ofRows
private theorem box36640_4_gram11_run24_eq : (box36640_4_gram11_run16.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a1)) = box36640_4_gram11_run24 := by decide +kernel

private def box36640_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram11_run24.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6))).map Grid.toRows)
private def box36640_4_gram11_run32 : Option (Grid 11) := box36640_4_gram11_run32Rows.map Grid.ofRows
private theorem box36640_4_gram11_run32_eq : (box36640_4_gram11_run24.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6)) = box36640_4_gram11_run32 := by decide +kernel

private def box36640_4_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram11_run32.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a9))).map Grid.toRows)
private def box36640_4_gram11_run40 : Option (Grid 11) := box36640_4_gram11_run40Rows.map Grid.ofRows
private theorem box36640_4_gram11_run40_eq : (box36640_4_gram11_run32.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a9)) = box36640_4_gram11_run40 := by decide +kernel

private def box36640_4_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram11_run40.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a761))).map Grid.toRows)
private def box36640_4_gram11_run48 : Option (Grid 11) := box36640_4_gram11_run48Rows.map Grid.ofRows
private theorem box36640_4_gram11_run48_eq : (box36640_4_gram11_run40.bind (run row36640Orientation.signs 8 0xa184817487a374a371a3a783a48343924382a371a761)) = box36640_4_gram11_run48 := by decide +kernel

private def box36640_4_gram11_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram11_run48.bind (run row36640Orientation.signs 3 0xa184817487a3))).map Grid.toRows)
private def box36640_4_gram11_run56 : Option (Grid 11) := box36640_4_gram11_run56Rows.map Grid.ofRows
private theorem box36640_4_gram11_run56_eq : (box36640_4_gram11_run48.bind (run row36640Orientation.signs 3 0xa184817487a3)) = box36640_4_gram11_run56 := by decide +kernel

private theorem box36640_4_gram11_run : box36640_4_gram9_right.bind (run row36640Orientation.signs 59 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a193a190a170a1a371a961a0519051502171303120321082a971a9a39821a67496a16571946194a96496549154a4524251) = box36640_4_gram11_run56 :=
  run_from_eq row36640Orientation.signs 8 51 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a193a190a170a1a371a961a0519051502171303120321082a971a9a39821a67496a16571946194a96496549154a4524251 box36640_4_gram11_run0_eq (run_from_eq row36640Orientation.signs 8 43 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a193a190a170a1a371a961a0519051502171303120321082a971a9a39821a67496 box36640_4_gram11_run8_eq (run_from_eq row36640Orientation.signs 8 35 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a193a190a170a1a371a961a05190515021 box36640_4_gram11_run16_eq (run_from_eq row36640Orientation.signs 8 27 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a1 box36640_4_gram11_run24_eq (run_from_eq row36640Orientation.signs 8 19 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6 box36640_4_gram11_run32_eq (run_from_eq row36640Orientation.signs 8 11 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a9 box36640_4_gram11_run40_eq (run_from_eq row36640Orientation.signs 8 3 0xa184817487a374a371a3a783a48343924382a371a761 box36640_4_gram11_run48_eq (box36640_4_gram11_run56_eq)))))))

def box36640_4_gram11 : Tree 11 := .close 59 0xa184817487a374a371a3a783a48343924382a371a76171a0829032903120321082a981a971a931a9a3983298a09890a7938742a621a6a465a16587a390738073a062605265a193a190a170a1a371a961a0519051502171303120321082a971a9a39821a67496a16571946194a96496549154a4524251
private theorem box36640_4_gram11_checked : box36640_4_gram11.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram11_run (by decide +kernel)

def box36640_4_gram9 : Tree 11 := .split 11 0xa0626052a26565a250213120321082a621a6a2659651 4 5 (76880130290693) box36640_4_gram10 box36640_4_gram11
private theorem box36640_4_gram9_checked : box36640_4_gram9.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram9_run box36640_4_gram9_left_eq box36640_4_gram9_right_eq box36640_4_gram10_checked box36640_4_gram11_checked

private theorem box36640_4_gram12_run : box36640_4_gram8_right.bind (run row36640Orientation.signs 0 0x0) = box36640_4_gram8_right :=
  run_from_zero row36640Orientation.signs 0 box36640_4_gram8_right

private def box36640_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram8_right 0 0 4 5 (76880130290693) false).map Grid.toRows)
private def box36640_4_gram12_left : Option (Grid 11) := box36640_4_gram12_leftRows.map Grid.ofRows
private theorem box36640_4_gram12_left_eq : splitChild? row36640Orientation.signs box36640_4_gram8_right 0 0 4 5 (76880130290693) false = box36640_4_gram12_left := by decide +kernel

private def box36640_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram8_right 0 0 4 5 (76880130290693) true).map Grid.toRows)
private def box36640_4_gram12_right : Option (Grid 11) := box36640_4_gram12_rightRows.map Grid.ofRows
private theorem box36640_4_gram12_right_eq : splitChild? row36640Orientation.signs box36640_4_gram8_right 0 0 4 5 (76880130290693) true = box36640_4_gram12_right := by decide +kernel

private def box36640_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram12_left.bind (run row36640Orientation.signs 8 0x32103120321071946194965496513120321091542154a4524251))).map Grid.toRows)
private def box36640_4_gram13_run0 : Option (Grid 11) := box36640_4_gram13_run0Rows.map Grid.ofRows
private theorem box36640_4_gram13_run0_eq : (box36640_4_gram12_left.bind (run row36640Orientation.signs 8 0x32103120321071946194965496513120321091542154a4524251)) = box36640_4_gram13_run0 := by decide +kernel

private def box36640_4_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram13_run0.bind (run row36640Orientation.signs 5 0x32103120321071946194))).map Grid.toRows)
private def box36640_4_gram13_run8 : Option (Grid 11) := box36640_4_gram13_run8Rows.map Grid.ofRows
private theorem box36640_4_gram13_run8_eq : (box36640_4_gram13_run0.bind (run row36640Orientation.signs 5 0x32103120321071946194)) = box36640_4_gram13_run8 := by decide +kernel

private theorem box36640_4_gram13_run : box36640_4_gram12_left.bind (run row36640Orientation.signs 13 0x32103120321071946194965496513120321091542154a4524251) = box36640_4_gram13_run8 :=
  run_from_eq row36640Orientation.signs 8 5 0x32103120321071946194965496513120321091542154a4524251 box36640_4_gram13_run0_eq (box36640_4_gram13_run8_eq)

private def box36640_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram13_run8 0 0 5 6 (76880130290693) false).map Grid.toRows)
private def box36640_4_gram13_left : Option (Grid 11) := box36640_4_gram13_leftRows.map Grid.ofRows
private theorem box36640_4_gram13_left_eq : splitChild? row36640Orientation.signs box36640_4_gram13_run8 0 0 5 6 (76880130290693) false = box36640_4_gram13_left := by decide +kernel

private def box36640_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram13_run8 0 0 5 6 (76880130290693) true).map Grid.toRows)
private def box36640_4_gram13_right : Option (Grid 11) := box36640_4_gram13_rightRows.map Grid.ofRows
private theorem box36640_4_gram13_right_eq : splitChild? row36640Orientation.signs box36640_4_gram13_run8 0 0 5 6 (76880130290693) true = box36640_4_gram13_right := by decide +kernel

private def box36640_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram13_left.bind (run row36640Orientation.signs 8 0xa6313120a398329863979387936487a3a361829043a8a398639790738092938290a170a1a371905187a982a971a9a964a0626052502182a6a465a26521659654))).map Grid.toRows)
private def box36640_4_gram14_run0 : Option (Grid 11) := box36640_4_gram14_run0Rows.map Grid.ofRows
private theorem box36640_4_gram14_run0_eq : (box36640_4_gram13_left.bind (run row36640Orientation.signs 8 0xa6313120a398329863979387936487a3a361829043a8a398639790738092938290a170a1a371905187a982a971a9a964a0626052502182a6a465a26521659654)) = box36640_4_gram14_run0 := by decide +kernel

private def box36640_4_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram14_run0.bind (run row36640Orientation.signs 8 0xa6313120a398329863979387936487a3a361829043a8a398639790738092938290a170a1a371905187a982a971a9a964))).map Grid.toRows)
private def box36640_4_gram14_run8 : Option (Grid 11) := box36640_4_gram14_run8Rows.map Grid.ofRows
private theorem box36640_4_gram14_run8_eq : (box36640_4_gram14_run0.bind (run row36640Orientation.signs 8 0xa6313120a398329863979387936487a3a361829043a8a398639790738092938290a170a1a371905187a982a971a9a964)) = box36640_4_gram14_run8 := by decide +kernel

private def box36640_4_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram14_run8.bind (run row36640Orientation.signs 8 0xa6313120a398329863979387936487a3a361829043a8a3986397907380929382))).map Grid.toRows)
private def box36640_4_gram14_run16 : Option (Grid 11) := box36640_4_gram14_run16Rows.map Grid.ofRows
private theorem box36640_4_gram14_run16_eq : (box36640_4_gram14_run8.bind (run row36640Orientation.signs 8 0xa6313120a398329863979387936487a3a361829043a8a3986397907380929382)) = box36640_4_gram14_run16 := by decide +kernel

private def box36640_4_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram14_run16.bind (run row36640Orientation.signs 8 0xa6313120a398329863979387936487a3))).map Grid.toRows)
private def box36640_4_gram14_run24 : Option (Grid 11) := box36640_4_gram14_run24Rows.map Grid.ofRows
private theorem box36640_4_gram14_run24_eq : (box36640_4_gram14_run16.bind (run row36640Orientation.signs 8 0xa6313120a398329863979387936487a3)) = box36640_4_gram14_run24 := by decide +kernel

private theorem box36640_4_gram14_run : box36640_4_gram13_left.bind (run row36640Orientation.signs 32 0xa6313120a398329863979387936487a3a361829043a8a398639790738092938290a170a1a371905187a982a971a9a964a0626052502182a6a465a26521659654) = box36640_4_gram14_run24 :=
  run_from_eq row36640Orientation.signs 8 24 0xa6313120a398329863979387936487a3a361829043a8a398639790738092938290a170a1a371905187a982a971a9a964a0626052502182a6a465a26521659654 box36640_4_gram14_run0_eq (run_from_eq row36640Orientation.signs 8 16 0xa6313120a398329863979387936487a3a361829043a8a398639790738092938290a170a1a371905187a982a971a9a964 box36640_4_gram14_run8_eq (run_from_eq row36640Orientation.signs 8 8 0xa6313120a398329863979387936487a3a361829043a8a3986397907380929382 box36640_4_gram14_run16_eq (box36640_4_gram14_run24_eq)))

def box36640_4_gram14 : Tree 11 := .close 32 0xa6313120a398329863979387936487a3a361829043a8a398639790738092938290a170a1a371905187a982a971a9a964a0626052502182a6a465a26521659654
private theorem box36640_4_gram14_checked : box36640_4_gram14.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box36640_4_gram14_run (by decide +kernel)

private def box36640_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram13_right.bind (run row36640Orientation.signs 8 0xa254a4834392a361316043a8a3976397a387938742a6a9648793a452934243a842a6a392a4526052a942502142a621a6a465a265a165619496546152))).map Grid.toRows)
private def box36640_4_gram15_run0 : Option (Grid 11) := box36640_4_gram15_run0Rows.map Grid.ofRows
private theorem box36640_4_gram15_run0_eq : (box36640_4_gram13_right.bind (run row36640Orientation.signs 8 0xa254a4834392a361316043a8a3976397a387938742a6a9648793a452934243a842a6a392a4526052a942502142a621a6a465a265a165619496546152)) = box36640_4_gram15_run0 := by decide +kernel

private def box36640_4_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram15_run0.bind (run row36640Orientation.signs 8 0xa254a4834392a361316043a8a3976397a387938742a6a9648793a452934243a842a6a392a4526052a9425021))).map Grid.toRows)
private def box36640_4_gram15_run8 : Option (Grid 11) := box36640_4_gram15_run8Rows.map Grid.ofRows
private theorem box36640_4_gram15_run8_eq : (box36640_4_gram15_run0.bind (run row36640Orientation.signs 8 0xa254a4834392a361316043a8a3976397a387938742a6a9648793a452934243a842a6a392a4526052a9425021)) = box36640_4_gram15_run8 := by decide +kernel

private def box36640_4_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram15_run8.bind (run row36640Orientation.signs 8 0xa254a4834392a361316043a8a3976397a387938742a6a9648793a452))).map Grid.toRows)
private def box36640_4_gram15_run16 : Option (Grid 11) := box36640_4_gram15_run16Rows.map Grid.ofRows
private theorem box36640_4_gram15_run16_eq : (box36640_4_gram15_run8.bind (run row36640Orientation.signs 8 0xa254a4834392a361316043a8a3976397a387938742a6a9648793a452)) = box36640_4_gram15_run16 := by decide +kernel

private def box36640_4_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram15_run16.bind (run row36640Orientation.signs 6 0xa254a4834392a361316043a8))).map Grid.toRows)
private def box36640_4_gram15_run24 : Option (Grid 11) := box36640_4_gram15_run24Rows.map Grid.ofRows
private theorem box36640_4_gram15_run24_eq : (box36640_4_gram15_run16.bind (run row36640Orientation.signs 6 0xa254a4834392a361316043a8)) = box36640_4_gram15_run24 := by decide +kernel

private theorem box36640_4_gram15_run : box36640_4_gram13_right.bind (run row36640Orientation.signs 30 0xa254a4834392a361316043a8a3976397a387938742a6a9648793a452934243a842a6a392a4526052a942502142a621a6a465a265a165619496546152) = box36640_4_gram15_run24 :=
  run_from_eq row36640Orientation.signs 8 22 0xa254a4834392a361316043a8a3976397a387938742a6a9648793a452934243a842a6a392a4526052a942502142a621a6a465a265a165619496546152 box36640_4_gram15_run0_eq (run_from_eq row36640Orientation.signs 8 14 0xa254a4834392a361316043a8a3976397a387938742a6a9648793a452934243a842a6a392a4526052a9425021 box36640_4_gram15_run8_eq (run_from_eq row36640Orientation.signs 8 6 0xa254a4834392a361316043a8a3976397a387938742a6a9648793a452 box36640_4_gram15_run16_eq (box36640_4_gram15_run24_eq)))

def box36640_4_gram15 : Tree 11 := .close 30 0xa254a4834392a361316043a8a3976397a387938742a6a9648793a452934243a842a6a392a4526052a942502142a621a6a465a265a165619496546152
private theorem box36640_4_gram15_checked : box36640_4_gram15.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram15_run (by decide +kernel)

def box36640_4_gram13 : Tree 11 := .split 13 0x32103120321071946194965496513120321091542154a4524251 5 6 (76880130290693) box36640_4_gram14 box36640_4_gram15
private theorem box36640_4_gram13_checked : box36640_4_gram13.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram13_run box36640_4_gram13_left_eq box36640_4_gram13_right_eq box36640_4_gram14_checked box36640_4_gram15_checked

private def box36640_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram12_right.bind (run row36640Orientation.signs 8 0x3120321031203210719490515021312032107465865482549154215450424251))).map Grid.toRows)
private def box36640_4_gram16_run0 : Option (Grid 11) := box36640_4_gram16_run0Rows.map Grid.ofRows
private theorem box36640_4_gram16_run0_eq : (box36640_4_gram12_right.bind (run row36640Orientation.signs 8 0x3120321031203210719490515021312032107465865482549154215450424251)) = box36640_4_gram16_run0 := by decide +kernel

private def box36640_4_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram16_run0.bind (run row36640Orientation.signs 8 0x31203210312032107194905150213120))).map Grid.toRows)
private def box36640_4_gram16_run8 : Option (Grid 11) := box36640_4_gram16_run8Rows.map Grid.ofRows
private theorem box36640_4_gram16_run8_eq : (box36640_4_gram16_run0.bind (run row36640Orientation.signs 8 0x31203210312032107194905150213120)) = box36640_4_gram16_run8 := by decide +kernel

private theorem box36640_4_gram16_run : box36640_4_gram12_right.bind (run row36640Orientation.signs 16 0x3120321031203210719490515021312032107465865482549154215450424251) = box36640_4_gram16_run8 :=
  run_from_eq row36640Orientation.signs 8 8 0x3120321031203210719490515021312032107465865482549154215450424251 box36640_4_gram16_run0_eq (box36640_4_gram16_run8_eq)

private def box36640_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram16_run8 0 0 5 6 (76880130290693) false).map Grid.toRows)
private def box36640_4_gram16_left : Option (Grid 11) := box36640_4_gram16_leftRows.map Grid.ofRows
private theorem box36640_4_gram16_left_eq : splitChild? row36640Orientation.signs box36640_4_gram16_run8 0 0 5 6 (76880130290693) false = box36640_4_gram16_left := by decide +kernel

private def box36640_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram16_run8 0 0 5 6 (76880130290693) true).map Grid.toRows)
private def box36640_4_gram16_right : Option (Grid 11) := box36640_4_gram16_rightRows.map Grid.ofRows
private theorem box36640_4_gram16_right_eq : splitChild? row36640Orientation.signs box36640_4_gram16_run8 0 0 5 6 (76880130290693) true = box36640_4_gram16_right := by decide +kernel

private def box36640_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram16_left.bind (run row36640Orientation.signs 8 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a371965140515021324043a842a67196a465216561947183a452a37196514051502181a67196a265716521656194965461529651))).map Grid.toRows)
private def box36640_4_gram17_run0 : Option (Grid 11) := box36640_4_gram17_run0Rows.map Grid.ofRows
private theorem box36640_4_gram17_run0_eq : (box36640_4_gram16_left.bind (run row36640Orientation.signs 8 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a371965140515021324043a842a67196a465216561947183a452a37196514051502181a67196a265716521656194965461529651)) = box36640_4_gram17_run0 := by decide +kernel

private def box36640_4_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram17_run0.bind (run row36640Orientation.signs 8 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a371965140515021324043a842a67196a465216561947183a452a37196514051502181a6))).map Grid.toRows)
private def box36640_4_gram17_run8 : Option (Grid 11) := box36640_4_gram17_run8Rows.map Grid.ofRows
private theorem box36640_4_gram17_run8_eq : (box36640_4_gram17_run0.bind (run row36640Orientation.signs 8 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a371965140515021324043a842a67196a465216561947183a452a37196514051502181a6)) = box36640_4_gram17_run8 := by decide +kernel

private def box36640_4_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram17_run8.bind (run row36640Orientation.signs 8 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a371965140515021324043a842a67196a4652165))).map Grid.toRows)
private def box36640_4_gram17_run16 : Option (Grid 11) := box36640_4_gram17_run16Rows.map Grid.ofRows
private theorem box36640_4_gram17_run16_eq : (box36640_4_gram17_run8.bind (run row36640Orientation.signs 8 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a371965140515021324043a842a67196a4652165)) = box36640_4_gram17_run16 := by decide +kernel

private def box36640_4_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram17_run16.bind (run row36640Orientation.signs 8 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a3719651))).map Grid.toRows)
private def box36640_4_gram17_run24 : Option (Grid 11) := box36640_4_gram17_run24Rows.map Grid.ofRows
private theorem box36640_4_gram17_run24_eq : (box36640_4_gram17_run16.bind (run row36640Orientation.signs 8 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a3719651)) = box36640_4_gram17_run24 := by decide +kernel

private def box36640_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram17_run24.bind (run row36640Orientation.signs 8 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194))).map Grid.toRows)
private def box36640_4_gram17_run32 : Option (Grid 11) := box36640_4_gram17_run32Rows.map Grid.ofRows
private theorem box36640_4_gram17_run32_eq : (box36640_4_gram17_run24.bind (run row36640Orientation.signs 8 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194)) = box36640_4_gram17_run32 := by decide +kernel

private def box36640_4_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram17_run32.bind (run row36640Orientation.signs 8 0x63a88697639786a4a3848793a48343929342))).map Grid.toRows)
private def box36640_4_gram17_run40 : Option (Grid 11) := box36640_4_gram17_run40Rows.map Grid.ofRows
private theorem box36640_4_gram17_run40_eq : (box36640_4_gram17_run32.bind (run row36640Orientation.signs 8 0x63a88697639786a4a3848793a48343929342)) = box36640_4_gram17_run40 := by decide +kernel

private def box36640_4_gram17_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram17_run40.bind (run row36640Orientation.signs 1 0x63a8))).map Grid.toRows)
private def box36640_4_gram17_run48 : Option (Grid 11) := box36640_4_gram17_run48Rows.map Grid.ofRows
private theorem box36640_4_gram17_run48_eq : (box36640_4_gram17_run40.bind (run row36640Orientation.signs 1 0x63a8)) = box36640_4_gram17_run48 := by decide +kernel

private theorem box36640_4_gram17_run : box36640_4_gram16_left.bind (run row36640Orientation.signs 49 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a371965140515021324043a842a67196a465216561947183a452a37196514051502181a67196a265716521656194965461529651) = box36640_4_gram17_run48 :=
  run_from_eq row36640Orientation.signs 8 41 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a371965140515021324043a842a67196a465216561947183a452a37196514051502181a67196a265716521656194965461529651 box36640_4_gram17_run0_eq (run_from_eq row36640Orientation.signs 8 33 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a371965140515021324043a842a67196a465216561947183a452a37196514051502181a6 box36640_4_gram17_run8_eq (run_from_eq row36640Orientation.signs 8 25 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a371965140515021324043a842a67196a4652165 box36640_4_gram17_run16_eq (run_from_eq row36640Orientation.signs 8 17 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a3719651 box36640_4_gram17_run24_eq (run_from_eq row36640Orientation.signs 8 9 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194 box36640_4_gram17_run32_eq (run_from_eq row36640Orientation.signs 8 1 0x63a88697639786a4a3848793a48343929342 box36640_4_gram17_run40_eq (box36640_4_gram17_run48_eq))))))

def box36640_4_gram17 : Tree 11 := .close 49 0x63a88697639786a4a3848793a48343929342a3613160324043a8a398639793876194a96492548793439260529342a371965140515021324043a842a67196a465216561947183a452a37196514051502181a67196a265716521656194965461529651
private theorem box36640_4_gram17_checked : box36640_4_gram17.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box36640_4_gram17_run (by decide +kernel)

private def box36640_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram16_right.bind (run row36640Orientation.signs 8 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041639782a681a6719486549382a0526052405185419021502182a681a621a67465a265a165716561949654865461529651))).map Grid.toRows)
private def box36640_4_gram18_run0 : Option (Grid 11) := box36640_4_gram18_run0Rows.map Grid.ofRows
private theorem box36640_4_gram18_run0_eq : (box36640_4_gram16_right.bind (run row36640Orientation.signs 8 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041639782a681a6719486549382a0526052405185419021502182a681a621a67465a265a165716561949654865461529651)) = box36640_4_gram18_run0 := by decide +kernel

private def box36640_4_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram18_run0.bind (run row36640Orientation.signs 8 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041639782a681a6719486549382a0526052405185419021502182a681a621a67465))).map Grid.toRows)
private def box36640_4_gram18_run8 : Option (Grid 11) := box36640_4_gram18_run8Rows.map Grid.ofRows
private theorem box36640_4_gram18_run8_eq : (box36640_4_gram18_run0.bind (run row36640Orientation.signs 8 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041639782a681a6719486549382a0526052405185419021502182a681a621a67465)) = box36640_4_gram18_run8 := by decide +kernel

private def box36640_4_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram18_run8.bind (run row36640Orientation.signs 8 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041639782a681a6719486549382a0526052))).map Grid.toRows)
private def box36640_4_gram18_run16 : Option (Grid 11) := box36640_4_gram18_run16Rows.map Grid.ofRows
private theorem box36640_4_gram18_run16_eq : (box36640_4_gram18_run8.bind (run row36640Orientation.signs 8 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041639782a681a6719486549382a0526052)) = box36640_4_gram18_run16 := by decide +kernel

private def box36640_4_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram18_run16.bind (run row36640Orientation.signs 8 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041))).map Grid.toRows)
private def box36640_4_gram18_run24 : Option (Grid 11) := box36640_4_gram18_run24Rows.map Grid.ofRows
private theorem box36640_4_gram18_run24_eq : (box36640_4_gram18_run16.bind (run row36640Orientation.signs 8 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041)) = box36640_4_gram18_run24 := by decide +kernel

private def box36640_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram18_run24.bind (run row36640Orientation.signs 8 0x9184814343924382983282903210938731968793907370a193613160))).map Grid.toRows)
private def box36640_4_gram18_run32 : Option (Grid 11) := box36640_4_gram18_run32Rows.map Grid.ofRows
private theorem box36640_4_gram18_run32_eq : (box36640_4_gram18_run24.bind (run row36640Orientation.signs 8 0x9184814343924382983282903210938731968793907370a193613160)) = box36640_4_gram18_run32 := by decide +kernel

private def box36640_4_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram18_run32.bind (run row36640Orientation.signs 6 0x918481434392438298328290))).map Grid.toRows)
private def box36640_4_gram18_run40 : Option (Grid 11) := box36640_4_gram18_run40Rows.map Grid.ofRows
private theorem box36640_4_gram18_run40_eq : (box36640_4_gram18_run32.bind (run row36640Orientation.signs 6 0x918481434392438298328290)) = box36640_4_gram18_run40 := by decide +kernel

private theorem box36640_4_gram18_run : box36640_4_gram16_right.bind (run row36640Orientation.signs 46 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041639782a681a6719486549382a0526052405185419021502182a681a621a67465a265a165716561949654865461529651) = box36640_4_gram18_run40 :=
  run_from_eq row36640Orientation.signs 8 38 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041639782a681a6719486549382a0526052405185419021502182a681a621a67465a265a165716561949654865461529651 box36640_4_gram18_run0_eq (run_from_eq row36640Orientation.signs 8 30 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041639782a681a6719486549382a0526052405185419021502182a681a621a67465 box36640_4_gram18_run8_eq (run_from_eq row36640Orientation.signs 8 22 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041639782a681a6719486549382a0526052 box36640_4_gram18_run16_eq (run_from_eq row36640Orientation.signs 8 14 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041 box36640_4_gram18_run24_eq (run_from_eq row36640Orientation.signs 8 6 0x9184814343924382983282903210938731968793907370a193613160 box36640_4_gram18_run32_eq (box36640_4_gram18_run40_eq)))))

def box36640_4_gram18 : Tree 11 := .close 46 0x9184814343924382983282903210938731968793907370a193613160639793877054879375619361a0618041639782a681a6719486549382a0526052405185419021502182a681a621a67465a265a165716561949654865461529651
private theorem box36640_4_gram18_checked : box36640_4_gram18.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram18_run (by decide +kernel)

def box36640_4_gram16 : Tree 11 := .split 16 0x3120321031203210719490515021312032107465865482549154215450424251 5 6 (76880130290693) box36640_4_gram17 box36640_4_gram18
private theorem box36640_4_gram16_checked : box36640_4_gram16.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box36640_4_gram16_run box36640_4_gram16_left_eq box36640_4_gram16_right_eq box36640_4_gram17_checked box36640_4_gram18_checked

def box36640_4_gram12 : Tree 11 := .split 0 0x0 4 5 (76880130290693) box36640_4_gram13 box36640_4_gram16
private theorem box36640_4_gram12_checked : box36640_4_gram12.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box36640_4_gram12_run box36640_4_gram12_left_eq box36640_4_gram12_right_eq box36640_4_gram13_checked box36640_4_gram16_checked

def box36640_4_gram8 : Tree 11 := .split 1 0x3120 5 6 (52982744496766) box36640_4_gram9 box36640_4_gram12
private theorem box36640_4_gram8_checked : box36640_4_gram8.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box36640_4_gram8_run box36640_4_gram8_left_eq box36640_4_gram8_right_eq box36640_4_gram9_checked box36640_4_gram12_checked

def box36640_4_gram2 : Tree 11 := .split 1 0xa265 4 5 (52982744496766) box36640_4_gram3 box36640_4_gram8
private theorem box36640_4_gram2_checked : box36640_4_gram2.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram2_run box36640_4_gram2_left_eq box36640_4_gram2_right_eq box36640_4_gram3_checked box36640_4_gram8_checked

private theorem box36640_4_gram19_run : box36640_4_gram1_right.bind (run row36640Orientation.signs 0 0x0) = box36640_4_gram1_right :=
  run_from_zero row36640Orientation.signs 0 box36640_4_gram1_right

private def box36640_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram1_right 0 0 5 6 (148572287672474) false).map Grid.toRows)
private def box36640_4_gram19_left : Option (Grid 11) := box36640_4_gram19_leftRows.map Grid.ofRows
private theorem box36640_4_gram19_left_eq : splitChild? row36640Orientation.signs box36640_4_gram1_right 0 0 5 6 (148572287672474) false = box36640_4_gram19_left := by decide +kernel

private def box36640_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram1_right 0 0 5 6 (148572287672474) true).map Grid.toRows)
private def box36640_4_gram19_right : Option (Grid 11) := box36640_4_gram19_rightRows.map Grid.ofRows
private theorem box36640_4_gram19_right_eq : splitChild? row36640Orientation.signs box36640_4_gram1_right 0 0 5 6 (148572287672474) true = box36640_4_gram19_right := by decide +kernel

private def box36640_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram19_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_4_gram20_run0 : Option (Grid 11) := box36640_4_gram20_run0Rows.map Grid.ofRows
private theorem box36640_4_gram20_run0_eq : (box36640_4_gram19_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_4_gram20_run0 := by decide +kernel

private theorem box36640_4_gram20_run : box36640_4_gram19_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_4_gram20_run0 :=
  box36640_4_gram20_run0_eq

private def box36640_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram20_run0 0 0 4 5 (52982744496766) false).map Grid.toRows)
private def box36640_4_gram20_left : Option (Grid 11) := box36640_4_gram20_leftRows.map Grid.ofRows
private theorem box36640_4_gram20_left_eq : splitChild? row36640Orientation.signs box36640_4_gram20_run0 0 0 4 5 (52982744496766) false = box36640_4_gram20_left := by decide +kernel

private def box36640_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram20_run0 0 0 4 5 (52982744496766) true).map Grid.toRows)
private def box36640_4_gram20_right : Option (Grid 11) := box36640_4_gram20_rightRows.map Grid.ofRows
private theorem box36640_4_gram20_right_eq : splitChild? row36640Orientation.signs box36640_4_gram20_run0 0 0 4 5 (52982744496766) true = box36640_4_gram20_right := by decide +kernel

private def box36640_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram20_left.bind (run row36640Orientation.signs 8 0x719490418230746586949654549140515021321031203210219491543120))).map Grid.toRows)
private def box36640_4_gram21_run0 : Option (Grid 11) := box36640_4_gram21_run0Rows.map Grid.ofRows
private theorem box36640_4_gram21_run0_eq : (box36640_4_gram20_left.bind (run row36640Orientation.signs 8 0x719490418230746586949654549140515021321031203210219491543120)) = box36640_4_gram21_run0 := by decide +kernel

private def box36640_4_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram21_run0.bind (run row36640Orientation.signs 7 0x7194904182307465869496545491))).map Grid.toRows)
private def box36640_4_gram21_run8 : Option (Grid 11) := box36640_4_gram21_run8Rows.map Grid.ofRows
private theorem box36640_4_gram21_run8_eq : (box36640_4_gram21_run0.bind (run row36640Orientation.signs 7 0x7194904182307465869496545491)) = box36640_4_gram21_run8 := by decide +kernel

private theorem box36640_4_gram21_run : box36640_4_gram20_left.bind (run row36640Orientation.signs 15 0x719490418230746586949654549140515021321031203210219491543120) = box36640_4_gram21_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x719490418230746586949654549140515021321031203210219491543120 box36640_4_gram21_run0_eq (box36640_4_gram21_run8_eq)

private def box36640_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram21_run8 0 0 5 6 (124674901878547) false).map Grid.toRows)
private def box36640_4_gram21_left : Option (Grid 11) := box36640_4_gram21_leftRows.map Grid.ofRows
private theorem box36640_4_gram21_left_eq : splitChild? row36640Orientation.signs box36640_4_gram21_run8 0 0 5 6 (124674901878547) false = box36640_4_gram21_left := by decide +kernel

private def box36640_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram21_run8 0 0 5 6 (124674901878547) true).map Grid.toRows)
private def box36640_4_gram21_right : Option (Grid 11) := box36640_4_gram21_rightRows.map Grid.ofRows
private theorem box36640_4_gram21_right_eq : splitChild? row36640Orientation.signs box36640_4_gram21_run8 0 0 5 6 (124674901878547) true = box36640_4_gram21_right := by decide +kernel

private def box36640_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram21_left.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092a942934290418230321043a8938742a6a46587a3a392a952a4529651405150213120321082a982a6a26521656152a052))).map Grid.toRows)
private def box36640_4_gram22_run0 : Option (Grid 11) := box36640_4_gram22_run0Rows.map Grid.ofRows
private theorem box36640_4_gram22_run0_eq : (box36640_4_gram21_left.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092a942934290418230321043a8938742a6a46587a3a392a952a4529651405150213120321082a982a6a26521656152a052)) = box36640_4_gram22_run0 := by decide +kernel

private def box36640_4_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram22_run0.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092a942934290418230321043a8938742a6a46587a3a392a952a452965140515021))).map Grid.toRows)
private def box36640_4_gram22_run8 : Option (Grid 11) := box36640_4_gram22_run8Rows.map Grid.ofRows
private theorem box36640_4_gram22_run8_eq : (box36640_4_gram22_run0.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092a942934290418230321043a8938742a6a46587a3a392a952a452965140515021)) = box36640_4_gram22_run8 := by decide +kernel

private def box36640_4_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram22_run8.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092a942934290418230321043a8938742a6))).map Grid.toRows)
private def box36640_4_gram22_run16 : Option (Grid 11) := box36640_4_gram22_run16Rows.map Grid.ofRows
private theorem box36640_4_gram22_run16_eq : (box36640_4_gram22_run8.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092a942934290418230321043a8938742a6)) = box36640_4_gram22_run16 := by decide +kernel

private def box36640_4_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram22_run16.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092))).map Grid.toRows)
private def box36640_4_gram22_run24 : Option (Grid 11) := box36640_4_gram22_run24Rows.map Grid.ofRows
private theorem box36640_4_gram22_run24_eq : (box36640_4_gram22_run16.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092)) = box36640_4_gram22_run24 := by decide +kernel

private def box36640_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram22_run24.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a48694))).map Grid.toRows)
private def box36640_4_gram22_run32 : Option (Grid 11) := box36640_4_gram22_run32Rows.map Grid.ofRows
private theorem box36640_4_gram22_run32_eq : (box36640_4_gram22_run24.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a48694)) = box36640_4_gram22_run32 := by decide +kernel

private def box36640_4_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram22_run32.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a7))).map Grid.toRows)
private def box36640_4_gram22_run40 : Option (Grid 11) := box36640_4_gram22_run40Rows.map Grid.ofRows
private theorem box36640_4_gram22_run40_eq : (box36640_4_gram22_run32.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a7)) = box36640_4_gram22_run40 := by decide +kernel

private def box36640_4_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram22_run40.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a021))).map Grid.toRows)
private def box36640_4_gram22_run48 : Option (Grid 11) := box36640_4_gram22_run48Rows.map Grid.ofRows
private theorem box36640_4_gram22_run48_eq : (box36640_4_gram22_run40.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a021)) = box36640_4_gram22_run48 := by decide +kernel

private def box36640_4_gram22_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram22_run48.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793))).map Grid.toRows)
private def box36640_4_gram22_run56 : Option (Grid 11) := box36640_4_gram22_run56Rows.map Grid.ofRows
private theorem box36640_4_gram22_run56_eq : (box36640_4_gram22_run48.bind (run row36640Orientation.signs 8 0xa85285428230a210321082a9329885a731948793)) = box36640_4_gram22_run56 := by decide +kernel

private def box36640_4_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram22_run56.bind (run row36640Orientation.signs 2 0xa8528542))).map Grid.toRows)
private def box36640_4_gram22_run64 : Option (Grid 11) := box36640_4_gram22_run64Rows.map Grid.ofRows
private theorem box36640_4_gram22_run64_eq : (box36640_4_gram22_run56.bind (run row36640Orientation.signs 2 0xa8528542)) = box36640_4_gram22_run64 := by decide +kernel

private theorem box36640_4_gram22_run : box36640_4_gram21_left.bind (run row36640Orientation.signs 66 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092a942934290418230321043a8938742a6a46587a3a392a952a4529651405150213120321082a982a6a26521656152a052) = box36640_4_gram22_run64 :=
  run_from_eq row36640Orientation.signs 8 58 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092a942934290418230321043a8938742a6a46587a3a392a952a4529651405150213120321082a982a6a26521656152a052 box36640_4_gram22_run0_eq (run_from_eq row36640Orientation.signs 8 50 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092a942934290418230321043a8938742a6a46587a3a392a952a452965140515021 box36640_4_gram22_run8_eq (run_from_eq row36640Orientation.signs 8 42 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092a942934290418230321043a8938742a6 box36640_4_gram22_run16_eq (run_from_eq row36640Orientation.signs 8 34 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092 box36640_4_gram22_run24_eq (run_from_eq row36640Orientation.signs 8 26 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a48694 box36640_4_gram22_run32_eq (run_from_eq row36640Orientation.signs 8 18 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a7 box36640_4_gram22_run40_eq (run_from_eq row36640Orientation.signs 8 10 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a021 box36640_4_gram22_run48_eq (run_from_eq row36640Orientation.signs 8 2 0xa85285428230a210321082a9329885a731948793 box36640_4_gram22_run56_eq (box36640_4_gram22_run64_eq))))))))

def box36640_4_gram22 : Tree 11 := .close 66 0xa85285428230a210321082a9329885a731948793a08380927562a94298429342a361a02182908230312082a932a943a8729882a76397a387938782a642a6a46586a4869421949654925487935492a392a0928092a942934290418230321043a8938742a6a46587a3a392a952a4529651405150213120321082a982a6a26521656152a052
private theorem box36640_4_gram22_checked : box36640_4_gram22.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box36640_4_gram22_run (by decide +kernel)

private def box36640_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram21_right.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a092a982854293428290823043a8938787a39083a3928092a952a452906182a982a6a975a2659652a052605275615061))).map Grid.toRows)
private def box36640_4_gram23_run0 : Option (Grid 11) := box36640_4_gram23_run0Rows.map Grid.ofRows
private theorem box36640_4_gram23_run0_eq : (box36640_4_gram21_right.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a092a982854293428290823043a8938787a39083a3928092a952a452906182a982a6a975a2659652a052605275615061)) = box36640_4_gram23_run0 := by decide +kernel

private def box36640_4_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram23_run0.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a092a982854293428290823043a8938787a39083a3928092a952a452906182a9))).map Grid.toRows)
private def box36640_4_gram23_run8 : Option (Grid 11) := box36640_4_gram23_run8Rows.map Grid.ofRows
private theorem box36640_4_gram23_run8_eq : (box36640_4_gram23_run0.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a092a982854293428290823043a8938787a39083a3928092a952a452906182a9)) = box36640_4_gram23_run8 := by decide +kernel

private def box36640_4_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram23_run8.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a092a982854293428290823043a89387))).map Grid.toRows)
private def box36640_4_gram23_run16 : Option (Grid 11) := box36640_4_gram23_run16Rows.map Grid.ofRows
private theorem box36640_4_gram23_run16_eq : (box36640_4_gram23_run8.bind (run row36640Orientation.signs 8 0xa120a195a985a083a392a092a982854293428290823043a89387)) = box36640_4_gram23_run16 := by decide +kernel

private def box36640_4_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram23_run16.bind (run row36640Orientation.signs 5 0xa120a195a985a083a392))).map Grid.toRows)
private def box36640_4_gram23_run24 : Option (Grid 11) := box36640_4_gram23_run24Rows.map Grid.ofRows
private theorem box36640_4_gram23_run24_eq : (box36640_4_gram23_run16.bind (run row36640Orientation.signs 5 0xa120a195a985a083a392)) = box36640_4_gram23_run24 := by decide +kernel

private theorem box36640_4_gram23_run : box36640_4_gram21_right.bind (run row36640Orientation.signs 29 0xa120a195a985a083a392a092a982854293428290823043a8938787a39083a3928092a952a452906182a982a6a975a2659652a052605275615061) = box36640_4_gram23_run24 :=
  run_from_eq row36640Orientation.signs 8 21 0xa120a195a985a083a392a092a982854293428290823043a8938787a39083a3928092a952a452906182a982a6a975a2659652a052605275615061 box36640_4_gram23_run0_eq (run_from_eq row36640Orientation.signs 8 13 0xa120a195a985a083a392a092a982854293428290823043a8938787a39083a3928092a952a452906182a9 box36640_4_gram23_run8_eq (run_from_eq row36640Orientation.signs 8 5 0xa120a195a985a083a392a092a982854293428290823043a89387 box36640_4_gram23_run16_eq (box36640_4_gram23_run24_eq)))

def box36640_4_gram23 : Tree 11 := .close 29 0xa120a195a985a083a392a092a982854293428290823043a8938787a39083a3928092a952a452906182a982a6a975a2659652a052605275615061
private theorem box36640_4_gram23_checked : box36640_4_gram23.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram23_run (by decide +kernel)

def box36640_4_gram21 : Tree 11 := .split 15 0x719490418230746586949654549140515021321031203210219491543120 5 6 (124674901878547) box36640_4_gram22 box36640_4_gram23
private theorem box36640_4_gram21_checked : box36640_4_gram21.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram21_run box36640_4_gram21_left_eq box36640_4_gram21_right_eq box36640_4_gram22_checked box36640_4_gram23_checked

private theorem box36640_4_gram24_run : box36640_4_gram20_right.bind (run row36640Orientation.signs 0 0x0) = box36640_4_gram20_right :=
  run_from_zero row36640Orientation.signs 0 box36640_4_gram20_right

private def box36640_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram20_right 0 0 4 5 (76880130290693) false).map Grid.toRows)
private def box36640_4_gram24_left : Option (Grid 11) := box36640_4_gram24_leftRows.map Grid.ofRows
private theorem box36640_4_gram24_left_eq : splitChild? row36640Orientation.signs box36640_4_gram20_right 0 0 4 5 (76880130290693) false = box36640_4_gram24_left := by decide +kernel

private def box36640_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram20_right 0 0 4 5 (76880130290693) true).map Grid.toRows)
private def box36640_4_gram24_right : Option (Grid 11) := box36640_4_gram24_rightRows.map Grid.ofRows
private theorem box36640_4_gram24_right_eq : splitChild? row36640Orientation.signs box36640_4_gram20_right 0 0 4 5 (76880130290693) true = box36640_4_gram24_right := by decide +kernel

private def box36640_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram24_left.bind (run row36640Orientation.signs 8 0x82733210938787a3a39231203210a97575613120321072947194502131207465915421544251))).map Grid.toRows)
private def box36640_4_gram25_run0 : Option (Grid 11) := box36640_4_gram25_run0Rows.map Grid.ofRows
private theorem box36640_4_gram25_run0_eq : (box36640_4_gram24_left.bind (run row36640Orientation.signs 8 0x82733210938787a3a39231203210a97575613120321072947194502131207465915421544251)) = box36640_4_gram25_run0 := by decide +kernel

private def box36640_4_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram25_run0.bind (run row36640Orientation.signs 8 0x82733210938787a3a39231203210a975756131203210))).map Grid.toRows)
private def box36640_4_gram25_run8 : Option (Grid 11) := box36640_4_gram25_run8Rows.map Grid.ofRows
private theorem box36640_4_gram25_run8_eq : (box36640_4_gram25_run0.bind (run row36640Orientation.signs 8 0x82733210938787a3a39231203210a975756131203210)) = box36640_4_gram25_run8 := by decide +kernel

private def box36640_4_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram25_run8.bind (run row36640Orientation.signs 3 0x827332109387))).map Grid.toRows)
private def box36640_4_gram25_run16 : Option (Grid 11) := box36640_4_gram25_run16Rows.map Grid.ofRows
private theorem box36640_4_gram25_run16_eq : (box36640_4_gram25_run8.bind (run row36640Orientation.signs 3 0x827332109387)) = box36640_4_gram25_run16 := by decide +kernel

private theorem box36640_4_gram25_run : box36640_4_gram24_left.bind (run row36640Orientation.signs 19 0x82733210938787a3a39231203210a97575613120321072947194502131207465915421544251) = box36640_4_gram25_run16 :=
  run_from_eq row36640Orientation.signs 8 11 0x82733210938787a3a39231203210a97575613120321072947194502131207465915421544251 box36640_4_gram25_run0_eq (run_from_eq row36640Orientation.signs 8 3 0x82733210938787a3a39231203210a975756131203210 box36640_4_gram25_run8_eq (box36640_4_gram25_run16_eq))

private def box36640_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram25_run16 0 0 5 6 (124674901878547) false).map Grid.toRows)
private def box36640_4_gram25_left : Option (Grid 11) := box36640_4_gram25_leftRows.map Grid.ofRows
private theorem box36640_4_gram25_left_eq : splitChild? row36640Orientation.signs box36640_4_gram25_run16 0 0 5 6 (124674901878547) false = box36640_4_gram25_left := by decide +kernel

private def box36640_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram25_run16 0 0 5 6 (124674901878547) true).map Grid.toRows)
private def box36640_4_gram25_right : Option (Grid 11) := box36640_4_gram25_rightRows.map Grid.ofRows
private theorem box36640_4_gram25_right_eq : splitChild? row36640Orientation.signs box36640_4_gram25_run16 0 0 5 6 (124674901878547) true = box36640_4_gram25_right := by decide +kernel

private def box36640_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram25_left.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a642a6a46572947194865487a3a392a952a45250619651405150217465a265a16571652165615475626152a05260525061))).map Grid.toRows)
private def box36640_4_gram26_run0 : Option (Grid 11) := box36640_4_gram26_run0Rows.map Grid.ofRows
private theorem box36640_4_gram26_run0_eq : (box36640_4_gram25_left.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a642a6a46572947194865487a3a392a952a45250619651405150217465a265a16571652165615475626152a05260525061)) = box36640_4_gram26_run0 := by decide +kernel

private def box36640_4_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram26_run0.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a642a6a46572947194865487a3a392a952a45250619651405150217465a265a165))).map Grid.toRows)
private def box36640_4_gram26_run8 : Option (Grid 11) := box36640_4_gram26_run8Rows.map Grid.ofRows
private theorem box36640_4_gram26_run8_eq : (box36640_4_gram26_run0.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a642a6a46572947194865487a3a392a952a45250619651405150217465a265a165)) = box36640_4_gram26_run8 := by decide +kernel

private def box36640_4_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram26_run8.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a642a6a46572947194865487a3a392a952))).map Grid.toRows)
private def box36640_4_gram26_run16 : Option (Grid 11) := box36640_4_gram26_run16Rows.map Grid.ofRows
private theorem box36640_4_gram26_run16_eq : (box36640_4_gram26_run8.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a642a6a46572947194865487a3a392a952)) = box36640_4_gram26_run16 := by decide +kernel

private def box36640_4_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram26_run16.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a6))).map Grid.toRows)
private def box36640_4_gram26_run24 : Option (Grid 11) := box36640_4_gram26_run24Rows.map Grid.ofRows
private theorem box36640_4_gram26_run24_eq : (box36640_4_gram26_run16.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a6)) = box36640_4_gram26_run24 := by decide +kernel

private def box36640_4_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram26_run24.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273))).map Grid.toRows)
private def box36640_4_gram26_run32 : Option (Grid 11) := box36640_4_gram26_run32Rows.map Grid.ofRows
private theorem box36640_4_gram26_run32_eq : (box36640_4_gram26_run24.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273)) = box36640_4_gram26_run32 := by decide +kernel

private def box36640_4_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram26_run32.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8))).map Grid.toRows)
private def box36640_4_gram26_run40 : Option (Grid 11) := box36640_4_gram26_run40Rows.map Grid.ofRows
private theorem box36640_4_gram26_run40_eq : (box36640_4_gram26_run32.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8)) = box36640_4_gram26_run40 := by decide +kernel

private def box36640_4_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram26_run40.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a0839083))).map Grid.toRows)
private def box36640_4_gram26_run48 : Option (Grid 11) := box36640_4_gram26_run48Rows.map Grid.ofRows
private theorem box36640_4_gram26_run48_eq : (box36640_4_gram26_run40.bind (run row36640Orientation.signs 8 0xa120a08380738092a34270a1a761321043a882a7a38787937183a0839083)) = box36640_4_gram26_run48 := by decide +kernel

private def box36640_4_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram26_run48.bind (run row36640Orientation.signs 7 0xa120a08380738092a34270a1a761))).map Grid.toRows)
private def box36640_4_gram26_run56 : Option (Grid 11) := box36640_4_gram26_run56Rows.map Grid.ofRows
private theorem box36640_4_gram26_run56_eq : (box36640_4_gram26_run48.bind (run row36640Orientation.signs 7 0xa120a08380738092a34270a1a761)) = box36640_4_gram26_run56 := by decide +kernel

private theorem box36640_4_gram26_run : box36640_4_gram25_left.bind (run row36640Orientation.signs 63 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a642a6a46572947194865487a3a392a952a45250619651405150217465a265a16571652165615475626152a05260525061) = box36640_4_gram26_run56 :=
  run_from_eq row36640Orientation.signs 8 55 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a642a6a46572947194865487a3a392a952a45250619651405150217465a265a16571652165615475626152a05260525061 box36640_4_gram26_run0_eq (run_from_eq row36640Orientation.signs 8 47 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a642a6a46572947194865487a3a392a952a45250619651405150217465a265a165 box36640_4_gram26_run8_eq (run_from_eq row36640Orientation.signs 8 39 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a642a6a46572947194865487a3a392a952 box36640_4_gram26_run16_eq (run_from_eq row36640Orientation.signs 8 31 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a6 box36640_4_gram26_run24_eq (run_from_eq row36640Orientation.signs 8 23 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273 box36640_4_gram26_run32_eq (run_from_eq row36640Orientation.signs 8 15 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8 box36640_4_gram26_run40_eq (run_from_eq row36640Orientation.signs 8 7 0xa120a08380738092a34270a1a761321043a882a7a38787937183a0839083 box36640_4_gram26_run48_eq (box36640_4_gram26_run56_eq)))))))

def box36640_4_gram26 : Tree 11 := .close 63 0xa120a08380738092a34270a1a761321043a882a7a38787937183a083908382738092a34293428041a021316043a8729882a781a76397a387938787938273a4526052a3429342904143a8938782a642a6a46572947194865487a3a392a952a45250619651405150217465a265a16571652165615475626152a05260525061
private theorem box36640_4_gram26_checked : box36640_4_gram26.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box36640_4_gram26_run (by decide +kernel)

private def box36640_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram25_right.bind (run row36640Orientation.signs 8 0x521050a660a5a083807360a2a092809250626052a34270a160a1a21043a850a6a47575947194a0839083a39280929382a452a96190619051a02182a67465a265716596548654a05260525061))).map Grid.toRows)
private def box36640_4_gram27_run0 : Option (Grid 11) := box36640_4_gram27_run0Rows.map Grid.ofRows
private theorem box36640_4_gram27_run0_eq : (box36640_4_gram25_right.bind (run row36640Orientation.signs 8 0x521050a660a5a083807360a2a092809250626052a34270a160a1a21043a850a6a47575947194a0839083a39280929382a452a96190619051a02182a67465a265716596548654a05260525061)) = box36640_4_gram27_run0 := by decide +kernel

private def box36640_4_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram27_run0.bind (run row36640Orientation.signs 8 0x521050a660a5a083807360a2a092809250626052a34270a160a1a21043a850a6a47575947194a0839083a39280929382a452a96190619051a02182a6))).map Grid.toRows)
private def box36640_4_gram27_run8 : Option (Grid 11) := box36640_4_gram27_run8Rows.map Grid.ofRows
private theorem box36640_4_gram27_run8_eq : (box36640_4_gram27_run0.bind (run row36640Orientation.signs 8 0x521050a660a5a083807360a2a092809250626052a34270a160a1a21043a850a6a47575947194a0839083a39280929382a452a96190619051a02182a6)) = box36640_4_gram27_run8 := by decide +kernel

private def box36640_4_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram27_run8.bind (run row36640Orientation.signs 8 0x521050a660a5a083807360a2a092809250626052a34270a160a1a21043a850a6a47575947194a0839083a392))).map Grid.toRows)
private def box36640_4_gram27_run16 : Option (Grid 11) := box36640_4_gram27_run16Rows.map Grid.ofRows
private theorem box36640_4_gram27_run16_eq : (box36640_4_gram27_run8.bind (run row36640Orientation.signs 8 0x521050a660a5a083807360a2a092809250626052a34270a160a1a21043a850a6a47575947194a0839083a392)) = box36640_4_gram27_run16 := by decide +kernel

private def box36640_4_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram27_run16.bind (run row36640Orientation.signs 8 0x521050a660a5a083807360a2a092809250626052a34270a160a1a210))).map Grid.toRows)
private def box36640_4_gram27_run24 : Option (Grid 11) := box36640_4_gram27_run24Rows.map Grid.ofRows
private theorem box36640_4_gram27_run24_eq : (box36640_4_gram27_run16.bind (run row36640Orientation.signs 8 0x521050a660a5a083807360a2a092809250626052a34270a160a1a210)) = box36640_4_gram27_run24 := by decide +kernel

private def box36640_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram27_run24.bind (run row36640Orientation.signs 6 0x521050a660a5a083807360a2))).map Grid.toRows)
private def box36640_4_gram27_run32 : Option (Grid 11) := box36640_4_gram27_run32Rows.map Grid.ofRows
private theorem box36640_4_gram27_run32_eq : (box36640_4_gram27_run24.bind (run row36640Orientation.signs 6 0x521050a660a5a083807360a2)) = box36640_4_gram27_run32 := by decide +kernel

private theorem box36640_4_gram27_run : box36640_4_gram25_right.bind (run row36640Orientation.signs 38 0x521050a660a5a083807360a2a092809250626052a34270a160a1a21043a850a6a47575947194a0839083a39280929382a452a96190619051a02182a67465a265716596548654a05260525061) = box36640_4_gram27_run32 :=
  run_from_eq row36640Orientation.signs 8 30 0x521050a660a5a083807360a2a092809250626052a34270a160a1a21043a850a6a47575947194a0839083a39280929382a452a96190619051a02182a67465a265716596548654a05260525061 box36640_4_gram27_run0_eq (run_from_eq row36640Orientation.signs 8 22 0x521050a660a5a083807360a2a092809250626052a34270a160a1a21043a850a6a47575947194a0839083a39280929382a452a96190619051a02182a6 box36640_4_gram27_run8_eq (run_from_eq row36640Orientation.signs 8 14 0x521050a660a5a083807360a2a092809250626052a34270a160a1a21043a850a6a47575947194a0839083a392 box36640_4_gram27_run16_eq (run_from_eq row36640Orientation.signs 8 6 0x521050a660a5a083807360a2a092809250626052a34270a160a1a210 box36640_4_gram27_run24_eq (box36640_4_gram27_run32_eq))))

def box36640_4_gram27 : Tree 11 := .close 38 0x521050a660a5a083807360a2a092809250626052a34270a160a1a21043a850a6a47575947194a0839083a39280929382a452a96190619051a02182a67465a265716596548654a05260525061
private theorem box36640_4_gram27_checked : box36640_4_gram27.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram27_run (by decide +kernel)

def box36640_4_gram25 : Tree 11 := .split 19 0x82733210938787a3a39231203210a97575613120321072947194502131207465915421544251 5 6 (124674901878547) box36640_4_gram26 box36640_4_gram27
private theorem box36640_4_gram25_checked : box36640_4_gram25.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram25_run box36640_4_gram25_left_eq box36640_4_gram25_right_eq box36640_4_gram26_checked box36640_4_gram27_checked

private def box36640_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram24_right.bind (run row36640Orientation.signs 8 0x718382733210938785a687a3a37131203210312032107294719486548541312081a674658654915421544251))).map Grid.toRows)
private def box36640_4_gram28_run0 : Option (Grid 11) := box36640_4_gram28_run0Rows.map Grid.ofRows
private theorem box36640_4_gram28_run0_eq : (box36640_4_gram24_right.bind (run row36640Orientation.signs 8 0x718382733210938785a687a3a37131203210312032107294719486548541312081a674658654915421544251)) = box36640_4_gram28_run0 := by decide +kernel

private def box36640_4_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram28_run0.bind (run row36640Orientation.signs 8 0x718382733210938785a687a3a3713120321031203210729471948654))).map Grid.toRows)
private def box36640_4_gram28_run8 : Option (Grid 11) := box36640_4_gram28_run8Rows.map Grid.ofRows
private theorem box36640_4_gram28_run8_eq : (box36640_4_gram28_run0.bind (run row36640Orientation.signs 8 0x718382733210938785a687a3a3713120321031203210729471948654)) = box36640_4_gram28_run8 := by decide +kernel

private def box36640_4_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram28_run8.bind (run row36640Orientation.signs 6 0x718382733210938785a687a3))).map Grid.toRows)
private def box36640_4_gram28_run16 : Option (Grid 11) := box36640_4_gram28_run16Rows.map Grid.ofRows
private theorem box36640_4_gram28_run16_eq : (box36640_4_gram28_run8.bind (run row36640Orientation.signs 6 0x718382733210938785a687a3)) = box36640_4_gram28_run16 := by decide +kernel

private theorem box36640_4_gram28_run : box36640_4_gram24_right.bind (run row36640Orientation.signs 22 0x718382733210938785a687a3a37131203210312032107294719486548541312081a674658654915421544251) = box36640_4_gram28_run16 :=
  run_from_eq row36640Orientation.signs 8 14 0x718382733210938785a687a3a37131203210312032107294719486548541312081a674658654915421544251 box36640_4_gram28_run0_eq (run_from_eq row36640Orientation.signs 8 6 0x718382733210938785a687a3a3713120321031203210729471948654 box36640_4_gram28_run8_eq (box36640_4_gram28_run16_eq))

private def box36640_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram28_run16 0 0 5 6 (124674901878547) false).map Grid.toRows)
private def box36640_4_gram28_left : Option (Grid 11) := box36640_4_gram28_leftRows.map Grid.ofRows
private theorem box36640_4_gram28_left_eq : splitChild? row36640Orientation.signs box36640_4_gram28_run16 0 0 5 6 (124674901878547) false = box36640_4_gram28_left := by decide +kernel

private def box36640_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram28_run16 0 0 5 6 (124674901878547) true).map Grid.toRows)
private def box36640_4_gram28_right : Option (Grid 11) := box36640_4_gram28_rightRows.map Grid.ofRows
private theorem box36640_4_gram28_right_eq : splitChild? row36640Orientation.signs box36640_4_gram28_run16 0 0 5 6 (124674901878547) true = box36640_4_gram28_right := by decide +kernel

private def box36640_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram28_left.bind (run row36640Orientation.signs 8 0x54315321312053983298938732a487938273938243825362729863974397a38782a686a587939382a45285a682a686a57465a265))).map Grid.toRows)
private def box36640_4_gram29_run0 : Option (Grid 11) := box36640_4_gram29_run0Rows.map Grid.ofRows
private theorem box36640_4_gram29_run0_eq : (box36640_4_gram28_left.bind (run row36640Orientation.signs 8 0x54315321312053983298938732a487938273938243825362729863974397a38782a686a587939382a45285a682a686a57465a265)) = box36640_4_gram29_run0 := by decide +kernel

private def box36640_4_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram29_run0.bind (run row36640Orientation.signs 8 0x54315321312053983298938732a487938273938243825362729863974397a38782a686a5))).map Grid.toRows)
private def box36640_4_gram29_run8 : Option (Grid 11) := box36640_4_gram29_run8Rows.map Grid.ofRows
private theorem box36640_4_gram29_run8_eq : (box36640_4_gram29_run0.bind (run row36640Orientation.signs 8 0x54315321312053983298938732a487938273938243825362729863974397a38782a686a5)) = box36640_4_gram29_run8 := by decide +kernel

private def box36640_4_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram29_run8.bind (run row36640Orientation.signs 8 0x54315321312053983298938732a4879382739382))).map Grid.toRows)
private def box36640_4_gram29_run16 : Option (Grid 11) := box36640_4_gram29_run16Rows.map Grid.ofRows
private theorem box36640_4_gram29_run16_eq : (box36640_4_gram29_run8.bind (run row36640Orientation.signs 8 0x54315321312053983298938732a4879382739382)) = box36640_4_gram29_run16 := by decide +kernel

private def box36640_4_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram29_run16.bind (run row36640Orientation.signs 2 0x54315321))).map Grid.toRows)
private def box36640_4_gram29_run24 : Option (Grid 11) := box36640_4_gram29_run24Rows.map Grid.ofRows
private theorem box36640_4_gram29_run24_eq : (box36640_4_gram29_run16.bind (run row36640Orientation.signs 2 0x54315321)) = box36640_4_gram29_run24 := by decide +kernel

private theorem box36640_4_gram29_run : box36640_4_gram28_left.bind (run row36640Orientation.signs 26 0x54315321312053983298938732a487938273938243825362729863974397a38782a686a587939382a45285a682a686a57465a265) = box36640_4_gram29_run24 :=
  run_from_eq row36640Orientation.signs 8 18 0x54315321312053983298938732a487938273938243825362729863974397a38782a686a587939382a45285a682a686a57465a265 box36640_4_gram29_run0_eq (run_from_eq row36640Orientation.signs 8 10 0x54315321312053983298938732a487938273938243825362729863974397a38782a686a5 box36640_4_gram29_run8_eq (run_from_eq row36640Orientation.signs 8 2 0x54315321312053983298938732a4879382739382 box36640_4_gram29_run16_eq (box36640_4_gram29_run24_eq)))

def box36640_4_gram29 : Tree 11 := .close 26 0x54315321312053983298938732a487938273938243825362729863974397a38782a686a587939382a45285a682a686a57465a265
private theorem box36640_4_gram29_checked : box36640_4_gram29.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box36640_4_gram29_run (by decide +kernel)

private def box36640_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram28_right.bind (run row36640Orientation.signs 8 0x6391637131606320321031967165965463545362605263a1a3715061))).map Grid.toRows)
private def box36640_4_gram30_run0 : Option (Grid 11) := box36640_4_gram30_run0Rows.map Grid.ofRows
private theorem box36640_4_gram30_run0_eq : (box36640_4_gram28_right.bind (run row36640Orientation.signs 8 0x6391637131606320321031967165965463545362605263a1a3715061)) = box36640_4_gram30_run0 := by decide +kernel

private def box36640_4_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram30_run0.bind (run row36640Orientation.signs 6 0x639163713160632032103196))).map Grid.toRows)
private def box36640_4_gram30_run8 : Option (Grid 11) := box36640_4_gram30_run8Rows.map Grid.ofRows
private theorem box36640_4_gram30_run8_eq : (box36640_4_gram30_run0.bind (run row36640Orientation.signs 6 0x639163713160632032103196)) = box36640_4_gram30_run8 := by decide +kernel

private theorem box36640_4_gram30_run : box36640_4_gram28_right.bind (run row36640Orientation.signs 14 0x6391637131606320321031967165965463545362605263a1a3715061) = box36640_4_gram30_run8 :=
  run_from_eq row36640Orientation.signs 8 6 0x6391637131606320321031967165965463545362605263a1a3715061 box36640_4_gram30_run0_eq (box36640_4_gram30_run8_eq)

def box36640_4_gram30 : Tree 11 := .close 14 0x6391637131606320321031967165965463545362605263a1a3715061
private theorem box36640_4_gram30_checked : box36640_4_gram30.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram30_run (by decide +kernel)

def box36640_4_gram28 : Tree 11 := .split 22 0x718382733210938785a687a3a37131203210312032107294719486548541312081a674658654915421544251 5 6 (124674901878547) box36640_4_gram29 box36640_4_gram30
private theorem box36640_4_gram28_checked : box36640_4_gram28.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box36640_4_gram28_run box36640_4_gram28_left_eq box36640_4_gram28_right_eq box36640_4_gram29_checked box36640_4_gram30_checked

def box36640_4_gram24 : Tree 11 := .split 0 0x0 4 5 (76880130290693) box36640_4_gram25 box36640_4_gram28
private theorem box36640_4_gram24_checked : box36640_4_gram24.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box36640_4_gram24_run box36640_4_gram24_left_eq box36640_4_gram24_right_eq box36640_4_gram25_checked box36640_4_gram28_checked

def box36640_4_gram20 : Tree 11 := .split 1 0xa265 4 5 (52982744496766) box36640_4_gram21 box36640_4_gram24
private theorem box36640_4_gram20_checked : box36640_4_gram20.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram20_run box36640_4_gram20_left_eq box36640_4_gram20_right_eq box36640_4_gram21_checked box36640_4_gram24_checked

private def box36640_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram19_right.bind (run row36640Orientation.signs 8 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a17590836052a7617561a06190613260809671945062a052605290429061905140517496a265716586945062965260525061))).map Grid.toRows)
private def box36640_4_gram31_run0 : Option (Grid 11) := box36640_4_gram31_run0Rows.map Grid.ofRows
private theorem box36640_4_gram31_run0_eq : (box36640_4_gram19_right.bind (run row36640Orientation.signs 8 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a17590836052a7617561a06190613260809671945062a052605290429061905140517496a265716586945062965260525061)) = box36640_4_gram31_run0 := by decide +kernel

private def box36640_4_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram31_run0.bind (run row36640Orientation.signs 8 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a17590836052a7617561a06190613260809671945062a05260529042906190514051))).map Grid.toRows)
private def box36640_4_gram31_run8 : Option (Grid 11) := box36640_4_gram31_run8Rows.map Grid.ofRows
private theorem box36640_4_gram31_run8_eq : (box36640_4_gram31_run0.bind (run row36640Orientation.signs 8 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a17590836052a7617561a06190613260809671945062a05260529042906190514051)) = box36640_4_gram31_run8 := by decide +kernel

private def box36640_4_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram31_run8.bind (run row36640Orientation.signs 8 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a17590836052a7617561a061906132608096))).map Grid.toRows)
private def box36640_4_gram31_run16 : Option (Grid 11) := box36640_4_gram31_run16Rows.map Grid.ofRows
private theorem box36640_4_gram31_run16_eq : (box36640_4_gram31_run8.bind (run row36640Orientation.signs 8 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a17590836052a7617561a061906132608096)) = box36640_4_gram31_run16 := by decide +kernel

private def box36640_4_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram31_run16.bind (run row36640Orientation.signs 8 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a175))).map Grid.toRows)
private def box36640_4_gram31_run24 : Option (Grid 11) := box36640_4_gram31_run24Rows.map Grid.ofRows
private theorem box36640_4_gram31_run24_eq : (box36640_4_gram31_run16.bind (run row36640Orientation.signs 8 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a175)) = box36640_4_gram31_run24 := by decide +kernel

private def box36640_4_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram31_run24.bind (run row36640Orientation.signs 8 0xa0838073a062605270a160a1a371a76131a0a21080a6))).map Grid.toRows)
private def box36640_4_gram31_run32 : Option (Grid 11) := box36640_4_gram31_run32Rows.map Grid.ofRows
private theorem box36640_4_gram31_run32_eq : (box36640_4_gram31_run24.bind (run row36640Orientation.signs 8 0xa0838073a062605270a160a1a371a76131a0a21080a6)) = box36640_4_gram31_run32 := by decide +kernel

private def box36640_4_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram31_run32.bind (run row36640Orientation.signs 3 0xa0838073a062))).map Grid.toRows)
private def box36640_4_gram31_run40 : Option (Grid 11) := box36640_4_gram31_run40Rows.map Grid.ofRows
private theorem box36640_4_gram31_run40_eq : (box36640_4_gram31_run32.bind (run row36640Orientation.signs 3 0xa0838073a062)) = box36640_4_gram31_run40 := by decide +kernel

private theorem box36640_4_gram31_run : box36640_4_gram19_right.bind (run row36640Orientation.signs 43 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a17590836052a7617561a06190613260809671945062a052605290429061905140517496a265716586945062965260525061) = box36640_4_gram31_run40 :=
  run_from_eq row36640Orientation.signs 8 35 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a17590836052a7617561a06190613260809671945062a052605290429061905140517496a265716586945062965260525061 box36640_4_gram31_run0_eq (run_from_eq row36640Orientation.signs 8 27 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a17590836052a7617561a06190613260809671945062a05260529042906190514051 box36640_4_gram31_run8_eq (run_from_eq row36640Orientation.signs 8 19 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a17590836052a7617561a061906132608096 box36640_4_gram31_run16_eq (run_from_eq row36640Orientation.signs 8 11 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a175 box36640_4_gram31_run24_eq (run_from_eq row36640Orientation.signs 8 3 0xa0838073a062605270a160a1a371a76131a0a21080a6 box36640_4_gram31_run32_eq (box36640_4_gram31_run40_eq)))))

def box36640_4_gram31 : Tree 11 := .close 43 0xa0838073a062605270a160a1a371a76131a0a21080a650a6a175a083a371a76131208096a17590836052a7617561a06190613260809671945062a052605290429061905140517496a265716586945062965260525061
private theorem box36640_4_gram31_checked : box36640_4_gram31.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram31_run (by decide +kernel)

def box36640_4_gram19 : Tree 11 := .split 0 0x0 5 6 (148572287672474) box36640_4_gram20 box36640_4_gram31
private theorem box36640_4_gram19_checked : box36640_4_gram19.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box36640_4_gram19_run box36640_4_gram19_left_eq box36640_4_gram19_right_eq box36640_4_gram20_checked box36640_4_gram31_checked

def box36640_4_gram1 : Tree 11 := .split 3 0x321021949154 5 6 (100777516084620) box36640_4_gram2 box36640_4_gram19
private theorem box36640_4_gram1_checked : box36640_4_gram1.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram1_run box36640_4_gram1_left_eq box36640_4_gram1_right_eq box36640_4_gram2_checked box36640_4_gram19_checked

private def box36640_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram0_right.bind (run row36640Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36640_4_gram32_run0 : Option (Grid 11) := box36640_4_gram32_run0Rows.map Grid.ofRows
private theorem box36640_4_gram32_run0_eq : (box36640_4_gram0_right.bind (run row36640Orientation.signs 1 0x6542)) = box36640_4_gram32_run0 := by decide +kernel

private theorem box36640_4_gram32_run : box36640_4_gram0_right.bind (run row36640Orientation.signs 1 0x6542) = box36640_4_gram32_run0 :=
  box36640_4_gram32_run0_eq

private def box36640_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram32_run0 0 0 5 6 (79173574677453) false).map Grid.toRows)
private def box36640_4_gram32_left : Option (Grid 11) := box36640_4_gram32_leftRows.map Grid.ofRows
private theorem box36640_4_gram32_left_eq : splitChild? row36640Orientation.signs box36640_4_gram32_run0 0 0 5 6 (79173574677453) false = box36640_4_gram32_left := by decide +kernel

private def box36640_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram32_run0 0 0 5 6 (79173574677453) true).map Grid.toRows)
private def box36640_4_gram32_right : Option (Grid 11) := box36640_4_gram32_rightRows.map Grid.ofRows
private theorem box36640_4_gram32_right_eq : splitChild? row36640Orientation.signs box36640_4_gram32_run0 0 0 5 6 (79173574677453) true = box36640_4_gram32_right := by decide +kernel

private def box36640_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram32_left.bind (run row36640Orientation.signs 4 0x5021321021a6a265))).map Grid.toRows)
private def box36640_4_gram33_run0 : Option (Grid 11) := box36640_4_gram33_run0Rows.map Grid.ofRows
private theorem box36640_4_gram33_run0_eq : (box36640_4_gram32_left.bind (run row36640Orientation.signs 4 0x5021321021a6a265)) = box36640_4_gram33_run0 := by decide +kernel

private theorem box36640_4_gram33_run : box36640_4_gram32_left.bind (run row36640Orientation.signs 4 0x5021321021a6a265) = box36640_4_gram33_run0 :=
  box36640_4_gram33_run0_eq

private def box36640_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram33_run0 0 0 4 5 (148572287672474) false).map Grid.toRows)
private def box36640_4_gram33_left : Option (Grid 11) := box36640_4_gram33_leftRows.map Grid.ofRows
private theorem box36640_4_gram33_left_eq : splitChild? row36640Orientation.signs box36640_4_gram33_run0 0 0 4 5 (148572287672474) false = box36640_4_gram33_left := by decide +kernel

private def box36640_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram33_run0 0 0 4 5 (148572287672474) true).map Grid.toRows)
private def box36640_4_gram33_right : Option (Grid 11) := box36640_4_gram33_rightRows.map Grid.ofRows
private theorem box36640_4_gram33_right_eq : splitChild? row36640Orientation.signs box36640_4_gram33_run0 0 0 4 5 (148572287672474) true = box36640_4_gram33_right := by decide +kernel

private def box36640_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram33_left.bind (run row36640Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36640_4_gram34_run0 : Option (Grid 11) := box36640_4_gram34_run0Rows.map Grid.ofRows
private theorem box36640_4_gram34_run0_eq : (box36640_4_gram33_left.bind (run row36640Orientation.signs 1 0x9154)) = box36640_4_gram34_run0 := by decide +kernel

private theorem box36640_4_gram34_run : box36640_4_gram33_left.bind (run row36640Orientation.signs 1 0x9154) = box36640_4_gram34_run0 :=
  box36640_4_gram34_run0_eq

private def box36640_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram34_run0 0 0 5 6 (42180773793183) false).map Grid.toRows)
private def box36640_4_gram34_left : Option (Grid 11) := box36640_4_gram34_leftRows.map Grid.ofRows
private theorem box36640_4_gram34_left_eq : splitChild? row36640Orientation.signs box36640_4_gram34_run0 0 0 5 6 (42180773793183) false = box36640_4_gram34_left := by decide +kernel

private def box36640_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram34_run0 0 0 5 6 (42180773793183) true).map Grid.toRows)
private def box36640_4_gram34_right : Option (Grid 11) := box36640_4_gram34_rightRows.map Grid.ofRows
private theorem box36640_4_gram34_right_eq : splitChild? row36640Orientation.signs box36640_4_gram34_run0 0 0 5 6 (42180773793183) true = box36640_4_gram34_right := by decide +kernel

private def box36640_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram34_left.bind (run row36640Orientation.signs 8 0xa795a971a761756171a071a9a965719465a2a06270a160a171957465a2657165965465a2a0626052965175a6a265a165))).map Grid.toRows)
private def box36640_4_gram35_run0 : Option (Grid 11) := box36640_4_gram35_run0Rows.map Grid.ofRows
private theorem box36640_4_gram35_run0_eq : (box36640_4_gram34_left.bind (run row36640Orientation.signs 8 0xa795a971a761756171a071a9a965719465a2a06270a160a171957465a2657165965465a2a0626052965175a6a265a165)) = box36640_4_gram35_run0 := by decide +kernel

private def box36640_4_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram35_run0.bind (run row36640Orientation.signs 8 0xa795a971a761756171a071a9a965719465a2a06270a160a171957465a2657165))).map Grid.toRows)
private def box36640_4_gram35_run8 : Option (Grid 11) := box36640_4_gram35_run8Rows.map Grid.ofRows
private theorem box36640_4_gram35_run8_eq : (box36640_4_gram35_run0.bind (run row36640Orientation.signs 8 0xa795a971a761756171a071a9a965719465a2a06270a160a171957465a2657165)) = box36640_4_gram35_run8 := by decide +kernel

private def box36640_4_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram35_run8.bind (run row36640Orientation.signs 8 0xa795a971a761756171a071a9a9657194))).map Grid.toRows)
private def box36640_4_gram35_run16 : Option (Grid 11) := box36640_4_gram35_run16Rows.map Grid.ofRows
private theorem box36640_4_gram35_run16_eq : (box36640_4_gram35_run8.bind (run row36640Orientation.signs 8 0xa795a971a761756171a071a9a9657194)) = box36640_4_gram35_run16 := by decide +kernel

private theorem box36640_4_gram35_run : box36640_4_gram34_left.bind (run row36640Orientation.signs 24 0xa795a971a761756171a071a9a965719465a2a06270a160a171957465a2657165965465a2a0626052965175a6a265a165) = box36640_4_gram35_run16 :=
  run_from_eq row36640Orientation.signs 8 16 0xa795a971a761756171a071a9a965719465a2a06270a160a171957465a2657165965465a2a0626052965175a6a265a165 box36640_4_gram35_run0_eq (run_from_eq row36640Orientation.signs 8 8 0xa795a971a761756171a071a9a965719465a2a06270a160a171957465a2657165 box36640_4_gram35_run8_eq (box36640_4_gram35_run16_eq))

def box36640_4_gram35 : Tree 11 := .close 24 0xa795a971a761756171a071a9a965719465a2a06270a160a171957465a2657165965465a2a0626052965175a6a265a165
private theorem box36640_4_gram35_checked : box36640_4_gram35.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box36640_4_gram35_run (by decide +kernel)

private def box36640_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram34_right.bind (run row36640Orientation.signs 8 0x321031203210312032103120321031209051502174652165))).map Grid.toRows)
private def box36640_4_gram36_run0 : Option (Grid 11) := box36640_4_gram36_run0Rows.map Grid.ofRows
private theorem box36640_4_gram36_run0_eq : (box36640_4_gram34_right.bind (run row36640Orientation.signs 8 0x321031203210312032103120321031209051502174652165)) = box36640_4_gram36_run0 := by decide +kernel

private def box36640_4_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram36_run0.bind (run row36640Orientation.signs 4 0x3210312032103120))).map Grid.toRows)
private def box36640_4_gram36_run8 : Option (Grid 11) := box36640_4_gram36_run8Rows.map Grid.ofRows
private theorem box36640_4_gram36_run8_eq : (box36640_4_gram36_run0.bind (run row36640Orientation.signs 4 0x3210312032103120)) = box36640_4_gram36_run8 := by decide +kernel

private theorem box36640_4_gram36_run : box36640_4_gram34_right.bind (run row36640Orientation.signs 12 0x321031203210312032103120321031209051502174652165) = box36640_4_gram36_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x321031203210312032103120321031209051502174652165 box36640_4_gram36_run0_eq (box36640_4_gram36_run8_eq)

private def box36640_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram36_run8 0 0 4 5 (124674901878547) false).map Grid.toRows)
private def box36640_4_gram36_left : Option (Grid 11) := box36640_4_gram36_leftRows.map Grid.ofRows
private theorem box36640_4_gram36_left_eq : splitChild? row36640Orientation.signs box36640_4_gram36_run8 0 0 4 5 (124674901878547) false = box36640_4_gram36_left := by decide +kernel

private def box36640_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram36_run8 0 0 4 5 (124674901878547) true).map Grid.toRows)
private def box36640_4_gram36_right : Option (Grid 11) := box36640_4_gram36_rightRows.map Grid.ofRows
private theorem box36640_4_gram36_right_eq : splitChild? row36640Orientation.signs box36640_4_gram36_run8 0 0 4 5 (124674901878547) true = box36640_4_gram36_right := by decide +kernel

private def box36640_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram36_left.bind (run row36640Orientation.signs 8 0x87a3a3717194718381a674658654825491544251))).map Grid.toRows)
private def box36640_4_gram37_run0 : Option (Grid 11) := box36640_4_gram37_run0Rows.map Grid.ofRows
private theorem box36640_4_gram37_run0_eq : (box36640_4_gram36_left.bind (run row36640Orientation.signs 8 0x87a3a3717194718381a674658654825491544251)) = box36640_4_gram37_run0 := by decide +kernel

private def box36640_4_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram37_run0.bind (run row36640Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box36640_4_gram37_run8 : Option (Grid 11) := box36640_4_gram37_run8Rows.map Grid.ofRows
private theorem box36640_4_gram37_run8_eq : (box36640_4_gram37_run0.bind (run row36640Orientation.signs 2 0x87a3a371)) = box36640_4_gram37_run8 := by decide +kernel

private theorem box36640_4_gram37_run : box36640_4_gram36_left.bind (run row36640Orientation.signs 10 0x87a3a3717194718381a674658654825491544251) = box36640_4_gram37_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x87a3a3717194718381a674658654825491544251 box36640_4_gram37_run0_eq (box36640_4_gram37_run8_eq)

private def box36640_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram37_run8 0 0 5 6 (60677174235318) false).map Grid.toRows)
private def box36640_4_gram37_left : Option (Grid 11) := box36640_4_gram37_leftRows.map Grid.ofRows
private theorem box36640_4_gram37_left_eq : splitChild? row36640Orientation.signs box36640_4_gram37_run8 0 0 5 6 (60677174235318) false = box36640_4_gram37_left := by decide +kernel

private def box36640_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram37_run8 0 0 5 6 (60677174235318) true).map Grid.toRows)
private def box36640_4_gram37_right : Option (Grid 11) := box36640_4_gram37_rightRows.map Grid.ofRows
private theorem box36640_4_gram37_right_eq : splitChild? row36640Orientation.signs box36640_4_gram37_run8 0 0 5 6 (60677174235318) true = box36640_4_gram37_right := by decide +kernel

private def box36640_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram37_left.bind (run row36640Orientation.signs 8 0x92109073934270a1324043a8a465a452a052a3714051902150217196a26542652165619496549651))).map Grid.toRows)
private def box36640_4_gram38_run0 : Option (Grid 11) := box36640_4_gram38_run0Rows.map Grid.ofRows
private theorem box36640_4_gram38_run0_eq : (box36640_4_gram37_left.bind (run row36640Orientation.signs 8 0x92109073934270a1324043a8a465a452a052a3714051902150217196a26542652165619496549651)) = box36640_4_gram38_run0 := by decide +kernel

private def box36640_4_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram38_run0.bind (run row36640Orientation.signs 8 0x92109073934270a1324043a8a465a452a052a37140519021))).map Grid.toRows)
private def box36640_4_gram38_run8 : Option (Grid 11) := box36640_4_gram38_run8Rows.map Grid.ofRows
private theorem box36640_4_gram38_run8_eq : (box36640_4_gram38_run0.bind (run row36640Orientation.signs 8 0x92109073934270a1324043a8a465a452a052a37140519021)) = box36640_4_gram38_run8 := by decide +kernel

private def box36640_4_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram38_run8.bind (run row36640Orientation.signs 4 0x92109073934270a1))).map Grid.toRows)
private def box36640_4_gram38_run16 : Option (Grid 11) := box36640_4_gram38_run16Rows.map Grid.ofRows
private theorem box36640_4_gram38_run16_eq : (box36640_4_gram38_run8.bind (run row36640Orientation.signs 4 0x92109073934270a1)) = box36640_4_gram38_run16 := by decide +kernel

private theorem box36640_4_gram38_run : box36640_4_gram37_left.bind (run row36640Orientation.signs 20 0x92109073934270a1324043a8a465a452a052a3714051902150217196a26542652165619496549651) = box36640_4_gram38_run16 :=
  run_from_eq row36640Orientation.signs 8 12 0x92109073934270a1324043a8a465a452a052a3714051902150217196a26542652165619496549651 box36640_4_gram38_run0_eq (run_from_eq row36640Orientation.signs 8 4 0x92109073934270a1324043a8a465a452a052a37140519021 box36640_4_gram38_run8_eq (box36640_4_gram38_run16_eq))

def box36640_4_gram38 : Tree 11 := .close 20 0x92109073934270a1324043a8a465a452a052a3714051902150217196a26542652165619496549651
private theorem box36640_4_gram38_checked : box36640_4_gram38.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box36640_4_gram38_run (by decide +kernel)

private def box36640_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram37_right.bind (run row36640Orientation.signs 8 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194865487a371839382a0626052a37185419021502182a681a671967465a2654265a1657165216561949654865461529651))).map Grid.toRows)
private def box36640_4_gram39_run0 : Option (Grid 11) := box36640_4_gram39_run0Rows.map Grid.ofRows
private theorem box36640_4_gram39_run0_eq : (box36640_4_gram37_right.bind (run row36640Orientation.signs 8 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194865487a371839382a0626052a37185419021502182a681a671967465a2654265a1657165216561949654865461529651)) = box36640_4_gram39_run0 := by decide +kernel

private def box36640_4_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram39_run0.bind (run row36640Orientation.signs 8 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194865487a371839382a0626052a37185419021502182a681a671967465a2654265))).map Grid.toRows)
private def box36640_4_gram39_run8 : Option (Grid 11) := box36640_4_gram39_run8Rows.map Grid.ofRows
private theorem box36640_4_gram39_run8_eq : (box36640_4_gram39_run0.bind (run row36640Orientation.signs 8 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194865487a371839382a0626052a37185419021502182a681a671967465a2654265)) = box36640_4_gram39_run8 := by decide +kernel

private def box36640_4_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram39_run8.bind (run row36640Orientation.signs 8 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194865487a371839382a0626052a3718541))).map Grid.toRows)
private def box36640_4_gram39_run16 : Option (Grid 11) := box36640_4_gram39_run16Rows.map Grid.ofRows
private theorem box36640_4_gram39_run16_eq : (box36640_4_gram39_run8.bind (run row36640Orientation.signs 8 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194865487a371839382a0626052a3718541)) = box36640_4_gram39_run16 := by decide +kernel

private def box36640_4_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram39_run16.bind (run row36640Orientation.signs 8 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194))).map Grid.toRows)
private def box36640_4_gram39_run24 : Option (Grid 11) := box36640_4_gram39_run24Rows.map Grid.ofRows
private theorem box36640_4_gram39_run24_eq : (box36640_4_gram39_run16.bind (run row36640Orientation.signs 8 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194)) = box36640_4_gram39_run24 := by decide +kernel

private def box36640_4_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram39_run24.bind (run row36640Orientation.signs 8 0x40838043439280924382984292514051502182903290219091209387))).map Grid.toRows)
private def box36640_4_gram39_run32 : Option (Grid 11) := box36640_4_gram39_run32Rows.map Grid.ofRows
private theorem box36640_4_gram39_run32_eq : (box36640_4_gram39_run24.bind (run row36640Orientation.signs 8 0x40838043439280924382984292514051502182903290219091209387)) = box36640_4_gram39_run32 := by decide +kernel

private def box36640_4_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram39_run32.bind (run row36640Orientation.signs 6 0x408380434392809243829842))).map Grid.toRows)
private def box36640_4_gram39_run40 : Option (Grid 11) := box36640_4_gram39_run40Rows.map Grid.ofRows
private theorem box36640_4_gram39_run40_eq : (box36640_4_gram39_run32.bind (run row36640Orientation.signs 6 0x408380434392809243829842)) = box36640_4_gram39_run40 := by decide +kernel

private theorem box36640_4_gram39_run : box36640_4_gram37_right.bind (run row36640Orientation.signs 46 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194865487a371839382a0626052a37185419021502182a681a671967465a2654265a1657165216561949654865461529651) = box36640_4_gram39_run40 :=
  run_from_eq row36640Orientation.signs 8 38 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194865487a371839382a0626052a37185419021502182a681a671967465a2654265a1657165216561949654865461529651 box36640_4_gram39_run0_eq (run_from_eq row36640Orientation.signs 8 30 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194865487a371839382a0626052a37185419021502182a681a671967465a2654265 box36640_4_gram39_run8_eq (run_from_eq row36640Orientation.signs 8 22 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194865487a371839382a0626052a3718541 box36640_4_gram39_run16_eq (run_from_eq row36640Orientation.signs 8 14 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194 box36640_4_gram39_run24_eq (run_from_eq row36640Orientation.signs 8 6 0x40838043439280924382984292514051502182903290219091209387 box36640_4_gram39_run32_eq (box36640_4_gram39_run40_eq)))))

def box36640_4_gram39 : Tree 11 := .close 46 0x408380434392809243829842925140515021829032902190912093878793907370a193616397938782a67194865487a371839382a0626052a37185419021502182a681a671967465a2654265a1657165216561949654865461529651
private theorem box36640_4_gram39_checked : box36640_4_gram39.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram39_run (by decide +kernel)

def box36640_4_gram37 : Tree 11 := .split 10 0x87a3a3717194718381a674658654825491544251 5 6 (60677174235318) box36640_4_gram38 box36640_4_gram39
private theorem box36640_4_gram37_checked : box36640_4_gram37.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram37_run box36640_4_gram37_left_eq box36640_4_gram37_right_eq box36640_4_gram38_checked box36640_4_gram39_checked

private def box36640_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram36_right.bind (run row36640Orientation.signs 8 0x63919671637131203298639793878793718393a19321312032989387719487a3a371a95171303120329882a681a6746571949654865482549154))).map Grid.toRows)
private def box36640_4_gram40_run0 : Option (Grid 11) := box36640_4_gram40_run0Rows.map Grid.ofRows
private theorem box36640_4_gram40_run0_eq : (box36640_4_gram36_right.bind (run row36640Orientation.signs 8 0x63919671637131203298639793878793718393a19321312032989387719487a3a371a95171303120329882a681a6746571949654865482549154)) = box36640_4_gram40_run0 := by decide +kernel

private def box36640_4_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram40_run0.bind (run row36640Orientation.signs 8 0x63919671637131203298639793878793718393a19321312032989387719487a3a371a951713031203298))).map Grid.toRows)
private def box36640_4_gram40_run8 : Option (Grid 11) := box36640_4_gram40_run8Rows.map Grid.ofRows
private theorem box36640_4_gram40_run8_eq : (box36640_4_gram40_run0.bind (run row36640Orientation.signs 8 0x63919671637131203298639793878793718393a19321312032989387719487a3a371a951713031203298)) = box36640_4_gram40_run8 := by decide +kernel

private def box36640_4_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram40_run8.bind (run row36640Orientation.signs 8 0x63919671637131203298639793878793718393a1932131203298))).map Grid.toRows)
private def box36640_4_gram40_run16 : Option (Grid 11) := box36640_4_gram40_run16Rows.map Grid.ofRows
private theorem box36640_4_gram40_run16_eq : (box36640_4_gram40_run8.bind (run row36640Orientation.signs 8 0x63919671637131203298639793878793718393a1932131203298)) = box36640_4_gram40_run16 := by decide +kernel

private def box36640_4_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram40_run16.bind (run row36640Orientation.signs 5 0x63919671637131203298))).map Grid.toRows)
private def box36640_4_gram40_run24 : Option (Grid 11) := box36640_4_gram40_run24Rows.map Grid.ofRows
private theorem box36640_4_gram40_run24_eq : (box36640_4_gram40_run16.bind (run row36640Orientation.signs 5 0x63919671637131203298)) = box36640_4_gram40_run24 := by decide +kernel

private theorem box36640_4_gram40_run : box36640_4_gram36_right.bind (run row36640Orientation.signs 29 0x63919671637131203298639793878793718393a19321312032989387719487a3a371a95171303120329882a681a6746571949654865482549154) = box36640_4_gram40_run24 :=
  run_from_eq row36640Orientation.signs 8 21 0x63919671637131203298639793878793718393a19321312032989387719487a3a371a95171303120329882a681a6746571949654865482549154 box36640_4_gram40_run0_eq (run_from_eq row36640Orientation.signs 8 13 0x63919671637131203298639793878793718393a19321312032989387719487a3a371a951713031203298 box36640_4_gram40_run8_eq (run_from_eq row36640Orientation.signs 8 5 0x63919671637131203298639793878793718393a1932131203298 box36640_4_gram40_run16_eq (box36640_4_gram40_run24_eq)))

def box36640_4_gram40 : Tree 11 := .close 29 0x63919671637131203298639793878793718393a19321312032989387719487a3a371a95171303120329882a681a6746571949654865482549154
private theorem box36640_4_gram40_checked : box36640_4_gram40.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram40_run (by decide +kernel)

def box36640_4_gram36 : Tree 11 := .split 12 0x321031203210312032103120321031209051502174652165 4 5 (124674901878547) box36640_4_gram37 box36640_4_gram40
private theorem box36640_4_gram36_checked : box36640_4_gram36.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box36640_4_gram36_run box36640_4_gram36_left_eq box36640_4_gram36_right_eq box36640_4_gram37_checked box36640_4_gram40_checked

def box36640_4_gram34 : Tree 11 := .split 1 0x9154 5 6 (42180773793183) box36640_4_gram35 box36640_4_gram36
private theorem box36640_4_gram34_checked : box36640_4_gram34.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram34_run box36640_4_gram34_left_eq box36640_4_gram34_right_eq box36640_4_gram35_checked box36640_4_gram36_checked

private def box36640_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram33_right.bind (run row36640Orientation.signs 8 0x4130432031203298928598428542405182a686a482545042a451))).map Grid.toRows)
private def box36640_4_gram41_run0 : Option (Grid 11) := box36640_4_gram41_run0Rows.map Grid.ofRows
private theorem box36640_4_gram41_run0_eq : (box36640_4_gram33_right.bind (run row36640Orientation.signs 8 0x4130432031203298928598428542405182a686a482545042a451)) = box36640_4_gram41_run0 := by decide +kernel

private def box36640_4_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram41_run0.bind (run row36640Orientation.signs 5 0x41304320312032989285))).map Grid.toRows)
private def box36640_4_gram41_run8 : Option (Grid 11) := box36640_4_gram41_run8Rows.map Grid.ofRows
private theorem box36640_4_gram41_run8_eq : (box36640_4_gram41_run0.bind (run row36640Orientation.signs 5 0x41304320312032989285)) = box36640_4_gram41_run8 := by decide +kernel

private theorem box36640_4_gram41_run : box36640_4_gram33_right.bind (run row36640Orientation.signs 13 0x4130432031203298928598428542405182a686a482545042a451) = box36640_4_gram41_run8 :=
  run_from_eq row36640Orientation.signs 8 5 0x4130432031203298928598428542405182a686a482545042a451 box36640_4_gram41_run0_eq (box36640_4_gram41_run8_eq)

def box36640_4_gram41 : Tree 11 := .close 13 0x4130432031203298928598428542405182a686a482545042a451
private theorem box36640_4_gram41_checked : box36640_4_gram41.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram41_run (by decide +kernel)

def box36640_4_gram33 : Tree 11 := .split 4 0x5021321021a6a265 4 5 (148572287672474) box36640_4_gram34 box36640_4_gram41
private theorem box36640_4_gram33_checked : box36640_4_gram33.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram33_run box36640_4_gram33_left_eq box36640_4_gram33_right_eq box36640_4_gram34_checked box36640_4_gram41_checked

private def box36640_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram32_right.bind (run row36640Orientation.signs 2 0x74655461))).map Grid.toRows)
private def box36640_4_gram42_run0 : Option (Grid 11) := box36640_4_gram42_run0Rows.map Grid.ofRows
private theorem box36640_4_gram42_run0_eq : (box36640_4_gram32_right.bind (run row36640Orientation.signs 2 0x74655461)) = box36640_4_gram42_run0 := by decide +kernel

private theorem box36640_4_gram42_run : box36640_4_gram32_right.bind (run row36640Orientation.signs 2 0x74655461) = box36640_4_gram42_run0 :=
  box36640_4_gram42_run0_eq

private def box36640_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram42_run0 0 0 5 6 (116166375561723) false).map Grid.toRows)
private def box36640_4_gram42_left : Option (Grid 11) := box36640_4_gram42_leftRows.map Grid.ofRows
private theorem box36640_4_gram42_left_eq : splitChild? row36640Orientation.signs box36640_4_gram42_run0 0 0 5 6 (116166375561723) false = box36640_4_gram42_left := by decide +kernel

private def box36640_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram42_run0 0 0 5 6 (116166375561723) true).map Grid.toRows)
private def box36640_4_gram42_right : Option (Grid 11) := box36640_4_gram42_rightRows.map Grid.ofRows
private theorem box36640_4_gram42_right_eq : splitChild? row36640Orientation.signs box36640_4_gram42_run0 0 0 5 6 (116166375561723) true = box36640_4_gram42_right := by decide +kernel

private def box36640_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram42_left.bind (run row36640Orientation.signs 7 0x5320312032102165312021a6a265))).map Grid.toRows)
private def box36640_4_gram43_run0 : Option (Grid 11) := box36640_4_gram43_run0Rows.map Grid.ofRows
private theorem box36640_4_gram43_run0_eq : (box36640_4_gram42_left.bind (run row36640Orientation.signs 7 0x5320312032102165312021a6a265)) = box36640_4_gram43_run0 := by decide +kernel

private theorem box36640_4_gram43_run : box36640_4_gram42_left.bind (run row36640Orientation.signs 7 0x5320312032102165312021a6a265) = box36640_4_gram43_run0 :=
  box36640_4_gram43_run0_eq

private def box36640_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram43_run0 0 0 4 5 (135561226403609) false).map Grid.toRows)
private def box36640_4_gram43_left : Option (Grid 11) := box36640_4_gram43_leftRows.map Grid.ofRows
private theorem box36640_4_gram43_left_eq : splitChild? row36640Orientation.signs box36640_4_gram43_run0 0 0 4 5 (135561226403609) false = box36640_4_gram43_left := by decide +kernel

private def box36640_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram43_run0 0 0 4 5 (135561226403609) true).map Grid.toRows)
private def box36640_4_gram43_right : Option (Grid 11) := box36640_4_gram43_rightRows.map Grid.ofRows
private theorem box36640_4_gram43_right_eq : splitChild? row36640Orientation.signs box36640_4_gram43_run0 0 0 4 5 (135561226403609) true = box36640_4_gram43_right := by decide +kernel

private def box36640_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram43_left.bind (run row36640Orientation.signs 8 0x938775947294938282a687649654865482549154))).map Grid.toRows)
private def box36640_4_gram44_run0 : Option (Grid 11) := box36640_4_gram44_run0Rows.map Grid.ofRows
private theorem box36640_4_gram44_run0_eq : (box36640_4_gram43_left.bind (run row36640Orientation.signs 8 0x938775947294938282a687649654865482549154)) = box36640_4_gram44_run0 := by decide +kernel

private def box36640_4_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram44_run0.bind (run row36640Orientation.signs 2 0x93877594))).map Grid.toRows)
private def box36640_4_gram44_run8 : Option (Grid 11) := box36640_4_gram44_run8Rows.map Grid.ofRows
private theorem box36640_4_gram44_run8_eq : (box36640_4_gram44_run0.bind (run row36640Orientation.signs 2 0x93877594)) = box36640_4_gram44_run8 := by decide +kernel

private theorem box36640_4_gram44_run : box36640_4_gram43_left.bind (run row36640Orientation.signs 10 0x938775947294938282a687649654865482549154) = box36640_4_gram44_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x938775947294938282a687649654865482549154 box36640_4_gram44_run0_eq (box36640_4_gram44_run8_eq)

private def box36640_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram44_run8 0 0 5 6 (97669975119588) false).map Grid.toRows)
private def box36640_4_gram44_left : Option (Grid 11) := box36640_4_gram44_leftRows.map Grid.ofRows
private theorem box36640_4_gram44_left_eq : splitChild? row36640Orientation.signs box36640_4_gram44_run8 0 0 5 6 (97669975119588) false = box36640_4_gram44_left := by decide +kernel

private def box36640_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_4_gram44_run8 0 0 5 6 (97669975119588) true).map Grid.toRows)
private def box36640_4_gram44_right : Option (Grid 11) := box36640_4_gram44_rightRows.map Grid.ofRows
private theorem box36640_4_gram44_right_eq : splitChild? row36640Orientation.signs box36640_4_gram44_run8 0 0 5 6 (97669975119588) true = box36640_4_gram44_right := by decide +kernel

private def box36640_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram44_left.bind (run row36640Orientation.signs 8 0x954343929382438253626352637131203210539893873196427674957594719471838273875393825362964285426371312032105398639793874276749575947294719487939382854296a13120321082a681a642767495a9757465a265a1657165216575626152))).map Grid.toRows)
private def box36640_4_gram45_run0 : Option (Grid 11) := box36640_4_gram45_run0Rows.map Grid.ofRows
private theorem box36640_4_gram45_run0_eq : (box36640_4_gram44_left.bind (run row36640Orientation.signs 8 0x954343929382438253626352637131203210539893873196427674957594719471838273875393825362964285426371312032105398639793874276749575947294719487939382854296a13120321082a681a642767495a9757465a265a1657165216575626152)) = box36640_4_gram45_run0 := by decide +kernel

private def box36640_4_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram45_run0.bind (run row36640Orientation.signs 8 0x954343929382438253626352637131203210539893873196427674957594719471838273875393825362964285426371312032105398639793874276749575947294719487939382854296a13120321082a681a642767495))).map Grid.toRows)
private def box36640_4_gram45_run8 : Option (Grid 11) := box36640_4_gram45_run8Rows.map Grid.ofRows
private theorem box36640_4_gram45_run8_eq : (box36640_4_gram45_run0.bind (run row36640Orientation.signs 8 0x954343929382438253626352637131203210539893873196427674957594719471838273875393825362964285426371312032105398639793874276749575947294719487939382854296a13120321082a681a642767495)) = box36640_4_gram45_run8 := by decide +kernel

private def box36640_4_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram45_run8.bind (run row36640Orientation.signs 8 0x954343929382438253626352637131203210539893873196427674957594719471838273875393825362964285426371312032105398639793874276749575947294719487939382))).map Grid.toRows)
private def box36640_4_gram45_run16 : Option (Grid 11) := box36640_4_gram45_run16Rows.map Grid.ofRows
private theorem box36640_4_gram45_run16_eq : (box36640_4_gram45_run8.bind (run row36640Orientation.signs 8 0x954343929382438253626352637131203210539893873196427674957594719471838273875393825362964285426371312032105398639793874276749575947294719487939382)) = box36640_4_gram45_run16 := by decide +kernel

private def box36640_4_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram45_run16.bind (run row36640Orientation.signs 8 0x9543439293824382536263526371312032105398938731964276749575947194718382738753938253629642854263713120321053986397))).map Grid.toRows)
private def box36640_4_gram45_run24 : Option (Grid 11) := box36640_4_gram45_run24Rows.map Grid.ofRows
private theorem box36640_4_gram45_run24_eq : (box36640_4_gram45_run16.bind (run row36640Orientation.signs 8 0x9543439293824382536263526371312032105398938731964276749575947194718382738753938253629642854263713120321053986397)) = box36640_4_gram45_run24 := by decide +kernel

private def box36640_4_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram45_run24.bind (run row36640Orientation.signs 8 0x95434392938243825362635263713120321053989387319642767495759471947183827387539382))).map Grid.toRows)
private def box36640_4_gram45_run32 : Option (Grid 11) := box36640_4_gram45_run32Rows.map Grid.ofRows
private theorem box36640_4_gram45_run32_eq : (box36640_4_gram45_run24.bind (run row36640Orientation.signs 8 0x95434392938243825362635263713120321053989387319642767495759471947183827387539382)) = box36640_4_gram45_run32 := by decide +kernel

private def box36640_4_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram45_run32.bind (run row36640Orientation.signs 8 0x954343929382438253626352637131203210539893873196))).map Grid.toRows)
private def box36640_4_gram45_run40 : Option (Grid 11) := box36640_4_gram45_run40Rows.map Grid.ofRows
private theorem box36640_4_gram45_run40_eq : (box36640_4_gram45_run32.bind (run row36640Orientation.signs 8 0x954343929382438253626352637131203210539893873196)) = box36640_4_gram45_run40 := by decide +kernel

private def box36640_4_gram45_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram45_run40.bind (run row36640Orientation.signs 4 0x9543439293824382))).map Grid.toRows)
private def box36640_4_gram45_run48 : Option (Grid 11) := box36640_4_gram45_run48Rows.map Grid.ofRows
private theorem box36640_4_gram45_run48_eq : (box36640_4_gram45_run40.bind (run row36640Orientation.signs 4 0x9543439293824382)) = box36640_4_gram45_run48 := by decide +kernel

private theorem box36640_4_gram45_run : box36640_4_gram44_left.bind (run row36640Orientation.signs 52 0x954343929382438253626352637131203210539893873196427674957594719471838273875393825362964285426371312032105398639793874276749575947294719487939382854296a13120321082a681a642767495a9757465a265a1657165216575626152) = box36640_4_gram45_run48 :=
  run_from_eq row36640Orientation.signs 8 44 0x954343929382438253626352637131203210539893873196427674957594719471838273875393825362964285426371312032105398639793874276749575947294719487939382854296a13120321082a681a642767495a9757465a265a1657165216575626152 box36640_4_gram45_run0_eq (run_from_eq row36640Orientation.signs 8 36 0x954343929382438253626352637131203210539893873196427674957594719471838273875393825362964285426371312032105398639793874276749575947294719487939382854296a13120321082a681a642767495 box36640_4_gram45_run8_eq (run_from_eq row36640Orientation.signs 8 28 0x954343929382438253626352637131203210539893873196427674957594719471838273875393825362964285426371312032105398639793874276749575947294719487939382 box36640_4_gram45_run16_eq (run_from_eq row36640Orientation.signs 8 20 0x9543439293824382536263526371312032105398938731964276749575947194718382738753938253629642854263713120321053986397 box36640_4_gram45_run24_eq (run_from_eq row36640Orientation.signs 8 12 0x95434392938243825362635263713120321053989387319642767495759471947183827387539382 box36640_4_gram45_run32_eq (run_from_eq row36640Orientation.signs 8 4 0x954343929382438253626352637131203210539893873196 box36640_4_gram45_run40_eq (box36640_4_gram45_run48_eq))))))

def box36640_4_gram45 : Tree 11 := .close 52 0x954343929382438253626352637131203210539893873196427674957594719471838273875393825362964285426371312032105398639793874276749575947294719487939382854296a13120321082a681a642767495a9757465a265a1657165216575626152
private theorem box36640_4_gram45_checked : box36640_4_gram45.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box36640_4_gram45_run (by decide +kernel)

private def box36640_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram44_right.bind (run row36640Orientation.signs 8 0x653232a1a37163717130312032105398a3879387319663857085759471948764938296a1534150213120321053984397938785a67495a9757465a265a165216587649654865475626152))).map Grid.toRows)
private def box36640_4_gram46_run0 : Option (Grid 11) := box36640_4_gram46_run0Rows.map Grid.ofRows
private theorem box36640_4_gram46_run0_eq : (box36640_4_gram44_right.bind (run row36640Orientation.signs 8 0x653232a1a37163717130312032105398a3879387319663857085759471948764938296a1534150213120321053984397938785a67495a9757465a265a165216587649654865475626152)) = box36640_4_gram46_run0 := by decide +kernel

private def box36640_4_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram46_run0.bind (run row36640Orientation.signs 8 0x653232a1a37163717130312032105398a3879387319663857085759471948764938296a1534150213120321053984397938785a67495a9757465))).map Grid.toRows)
private def box36640_4_gram46_run8 : Option (Grid 11) := box36640_4_gram46_run8Rows.map Grid.ofRows
private theorem box36640_4_gram46_run8_eq : (box36640_4_gram46_run0.bind (run row36640Orientation.signs 8 0x653232a1a37163717130312032105398a3879387319663857085759471948764938296a1534150213120321053984397938785a67495a9757465)) = box36640_4_gram46_run8 := by decide +kernel

private def box36640_4_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram46_run8.bind (run row36640Orientation.signs 8 0x653232a1a37163717130312032105398a3879387319663857085759471948764938296a1534150213120))).map Grid.toRows)
private def box36640_4_gram46_run16 : Option (Grid 11) := box36640_4_gram46_run16Rows.map Grid.ofRows
private theorem box36640_4_gram46_run16_eq : (box36640_4_gram46_run8.bind (run row36640Orientation.signs 8 0x653232a1a37163717130312032105398a3879387319663857085759471948764938296a1534150213120)) = box36640_4_gram46_run16 := by decide +kernel

private def box36640_4_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram46_run16.bind (run row36640Orientation.signs 8 0x653232a1a37163717130312032105398a3879387319663857085))).map Grid.toRows)
private def box36640_4_gram46_run24 : Option (Grid 11) := box36640_4_gram46_run24Rows.map Grid.ofRows
private theorem box36640_4_gram46_run24_eq : (box36640_4_gram46_run16.bind (run row36640Orientation.signs 8 0x653232a1a37163717130312032105398a3879387319663857085)) = box36640_4_gram46_run24 := by decide +kernel

private def box36640_4_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram46_run24.bind (run row36640Orientation.signs 5 0x653232a1a37163717130))).map Grid.toRows)
private def box36640_4_gram46_run32 : Option (Grid 11) := box36640_4_gram46_run32Rows.map Grid.ofRows
private theorem box36640_4_gram46_run32_eq : (box36640_4_gram46_run24.bind (run row36640Orientation.signs 5 0x653232a1a37163717130)) = box36640_4_gram46_run32 := by decide +kernel

private theorem box36640_4_gram46_run : box36640_4_gram44_right.bind (run row36640Orientation.signs 37 0x653232a1a37163717130312032105398a3879387319663857085759471948764938296a1534150213120321053984397938785a67495a9757465a265a165216587649654865475626152) = box36640_4_gram46_run32 :=
  run_from_eq row36640Orientation.signs 8 29 0x653232a1a37163717130312032105398a3879387319663857085759471948764938296a1534150213120321053984397938785a67495a9757465a265a165216587649654865475626152 box36640_4_gram46_run0_eq (run_from_eq row36640Orientation.signs 8 21 0x653232a1a37163717130312032105398a3879387319663857085759471948764938296a1534150213120321053984397938785a67495a9757465 box36640_4_gram46_run8_eq (run_from_eq row36640Orientation.signs 8 13 0x653232a1a37163717130312032105398a3879387319663857085759471948764938296a1534150213120 box36640_4_gram46_run16_eq (run_from_eq row36640Orientation.signs 8 5 0x653232a1a37163717130312032105398a3879387319663857085 box36640_4_gram46_run24_eq (box36640_4_gram46_run32_eq))))

def box36640_4_gram46 : Tree 11 := .close 37 0x653232a1a37163717130312032105398a3879387319663857085759471948764938296a1534150213120321053984397938785a67495a9757465a265a165216587649654865475626152
private theorem box36640_4_gram46_checked : box36640_4_gram46.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram46_run (by decide +kernel)

def box36640_4_gram44 : Tree 11 := .split 10 0x938775947294938282a687649654865482549154 5 6 (97669975119588) box36640_4_gram45 box36640_4_gram46
private theorem box36640_4_gram44_checked : box36640_4_gram44.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram43_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram44_run box36640_4_gram44_left_eq box36640_4_gram44_right_eq box36640_4_gram45_checked box36640_4_gram46_checked

private def box36640_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram43_right.bind (run row36640Orientation.signs 8 0x321032963196638585645364965486549154))).map Grid.toRows)
private def box36640_4_gram47_run0 : Option (Grid 11) := box36640_4_gram47_run0Rows.map Grid.ofRows
private theorem box36640_4_gram47_run0_eq : (box36640_4_gram43_right.bind (run row36640Orientation.signs 8 0x321032963196638585645364965486549154)) = box36640_4_gram47_run0 := by decide +kernel

private def box36640_4_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram47_run0.bind (run row36640Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36640_4_gram47_run8 : Option (Grid 11) := box36640_4_gram47_run8Rows.map Grid.ofRows
private theorem box36640_4_gram47_run8_eq : (box36640_4_gram47_run0.bind (run row36640Orientation.signs 1 0x3210)) = box36640_4_gram47_run8 := by decide +kernel

private theorem box36640_4_gram47_run : box36640_4_gram43_right.bind (run row36640Orientation.signs 9 0x321032963196638585645364965486549154) = box36640_4_gram47_run8 :=
  run_from_eq row36640Orientation.signs 8 1 0x321032963196638585645364965486549154 box36640_4_gram47_run0_eq (box36640_4_gram47_run8_eq)

def box36640_4_gram47 : Tree 11 := .close 9 0x321032963196638585645364965486549154
private theorem box36640_4_gram47_checked : box36640_4_gram47.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram43_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram47_run (by decide +kernel)

def box36640_4_gram43 : Tree 11 := .split 7 0x5320312032102165312021a6a265 4 5 (135561226403609) box36640_4_gram44 box36640_4_gram47
private theorem box36640_4_gram43_checked : box36640_4_gram43.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram42_left = true :=
  Tree.checkToFrom_split_eq box36640_4_gram43_run box36640_4_gram43_left_eq box36640_4_gram43_right_eq box36640_4_gram44_checked box36640_4_gram47_checked

private def box36640_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram42_right.bind (run row36640Orientation.signs 8 0x2130329882a721a79387829631968765a26571657194619463848564756491649654865491545461))).map Grid.toRows)
private def box36640_4_gram48_run0 : Option (Grid 11) := box36640_4_gram48_run0Rows.map Grid.ofRows
private theorem box36640_4_gram48_run0_eq : (box36640_4_gram42_right.bind (run row36640Orientation.signs 8 0x2130329882a721a79387829631968765a26571657194619463848564756491649654865491545461)) = box36640_4_gram48_run0 := by decide +kernel

private def box36640_4_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram48_run0.bind (run row36640Orientation.signs 8 0x2130329882a721a79387829631968765a265716571946194))).map Grid.toRows)
private def box36640_4_gram48_run8 : Option (Grid 11) := box36640_4_gram48_run8Rows.map Grid.ofRows
private theorem box36640_4_gram48_run8_eq : (box36640_4_gram48_run0.bind (run row36640Orientation.signs 8 0x2130329882a721a79387829631968765a265716571946194)) = box36640_4_gram48_run8 := by decide +kernel

private def box36640_4_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_4_gram48_run8.bind (run row36640Orientation.signs 4 0x2130329882a721a7))).map Grid.toRows)
private def box36640_4_gram48_run16 : Option (Grid 11) := box36640_4_gram48_run16Rows.map Grid.ofRows
private theorem box36640_4_gram48_run16_eq : (box36640_4_gram48_run8.bind (run row36640Orientation.signs 4 0x2130329882a721a7)) = box36640_4_gram48_run16 := by decide +kernel

private theorem box36640_4_gram48_run : box36640_4_gram42_right.bind (run row36640Orientation.signs 20 0x2130329882a721a79387829631968765a26571657194619463848564756491649654865491545461) = box36640_4_gram48_run16 :=
  run_from_eq row36640Orientation.signs 8 12 0x2130329882a721a79387829631968765a26571657194619463848564756491649654865491545461 box36640_4_gram48_run0_eq (run_from_eq row36640Orientation.signs 8 4 0x2130329882a721a79387829631968765a265716571946194 box36640_4_gram48_run8_eq (box36640_4_gram48_run16_eq))

def box36640_4_gram48 : Tree 11 := .close 20 0x2130329882a721a79387829631968765a26571657194619463848564756491649654865491545461
private theorem box36640_4_gram48_checked : box36640_4_gram48.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box36640_4_gram48_run (by decide +kernel)

def box36640_4_gram42 : Tree 11 := .split 2 0x74655461 5 6 (116166375561723) box36640_4_gram43 box36640_4_gram48
private theorem box36640_4_gram42_checked : box36640_4_gram42.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box36640_4_gram42_run box36640_4_gram42_left_eq box36640_4_gram42_right_eq box36640_4_gram43_checked box36640_4_gram48_checked

def box36640_4_gram32 : Tree 11 := .split 1 0x6542 5 6 (79173574677453) box36640_4_gram33 box36640_4_gram42
private theorem box36640_4_gram32_checked : box36640_4_gram32.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box36640_4_gram32_run box36640_4_gram32_left_eq box36640_4_gram32_right_eq box36640_4_gram33_checked box36640_4_gram42_checked

def box36640_4_gram0 : Tree 11 := .split 5 0x9387a975879375a99387 4 5 (100777516084620) box36640_4_gram1 box36640_4_gram32
private theorem box36640_4_gram0_checked : box36640_4_gram0.checkToFrom row36640Orientation.signs (fun _ => false) box36640_4_start = true :=
  Tree.checkToFrom_split_eq box36640_4_gram0_run box36640_4_gram0_left_eq box36640_4_gram0_right_eq box36640_4_gram1_checked box36640_4_gram32_checked

def box36640_4 : CoherenceTree 11 := .box box36640_4_gram0

theorem box36640_4_checked : box36640_4.withAngles row36640Pattern row36640Orientation.signs row36640Cuts
    (fun _ _ => false) (195937194194333, 196367059260328) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36640Pattern) (s := row36640Orientation.signs) (cuts := row36640Cuts)
    (finish := (fun _ _ => false)) (b := (195937194194333, 196367059260328)) (t := box36640_4_gram0)
    box36640_4_start_eq box36640_4_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
