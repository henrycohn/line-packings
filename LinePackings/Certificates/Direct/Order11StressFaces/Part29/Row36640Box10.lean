module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36640 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36640_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36640Pattern row36640Cuts (198516384590305, 198946249656300)))).map Grid.toRows)
private def box36640_10_start : Option (Grid 11) := box36640_10_startRows.map Grid.ofRows
private theorem box36640_10_start_eq : (some (angleStart row36640Pattern row36640Cuts (198516384590305, 198946249656300))) = box36640_10_start := by decide +kernel

private def box36640_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_start.bind (run row36640Orientation.signs 2 0x93878793))).map Grid.toRows)
private def box36640_10_gram0_run0 : Option (Grid 11) := box36640_10_gram0_run0Rows.map Grid.ofRows
private theorem box36640_10_gram0_run0_eq : (box36640_10_start.bind (run row36640Orientation.signs 2 0x93878793)) = box36640_10_gram0_run0 := by decide +kernel

private theorem box36640_10_gram0_run : box36640_10_start.bind (run row36640Orientation.signs 2 0x93878793) = box36640_10_gram0_run0 :=
  box36640_10_gram0_run0_eq

private def box36640_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram0_run0 0 0 4 5 (100420698943219) false).map Grid.toRows)
private def box36640_10_gram0_left : Option (Grid 11) := box36640_10_gram0_leftRows.map Grid.ofRows
private theorem box36640_10_gram0_left_eq : splitChild? row36640Orientation.signs box36640_10_gram0_run0 0 0 4 5 (100420698943219) false = box36640_10_gram0_left := by decide +kernel

private def box36640_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram0_run0 0 0 4 5 (100420698943219) true).map Grid.toRows)
private def box36640_10_gram0_right : Option (Grid 11) := box36640_10_gram0_rightRows.map Grid.ofRows
private theorem box36640_10_gram0_right_eq : splitChild? row36640Orientation.signs box36640_10_gram0_run0 0 0 4 5 (100420698943219) true = box36640_10_gram0_right := by decide +kernel

private theorem box36640_10_gram1_run : box36640_10_gram0_left.bind (run row36640Orientation.signs 0 0x0) = box36640_10_gram0_left :=
  run_from_zero row36640Orientation.signs 0 box36640_10_gram0_left

private def box36640_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram0_left 0 0 5 6 (100420698943219) false).map Grid.toRows)
private def box36640_10_gram1_left : Option (Grid 11) := box36640_10_gram1_leftRows.map Grid.ofRows
private theorem box36640_10_gram1_left_eq : splitChild? row36640Orientation.signs box36640_10_gram0_left 0 0 5 6 (100420698943219) false = box36640_10_gram1_left := by decide +kernel

private def box36640_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram0_left 0 0 5 6 (100420698943219) true).map Grid.toRows)
private def box36640_10_gram1_right : Option (Grid 11) := box36640_10_gram1_rightRows.map Grid.ofRows
private theorem box36640_10_gram1_right_eq : splitChild? row36640Orientation.signs box36640_10_gram0_left 0 0 5 6 (100420698943219) true = box36640_10_gram1_right := by decide +kernel

private def box36640_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram1_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_10_gram2_run0 : Option (Grid 11) := box36640_10_gram2_run0Rows.map Grid.ofRows
private theorem box36640_10_gram2_run0_eq : (box36640_10_gram1_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_10_gram2_run0 := by decide +kernel

private theorem box36640_10_gram2_run : box36640_10_gram1_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_10_gram2_run0 :=
  box36640_10_gram2_run0_eq

private def box36640_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram2_run0 0 0 4 5 (51157923586678) false).map Grid.toRows)
private def box36640_10_gram2_left : Option (Grid 11) := box36640_10_gram2_leftRows.map Grid.ofRows
private theorem box36640_10_gram2_left_eq : splitChild? row36640Orientation.signs box36640_10_gram2_run0 0 0 4 5 (51157923586678) false = box36640_10_gram2_left := by decide +kernel

private def box36640_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram2_run0 0 0 4 5 (51157923586678) true).map Grid.toRows)
private def box36640_10_gram2_right : Option (Grid 11) := box36640_10_gram2_rightRows.map Grid.ofRows
private theorem box36640_10_gram2_right_eq : splitChild? row36640Orientation.signs box36640_10_gram2_run0 0 0 4 5 (51157923586678) true = box36640_10_gram2_right := by decide +kernel

private def box36640_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram2_left.bind (run row36640Orientation.signs 8 0x5491405150219154215454919154549121949154a452))).map Grid.toRows)
private def box36640_10_gram3_run0 : Option (Grid 11) := box36640_10_gram3_run0Rows.map Grid.ofRows
private theorem box36640_10_gram3_run0_eq : (box36640_10_gram2_left.bind (run row36640Orientation.signs 8 0x5491405150219154215454919154549121949154a452)) = box36640_10_gram3_run0 := by decide +kernel

private def box36640_10_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram3_run0.bind (run row36640Orientation.signs 3 0x549140515021))).map Grid.toRows)
private def box36640_10_gram3_run8 : Option (Grid 11) := box36640_10_gram3_run8Rows.map Grid.ofRows
private theorem box36640_10_gram3_run8_eq : (box36640_10_gram3_run0.bind (run row36640Orientation.signs 3 0x549140515021)) = box36640_10_gram3_run8 := by decide +kernel

private theorem box36640_10_gram3_run : box36640_10_gram2_left.bind (run row36640Orientation.signs 11 0x5491405150219154215454919154549121949154a452) = box36640_10_gram3_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x5491405150219154215454919154549121949154a452 box36640_10_gram3_run0_eq (box36640_10_gram3_run8_eq)

private def box36640_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram3_run8 0 0 5 6 (51157923586678) false).map Grid.toRows)
private def box36640_10_gram3_left : Option (Grid 11) := box36640_10_gram3_leftRows.map Grid.ofRows
private theorem box36640_10_gram3_left_eq : splitChild? row36640Orientation.signs box36640_10_gram3_run8 0 0 5 6 (51157923586678) false = box36640_10_gram3_left := by decide +kernel

private def box36640_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram3_run8 0 0 5 6 (51157923586678) true).map Grid.toRows)
private def box36640_10_gram3_right : Option (Grid 11) := box36640_10_gram3_rightRows.map Grid.ofRows
private theorem box36640_10_gram3_right_eq : splitChild? row36640Orientation.signs box36640_10_gram3_run8 0 0 5 6 (51157923586678) true = box36640_10_gram3_right := by decide +kernel

private def box36640_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram3_left.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76187a982a971a9a1656194a964965465a2a092a062a452a265a96196519041))).map Grid.toRows)
private def box36640_10_gram4_run0 : Option (Grid 11) := box36640_10_gram4_run0Rows.map Grid.ofRows
private theorem box36640_10_gram4_run0_eq : (box36640_10_gram3_left.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76187a982a971a9a1656194a964965465a2a092a062a452a265a96196519041)) = box36640_10_gram4_run0 := by decide +kernel

private def box36640_10_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram4_run0.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76187a982a971a9a1656194a9649654))).map Grid.toRows)
private def box36640_10_gram4_run8 : Option (Grid 11) := box36640_10_gram4_run8Rows.map Grid.ofRows
private theorem box36640_10_gram4_run8_eq : (box36640_10_gram4_run0.bind (run row36640Orientation.signs 8 0x80738092984290a170a1a76187a982a971a9a1656194a9649654)) = box36640_10_gram4_run8 := by decide +kernel

private def box36640_10_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram4_run8.bind (run row36640Orientation.signs 5 0x80738092984290a170a1))).map Grid.toRows)
private def box36640_10_gram4_run16 : Option (Grid 11) := box36640_10_gram4_run16Rows.map Grid.ofRows
private theorem box36640_10_gram4_run16_eq : (box36640_10_gram4_run8.bind (run row36640Orientation.signs 5 0x80738092984290a170a1)) = box36640_10_gram4_run16 := by decide +kernel

private theorem box36640_10_gram4_run : box36640_10_gram3_left.bind (run row36640Orientation.signs 21 0x80738092984290a170a1a76187a982a971a9a1656194a964965465a2a092a062a452a265a96196519041) = box36640_10_gram4_run16 :=
  run_from_eq row36640Orientation.signs 8 13 0x80738092984290a170a1a76187a982a971a9a1656194a964965465a2a092a062a452a265a96196519041 box36640_10_gram4_run0_eq (run_from_eq row36640Orientation.signs 8 5 0x80738092984290a170a1a76187a982a971a9a1656194a9649654 box36640_10_gram4_run8_eq (box36640_10_gram4_run16_eq))

def box36640_10_gram4 : Tree 11 := .close 21 0x80738092984290a170a1a76187a982a971a9a1656194a964965465a2a092a062a452a265a96196519041
private theorem box36640_10_gram4_checked : box36640_10_gram4.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram4_run (by decide +kernel)

private def box36640_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram3_right.bind (run row36640Orientation.signs 6 0xa964a4659654865496519041))).map Grid.toRows)
private def box36640_10_gram5_run0 : Option (Grid 11) := box36640_10_gram5_run0Rows.map Grid.ofRows
private theorem box36640_10_gram5_run0_eq : (box36640_10_gram3_right.bind (run row36640Orientation.signs 6 0xa964a4659654865496519041)) = box36640_10_gram5_run0 := by decide +kernel

private theorem box36640_10_gram5_run : box36640_10_gram3_right.bind (run row36640Orientation.signs 6 0xa964a4659654865496519041) = box36640_10_gram5_run0 :=
  box36640_10_gram5_run0_eq

private def box36640_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram5_run0 0 0 5 6 (75789311264948) false).map Grid.toRows)
private def box36640_10_gram5_left : Option (Grid 11) := box36640_10_gram5_leftRows.map Grid.ofRows
private theorem box36640_10_gram5_left_eq : splitChild? row36640Orientation.signs box36640_10_gram5_run0 0 0 5 6 (75789311264948) false = box36640_10_gram5_left := by decide +kernel

private def box36640_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram5_run0 0 0 5 6 (75789311264948) true).map Grid.toRows)
private def box36640_10_gram5_right : Option (Grid 11) := box36640_10_gram5_rightRows.map Grid.ofRows
private theorem box36640_10_gram5_right_eq : splitChild? row36640Orientation.signs box36640_10_gram5_run0 0 0 5 6 (75789311264948) true = box36640_10_gram5_right := by decide +kernel

private def box36640_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram5_left.bind (run row36640Orientation.signs 8 0x8073809290a170a1a761829087a982a971a9a098a964a0928092a062a76182a971a982a6a465a2656194a9649654))).map Grid.toRows)
private def box36640_10_gram6_run0 : Option (Grid 11) := box36640_10_gram6_run0Rows.map Grid.ofRows
private theorem box36640_10_gram6_run0_eq : (box36640_10_gram5_left.bind (run row36640Orientation.signs 8 0x8073809290a170a1a761829087a982a971a9a098a964a0928092a062a76182a971a982a6a465a2656194a9649654)) = box36640_10_gram6_run0 := by decide +kernel

private def box36640_10_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram6_run0.bind (run row36640Orientation.signs 8 0x8073809290a170a1a761829087a982a971a9a098a964a0928092a062a761))).map Grid.toRows)
private def box36640_10_gram6_run8 : Option (Grid 11) := box36640_10_gram6_run8Rows.map Grid.ofRows
private theorem box36640_10_gram6_run8_eq : (box36640_10_gram6_run0.bind (run row36640Orientation.signs 8 0x8073809290a170a1a761829087a982a971a9a098a964a0928092a062a761)) = box36640_10_gram6_run8 := by decide +kernel

private def box36640_10_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram6_run8.bind (run row36640Orientation.signs 7 0x8073809290a170a1a761829087a9))).map Grid.toRows)
private def box36640_10_gram6_run16 : Option (Grid 11) := box36640_10_gram6_run16Rows.map Grid.ofRows
private theorem box36640_10_gram6_run16_eq : (box36640_10_gram6_run8.bind (run row36640Orientation.signs 7 0x8073809290a170a1a761829087a9)) = box36640_10_gram6_run16 := by decide +kernel

private theorem box36640_10_gram6_run : box36640_10_gram5_left.bind (run row36640Orientation.signs 23 0x8073809290a170a1a761829087a982a971a9a098a964a0928092a062a76182a971a982a6a465a2656194a9649654) = box36640_10_gram6_run16 :=
  run_from_eq row36640Orientation.signs 8 15 0x8073809290a170a1a761829087a982a971a9a098a964a0928092a062a76182a971a982a6a465a2656194a9649654 box36640_10_gram6_run0_eq (run_from_eq row36640Orientation.signs 8 7 0x8073809290a170a1a761829087a982a971a9a098a964a0928092a062a761 box36640_10_gram6_run8_eq (box36640_10_gram6_run16_eq))

def box36640_10_gram6 : Tree 11 := .close 23 0x8073809290a170a1a761829087a982a971a9a098a964a0928092a062a76182a971a982a6a465a2656194a9649654
private theorem box36640_10_gram6_checked : box36640_10_gram6.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram6_run (by decide +kernel)

private def box36640_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram5_right.bind (run row36640Orientation.signs 8 0xa083807370a1a371a071a76171a03120321071a93298a09890837083a0928092a76190418290312082a971a9a398a96492548092a0524051502182a982a642a6a465a265a165216561949654))).map Grid.toRows)
private def box36640_10_gram7_run0 : Option (Grid 11) := box36640_10_gram7_run0Rows.map Grid.ofRows
private theorem box36640_10_gram7_run0_eq : (box36640_10_gram5_right.bind (run row36640Orientation.signs 8 0xa083807370a1a371a071a76171a03120321071a93298a09890837083a0928092a76190418290312082a971a9a398a96492548092a0524051502182a982a642a6a465a265a165216561949654)) = box36640_10_gram7_run0 := by decide +kernel

private def box36640_10_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram7_run0.bind (run row36640Orientation.signs 8 0xa083807370a1a371a071a76171a03120321071a93298a09890837083a0928092a76190418290312082a971a9a398a96492548092a0524051502182a9))).map Grid.toRows)
private def box36640_10_gram7_run8 : Option (Grid 11) := box36640_10_gram7_run8Rows.map Grid.ofRows
private theorem box36640_10_gram7_run8_eq : (box36640_10_gram7_run0.bind (run row36640Orientation.signs 8 0xa083807370a1a371a071a76171a03120321071a93298a09890837083a0928092a76190418290312082a971a9a398a96492548092a0524051502182a9)) = box36640_10_gram7_run8 := by decide +kernel

private def box36640_10_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram7_run8.bind (run row36640Orientation.signs 8 0xa083807370a1a371a071a76171a03120321071a93298a09890837083a0928092a76190418290312082a971a9))).map Grid.toRows)
private def box36640_10_gram7_run16 : Option (Grid 11) := box36640_10_gram7_run16Rows.map Grid.ofRows
private theorem box36640_10_gram7_run16_eq : (box36640_10_gram7_run8.bind (run row36640Orientation.signs 8 0xa083807370a1a371a071a76171a03120321071a93298a09890837083a0928092a76190418290312082a971a9)) = box36640_10_gram7_run16 := by decide +kernel

private def box36640_10_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram7_run16.bind (run row36640Orientation.signs 8 0xa083807370a1a371a071a76171a03120321071a93298a09890837083))).map Grid.toRows)
private def box36640_10_gram7_run24 : Option (Grid 11) := box36640_10_gram7_run24Rows.map Grid.ofRows
private theorem box36640_10_gram7_run24_eq : (box36640_10_gram7_run16.bind (run row36640Orientation.signs 8 0xa083807370a1a371a071a76171a03120321071a93298a09890837083)) = box36640_10_gram7_run24 := by decide +kernel

private def box36640_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram7_run24.bind (run row36640Orientation.signs 6 0xa083807370a1a371a071a761))).map Grid.toRows)
private def box36640_10_gram7_run32 : Option (Grid 11) := box36640_10_gram7_run32Rows.map Grid.ofRows
private theorem box36640_10_gram7_run32_eq : (box36640_10_gram7_run24.bind (run row36640Orientation.signs 6 0xa083807370a1a371a071a761)) = box36640_10_gram7_run32 := by decide +kernel

private theorem box36640_10_gram7_run : box36640_10_gram5_right.bind (run row36640Orientation.signs 38 0xa083807370a1a371a071a76171a03120321071a93298a09890837083a0928092a76190418290312082a971a9a398a96492548092a0524051502182a982a642a6a465a265a165216561949654) = box36640_10_gram7_run32 :=
  run_from_eq row36640Orientation.signs 8 30 0xa083807370a1a371a071a76171a03120321071a93298a09890837083a0928092a76190418290312082a971a9a398a96492548092a0524051502182a982a642a6a465a265a165216561949654 box36640_10_gram7_run0_eq (run_from_eq row36640Orientation.signs 8 22 0xa083807370a1a371a071a76171a03120321071a93298a09890837083a0928092a76190418290312082a971a9a398a96492548092a0524051502182a9 box36640_10_gram7_run8_eq (run_from_eq row36640Orientation.signs 8 14 0xa083807370a1a371a071a76171a03120321071a93298a09890837083a0928092a76190418290312082a971a9 box36640_10_gram7_run16_eq (run_from_eq row36640Orientation.signs 8 6 0xa083807370a1a371a071a76171a03120321071a93298a09890837083 box36640_10_gram7_run24_eq (box36640_10_gram7_run32_eq))))

def box36640_10_gram7 : Tree 11 := .close 38 0xa083807370a1a371a071a76171a03120321071a93298a09890837083a0928092a76190418290312082a971a9a398a96492548092a0524051502182a982a642a6a465a265a165216561949654
private theorem box36640_10_gram7_checked : box36640_10_gram7.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram7_run (by decide +kernel)

def box36640_10_gram5 : Tree 11 := .split 6 0xa964a4659654865496519041 5 6 (75789311264948) box36640_10_gram6 box36640_10_gram7
private theorem box36640_10_gram5_checked : box36640_10_gram5.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram5_run box36640_10_gram5_left_eq box36640_10_gram5_right_eq box36640_10_gram6_checked box36640_10_gram7_checked

def box36640_10_gram3 : Tree 11 := .split 11 0x5491405150219154215454919154549121949154a452 5 6 (51157923586678) box36640_10_gram4 box36640_10_gram5
private theorem box36640_10_gram3_checked : box36640_10_gram3.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram3_run box36640_10_gram3_left_eq box36640_10_gram3_right_eq box36640_10_gram4_checked box36640_10_gram5_checked

private def box36640_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram2_right.bind (run row36640Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box36640_10_gram8_run0 : Option (Grid 11) := box36640_10_gram8_run0Rows.map Grid.ofRows
private theorem box36640_10_gram8_run0_eq : (box36640_10_gram2_right.bind (run row36640Orientation.signs 2 0x21949154)) = box36640_10_gram8_run0 := by decide +kernel

private theorem box36640_10_gram8_run : box36640_10_gram2_right.bind (run row36640Orientation.signs 2 0x21949154) = box36640_10_gram8_run0 :=
  box36640_10_gram8_run0_eq

private def box36640_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram8_run0 0 0 5 6 (51157923586678) false).map Grid.toRows)
private def box36640_10_gram8_left : Option (Grid 11) := box36640_10_gram8_leftRows.map Grid.ofRows
private theorem box36640_10_gram8_left_eq : splitChild? row36640Orientation.signs box36640_10_gram8_run0 0 0 5 6 (51157923586678) false = box36640_10_gram8_left := by decide +kernel

private def box36640_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram8_run0 0 0 5 6 (51157923586678) true).map Grid.toRows)
private def box36640_10_gram8_right : Option (Grid 11) := box36640_10_gram8_rightRows.map Grid.ofRows
private theorem box36640_10_gram8_right_eq : splitChild? row36640Orientation.signs box36640_10_gram8_run0 0 0 5 6 (51157923586678) true = box36640_10_gram8_right := by decide +kernel

private def box36640_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram8_left.bind (run row36640Orientation.signs 8 0x82a998423120321082a942a6a4652165a96465a298423120321082a942a6a465a2652165a96465a231203210a465a26565a2a452a26565a282a621a6a26596549651))).map Grid.toRows)
private def box36640_10_gram9_run0 : Option (Grid 11) := box36640_10_gram9_run0Rows.map Grid.ofRows
private theorem box36640_10_gram9_run0_eq : (box36640_10_gram8_left.bind (run row36640Orientation.signs 8 0x82a998423120321082a942a6a4652165a96465a298423120321082a942a6a465a2652165a96465a231203210a465a26565a2a452a26565a282a621a6a26596549651)) = box36640_10_gram9_run0 := by decide +kernel

private def box36640_10_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram9_run0.bind (run row36640Orientation.signs 8 0x82a998423120321082a942a6a4652165a96465a298423120321082a942a6a465a2652165a96465a231203210a465a26565a2))).map Grid.toRows)
private def box36640_10_gram9_run8 : Option (Grid 11) := box36640_10_gram9_run8Rows.map Grid.ofRows
private theorem box36640_10_gram9_run8_eq : (box36640_10_gram9_run0.bind (run row36640Orientation.signs 8 0x82a998423120321082a942a6a4652165a96465a298423120321082a942a6a465a2652165a96465a231203210a465a26565a2)) = box36640_10_gram9_run8 := by decide +kernel

private def box36640_10_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram9_run8.bind (run row36640Orientation.signs 8 0x82a998423120321082a942a6a4652165a96465a298423120321082a942a6a465a265))).map Grid.toRows)
private def box36640_10_gram9_run16 : Option (Grid 11) := box36640_10_gram9_run16Rows.map Grid.ofRows
private theorem box36640_10_gram9_run16_eq : (box36640_10_gram9_run8.bind (run row36640Orientation.signs 8 0x82a998423120321082a942a6a4652165a96465a298423120321082a942a6a465a265)) = box36640_10_gram9_run16 := by decide +kernel

private def box36640_10_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram9_run16.bind (run row36640Orientation.signs 8 0x82a998423120321082a942a6a4652165a964))).map Grid.toRows)
private def box36640_10_gram9_run24 : Option (Grid 11) := box36640_10_gram9_run24Rows.map Grid.ofRows
private theorem box36640_10_gram9_run24_eq : (box36640_10_gram9_run16.bind (run row36640Orientation.signs 8 0x82a998423120321082a942a6a4652165a964)) = box36640_10_gram9_run24 := by decide +kernel

private def box36640_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram9_run24.bind (run row36640Orientation.signs 1 0x82a9))).map Grid.toRows)
private def box36640_10_gram9_run32 : Option (Grid 11) := box36640_10_gram9_run32Rows.map Grid.ofRows
private theorem box36640_10_gram9_run32_eq : (box36640_10_gram9_run24.bind (run row36640Orientation.signs 1 0x82a9)) = box36640_10_gram9_run32 := by decide +kernel

private theorem box36640_10_gram9_run : box36640_10_gram8_left.bind (run row36640Orientation.signs 33 0x82a998423120321082a942a6a4652165a96465a298423120321082a942a6a465a2652165a96465a231203210a465a26565a2a452a26565a282a621a6a26596549651) = box36640_10_gram9_run32 :=
  run_from_eq row36640Orientation.signs 8 25 0x82a998423120321082a942a6a4652165a96465a298423120321082a942a6a465a2652165a96465a231203210a465a26565a2a452a26565a282a621a6a26596549651 box36640_10_gram9_run0_eq (run_from_eq row36640Orientation.signs 8 17 0x82a998423120321082a942a6a4652165a96465a298423120321082a942a6a465a2652165a96465a231203210a465a26565a2 box36640_10_gram9_run8_eq (run_from_eq row36640Orientation.signs 8 9 0x82a998423120321082a942a6a4652165a96465a298423120321082a942a6a465a265 box36640_10_gram9_run16_eq (run_from_eq row36640Orientation.signs 8 1 0x82a998423120321082a942a6a4652165a964 box36640_10_gram9_run24_eq (box36640_10_gram9_run32_eq))))

private def box36640_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram9_run32 0 0 4 5 (75789311264948) false).map Grid.toRows)
private def box36640_10_gram9_left : Option (Grid 11) := box36640_10_gram9_leftRows.map Grid.ofRows
private theorem box36640_10_gram9_left_eq : splitChild? row36640Orientation.signs box36640_10_gram9_run32 0 0 4 5 (75789311264948) false = box36640_10_gram9_left := by decide +kernel

private def box36640_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram9_run32 0 0 4 5 (75789311264948) true).map Grid.toRows)
private def box36640_10_gram9_right : Option (Grid 11) := box36640_10_gram9_rightRows.map Grid.ofRows
private theorem box36640_10_gram9_right_eq : splitChild? row36640Orientation.signs box36640_10_gram9_run32 0 0 4 5 (75789311264948) true = box36640_10_gram9_right := by decide +kernel

private def box36640_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram9_left.bind (run row36640Orientation.signs 8 0xa7313120321071a931a9a3983298a964984282a942a6a465a1652165a964965491546154))).map Grid.toRows)
private def box36640_10_gram10_run0 : Option (Grid 11) := box36640_10_gram10_run0Rows.map Grid.ofRows
private theorem box36640_10_gram10_run0_eq : (box36640_10_gram9_left.bind (run row36640Orientation.signs 8 0xa7313120321071a931a9a3983298a964984282a942a6a465a1652165a964965491546154)) = box36640_10_gram10_run0 := by decide +kernel

private def box36640_10_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram10_run0.bind (run row36640Orientation.signs 8 0xa7313120321071a931a9a3983298a964984282a9))).map Grid.toRows)
private def box36640_10_gram10_run8 : Option (Grid 11) := box36640_10_gram10_run8Rows.map Grid.ofRows
private theorem box36640_10_gram10_run8_eq : (box36640_10_gram10_run0.bind (run row36640Orientation.signs 8 0xa7313120321071a931a9a3983298a964984282a9)) = box36640_10_gram10_run8 := by decide +kernel

private def box36640_10_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram10_run8.bind (run row36640Orientation.signs 2 0xa7313120))).map Grid.toRows)
private def box36640_10_gram10_run16 : Option (Grid 11) := box36640_10_gram10_run16Rows.map Grid.ofRows
private theorem box36640_10_gram10_run16_eq : (box36640_10_gram10_run8.bind (run row36640Orientation.signs 2 0xa7313120)) = box36640_10_gram10_run16 := by decide +kernel

private theorem box36640_10_gram10_run : box36640_10_gram9_left.bind (run row36640Orientation.signs 18 0xa7313120321071a931a9a3983298a964984282a942a6a465a1652165a964965491546154) = box36640_10_gram10_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0xa7313120321071a931a9a3983298a964984282a942a6a465a1652165a964965491546154 box36640_10_gram10_run0_eq (run_from_eq row36640Orientation.signs 8 2 0xa7313120321071a931a9a3983298a964984282a9 box36640_10_gram10_run8_eq (box36640_10_gram10_run16_eq))

def box36640_10_gram10 : Tree 11 := .close 18 0xa7313120321071a931a9a3983298a964984282a942a6a465a1652165a964965491546154
private theorem box36640_10_gram10_checked : box36640_10_gram10.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram10_run (by decide +kernel)

private def box36640_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram9_right.bind (run row36640Orientation.signs 8 0x639763944392938243829842321082a931a9a39842a6a465a16521656194a964965491549842))).map Grid.toRows)
private def box36640_10_gram11_run0 : Option (Grid 11) := box36640_10_gram11_run0Rows.map Grid.ofRows
private theorem box36640_10_gram11_run0_eq : (box36640_10_gram9_right.bind (run row36640Orientation.signs 8 0x639763944392938243829842321082a931a9a39842a6a465a16521656194a964965491549842)) = box36640_10_gram11_run0 := by decide +kernel

private def box36640_10_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram11_run0.bind (run row36640Orientation.signs 8 0x639763944392938243829842321082a931a9a39842a6))).map Grid.toRows)
private def box36640_10_gram11_run8 : Option (Grid 11) := box36640_10_gram11_run8Rows.map Grid.ofRows
private theorem box36640_10_gram11_run8_eq : (box36640_10_gram11_run0.bind (run row36640Orientation.signs 8 0x639763944392938243829842321082a931a9a39842a6)) = box36640_10_gram11_run8 := by decide +kernel

private def box36640_10_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram11_run8.bind (run row36640Orientation.signs 3 0x639763944392))).map Grid.toRows)
private def box36640_10_gram11_run16 : Option (Grid 11) := box36640_10_gram11_run16Rows.map Grid.ofRows
private theorem box36640_10_gram11_run16_eq : (box36640_10_gram11_run8.bind (run row36640Orientation.signs 3 0x639763944392)) = box36640_10_gram11_run16 := by decide +kernel

private theorem box36640_10_gram11_run : box36640_10_gram9_right.bind (run row36640Orientation.signs 19 0x639763944392938243829842321082a931a9a39842a6a465a16521656194a964965491549842) = box36640_10_gram11_run16 :=
  run_from_eq row36640Orientation.signs 8 11 0x639763944392938243829842321082a931a9a39842a6a465a16521656194a964965491549842 box36640_10_gram11_run0_eq (run_from_eq row36640Orientation.signs 8 3 0x639763944392938243829842321082a931a9a39842a6 box36640_10_gram11_run8_eq (box36640_10_gram11_run16_eq))

def box36640_10_gram11 : Tree 11 := .close 19 0x639763944392938243829842321082a931a9a39842a6a465a16521656194a964965491549842
private theorem box36640_10_gram11_checked : box36640_10_gram11.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram11_run (by decide +kernel)

def box36640_10_gram9 : Tree 11 := .split 33 0x82a998423120321082a942a6a4652165a96465a298423120321082a942a6a465a2652165a96465a231203210a465a26565a2a452a26565a282a621a6a26596549651 4 5 (75789311264948) box36640_10_gram10 box36640_10_gram11
private theorem box36640_10_gram9_checked : box36640_10_gram9.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram9_run box36640_10_gram9_left_eq box36640_10_gram9_right_eq box36640_10_gram10_checked box36640_10_gram11_checked

private theorem box36640_10_gram12_run : box36640_10_gram8_right.bind (run row36640Orientation.signs 0 0x0) = box36640_10_gram8_right :=
  run_from_zero row36640Orientation.signs 0 box36640_10_gram8_right

private def box36640_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram8_right 0 0 4 5 (75789311264948) false).map Grid.toRows)
private def box36640_10_gram12_left : Option (Grid 11) := box36640_10_gram12_leftRows.map Grid.ofRows
private theorem box36640_10_gram12_left_eq : splitChild? row36640Orientation.signs box36640_10_gram8_right 0 0 4 5 (75789311264948) false = box36640_10_gram12_left := by decide +kernel

private def box36640_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram8_right 0 0 4 5 (75789311264948) true).map Grid.toRows)
private def box36640_10_gram12_right : Option (Grid 11) := box36640_10_gram12_rightRows.map Grid.ofRows
private theorem box36640_10_gram12_right_eq : splitChild? row36640Orientation.signs box36640_10_gram8_right 0 0 4 5 (75789311264948) true = box36640_10_gram12_right := by decide +kernel

private def box36640_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram12_left.bind (run row36640Orientation.signs 4 0x965182a69154a452))).map Grid.toRows)
private def box36640_10_gram13_run0 : Option (Grid 11) := box36640_10_gram13_run0Rows.map Grid.ofRows
private theorem box36640_10_gram13_run0_eq : (box36640_10_gram12_left.bind (run row36640Orientation.signs 4 0x965182a69154a452)) = box36640_10_gram13_run0 := by decide +kernel

private theorem box36640_10_gram13_run : box36640_10_gram12_left.bind (run row36640Orientation.signs 4 0x965182a69154a452) = box36640_10_gram13_run0 :=
  box36640_10_gram13_run0_eq

private def box36640_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram13_run0 0 0 5 6 (75789311264948) false).map Grid.toRows)
private def box36640_10_gram13_left : Option (Grid 11) := box36640_10_gram13_leftRows.map Grid.ofRows
private theorem box36640_10_gram13_left_eq : splitChild? row36640Orientation.signs box36640_10_gram13_run0 0 0 5 6 (75789311264948) false = box36640_10_gram13_left := by decide +kernel

private def box36640_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram13_run0 0 0 5 6 (75789311264948) true).map Grid.toRows)
private def box36640_10_gram13_right : Option (Grid 11) := box36640_10_gram13_rightRows.map Grid.ofRows
private theorem box36640_10_gram13_right_eq : splitChild? row36640Orientation.signs box36640_10_gram13_run0 0 0 5 6 (75789311264948) true = box36640_10_gram13_right := by decide +kernel

private def box36640_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram13_left.bind (run row36640Orientation.signs 7 0x3210502131203210a465a2652165))).map Grid.toRows)
private def box36640_10_gram14_run0 : Option (Grid 11) := box36640_10_gram14_run0Rows.map Grid.ofRows
private theorem box36640_10_gram14_run0_eq : (box36640_10_gram13_left.bind (run row36640Orientation.signs 7 0x3210502131203210a465a2652165)) = box36640_10_gram14_run0 := by decide +kernel

private theorem box36640_10_gram14_run : box36640_10_gram13_left.bind (run row36640Orientation.signs 7 0x3210502131203210a465a2652165) = box36640_10_gram14_run0 :=
  box36640_10_gram14_run0_eq

private def box36640_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram14_run0 0 0 4 5 (63473617425813) false).map Grid.toRows)
private def box36640_10_gram14_left : Option (Grid 11) := box36640_10_gram14_leftRows.map Grid.ofRows
private theorem box36640_10_gram14_left_eq : splitChild? row36640Orientation.signs box36640_10_gram14_run0 0 0 4 5 (63473617425813) false = box36640_10_gram14_left := by decide +kernel

private def box36640_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram14_run0 0 0 4 5 (63473617425813) true).map Grid.toRows)
private def box36640_10_gram14_right : Option (Grid 11) := box36640_10_gram14_rightRows.map Grid.ofRows
private theorem box36640_10_gram14_right_eq : splitChild? row36640Orientation.signs box36640_10_gram14_run0 0 0 4 5 (63473617425813) true = box36640_10_gram14_right := by decide +kernel

private def box36640_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram14_left.bind (run row36640Orientation.signs 8 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a761312087a982a971a9a3983298a098a9649083a0928092a0626052a761904182a971a97496a46521656194a964965491544051))).map Grid.toRows)
private def box36640_10_gram15_run0 : Option (Grid 11) := box36640_10_gram15_run0Rows.map Grid.ofRows
private theorem box36640_10_gram15_run0_eq : (box36640_10_gram14_left.bind (run row36640Orientation.signs 8 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a761312087a982a971a9a3983298a098a9649083a0928092a0626052a761904182a971a97496a46521656194a964965491544051)) = box36640_10_gram15_run0 := by decide +kernel

private def box36640_10_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram15_run0.bind (run row36640Orientation.signs 8 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a761312087a982a971a9a3983298a098a9649083a0928092a0626052a761904182a971a9))).map Grid.toRows)
private def box36640_10_gram15_run8 : Option (Grid 11) := box36640_10_gram15_run8Rows.map Grid.ofRows
private theorem box36640_10_gram15_run8_eq : (box36640_10_gram15_run0.bind (run row36640Orientation.signs 8 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a761312087a982a971a9a3983298a098a9649083a0928092a0626052a761904182a971a9)) = box36640_10_gram15_run8 := by decide +kernel

private def box36640_10_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram15_run8.bind (run row36640Orientation.signs 8 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a761312087a982a971a9a3983298a098a9649083))).map Grid.toRows)
private def box36640_10_gram15_run16 : Option (Grid 11) := box36640_10_gram15_run16Rows.map Grid.ofRows
private theorem box36640_10_gram15_run16_eq : (box36640_10_gram15_run8.bind (run row36640Orientation.signs 8 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a761312087a982a971a9a3983298a098a9649083)) = box36640_10_gram15_run16 := by decide +kernel

private def box36640_10_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram15_run16.bind (run row36640Orientation.signs 8 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a7613120))).map Grid.toRows)
private def box36640_10_gram15_run24 : Option (Grid 11) := box36640_10_gram15_run24Rows.map Grid.ofRows
private theorem box36640_10_gram15_run24_eq : (box36640_10_gram15_run16.bind (run row36640Orientation.signs 8 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a7613120)) = box36640_10_gram15_run24 := by decide +kernel

private def box36640_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram15_run24.bind (run row36640Orientation.signs 8 0x9471743171a03120321071a943a83298a09831a790a79387a0837083))).map Grid.toRows)
private def box36640_10_gram15_run32 : Option (Grid 11) := box36640_10_gram15_run32Rows.map Grid.ofRows
private theorem box36640_10_gram15_run32_eq : (box36640_10_gram15_run24.bind (run row36640Orientation.signs 8 0x9471743171a03120321071a943a83298a09831a790a79387a0837083)) = box36640_10_gram15_run32 := by decide +kernel

private def box36640_10_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram15_run32.bind (run row36640Orientation.signs 6 0x9471743171a03120321071a9))).map Grid.toRows)
private def box36640_10_gram15_run40 : Option (Grid 11) := box36640_10_gram15_run40Rows.map Grid.ofRows
private theorem box36640_10_gram15_run40_eq : (box36640_10_gram15_run32.bind (run row36640Orientation.signs 6 0x9471743171a03120321071a9)) = box36640_10_gram15_run40 := by decide +kernel

private theorem box36640_10_gram15_run : box36640_10_gram14_left.bind (run row36640Orientation.signs 46 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a761312087a982a971a9a3983298a098a9649083a0928092a0626052a761904182a971a97496a46521656194a964965491544051) = box36640_10_gram15_run40 :=
  run_from_eq row36640Orientation.signs 8 38 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a761312087a982a971a9a3983298a098a9649083a0928092a0626052a761904182a971a97496a46521656194a964965491544051 box36640_10_gram15_run0_eq (run_from_eq row36640Orientation.signs 8 30 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a761312087a982a971a9a3983298a098a9649083a0928092a0626052a761904182a971a9 box36640_10_gram15_run8_eq (run_from_eq row36640Orientation.signs 8 22 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a761312087a982a971a9a3983298a098a9649083 box36640_10_gram15_run16_eq (run_from_eq row36640Orientation.signs 8 14 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a7613120 box36640_10_gram15_run24_eq (run_from_eq row36640Orientation.signs 8 6 0x9471743171a03120321071a943a83298a09831a790a79387a0837083 box36640_10_gram15_run32_eq (box36640_10_gram15_run40_eq)))))

def box36640_10_gram15 : Tree 11 := .close 46 0x9471743171a03120321071a943a83298a09831a790a79387a08370838073a092809290a170a1a371a761312087a982a971a9a3983298a098a9649083a0928092a0626052a761904182a971a97496a46521656194a964965491544051
private theorem box36640_10_gram15_checked : box36640_10_gram15.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram15_run (by decide +kernel)

private def box36640_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram14_right.bind (run row36640Orientation.signs 8 0x964343a8639793a1a3613120321031a9a398329863979387a96487939382321082a931a9a398a46521656194a96496549154))).map Grid.toRows)
private def box36640_10_gram16_run0 : Option (Grid 11) := box36640_10_gram16_run0Rows.map Grid.ofRows
private theorem box36640_10_gram16_run0_eq : (box36640_10_gram14_right.bind (run row36640Orientation.signs 8 0x964343a8639793a1a3613120321031a9a398329863979387a96487939382321082a931a9a398a46521656194a96496549154)) = box36640_10_gram16_run0 := by decide +kernel

private def box36640_10_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram16_run0.bind (run row36640Orientation.signs 8 0x964343a8639793a1a3613120321031a9a398329863979387a96487939382321082a9))).map Grid.toRows)
private def box36640_10_gram16_run8 : Option (Grid 11) := box36640_10_gram16_run8Rows.map Grid.ofRows
private theorem box36640_10_gram16_run8_eq : (box36640_10_gram16_run0.bind (run row36640Orientation.signs 8 0x964343a8639793a1a3613120321031a9a398329863979387a96487939382321082a9)) = box36640_10_gram16_run8 := by decide +kernel

private def box36640_10_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram16_run8.bind (run row36640Orientation.signs 8 0x964343a8639793a1a3613120321031a9a398))).map Grid.toRows)
private def box36640_10_gram16_run16 : Option (Grid 11) := box36640_10_gram16_run16Rows.map Grid.ofRows
private theorem box36640_10_gram16_run16_eq : (box36640_10_gram16_run8.bind (run row36640Orientation.signs 8 0x964343a8639793a1a3613120321031a9a398)) = box36640_10_gram16_run16 := by decide +kernel

private def box36640_10_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram16_run16.bind (run row36640Orientation.signs 1 0x9643))).map Grid.toRows)
private def box36640_10_gram16_run24 : Option (Grid 11) := box36640_10_gram16_run24Rows.map Grid.ofRows
private theorem box36640_10_gram16_run24_eq : (box36640_10_gram16_run16.bind (run row36640Orientation.signs 1 0x9643)) = box36640_10_gram16_run24 := by decide +kernel

private theorem box36640_10_gram16_run : box36640_10_gram14_right.bind (run row36640Orientation.signs 25 0x964343a8639793a1a3613120321031a9a398329863979387a96487939382321082a931a9a398a46521656194a96496549154) = box36640_10_gram16_run24 :=
  run_from_eq row36640Orientation.signs 8 17 0x964343a8639793a1a3613120321031a9a398329863979387a96487939382321082a931a9a398a46521656194a96496549154 box36640_10_gram16_run0_eq (run_from_eq row36640Orientation.signs 8 9 0x964343a8639793a1a3613120321031a9a398329863979387a96487939382321082a9 box36640_10_gram16_run8_eq (run_from_eq row36640Orientation.signs 8 1 0x964343a8639793a1a3613120321031a9a398 box36640_10_gram16_run16_eq (box36640_10_gram16_run24_eq)))

def box36640_10_gram16 : Tree 11 := .close 25 0x964343a8639793a1a3613120321031a9a398329863979387a96487939382321082a931a9a398a46521656194a96496549154
private theorem box36640_10_gram16_checked : box36640_10_gram16.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram16_run (by decide +kernel)

def box36640_10_gram14 : Tree 11 := .split 7 0x3210502131203210a465a2652165 4 5 (63473617425813) box36640_10_gram15 box36640_10_gram16
private theorem box36640_10_gram14_checked : box36640_10_gram14.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram14_run box36640_10_gram14_left_eq box36640_10_gram14_right_eq box36640_10_gram15_checked box36640_10_gram16_checked

private def box36640_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram13_right.bind (run row36640Orientation.signs 8 0xa392605293425021321043a863979387925421548793a39293423120321043a842a6a392a4523120321042a631203210a964a4523120321042a6a465a265216561949654))).map Grid.toRows)
private def box36640_10_gram17_run0 : Option (Grid 11) := box36640_10_gram17_run0Rows.map Grid.ofRows
private theorem box36640_10_gram17_run0_eq : (box36640_10_gram13_right.bind (run row36640Orientation.signs 8 0xa392605293425021321043a863979387925421548793a39293423120321043a842a6a392a4523120321042a631203210a964a4523120321042a6a465a265216561949654)) = box36640_10_gram17_run0 := by decide +kernel

private def box36640_10_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram17_run0.bind (run row36640Orientation.signs 8 0xa392605293425021321043a863979387925421548793a39293423120321043a842a6a392a4523120321042a631203210a964a452))).map Grid.toRows)
private def box36640_10_gram17_run8 : Option (Grid 11) := box36640_10_gram17_run8Rows.map Grid.ofRows
private theorem box36640_10_gram17_run8_eq : (box36640_10_gram17_run0.bind (run row36640Orientation.signs 8 0xa392605293425021321043a863979387925421548793a39293423120321043a842a6a392a4523120321042a631203210a964a452)) = box36640_10_gram17_run8 := by decide +kernel

private def box36640_10_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram17_run8.bind (run row36640Orientation.signs 8 0xa392605293425021321043a863979387925421548793a39293423120321043a842a6a392))).map Grid.toRows)
private def box36640_10_gram17_run16 : Option (Grid 11) := box36640_10_gram17_run16Rows.map Grid.ofRows
private theorem box36640_10_gram17_run16_eq : (box36640_10_gram17_run8.bind (run row36640Orientation.signs 8 0xa392605293425021321043a863979387925421548793a39293423120321043a842a6a392)) = box36640_10_gram17_run16 := by decide +kernel

private def box36640_10_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram17_run16.bind (run row36640Orientation.signs 8 0xa392605293425021321043a86397938792542154))).map Grid.toRows)
private def box36640_10_gram17_run24 : Option (Grid 11) := box36640_10_gram17_run24Rows.map Grid.ofRows
private theorem box36640_10_gram17_run24_eq : (box36640_10_gram17_run16.bind (run row36640Orientation.signs 8 0xa392605293425021321043a86397938792542154)) = box36640_10_gram17_run24 := by decide +kernel

private def box36640_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram17_run24.bind (run row36640Orientation.signs 2 0xa3926052))).map Grid.toRows)
private def box36640_10_gram17_run32 : Option (Grid 11) := box36640_10_gram17_run32Rows.map Grid.ofRows
private theorem box36640_10_gram17_run32_eq : (box36640_10_gram17_run24.bind (run row36640Orientation.signs 2 0xa3926052)) = box36640_10_gram17_run32 := by decide +kernel

private theorem box36640_10_gram17_run : box36640_10_gram13_right.bind (run row36640Orientation.signs 34 0xa392605293425021321043a863979387925421548793a39293423120321043a842a6a392a4523120321042a631203210a964a4523120321042a6a465a265216561949654) = box36640_10_gram17_run32 :=
  run_from_eq row36640Orientation.signs 8 26 0xa392605293425021321043a863979387925421548793a39293423120321043a842a6a392a4523120321042a631203210a964a4523120321042a6a465a265216561949654 box36640_10_gram17_run0_eq (run_from_eq row36640Orientation.signs 8 18 0xa392605293425021321043a863979387925421548793a39293423120321043a842a6a392a4523120321042a631203210a964a452 box36640_10_gram17_run8_eq (run_from_eq row36640Orientation.signs 8 10 0xa392605293425021321043a863979387925421548793a39293423120321043a842a6a392 box36640_10_gram17_run16_eq (run_from_eq row36640Orientation.signs 8 2 0xa392605293425021321043a86397938792542154 box36640_10_gram17_run24_eq (box36640_10_gram17_run32_eq))))

private def box36640_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram17_run32 0 0 5 6 (88105005104083) false).map Grid.toRows)
private def box36640_10_gram17_left : Option (Grid 11) := box36640_10_gram17_leftRows.map Grid.ofRows
private theorem box36640_10_gram17_left_eq : splitChild? row36640Orientation.signs box36640_10_gram17_run32 0 0 5 6 (88105005104083) false = box36640_10_gram17_left := by decide +kernel

private def box36640_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram17_run32 0 0 5 6 (88105005104083) true).map Grid.toRows)
private def box36640_10_gram17_right : Option (Grid 11) := box36640_10_gram17_rightRows.map Grid.ofRows
private theorem box36640_10_gram17_right_eq : splitChild? row36640Orientation.signs box36640_10_gram17_run32 0 0 5 6 (88105005104083) true = box36640_10_gram17_right := by decide +kernel

private def box36640_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram17_left.bind (run row36640Orientation.signs 8 0x964343a86397a38793878793a4529342a361316043a8639742a6a45260529342a361506143a8639742a6a465a265a165619496546052))).map Grid.toRows)
private def box36640_10_gram18_run0 : Option (Grid 11) := box36640_10_gram18_run0Rows.map Grid.ofRows
private theorem box36640_10_gram18_run0_eq : (box36640_10_gram17_left.bind (run row36640Orientation.signs 8 0x964343a86397a38793878793a4529342a361316043a8639742a6a45260529342a361506143a8639742a6a465a265a165619496546052)) = box36640_10_gram18_run0 := by decide +kernel

private def box36640_10_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram18_run0.bind (run row36640Orientation.signs 8 0x964343a86397a38793878793a4529342a361316043a8639742a6a45260529342a361506143a8))).map Grid.toRows)
private def box36640_10_gram18_run8 : Option (Grid 11) := box36640_10_gram18_run8Rows.map Grid.ofRows
private theorem box36640_10_gram18_run8_eq : (box36640_10_gram18_run0.bind (run row36640Orientation.signs 8 0x964343a86397a38793878793a4529342a361316043a8639742a6a45260529342a361506143a8)) = box36640_10_gram18_run8 := by decide +kernel

private def box36640_10_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram18_run8.bind (run row36640Orientation.signs 8 0x964343a86397a38793878793a4529342a361316043a8))).map Grid.toRows)
private def box36640_10_gram18_run16 : Option (Grid 11) := box36640_10_gram18_run16Rows.map Grid.ofRows
private theorem box36640_10_gram18_run16_eq : (box36640_10_gram18_run8.bind (run row36640Orientation.signs 8 0x964343a86397a38793878793a4529342a361316043a8)) = box36640_10_gram18_run16 := by decide +kernel

private def box36640_10_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram18_run16.bind (run row36640Orientation.signs 3 0x964343a86397))).map Grid.toRows)
private def box36640_10_gram18_run24 : Option (Grid 11) := box36640_10_gram18_run24Rows.map Grid.ofRows
private theorem box36640_10_gram18_run24_eq : (box36640_10_gram18_run16.bind (run row36640Orientation.signs 3 0x964343a86397)) = box36640_10_gram18_run24 := by decide +kernel

private theorem box36640_10_gram18_run : box36640_10_gram17_left.bind (run row36640Orientation.signs 27 0x964343a86397a38793878793a4529342a361316043a8639742a6a45260529342a361506143a8639742a6a465a265a165619496546052) = box36640_10_gram18_run24 :=
  run_from_eq row36640Orientation.signs 8 19 0x964343a86397a38793878793a4529342a361316043a8639742a6a45260529342a361506143a8639742a6a465a265a165619496546052 box36640_10_gram18_run0_eq (run_from_eq row36640Orientation.signs 8 11 0x964343a86397a38793878793a4529342a361316043a8639742a6a45260529342a361506143a8 box36640_10_gram18_run8_eq (run_from_eq row36640Orientation.signs 8 3 0x964343a86397a38793878793a4529342a361316043a8 box36640_10_gram18_run16_eq (box36640_10_gram18_run24_eq)))

def box36640_10_gram18 : Tree 11 := .close 27 0x964343a86397a38793878793a4529342a361316043a8639742a6a45260529342a361506143a8639742a6a465a265a165619496546052
private theorem box36640_10_gram18_checked : box36640_10_gram18.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram18_run (by decide +kernel)

private def box36640_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram17_right.bind (run row36640Orientation.signs 8 0xa48282303298938782a49254879382738092a4529342321043a842a682a472942194a4529051316082a982a642a6a4657465a2656194965460525061))).map Grid.toRows)
private def box36640_10_gram19_run0 : Option (Grid 11) := box36640_10_gram19_run0Rows.map Grid.ofRows
private theorem box36640_10_gram19_run0_eq : (box36640_10_gram17_right.bind (run row36640Orientation.signs 8 0xa48282303298938782a49254879382738092a4529342321043a842a682a472942194a4529051316082a982a642a6a4657465a2656194965460525061)) = box36640_10_gram19_run0 := by decide +kernel

private def box36640_10_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram19_run0.bind (run row36640Orientation.signs 8 0xa48282303298938782a49254879382738092a4529342321043a842a682a472942194a4529051316082a982a6))).map Grid.toRows)
private def box36640_10_gram19_run8 : Option (Grid 11) := box36640_10_gram19_run8Rows.map Grid.ofRows
private theorem box36640_10_gram19_run8_eq : (box36640_10_gram19_run0.bind (run row36640Orientation.signs 8 0xa48282303298938782a49254879382738092a4529342321043a842a682a472942194a4529051316082a982a6)) = box36640_10_gram19_run8 := by decide +kernel

private def box36640_10_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram19_run8.bind (run row36640Orientation.signs 8 0xa48282303298938782a49254879382738092a4529342321043a842a6))).map Grid.toRows)
private def box36640_10_gram19_run16 : Option (Grid 11) := box36640_10_gram19_run16Rows.map Grid.ofRows
private theorem box36640_10_gram19_run16_eq : (box36640_10_gram19_run8.bind (run row36640Orientation.signs 8 0xa48282303298938782a49254879382738092a4529342321043a842a6)) = box36640_10_gram19_run16 := by decide +kernel

private def box36640_10_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram19_run16.bind (run row36640Orientation.signs 6 0xa48282303298938782a49254))).map Grid.toRows)
private def box36640_10_gram19_run24 : Option (Grid 11) := box36640_10_gram19_run24Rows.map Grid.ofRows
private theorem box36640_10_gram19_run24_eq : (box36640_10_gram19_run16.bind (run row36640Orientation.signs 6 0xa48282303298938782a49254)) = box36640_10_gram19_run24 := by decide +kernel

private theorem box36640_10_gram19_run : box36640_10_gram17_right.bind (run row36640Orientation.signs 30 0xa48282303298938782a49254879382738092a4529342321043a842a682a472942194a4529051316082a982a642a6a4657465a2656194965460525061) = box36640_10_gram19_run24 :=
  run_from_eq row36640Orientation.signs 8 22 0xa48282303298938782a49254879382738092a4529342321043a842a682a472942194a4529051316082a982a642a6a4657465a2656194965460525061 box36640_10_gram19_run0_eq (run_from_eq row36640Orientation.signs 8 14 0xa48282303298938782a49254879382738092a4529342321043a842a682a472942194a4529051316082a982a6 box36640_10_gram19_run8_eq (run_from_eq row36640Orientation.signs 8 6 0xa48282303298938782a49254879382738092a4529342321043a842a6 box36640_10_gram19_run16_eq (box36640_10_gram19_run24_eq)))

def box36640_10_gram19 : Tree 11 := .close 30 0xa48282303298938782a49254879382738092a4529342321043a842a682a472942194a4529051316082a982a642a6a4657465a2656194965460525061
private theorem box36640_10_gram19_checked : box36640_10_gram19.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram19_run (by decide +kernel)

def box36640_10_gram17 : Tree 11 := .split 34 0xa392605293425021321043a863979387925421548793a39293423120321043a842a6a392a4523120321042a631203210a964a4523120321042a6a465a265216561949654 5 6 (88105005104083) box36640_10_gram18 box36640_10_gram19
private theorem box36640_10_gram17_checked : box36640_10_gram17.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram17_run box36640_10_gram17_left_eq box36640_10_gram17_right_eq box36640_10_gram18_checked box36640_10_gram19_checked

def box36640_10_gram13 : Tree 11 := .split 4 0x965182a69154a452 5 6 (75789311264948) box36640_10_gram14 box36640_10_gram17
private theorem box36640_10_gram13_checked : box36640_10_gram13.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram13_run box36640_10_gram13_left_eq box36640_10_gram13_right_eq box36640_10_gram14_checked box36640_10_gram17_checked

private def box36640_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram12_right.bind (run row36640Orientation.signs 4 0x312082a686549154))).map Grid.toRows)
private def box36640_10_gram20_run0 : Option (Grid 11) := box36640_10_gram20_run0Rows.map Grid.ofRows
private theorem box36640_10_gram20_run0_eq : (box36640_10_gram12_right.bind (run row36640Orientation.signs 4 0x312082a686549154)) = box36640_10_gram20_run0 := by decide +kernel

private theorem box36640_10_gram20_run : box36640_10_gram12_right.bind (run row36640Orientation.signs 4 0x312082a686549154) = box36640_10_gram20_run0 :=
  box36640_10_gram20_run0_eq

private def box36640_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram20_run0 0 0 5 6 (75789311264948) false).map Grid.toRows)
private def box36640_10_gram20_left : Option (Grid 11) := box36640_10_gram20_leftRows.map Grid.ofRows
private theorem box36640_10_gram20_left_eq : splitChild? row36640Orientation.signs box36640_10_gram20_run0 0 0 5 6 (75789311264948) false = box36640_10_gram20_left := by decide +kernel

private def box36640_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram20_run0 0 0 5 6 (75789311264948) true).map Grid.toRows)
private def box36640_10_gram20_right : Option (Grid 11) := box36640_10_gram20_rightRows.map Grid.ofRows
private theorem box36640_10_gram20_right_eq : splitChild? row36640Orientation.signs box36640_10_gram20_run0 0 0 5 6 (75789311264948) true = box36640_10_gram20_right := by decide +kernel

private def box36640_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram20_left.bind (run row36640Orientation.signs 8 0x3120321031203210a461312032107465a2652165619496549651))).map Grid.toRows)
private def box36640_10_gram21_run0 : Option (Grid 11) := box36640_10_gram21_run0Rows.map Grid.ofRows
private theorem box36640_10_gram21_run0_eq : (box36640_10_gram20_left.bind (run row36640Orientation.signs 8 0x3120321031203210a461312032107465a2652165619496549651)) = box36640_10_gram21_run0 := by decide +kernel

private def box36640_10_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram21_run0.bind (run row36640Orientation.signs 5 0x3120321031203210a461))).map Grid.toRows)
private def box36640_10_gram21_run8 : Option (Grid 11) := box36640_10_gram21_run8Rows.map Grid.ofRows
private theorem box36640_10_gram21_run8_eq : (box36640_10_gram21_run0.bind (run row36640Orientation.signs 5 0x3120321031203210a461)) = box36640_10_gram21_run8 := by decide +kernel

private theorem box36640_10_gram21_run : box36640_10_gram20_left.bind (run row36640Orientation.signs 13 0x3120321031203210a461312032107465a2652165619496549651) = box36640_10_gram21_run8 :=
  run_from_eq row36640Orientation.signs 8 5 0x3120321031203210a461312032107465a2652165619496549651 box36640_10_gram21_run0_eq (box36640_10_gram21_run8_eq)

private def box36640_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram21_run8 0 0 4 5 (88105005104083) false).map Grid.toRows)
private def box36640_10_gram21_left : Option (Grid 11) := box36640_10_gram21_leftRows.map Grid.ofRows
private theorem box36640_10_gram21_left_eq : splitChild? row36640Orientation.signs box36640_10_gram21_run8 0 0 4 5 (88105005104083) false = box36640_10_gram21_left := by decide +kernel

private def box36640_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram21_run8 0 0 4 5 (88105005104083) true).map Grid.toRows)
private def box36640_10_gram21_right : Option (Grid 11) := box36640_10_gram21_rightRows.map Grid.ofRows
private theorem box36640_10_gram21_right_eq : splitChild? row36640Orientation.signs box36640_10_gram21_run8 0 0 4 5 (88105005104083) true = box36640_10_gram21_right := by decide +kernel

private def box36640_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram21_left.bind (run row36640Orientation.signs 8 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a170a19051321082a931a943a8a398a9649254a06260525042a3714051502142a67196a465a16521657194619496549154))).map Grid.toRows)
private def box36640_10_gram22_run0 : Option (Grid 11) := box36640_10_gram22_run0Rows.map Grid.ofRows
private theorem box36640_10_gram22_run0_eq : (box36640_10_gram21_left.bind (run row36640Orientation.signs 8 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a170a19051321082a931a943a8a398a9649254a06260525042a3714051502142a67196a465a16521657194619496549154)) = box36640_10_gram22_run0 := by decide +kernel

private def box36640_10_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram22_run0.bind (run row36640Orientation.signs 8 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a170a19051321082a931a943a8a398a9649254a06260525042a3714051502142a6))).map Grid.toRows)
private def box36640_10_gram22_run8 : Option (Grid 11) := box36640_10_gram22_run8Rows.map Grid.ofRows
private theorem box36640_10_gram22_run8_eq : (box36640_10_gram22_run0.bind (run row36640Orientation.signs 8 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a170a19051321082a931a943a8a398a9649254a06260525042a3714051502142a6)) = box36640_10_gram22_run8 := by decide +kernel

private def box36640_10_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram22_run8.bind (run row36640Orientation.signs 8 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a170a19051321082a931a943a8a398a964))).map Grid.toRows)
private def box36640_10_gram22_run16 : Option (Grid 11) := box36640_10_gram22_run16Rows.map Grid.ofRows
private theorem box36640_10_gram22_run16_eq : (box36640_10_gram22_run8.bind (run row36640Orientation.signs 8 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a170a19051321082a931a943a8a398a964)) = box36640_10_gram22_run16 := by decide +kernel

private def box36640_10_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram22_run16.bind (run row36640Orientation.signs 8 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a1))).map Grid.toRows)
private def box36640_10_gram22_run24 : Option (Grid 11) := box36640_10_gram22_run24Rows.map Grid.ofRows
private theorem box36640_10_gram22_run24_eq : (box36640_10_gram22_run16.bind (run row36640Orientation.signs 8 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a1)) = box36640_10_gram22_run24 := by decide +kernel

private def box36640_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram22_run24.bind (run row36640Orientation.signs 8 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098))).map Grid.toRows)
private def box36640_10_gram22_run32 : Option (Grid 11) := box36640_10_gram22_run32Rows.map Grid.ofRows
private theorem box36640_10_gram22_run32_eq : (box36640_10_gram22_run24.bind (run row36640Orientation.signs 8 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098)) = box36640_10_gram22_run32 := by decide +kernel

private def box36640_10_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram22_run32.bind (run row36640Orientation.signs 8 0x967171a0a783a08370838073a0928092))).map Grid.toRows)
private def box36640_10_gram22_run40 : Option (Grid 11) := box36640_10_gram22_run40Rows.map Grid.ofRows
private theorem box36640_10_gram22_run40_eq : (box36640_10_gram22_run32.bind (run row36640Orientation.signs 8 0x967171a0a783a08370838073a0928092)) = box36640_10_gram22_run40 := by decide +kernel

private theorem box36640_10_gram22_run : box36640_10_gram21_left.bind (run row36640Orientation.signs 48 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a170a19051321082a931a943a8a398a9649254a06260525042a3714051502142a67196a465a16521657194619496549154) = box36640_10_gram22_run40 :=
  run_from_eq row36640Orientation.signs 8 40 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a170a19051321082a931a943a8a398a9649254a06260525042a3714051502142a67196a465a16521657194619496549154 box36640_10_gram22_run0_eq (run_from_eq row36640Orientation.signs 8 32 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a170a19051321082a931a943a8a398a9649254a06260525042a3714051502142a6 box36640_10_gram22_run8_eq (run_from_eq row36640Orientation.signs 8 24 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a170a19051321082a931a943a8a398a964 box36640_10_gram22_run16_eq (run_from_eq row36640Orientation.signs 8 16 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a1 box36640_10_gram22_run24_eq (run_from_eq row36640Orientation.signs 8 8 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098 box36640_10_gram22_run32_eq (box36640_10_gram22_run40_eq)))))

def box36640_10_gram22 : Tree 11 := .close 48 0x967171a0a783a08370838073a092809270a1a36182907130312031a93298a098639793878793907380738092934290a170a19051321082a931a943a8a398a9649254a06260525042a3714051502142a67196a465a16521657194619496549154
private theorem box36640_10_gram22_checked : box36640_10_gram22.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram22_run (by decide +kernel)

private def box36640_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram21_right.bind (run row36640Orientation.signs 8 0x96717130312032103298319670a1965182a963976194a964986492547183a052504293619651639742a681a67196a4652165719461949654865482549154))).map Grid.toRows)
private def box36640_10_gram23_run0 : Option (Grid 11) := box36640_10_gram23_run0Rows.map Grid.ofRows
private theorem box36640_10_gram23_run0_eq : (box36640_10_gram21_right.bind (run row36640Orientation.signs 8 0x96717130312032103298319670a1965182a963976194a964986492547183a052504293619651639742a681a67196a4652165719461949654865482549154)) = box36640_10_gram23_run0 := by decide +kernel

private def box36640_10_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram23_run0.bind (run row36640Orientation.signs 8 0x96717130312032103298319670a1965182a963976194a964986492547183a052504293619651639742a681a67196))).map Grid.toRows)
private def box36640_10_gram23_run8 : Option (Grid 11) := box36640_10_gram23_run8Rows.map Grid.ofRows
private theorem box36640_10_gram23_run8_eq : (box36640_10_gram23_run0.bind (run row36640Orientation.signs 8 0x96717130312032103298319670a1965182a963976194a964986492547183a052504293619651639742a681a67196)) = box36640_10_gram23_run8 := by decide +kernel

private def box36640_10_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram23_run8.bind (run row36640Orientation.signs 8 0x96717130312032103298319670a1965182a963976194a964986492547183))).map Grid.toRows)
private def box36640_10_gram23_run16 : Option (Grid 11) := box36640_10_gram23_run16Rows.map Grid.ofRows
private theorem box36640_10_gram23_run16_eq : (box36640_10_gram23_run8.bind (run row36640Orientation.signs 8 0x96717130312032103298319670a1965182a963976194a964986492547183)) = box36640_10_gram23_run16 := by decide +kernel

private def box36640_10_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram23_run16.bind (run row36640Orientation.signs 7 0x96717130312032103298319670a1))).map Grid.toRows)
private def box36640_10_gram23_run24 : Option (Grid 11) := box36640_10_gram23_run24Rows.map Grid.ofRows
private theorem box36640_10_gram23_run24_eq : (box36640_10_gram23_run16.bind (run row36640Orientation.signs 7 0x96717130312032103298319670a1)) = box36640_10_gram23_run24 := by decide +kernel

private theorem box36640_10_gram23_run : box36640_10_gram21_right.bind (run row36640Orientation.signs 31 0x96717130312032103298319670a1965182a963976194a964986492547183a052504293619651639742a681a67196a4652165719461949654865482549154) = box36640_10_gram23_run24 :=
  run_from_eq row36640Orientation.signs 8 23 0x96717130312032103298319670a1965182a963976194a964986492547183a052504293619651639742a681a67196a4652165719461949654865482549154 box36640_10_gram23_run0_eq (run_from_eq row36640Orientation.signs 8 15 0x96717130312032103298319670a1965182a963976194a964986492547183a052504293619651639742a681a67196 box36640_10_gram23_run8_eq (run_from_eq row36640Orientation.signs 8 7 0x96717130312032103298319670a1965182a963976194a964986492547183 box36640_10_gram23_run16_eq (box36640_10_gram23_run24_eq)))

def box36640_10_gram23 : Tree 11 := .close 31 0x96717130312032103298319670a1965182a963976194a964986492547183a052504293619651639742a681a67196a4652165719461949654865482549154
private theorem box36640_10_gram23_checked : box36640_10_gram23.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram23_run (by decide +kernel)

def box36640_10_gram21 : Tree 11 := .split 13 0x3120321031203210a461312032107465a2652165619496549651 4 5 (88105005104083) box36640_10_gram22 box36640_10_gram23
private theorem box36640_10_gram21_checked : box36640_10_gram21.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram21_run box36640_10_gram21_left_eq box36640_10_gram21_right_eq box36640_10_gram22_checked box36640_10_gram23_checked

private def box36640_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram20_right.bind (run row36640Orientation.signs 8 0x31203210312032107465a2657165216561549651))).map Grid.toRows)
private def box36640_10_gram24_run0 : Option (Grid 11) := box36640_10_gram24_run0Rows.map Grid.ofRows
private theorem box36640_10_gram24_run0_eq : (box36640_10_gram20_right.bind (run row36640Orientation.signs 8 0x31203210312032107465a2657165216561549651)) = box36640_10_gram24_run0 := by decide +kernel

private def box36640_10_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram24_run0.bind (run row36640Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36640_10_gram24_run8 : Option (Grid 11) := box36640_10_gram24_run8Rows.map Grid.ofRows
private theorem box36640_10_gram24_run8_eq : (box36640_10_gram24_run0.bind (run row36640Orientation.signs 2 0x31203210)) = box36640_10_gram24_run8 := by decide +kernel

private theorem box36640_10_gram24_run : box36640_10_gram20_right.bind (run row36640Orientation.signs 10 0x31203210312032107465a2657165216561549651) = box36640_10_gram24_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x31203210312032107465a2657165216561549651 box36640_10_gram24_run0_eq (box36640_10_gram24_run8_eq)

private def box36640_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram24_run8 0 0 4 5 (88105005104083) false).map Grid.toRows)
private def box36640_10_gram24_left : Option (Grid 11) := box36640_10_gram24_leftRows.map Grid.ofRows
private theorem box36640_10_gram24_left_eq : splitChild? row36640Orientation.signs box36640_10_gram24_run8 0 0 4 5 (88105005104083) false = box36640_10_gram24_left := by decide +kernel

private def box36640_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram24_run8 0 0 4 5 (88105005104083) true).map Grid.toRows)
private def box36640_10_gram24_right : Option (Grid 11) := box36640_10_gram24_rightRows.map Grid.ofRows
private theorem box36640_10_gram24_right_eq : splitChild? row36640Orientation.signs box36640_10_gram24_run8 0 0 4 5 (88105005104083) true = box36640_10_gram24_right := by decide +kernel

private def box36640_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram24_left.bind (run row36640Orientation.signs 8 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a4729421949254a452a05260525042a371a761405150213120321042a621a67196a465a165719461949654865482549154a452))).map Grid.toRows)
private def box36640_10_gram25_run0 : Option (Grid 11) := box36640_10_gram25_run0Rows.map Grid.ofRows
private theorem box36640_10_gram25_run0_eq : (box36640_10_gram24_left.bind (run row36640Orientation.signs 8 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a4729421949254a452a05260525042a371a761405150213120321042a621a67196a465a165719461949654865482549154a452)) = box36640_10_gram25_run0 := by decide +kernel

private def box36640_10_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram25_run0.bind (run row36640Orientation.signs 8 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a4729421949254a452a05260525042a371a761405150213120321042a621a67196a465))).map Grid.toRows)
private def box36640_10_gram25_run8 : Option (Grid 11) := box36640_10_gram25_run8Rows.map Grid.ofRows
private theorem box36640_10_gram25_run8_eq : (box36640_10_gram25_run0.bind (run row36640Orientation.signs 8 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a4729421949254a452a05260525042a371a761405150213120321042a621a67196a465)) = box36640_10_gram25_run8 := by decide +kernel

private def box36640_10_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram25_run8.bind (run row36640Orientation.signs 8 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a4729421949254a452a05260525042a371a761))).map Grid.toRows)
private def box36640_10_gram25_run16 : Option (Grid 11) := box36640_10_gram25_run16Rows.map Grid.ofRows
private theorem box36640_10_gram25_run16_eq : (box36640_10_gram25_run8.bind (run row36640Orientation.signs 8 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a4729421949254a452a05260525042a371a761)) = box36640_10_gram25_run16 := by decide +kernel

private def box36640_10_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram25_run16.bind (run row36640Orientation.signs 8 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a47294))).map Grid.toRows)
private def box36640_10_gram25_run24 : Option (Grid 11) := box36640_10_gram25_run24Rows.map Grid.ofRows
private theorem box36640_10_gram25_run24_eq : (box36640_10_gram25_run16.bind (run row36640Orientation.signs 8 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a47294)) = box36640_10_gram25_run24 := by decide +kernel

private def box36640_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram25_run24.bind (run row36640Orientation.signs 8 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a0619051))).map Grid.toRows)
private def box36640_10_gram25_run32 : Option (Grid 11) := box36640_10_gram25_run32Rows.map Grid.ofRows
private theorem box36640_10_gram25_run32_eq : (box36640_10_gram25_run24.bind (run row36640Orientation.signs 8 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a0619051)) = box36640_10_gram25_run32 := by decide +kernel

private def box36640_10_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram25_run32.bind (run row36640Orientation.signs 8 0x21303284318482938273814343924382984293618290329031603240))).map Grid.toRows)
private def box36640_10_gram25_run40 : Option (Grid 11) := box36640_10_gram25_run40Rows.map Grid.ofRows
private theorem box36640_10_gram25_run40_eq : (box36640_10_gram25_run32.bind (run row36640Orientation.signs 8 0x21303284318482938273814343924382984293618290329031603240)) = box36640_10_gram25_run40 := by decide +kernel

private def box36640_10_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram25_run40.bind (run row36640Orientation.signs 6 0x213032843184829382738143))).map Grid.toRows)
private def box36640_10_gram25_run48 : Option (Grid 11) := box36640_10_gram25_run48Rows.map Grid.ofRows
private theorem box36640_10_gram25_run48_eq : (box36640_10_gram25_run40.bind (run row36640Orientation.signs 6 0x213032843184829382738143)) = box36640_10_gram25_run48 := by decide +kernel

private theorem box36640_10_gram25_run : box36640_10_gram24_left.bind (run row36640Orientation.signs 54 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a4729421949254a452a05260525042a371a761405150213120321042a621a67196a465a165719461949654865482549154a452) = box36640_10_gram25_run48 :=
  run_from_eq row36640Orientation.signs 8 46 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a4729421949254a452a05260525042a371a761405150213120321042a621a67196a465a165719461949654865482549154a452 box36640_10_gram25_run0_eq (run_from_eq row36640Orientation.signs 8 38 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a4729421949254a452a05260525042a371a761405150213120321042a621a67196a465 box36640_10_gram25_run8_eq (run_from_eq row36640Orientation.signs 8 30 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a4729421949254a452a05260525042a371a761 box36640_10_gram25_run16_eq (run_from_eq row36640Orientation.signs 8 22 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a47294 box36640_10_gram25_run24_eq (run_from_eq row36640Orientation.signs 8 14 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a0619051 box36640_10_gram25_run32_eq (run_from_eq row36640Orientation.signs 8 6 0x21303284318482938273814343924382984293618290329031603240 box36640_10_gram25_run40_eq (box36640_10_gram25_run48_eq))))))

def box36640_10_gram25 : Tree 11 := .close 54 0x213032843184829382738143439243829842936182903290316032406397938787939073934270a1a061905140518041502143a882a681a686a4729421949254a452a05260525042a371a761405150213120321042a621a67196a465a165719461949654865482549154a452
private theorem box36640_10_gram25_checked : box36640_10_gram25.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram25_run (by decide +kernel)

private def box36640_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram24_right.bind (run row36640Orientation.signs 8 0x31203210329821a631966194986463719631312032103298938721a63196a16561949654925487a3718363a1a371965131203210329882a681a64265a165216571948654825491546154))).map Grid.toRows)
private def box36640_10_gram26_run0 : Option (Grid 11) := box36640_10_gram26_run0Rows.map Grid.ofRows
private theorem box36640_10_gram26_run0_eq : (box36640_10_gram24_right.bind (run row36640Orientation.signs 8 0x31203210329821a631966194986463719631312032103298938721a63196a16561949654925487a3718363a1a371965131203210329882a681a64265a165216571948654825491546154)) = box36640_10_gram26_run0 := by decide +kernel

private def box36640_10_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram26_run0.bind (run row36640Orientation.signs 8 0x31203210329821a631966194986463719631312032103298938721a63196a16561949654925487a3718363a1a371965131203210329882a681a6))).map Grid.toRows)
private def box36640_10_gram26_run8 : Option (Grid 11) := box36640_10_gram26_run8Rows.map Grid.ofRows
private theorem box36640_10_gram26_run8_eq : (box36640_10_gram26_run0.bind (run row36640Orientation.signs 8 0x31203210329821a631966194986463719631312032103298938721a63196a16561949654925487a3718363a1a371965131203210329882a681a6)) = box36640_10_gram26_run8 := by decide +kernel

private def box36640_10_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram26_run8.bind (run row36640Orientation.signs 8 0x31203210329821a631966194986463719631312032103298938721a63196a16561949654925487a37183))).map Grid.toRows)
private def box36640_10_gram26_run16 : Option (Grid 11) := box36640_10_gram26_run16Rows.map Grid.ofRows
private theorem box36640_10_gram26_run16_eq : (box36640_10_gram26_run8.bind (run row36640Orientation.signs 8 0x31203210329821a631966194986463719631312032103298938721a63196a16561949654925487a37183)) = box36640_10_gram26_run16 := by decide +kernel

private def box36640_10_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram26_run16.bind (run row36640Orientation.signs 8 0x31203210329821a6319661949864637196313120321032989387))).map Grid.toRows)
private def box36640_10_gram26_run24 : Option (Grid 11) := box36640_10_gram26_run24Rows.map Grid.ofRows
private theorem box36640_10_gram26_run24_eq : (box36640_10_gram26_run16.bind (run row36640Orientation.signs 8 0x31203210329821a6319661949864637196313120321032989387)) = box36640_10_gram26_run24 := by decide +kernel

private def box36640_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram26_run24.bind (run row36640Orientation.signs 5 0x31203210329821a63196))).map Grid.toRows)
private def box36640_10_gram26_run32 : Option (Grid 11) := box36640_10_gram26_run32Rows.map Grid.ofRows
private theorem box36640_10_gram26_run32_eq : (box36640_10_gram26_run24.bind (run row36640Orientation.signs 5 0x31203210329821a63196)) = box36640_10_gram26_run32 := by decide +kernel

private theorem box36640_10_gram26_run : box36640_10_gram24_right.bind (run row36640Orientation.signs 37 0x31203210329821a631966194986463719631312032103298938721a63196a16561949654925487a3718363a1a371965131203210329882a681a64265a165216571948654825491546154) = box36640_10_gram26_run32 :=
  run_from_eq row36640Orientation.signs 8 29 0x31203210329821a631966194986463719631312032103298938721a63196a16561949654925487a3718363a1a371965131203210329882a681a64265a165216571948654825491546154 box36640_10_gram26_run0_eq (run_from_eq row36640Orientation.signs 8 21 0x31203210329821a631966194986463719631312032103298938721a63196a16561949654925487a3718363a1a371965131203210329882a681a6 box36640_10_gram26_run8_eq (run_from_eq row36640Orientation.signs 8 13 0x31203210329821a631966194986463719631312032103298938721a63196a16561949654925487a37183 box36640_10_gram26_run16_eq (run_from_eq row36640Orientation.signs 8 5 0x31203210329821a6319661949864637196313120321032989387 box36640_10_gram26_run24_eq (box36640_10_gram26_run32_eq))))

def box36640_10_gram26 : Tree 11 := .close 37 0x31203210329821a631966194986463719631312032103298938721a63196a16561949654925487a3718363a1a371965131203210329882a681a64265a165216571948654825491546154
private theorem box36640_10_gram26_checked : box36640_10_gram26.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram26_run (by decide +kernel)

def box36640_10_gram24 : Tree 11 := .split 10 0x31203210312032107465a2657165216561549651 4 5 (88105005104083) box36640_10_gram25 box36640_10_gram26
private theorem box36640_10_gram24_checked : box36640_10_gram24.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram24_run box36640_10_gram24_left_eq box36640_10_gram24_right_eq box36640_10_gram25_checked box36640_10_gram26_checked

def box36640_10_gram20 : Tree 11 := .split 4 0x312082a686549154 5 6 (75789311264948) box36640_10_gram21 box36640_10_gram24
private theorem box36640_10_gram20_checked : box36640_10_gram20.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram20_run box36640_10_gram20_left_eq box36640_10_gram20_right_eq box36640_10_gram21_checked box36640_10_gram24_checked

def box36640_10_gram12 : Tree 11 := .split 0 0x0 4 5 (75789311264948) box36640_10_gram13 box36640_10_gram20
private theorem box36640_10_gram12_checked : box36640_10_gram12.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram12_run box36640_10_gram12_left_eq box36640_10_gram12_right_eq box36640_10_gram13_checked box36640_10_gram20_checked

def box36640_10_gram8 : Tree 11 := .split 2 0x21949154 5 6 (51157923586678) box36640_10_gram9 box36640_10_gram12
private theorem box36640_10_gram8_checked : box36640_10_gram8.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram8_run box36640_10_gram8_left_eq box36640_10_gram8_right_eq box36640_10_gram9_checked box36640_10_gram12_checked

def box36640_10_gram2 : Tree 11 := .split 1 0xa265 4 5 (51157923586678) box36640_10_gram3 box36640_10_gram8
private theorem box36640_10_gram2_checked : box36640_10_gram2.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram2_run box36640_10_gram2_left_eq box36640_10_gram2_right_eq box36640_10_gram3_checked box36640_10_gram8_checked

private theorem box36640_10_gram27_run : box36640_10_gram1_right.bind (run row36640Orientation.signs 0 0x0) = box36640_10_gram1_right :=
  run_from_zero row36640Orientation.signs 0 box36640_10_gram1_right

private def box36640_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram1_right 0 0 4 5 (51157923586678) false).map Grid.toRows)
private def box36640_10_gram27_left : Option (Grid 11) := box36640_10_gram27_leftRows.map Grid.ofRows
private theorem box36640_10_gram27_left_eq : splitChild? row36640Orientation.signs box36640_10_gram1_right 0 0 4 5 (51157923586678) false = box36640_10_gram27_left := by decide +kernel

private def box36640_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram1_right 0 0 4 5 (51157923586678) true).map Grid.toRows)
private def box36640_10_gram27_right : Option (Grid 11) := box36640_10_gram27_rightRows.map Grid.ofRows
private theorem box36640_10_gram27_right_eq : splitChild? row36640Orientation.signs box36640_10_gram1_right 0 0 4 5 (51157923586678) true = box36640_10_gram27_right := by decide +kernel

private def box36640_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram27_left.bind (run row36640Orientation.signs 8 0x321086949654549182549154549140515021312032109154215454919154549121949154))).map Grid.toRows)
private def box36640_10_gram28_run0 : Option (Grid 11) := box36640_10_gram28_run0Rows.map Grid.ofRows
private theorem box36640_10_gram28_run0_eq : (box36640_10_gram27_left.bind (run row36640Orientation.signs 8 0x321086949654549182549154549140515021312032109154215454919154549121949154)) = box36640_10_gram28_run0 := by decide +kernel

private def box36640_10_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram28_run0.bind (run row36640Orientation.signs 8 0x3210869496545491825491545491405150213120))).map Grid.toRows)
private def box36640_10_gram28_run8 : Option (Grid 11) := box36640_10_gram28_run8Rows.map Grid.ofRows
private theorem box36640_10_gram28_run8_eq : (box36640_10_gram28_run0.bind (run row36640Orientation.signs 8 0x3210869496545491825491545491405150213120)) = box36640_10_gram28_run8 := by decide +kernel

private def box36640_10_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram28_run8.bind (run row36640Orientation.signs 2 0x32108694))).map Grid.toRows)
private def box36640_10_gram28_run16 : Option (Grid 11) := box36640_10_gram28_run16Rows.map Grid.ofRows
private theorem box36640_10_gram28_run16_eq : (box36640_10_gram28_run8.bind (run row36640Orientation.signs 2 0x32108694)) = box36640_10_gram28_run16 := by decide +kernel

private theorem box36640_10_gram28_run : box36640_10_gram27_left.bind (run row36640Orientation.signs 18 0x321086949654549182549154549140515021312032109154215454919154549121949154) = box36640_10_gram28_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0x321086949654549182549154549140515021312032109154215454919154549121949154 box36640_10_gram28_run0_eq (run_from_eq row36640Orientation.signs 8 2 0x3210869496545491825491545491405150213120 box36640_10_gram28_run8_eq (box36640_10_gram28_run16_eq))

private def box36640_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram28_run16 0 0 5 6 (149683474299759) false).map Grid.toRows)
private def box36640_10_gram28_left : Option (Grid 11) := box36640_10_gram28_leftRows.map Grid.ofRows
private theorem box36640_10_gram28_left_eq : splitChild? row36640Orientation.signs box36640_10_gram28_run16 0 0 5 6 (149683474299759) false = box36640_10_gram28_left := by decide +kernel

private def box36640_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram28_run16 0 0 5 6 (149683474299759) true).map Grid.toRows)
private def box36640_10_gram28_right : Option (Grid 11) := box36640_10_gram28_rightRows.map Grid.ofRows
private theorem box36640_10_gram28_right_eq : splitChild? row36640Orientation.signs box36640_10_gram28_run16 0 0 5 6 (149683474299759) true = box36640_10_gram28_right := by decide +kernel

private def box36640_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram28_left.bind (run row36640Orientation.signs 5 0xa9757561719474659041))).map Grid.toRows)
private def box36640_10_gram29_run0 : Option (Grid 11) := box36640_10_gram29_run0Rows.map Grid.ofRows
private theorem box36640_10_gram29_run0_eq : (box36640_10_gram28_left.bind (run row36640Orientation.signs 5 0xa9757561719474659041)) = box36640_10_gram29_run0 := by decide +kernel

private theorem box36640_10_gram29_run : box36640_10_gram28_left.bind (run row36640Orientation.signs 5 0xa9757561719474659041) = box36640_10_gram29_run0 :=
  box36640_10_gram29_run0_eq

private def box36640_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram29_run0 0 0 5 6 (125052086621489) false).map Grid.toRows)
private def box36640_10_gram29_left : Option (Grid 11) := box36640_10_gram29_leftRows.map Grid.ofRows
private theorem box36640_10_gram29_left_eq : splitChild? row36640Orientation.signs box36640_10_gram29_run0 0 0 5 6 (125052086621489) false = box36640_10_gram29_left := by decide +kernel

private def box36640_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram29_run0 0 0 5 6 (125052086621489) true).map Grid.toRows)
private def box36640_10_gram29_right : Option (Grid 11) := box36640_10_gram29_rightRows.map Grid.ofRows
private theorem box36640_10_gram29_right_eq : splitChild? row36640Orientation.signs box36640_10_gram29_run0 0 0 5 6 (125052086621489) true = box36640_10_gram29_right := by decide +kernel

private def box36640_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram29_left.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465216561949654925487a3a3928092a4526052906150619651405150213120321085a682a6a26542652165615460525061))).map Grid.toRows)
private def box36640_10_gram30_run0 : Option (Grid 11) := box36640_10_gram30_run0Rows.map Grid.ofRows
private theorem box36640_10_gram30_run0_eq : (box36640_10_gram29_left.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465216561949654925487a3a3928092a4526052906150619651405150213120321085a682a6a26542652165615460525061)) = box36640_10_gram30_run0 := by decide +kernel

private def box36640_10_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram30_run0.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465216561949654925487a3a3928092a45260529061506196514051502131203210))).map Grid.toRows)
private def box36640_10_gram30_run8 : Option (Grid 11) := box36640_10_gram30_run8Rows.map Grid.ofRows
private theorem box36640_10_gram30_run8_eq : (box36640_10_gram30_run0.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465216561949654925487a3a3928092a45260529061506196514051502131203210)) = box36640_10_gram30_run8 := by decide +kernel

private def box36640_10_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram30_run8.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465216561949654925487a3a3928092a452))).map Grid.toRows)
private def box36640_10_gram30_run16 : Option (Grid 11) := box36640_10_gram30_run16Rows.map Grid.ofRows
private theorem box36640_10_gram30_run16_eq : (box36640_10_gram30_run8.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465216561949654925487a3a3928092a452)) = box36640_10_gram30_run16 := by decide +kernel

private def box36640_10_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram30_run16.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465))).map Grid.toRows)
private def box36640_10_gram30_run24 : Option (Grid 11) := box36640_10_gram30_run24Rows.map Grid.ofRows
private theorem box36640_10_gram30_run24_eq : (box36640_10_gram30_run16.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465)) = box36640_10_gram30_run24 := by decide +kernel

private def box36640_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram30_run24.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041))).map Grid.toRows)
private def box36640_10_gram30_run32 : Option (Grid 11) := box36640_10_gram30_run32Rows.map Grid.ofRows
private theorem box36640_10_gram30_run32_eq : (box36640_10_gram30_run24.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041)) = box36640_10_gram30_run32 := by decide +kernel

private def box36640_10_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram30_run32.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a452))).map Grid.toRows)
private def box36640_10_gram30_run40 : Option (Grid 11) := box36640_10_gram30_run40Rows.map Grid.ofRows
private theorem box36640_10_gram30_run40_eq : (box36640_10_gram30_run32.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a452)) = box36640_10_gram30_run40 := by decide +kernel

private def box36640_10_gram30_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram30_run40.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a6))).map Grid.toRows)
private def box36640_10_gram30_run48 : Option (Grid 11) := box36640_10_gram30_run48Rows.map Grid.ofRows
private theorem box36640_10_gram30_run48_eq : (box36640_10_gram30_run40.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a6)) = box36640_10_gram30_run48 := by decide +kernel

private def box36640_10_gram30_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram30_run48.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120))).map Grid.toRows)
private def box36640_10_gram30_run56 : Option (Grid 11) := box36640_10_gram30_run56Rows.map Grid.ofRows
private theorem box36640_10_gram30_run56_eq : (box36640_10_gram30_run48.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120)) = box36640_10_gram30_run56 := by decide +kernel

private def box36640_10_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram30_run56.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a452))).map Grid.toRows)
private def box36640_10_gram30_run64 : Option (Grid 11) := box36640_10_gram30_run64Rows.map Grid.ofRows
private theorem box36640_10_gram30_run64_eq : (box36640_10_gram30_run56.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a452)) = box36640_10_gram30_run64 := by decide +kernel

private def box36640_10_gram30_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram30_run64.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a5))).map Grid.toRows)
private def box36640_10_gram30_run72 : Option (Grid 11) := box36640_10_gram30_run72Rows.map Grid.ofRows
private theorem box36640_10_gram30_run72_eq : (box36640_10_gram30_run64.bind (run row36640Orientation.signs 8 0x953193203120321053983298938785a682a686a5)) = box36640_10_gram30_run72 := by decide +kernel

private def box36640_10_gram30_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram30_run72.bind (run row36640Orientation.signs 2 0x95319320))).map Grid.toRows)
private def box36640_10_gram30_run80 : Option (Grid 11) := box36640_10_gram30_run80Rows.map Grid.ofRows
private theorem box36640_10_gram30_run80_eq : (box36640_10_gram30_run72.bind (run row36640Orientation.signs 2 0x95319320)) = box36640_10_gram30_run80 := by decide +kernel

private theorem box36640_10_gram30_run : box36640_10_gram29_left.bind (run row36640Orientation.signs 82 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465216561949654925487a3a3928092a4526052906150619651405150213120321085a682a6a26542652165615460525061) = box36640_10_gram30_run80 :=
  run_from_eq row36640Orientation.signs 8 74 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465216561949654925487a3a3928092a4526052906150619651405150213120321085a682a6a26542652165615460525061 box36640_10_gram30_run0_eq (run_from_eq row36640Orientation.signs 8 66 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465216561949654925487a3a3928092a45260529061506196514051502131203210 box36640_10_gram30_run8_eq (run_from_eq row36640Orientation.signs 8 58 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465216561949654925487a3a3928092a452 box36640_10_gram30_run16_eq (run_from_eq row36640Orientation.signs 8 50 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465 box36640_10_gram30_run24_eq (run_from_eq row36640Orientation.signs 8 42 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041 box36640_10_gram30_run32_eq (run_from_eq row36640Orientation.signs 8 34 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a452 box36640_10_gram30_run40_eq (run_from_eq row36640Orientation.signs 8 26 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a6 box36640_10_gram30_run48_eq (run_from_eq row36640Orientation.signs 8 18 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120 box36640_10_gram30_run56_eq (run_from_eq row36640Orientation.signs 8 10 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a452 box36640_10_gram30_run64_eq (run_from_eq row36640Orientation.signs 8 2 0x953193203120321053983298938785a682a686a5 box36640_10_gram30_run72_eq (box36640_10_gram30_run80_eq))))))))))

def box36640_10_gram30 : Tree 11 := .close 82 0x953193203120321053983298938785a682a686a52194a28486549254879390838092a45298428542539190619341534182903120321043a83298a387938785a682a642a686a5865487939083a3928092a952a4526052a942984285429342906150619041502182903120321043a8938742a6a465216561949654925487a3a3928092a4526052906150619651405150213120321085a682a6a26542652165615460525061
private theorem box36640_10_gram30_checked : box36640_10_gram30.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram30_run (by decide +kernel)

private def box36640_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram29_right.bind (run row36640Orientation.signs 8 0x82a6a28686a582a585a4a254a48286528542829085a682a6a475908386928092a7617561829071948092a4529061905182a67465a26571659654865460525061))).map Grid.toRows)
private def box36640_10_gram31_run0 : Option (Grid 11) := box36640_10_gram31_run0Rows.map Grid.ofRows
private theorem box36640_10_gram31_run0_eq : (box36640_10_gram29_right.bind (run row36640Orientation.signs 8 0x82a6a28686a582a585a4a254a48286528542829085a682a6a475908386928092a7617561829071948092a4529061905182a67465a26571659654865460525061)) = box36640_10_gram31_run0 := by decide +kernel

private def box36640_10_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram31_run0.bind (run row36640Orientation.signs 8 0x82a6a28686a582a585a4a254a48286528542829085a682a6a475908386928092a7617561829071948092a45290619051))).map Grid.toRows)
private def box36640_10_gram31_run8 : Option (Grid 11) := box36640_10_gram31_run8Rows.map Grid.ofRows
private theorem box36640_10_gram31_run8_eq : (box36640_10_gram31_run0.bind (run row36640Orientation.signs 8 0x82a6a28686a582a585a4a254a48286528542829085a682a6a475908386928092a7617561829071948092a45290619051)) = box36640_10_gram31_run8 := by decide +kernel

private def box36640_10_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram31_run8.bind (run row36640Orientation.signs 8 0x82a6a28686a582a585a4a254a48286528542829085a682a6a475908386928092))).map Grid.toRows)
private def box36640_10_gram31_run16 : Option (Grid 11) := box36640_10_gram31_run16Rows.map Grid.ofRows
private theorem box36640_10_gram31_run16_eq : (box36640_10_gram31_run8.bind (run row36640Orientation.signs 8 0x82a6a28686a582a585a4a254a48286528542829085a682a6a475908386928092)) = box36640_10_gram31_run16 := by decide +kernel

private def box36640_10_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram31_run16.bind (run row36640Orientation.signs 8 0x82a6a28686a582a585a4a254a4828652))).map Grid.toRows)
private def box36640_10_gram31_run24 : Option (Grid 11) := box36640_10_gram31_run24Rows.map Grid.ofRows
private theorem box36640_10_gram31_run24_eq : (box36640_10_gram31_run16.bind (run row36640Orientation.signs 8 0x82a6a28686a582a585a4a254a4828652)) = box36640_10_gram31_run24 := by decide +kernel

private theorem box36640_10_gram31_run : box36640_10_gram29_right.bind (run row36640Orientation.signs 32 0x82a6a28686a582a585a4a254a48286528542829085a682a6a475908386928092a7617561829071948092a4529061905182a67465a26571659654865460525061) = box36640_10_gram31_run24 :=
  run_from_eq row36640Orientation.signs 8 24 0x82a6a28686a582a585a4a254a48286528542829085a682a6a475908386928092a7617561829071948092a4529061905182a67465a26571659654865460525061 box36640_10_gram31_run0_eq (run_from_eq row36640Orientation.signs 8 16 0x82a6a28686a582a585a4a254a48286528542829085a682a6a475908386928092a7617561829071948092a45290619051 box36640_10_gram31_run8_eq (run_from_eq row36640Orientation.signs 8 8 0x82a6a28686a582a585a4a254a48286528542829085a682a6a475908386928092 box36640_10_gram31_run16_eq (box36640_10_gram31_run24_eq)))

def box36640_10_gram31 : Tree 11 := .close 32 0x82a6a28686a582a585a4a254a48286528542829085a682a6a475908386928092a7617561829071948092a4529061905182a67465a26571659654865460525061
private theorem box36640_10_gram31_checked : box36640_10_gram31.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram31_run (by decide +kernel)

def box36640_10_gram29 : Tree 11 := .split 5 0xa9757561719474659041 5 6 (125052086621489) box36640_10_gram30 box36640_10_gram31
private theorem box36640_10_gram29_checked : box36640_10_gram29.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram29_run box36640_10_gram29_left_eq box36640_10_gram29_right_eq box36640_10_gram30_checked box36640_10_gram31_checked

private def box36640_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram28_right.bind (run row36640Orientation.signs 8 0x96306320321063973196635460529061534131606320437574657564965450626152605250615310))).map Grid.toRows)
private def box36640_10_gram32_run0 : Option (Grid 11) := box36640_10_gram32_run0Rows.map Grid.ofRows
private theorem box36640_10_gram32_run0_eq : (box36640_10_gram28_right.bind (run row36640Orientation.signs 8 0x96306320321063973196635460529061534131606320437574657564965450626152605250615310)) = box36640_10_gram32_run0 := by decide +kernel

private def box36640_10_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram32_run0.bind (run row36640Orientation.signs 8 0x963063203210639731966354605290615341316063204375))).map Grid.toRows)
private def box36640_10_gram32_run8 : Option (Grid 11) := box36640_10_gram32_run8Rows.map Grid.ofRows
private theorem box36640_10_gram32_run8_eq : (box36640_10_gram32_run0.bind (run row36640Orientation.signs 8 0x963063203210639731966354605290615341316063204375)) = box36640_10_gram32_run8 := by decide +kernel

private def box36640_10_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram32_run8.bind (run row36640Orientation.signs 4 0x9630632032106397))).map Grid.toRows)
private def box36640_10_gram32_run16 : Option (Grid 11) := box36640_10_gram32_run16Rows.map Grid.ofRows
private theorem box36640_10_gram32_run16_eq : (box36640_10_gram32_run8.bind (run row36640Orientation.signs 4 0x9630632032106397)) = box36640_10_gram32_run16 := by decide +kernel

private theorem box36640_10_gram32_run : box36640_10_gram28_right.bind (run row36640Orientation.signs 20 0x96306320321063973196635460529061534131606320437574657564965450626152605250615310) = box36640_10_gram32_run16 :=
  run_from_eq row36640Orientation.signs 8 12 0x96306320321063973196635460529061534131606320437574657564965450626152605250615310 box36640_10_gram32_run0_eq (run_from_eq row36640Orientation.signs 8 4 0x963063203210639731966354605290615341316063204375 box36640_10_gram32_run8_eq (box36640_10_gram32_run16_eq))

def box36640_10_gram32 : Tree 11 := .close 20 0x96306320321063973196635460529061534131606320437574657564965450626152605250615310
private theorem box36640_10_gram32_checked : box36640_10_gram32.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram32_run (by decide +kernel)

def box36640_10_gram28 : Tree 11 := .split 18 0x321086949654549182549154549140515021312032109154215454919154549121949154 5 6 (149683474299759) box36640_10_gram29 box36640_10_gram32
private theorem box36640_10_gram28_checked : box36640_10_gram28.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram27_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram28_run box36640_10_gram28_left_eq box36640_10_gram28_right_eq box36640_10_gram29_checked box36640_10_gram32_checked

private def box36640_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram27_right.bind (run row36640Orientation.signs 5 0x71943120746521949154))).map Grid.toRows)
private def box36640_10_gram33_run0 : Option (Grid 11) := box36640_10_gram33_run0Rows.map Grid.ofRows
private theorem box36640_10_gram33_run0_eq : (box36640_10_gram27_right.bind (run row36640Orientation.signs 5 0x71943120746521949154)) = box36640_10_gram33_run0 := by decide +kernel

private theorem box36640_10_gram33_run : box36640_10_gram27_right.bind (run row36640Orientation.signs 5 0x71943120746521949154) = box36640_10_gram33_run0 :=
  box36640_10_gram33_run0_eq

private def box36640_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram33_run0 0 0 5 6 (145323679082182) false).map Grid.toRows)
private def box36640_10_gram33_left : Option (Grid 11) := box36640_10_gram33_leftRows.map Grid.ofRows
private theorem box36640_10_gram33_left_eq : splitChild? row36640Orientation.signs box36640_10_gram33_run0 0 0 5 6 (145323679082182) false = box36640_10_gram33_left := by decide +kernel

private def box36640_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram33_run0 0 0 5 6 (145323679082182) true).map Grid.toRows)
private def box36640_10_gram33_right : Option (Grid 11) := box36640_10_gram33_rightRows.map Grid.ofRows
private theorem box36640_10_gram33_right_eq : splitChild? row36640Orientation.signs box36640_10_gram33_run0 0 0 5 6 (145323679082182) true = box36640_10_gram33_right := by decide +kernel

private def box36640_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram33_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_10_gram34_run0 : Option (Grid 11) := box36640_10_gram34_run0Rows.map Grid.ofRows
private theorem box36640_10_gram34_run0_eq : (box36640_10_gram33_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_10_gram34_run0 := by decide +kernel

private theorem box36640_10_gram34_run : box36640_10_gram33_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_10_gram34_run0 :=
  box36640_10_gram34_run0_eq

private def box36640_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram34_run0 0 0 4 5 (75789311264948) false).map Grid.toRows)
private def box36640_10_gram34_left : Option (Grid 11) := box36640_10_gram34_leftRows.map Grid.ofRows
private theorem box36640_10_gram34_left_eq : splitChild? row36640Orientation.signs box36640_10_gram34_run0 0 0 4 5 (75789311264948) false = box36640_10_gram34_left := by decide +kernel

private def box36640_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram34_run0 0 0 4 5 (75789311264948) true).map Grid.toRows)
private def box36640_10_gram34_right : Option (Grid 11) := box36640_10_gram34_rightRows.map Grid.ofRows
private theorem box36640_10_gram34_right_eq : splitChild? row36640Orientation.signs box36640_10_gram34_run0 0 0 4 5 (75789311264948) true = box36640_10_gram34_right := by decide +kernel

private def box36640_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram34_left.bind (run row36640Orientation.signs 8 0x938787a3a392a975321031203210825491542154))).map Grid.toRows)
private def box36640_10_gram35_run0 : Option (Grid 11) := box36640_10_gram35_run0Rows.map Grid.ofRows
private theorem box36640_10_gram35_run0_eq : (box36640_10_gram34_left.bind (run row36640Orientation.signs 8 0x938787a3a392a975321031203210825491542154)) = box36640_10_gram35_run0 := by decide +kernel

private def box36640_10_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram35_run0.bind (run row36640Orientation.signs 2 0x938787a3))).map Grid.toRows)
private def box36640_10_gram35_run8 : Option (Grid 11) := box36640_10_gram35_run8Rows.map Grid.ofRows
private theorem box36640_10_gram35_run8_eq : (box36640_10_gram35_run0.bind (run row36640Orientation.signs 2 0x938787a3)) = box36640_10_gram35_run8 := by decide +kernel

private theorem box36640_10_gram35_run : box36640_10_gram34_left.bind (run row36640Orientation.signs 10 0x938787a3a392a975321031203210825491542154) = box36640_10_gram35_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x938787a3a392a975321031203210825491542154 box36640_10_gram35_run0_eq (box36640_10_gram35_run8_eq)

private def box36640_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram35_run8 0 0 5 6 (122872189012700) false).map Grid.toRows)
private def box36640_10_gram35_left : Option (Grid 11) := box36640_10_gram35_leftRows.map Grid.ofRows
private theorem box36640_10_gram35_left_eq : splitChild? row36640Orientation.signs box36640_10_gram35_run8 0 0 5 6 (122872189012700) false = box36640_10_gram35_left := by decide +kernel

private def box36640_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram35_run8 0 0 5 6 (122872189012700) true).map Grid.toRows)
private def box36640_10_gram35_right : Option (Grid 11) := box36640_10_gram35_rightRows.map Grid.ofRows
private theorem box36640_10_gram35_right_eq : splitChild? row36640Orientation.signs box36640_10_gram35_run8 0 0 5 6 (122872189012700) true = box36640_10_gram35_right := by decide +kernel

private def box36640_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram35_left.bind (run row36640Orientation.signs 8 0xa392a9757561321031203210a265216561545061))).map Grid.toRows)
private def box36640_10_gram36_run0 : Option (Grid 11) := box36640_10_gram36_run0Rows.map Grid.ofRows
private theorem box36640_10_gram36_run0_eq : (box36640_10_gram35_left.bind (run row36640Orientation.signs 8 0xa392a9757561321031203210a265216561545061)) = box36640_10_gram36_run0 := by decide +kernel

private def box36640_10_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram36_run0.bind (run row36640Orientation.signs 2 0xa392a975))).map Grid.toRows)
private def box36640_10_gram36_run8 : Option (Grid 11) := box36640_10_gram36_run8Rows.map Grid.ofRows
private theorem box36640_10_gram36_run8_eq : (box36640_10_gram36_run0.bind (run row36640Orientation.signs 2 0xa392a975)) = box36640_10_gram36_run8 := by decide +kernel

private theorem box36640_10_gram36_run : box36640_10_gram35_left.bind (run row36640Orientation.signs 10 0xa392a9757561321031203210a265216561545061) = box36640_10_gram36_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0xa392a9757561321031203210a265216561545061 box36640_10_gram36_run0_eq (box36640_10_gram36_run8_eq)

private def box36640_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram36_run8 0 0 4 5 (63473617425813) false).map Grid.toRows)
private def box36640_10_gram36_left : Option (Grid 11) := box36640_10_gram36_leftRows.map Grid.ofRows
private theorem box36640_10_gram36_left_eq : splitChild? row36640Orientation.signs box36640_10_gram36_run8 0 0 4 5 (63473617425813) false = box36640_10_gram36_left := by decide +kernel

private def box36640_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram36_run8 0 0 4 5 (63473617425813) true).map Grid.toRows)
private def box36640_10_gram36_right : Option (Grid 11) := box36640_10_gram36_rightRows.map Grid.ofRows
private theorem box36640_10_gram36_right_eq : splitChild? row36640Orientation.signs box36640_10_gram36_run8 0 0 4 5 (63473617425813) true = box36640_10_gram36_right := by decide +kernel

private def box36640_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram36_left.bind (run row36640Orientation.signs 8 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a16561949654879390838092a4526052a342934250619651905150213120321043a882a642a6a4658654915461542154a452))).map Grid.toRows)
private def box36640_10_gram37_run0 : Option (Grid 11) := box36640_10_gram37_run0Rows.map Grid.ofRows
private theorem box36640_10_gram37_run0_eq : (box36640_10_gram36_left.bind (run row36640Orientation.signs 8 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a16561949654879390838092a4526052a342934250619651905150213120321043a882a642a6a4658654915461542154a452)) = box36640_10_gram37_run0 := by decide +kernel

private def box36640_10_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram37_run0.bind (run row36640Orientation.signs 8 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a16561949654879390838092a4526052a342934250619651905150213120321043a8))).map Grid.toRows)
private def box36640_10_gram37_run8 : Option (Grid 11) := box36640_10_gram37_run8Rows.map Grid.ofRows
private theorem box36640_10_gram37_run8_eq : (box36640_10_gram37_run0.bind (run row36640Orientation.signs 8 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a16561949654879390838092a4526052a342934250619651905150213120321043a8)) = box36640_10_gram37_run8 := by decide +kernel

private def box36640_10_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram37_run8.bind (run row36640Orientation.signs 8 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a16561949654879390838092a4526052a342))).map Grid.toRows)
private def box36640_10_gram37_run16 : Option (Grid 11) := box36640_10_gram37_run16Rows.map Grid.ofRows
private theorem box36640_10_gram37_run16_eq : (box36640_10_gram37_run8.bind (run row36640Orientation.signs 8 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a16561949654879390838092a4526052a342)) = box36640_10_gram37_run16 := by decide +kernel

private def box36640_10_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram37_run16.bind (run row36640Orientation.signs 8 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a165))).map Grid.toRows)
private def box36640_10_gram37_run24 : Option (Grid 11) := box36640_10_gram37_run24Rows.map Grid.ofRows
private theorem box36640_10_gram37_run24_eq : (box36640_10_gram37_run16.bind (run row36640Orientation.signs 8 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a165)) = box36640_10_gram37_run24 := by decide +kernel

private def box36640_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram37_run24.bind (run row36640Orientation.signs 8 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a3618290))).map Grid.toRows)
private def box36640_10_gram37_run32 : Option (Grid 11) := box36640_10_gram37_run32Rows.map Grid.ofRows
private theorem box36640_10_gram37_run32_eq : (box36640_10_gram37_run24.bind (run row36640Orientation.signs 8 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a3618290)) = box36640_10_gram37_run32 := by decide +kernel

private def box36640_10_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram37_run32.bind (run row36640Orientation.signs 8 0xa4834392a3613120321043a832986397a387938782a632963196))).map Grid.toRows)
private def box36640_10_gram37_run40 : Option (Grid 11) := box36640_10_gram37_run40Rows.map Grid.ofRows
private theorem box36640_10_gram37_run40_eq : (box36640_10_gram37_run32.bind (run row36640Orientation.signs 8 0xa4834392a3613120321043a832986397a387938782a632963196)) = box36640_10_gram37_run40 := by decide +kernel

private def box36640_10_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram37_run40.bind (run row36640Orientation.signs 5 0xa4834392a36131203210))).map Grid.toRows)
private def box36640_10_gram37_run48 : Option (Grid 11) := box36640_10_gram37_run48Rows.map Grid.ofRows
private theorem box36640_10_gram37_run48_eq : (box36640_10_gram37_run40.bind (run row36640Orientation.signs 5 0xa4834392a36131203210)) = box36640_10_gram37_run48 := by decide +kernel

private theorem box36640_10_gram37_run : box36640_10_gram36_left.bind (run row36640Orientation.signs 53 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a16561949654879390838092a4526052a342934250619651905150213120321043a882a642a6a4658654915461542154a452) = box36640_10_gram37_run48 :=
  run_from_eq row36640Orientation.signs 8 45 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a16561949654879390838092a4526052a342934250619651905150213120321043a882a642a6a4658654915461542154a452 box36640_10_gram37_run0_eq (run_from_eq row36640Orientation.signs 8 37 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a16561949654879390838092a4526052a342934250619651905150213120321043a8 box36640_10_gram37_run8_eq (run_from_eq row36640Orientation.signs 8 29 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a16561949654879390838092a4526052a342 box36640_10_gram37_run16_eq (run_from_eq row36640Orientation.signs 8 21 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a165 box36640_10_gram37_run24_eq (run_from_eq row36640Orientation.signs 8 13 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a3618290 box36640_10_gram37_run32_eq (run_from_eq row36640Orientation.signs 8 5 0xa4834392a3613120321043a832986397a387938782a632963196 box36640_10_gram37_run40_eq (box36640_10_gram37_run48_eq))))))

def box36640_10_gram37 : Tree 11 := .close 53 0xa4834392a3613120321043a832986397a387938782a63296319686a421548793a4529342a761a36182903160321043a86397938742a67196a16561949654879390838092a4526052a342934250619651905150213120321043a882a642a6a4658654915461542154a452
private theorem box36640_10_gram37_checked : box36640_10_gram37.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram37_run (by decide +kernel)

private def box36640_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram36_right.bind (run row36640Orientation.signs 8 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761936131606397a165719461949654215480926052934250619651905143a882a642a6a46574658654825491546154a452))).map Grid.toRows)
private def box36640_10_gram38_run0 : Option (Grid 11) := box36640_10_gram38_run0Rows.map Grid.ofRows
private theorem box36640_10_gram38_run0_eq : (box36640_10_gram36_right.bind (run row36640Orientation.signs 8 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761936131606397a165719461949654215480926052934250619651905143a882a642a6a46574658654825491546154a452)) = box36640_10_gram38_run0 := by decide +kernel

private def box36640_10_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram38_run0.bind (run row36640Orientation.signs 8 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761936131606397a165719461949654215480926052934250619651905143a882a6))).map Grid.toRows)
private def box36640_10_gram38_run8 : Option (Grid 11) := box36640_10_gram38_run8Rows.map Grid.ofRows
private theorem box36640_10_gram38_run8_eq : (box36640_10_gram38_run0.bind (run row36640Orientation.signs 8 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761936131606397a165719461949654215480926052934250619651905143a882a6)) = box36640_10_gram38_run8 := by decide +kernel

private def box36640_10_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram38_run8.bind (run row36640Orientation.signs 8 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761936131606397a1657194619496542154))).map Grid.toRows)
private def box36640_10_gram38_run16 : Option (Grid 11) := box36640_10_gram38_run16Rows.map Grid.ofRows
private theorem box36640_10_gram38_run16_eq : (box36640_10_gram38_run8.bind (run row36640Orientation.signs 8 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761936131606397a1657194619496542154)) = box36640_10_gram38_run16 := by decide +kernel

private def box36640_10_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram38_run16.bind (run row36640Orientation.signs 8 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761))).map Grid.toRows)
private def box36640_10_gram38_run24 : Option (Grid 11) := box36640_10_gram38_run24Rows.map Grid.ofRows
private theorem box36640_10_gram38_run24_eq : (box36640_10_gram38_run16.bind (run row36640Orientation.signs 8 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761)) = box36640_10_gram38_run24 := by decide +kernel

private def box36640_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram38_run24.bind (run row36640Orientation.signs 8 0xa9829842a932a961a36193619631823031203210))).map Grid.toRows)
private def box36640_10_gram38_run32 : Option (Grid 11) := box36640_10_gram38_run32Rows.map Grid.ofRows
private theorem box36640_10_gram38_run32_eq : (box36640_10_gram38_run24.bind (run row36640Orientation.signs 8 0xa9829842a932a961a36193619631823031203210)) = box36640_10_gram38_run32 := by decide +kernel

private def box36640_10_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram38_run32.bind (run row36640Orientation.signs 2 0xa9829842))).map Grid.toRows)
private def box36640_10_gram38_run40 : Option (Grid 11) := box36640_10_gram38_run40Rows.map Grid.ofRows
private theorem box36640_10_gram38_run40_eq : (box36640_10_gram38_run32.bind (run row36640Orientation.signs 2 0xa9829842)) = box36640_10_gram38_run40 := by decide +kernel

private theorem box36640_10_gram38_run : box36640_10_gram36_right.bind (run row36640Orientation.signs 42 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761936131606397a165719461949654215480926052934250619651905143a882a642a6a46574658654825491546154a452) = box36640_10_gram38_run40 :=
  run_from_eq row36640Orientation.signs 8 34 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761936131606397a165719461949654215480926052934250619651905143a882a642a6a46574658654825491546154a452 box36640_10_gram38_run0_eq (run_from_eq row36640Orientation.signs 8 26 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761936131606397a165719461949654215480926052934250619651905143a882a6 box36640_10_gram38_run8_eq (run_from_eq row36640Orientation.signs 8 18 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761936131606397a1657194619496542154 box36640_10_gram38_run16_eq (run_from_eq row36640Orientation.signs 8 10 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761 box36640_10_gram38_run24_eq (run_from_eq row36640Orientation.signs 8 2 0xa9829842a932a961a36193619631823031203210 box36640_10_gram38_run32_eq (box36640_10_gram38_run40_eq)))))

def box36640_10_gram38 : Tree 11 := .close 42 0xa9829842a932a961a3619361963182303120321032986397a3873296319687936371a761936131606397a165719461949654215480926052934250619651905143a882a642a6a46574658654825491546154a452
private theorem box36640_10_gram38_checked : box36640_10_gram38.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram38_run (by decide +kernel)

def box36640_10_gram36 : Tree 11 := .split 10 0xa392a9757561321031203210a265216561545061 4 5 (63473617425813) box36640_10_gram37 box36640_10_gram38
private theorem box36640_10_gram36_checked : box36640_10_gram36.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram36_run box36640_10_gram36_left_eq box36640_10_gram36_right_eq box36640_10_gram37_checked box36640_10_gram38_checked

private def box36640_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram35_right.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387a975a47590838092a76175619387719487649083a392809290619051539885a682a67465a26571659654865460525061))).map Grid.toRows)
private def box36640_10_gram39_run0 : Option (Grid 11) := box36640_10_gram39_run0Rows.map Grid.ofRows
private theorem box36640_10_gram39_run0_eq : (box36640_10_gram35_right.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387a975a47590838092a76175619387719487649083a392809290619051539885a682a67465a26571659654865460525061)) = box36640_10_gram39_run0 := by decide +kernel

private def box36640_10_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram39_run0.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387a975a47590838092a76175619387719487649083a392809290619051539885a6))).map Grid.toRows)
private def box36640_10_gram39_run8 : Option (Grid 11) := box36640_10_gram39_run8Rows.map Grid.ofRows
private theorem box36640_10_gram39_run8_eq : (box36640_10_gram39_run0.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387a975a47590838092a76175619387719487649083a392809290619051539885a6)) = box36640_10_gram39_run8 := by decide +kernel

private def box36640_10_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram39_run8.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387a975a47590838092a761756193877194))).map Grid.toRows)
private def box36640_10_gram39_run16 : Option (Grid 11) := box36640_10_gram39_run16Rows.map Grid.ofRows
private theorem box36640_10_gram39_run16_eq : (box36640_10_gram39_run8.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387a975a47590838092a761756193877194)) = box36640_10_gram39_run16 := by decide +kernel

private def box36640_10_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram39_run16.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387))).map Grid.toRows)
private def box36640_10_gram39_run24 : Option (Grid 11) := box36640_10_gram39_run24Rows.map Grid.ofRows
private theorem box36640_10_gram39_run24_eq : (box36640_10_gram39_run16.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387)) = box36640_10_gram39_run24 := by decide +kernel

private def box36640_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram39_run24.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a0839083))).map Grid.toRows)
private def box36640_10_gram39_run32 : Option (Grid 11) := box36640_10_gram39_run32Rows.map Grid.ofRows
private theorem box36640_10_gram39_run32_eq : (box36640_10_gram39_run24.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a0839083)) = box36640_10_gram39_run32 := by decide +kernel

private def box36640_10_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram39_run32.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371))).map Grid.toRows)
private def box36640_10_gram39_run40 : Option (Grid 11) := box36640_10_gram39_run40Rows.map Grid.ofRows
private theorem box36640_10_gram39_run40_eq : (box36640_10_gram39_run32.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371)) = box36640_10_gram39_run40 := by decide +kernel

private def box36640_10_gram39_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram39_run40.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395))).map Grid.toRows)
private def box36640_10_gram39_run48 : Option (Grid 11) := box36640_10_gram39_run48Rows.map Grid.ofRows
private theorem box36640_10_gram39_run48_eq : (box36640_10_gram39_run40.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395)) = box36640_10_gram39_run48 := by decide +kernel

private def box36640_10_gram39_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram39_run48.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120))).map Grid.toRows)
private def box36640_10_gram39_run56 : Option (Grid 11) := box36640_10_gram39_run56Rows.map Grid.ofRows
private theorem box36640_10_gram39_run56_eq : (box36640_10_gram39_run48.bind (run row36640Orientation.signs 8 0x403243a132a14051a241a431502121a021303120)) = box36640_10_gram39_run56 := by decide +kernel

private def box36640_10_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram39_run56.bind (run row36640Orientation.signs 2 0x403243a1))).map Grid.toRows)
private def box36640_10_gram39_run64 : Option (Grid 11) := box36640_10_gram39_run64Rows.map Grid.ofRows
private theorem box36640_10_gram39_run64_eq : (box36640_10_gram39_run56.bind (run row36640Orientation.signs 2 0x403243a1)) = box36640_10_gram39_run64 := by decide +kernel

private theorem box36640_10_gram39_run : box36640_10_gram35_right.bind (run row36640Orientation.signs 66 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387a975a47590838092a76175619387719487649083a392809290619051539885a682a67465a26571659654865460525061) = box36640_10_gram39_run64 :=
  run_from_eq row36640Orientation.signs 8 58 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387a975a47590838092a76175619387719487649083a392809290619051539885a682a67465a26571659654865460525061 box36640_10_gram39_run0_eq (run_from_eq row36640Orientation.signs 8 50 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387a975a47590838092a76175619387719487649083a392809290619051539885a6 box36640_10_gram39_run8_eq (run_from_eq row36640Orientation.signs 8 42 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387a975a47590838092a761756193877194 box36640_10_gram39_run16_eq (run_from_eq row36640Orientation.signs 8 34 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387 box36640_10_gram39_run24_eq (run_from_eq row36640Orientation.signs 8 26 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a0839083 box36640_10_gram39_run32_eq (run_from_eq row36640Orientation.signs 8 18 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371 box36640_10_gram39_run40_eq (run_from_eq row36640Orientation.signs 8 10 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395 box36640_10_gram39_run48_eq (run_from_eq row36640Orientation.signs 8 2 0x403243a132a14051a241a431502121a021303120 box36640_10_gram39_run56_eq (box36640_10_gram39_run64_eq))))))))

def box36640_10_gram39 : Tree 11 := .close 66 0x403243a132a14051a241a431502121a021303120321043a832a882a7a38742a63196a395a1958764a083a092a982a4828652a371637153418290932031203298a083908380924382829043a8908380928290a387a975a47590838092a76175619387719487649083a392809290619051539885a682a67465a26571659654865460525061
private theorem box36640_10_gram39_checked : box36640_10_gram39.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram39_run (by decide +kernel)

def box36640_10_gram35 : Tree 11 := .split 10 0x938787a3a392a975321031203210825491542154 5 6 (122872189012700) box36640_10_gram36 box36640_10_gram39
private theorem box36640_10_gram35_checked : box36640_10_gram35.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram35_run box36640_10_gram35_left_eq box36640_10_gram35_right_eq box36640_10_gram36_checked box36640_10_gram39_checked

private def box36640_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram34_right.bind (run row36640Orientation.signs 6 0x3210a9757465759421949154))).map Grid.toRows)
private def box36640_10_gram40_run0 : Option (Grid 11) := box36640_10_gram40_run0Rows.map Grid.ofRows
private theorem box36640_10_gram40_run0_eq : (box36640_10_gram34_right.bind (run row36640Orientation.signs 6 0x3210a9757465759421949154)) = box36640_10_gram40_run0 := by decide +kernel

private theorem box36640_10_gram40_run : box36640_10_gram34_right.bind (run row36640Orientation.signs 6 0x3210a9757465759421949154) = box36640_10_gram40_run0 :=
  box36640_10_gram40_run0_eq

private def box36640_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram40_run0 0 0 5 6 (122872189012700) false).map Grid.toRows)
private def box36640_10_gram40_left : Option (Grid 11) := box36640_10_gram40_leftRows.map Grid.ofRows
private theorem box36640_10_gram40_left_eq : splitChild? row36640Orientation.signs box36640_10_gram40_run0 0 0 5 6 (122872189012700) false = box36640_10_gram40_left := by decide +kernel

private def box36640_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram40_run0 0 0 5 6 (122872189012700) true).map Grid.toRows)
private def box36640_10_gram40_right : Option (Grid 11) := box36640_10_gram40_rightRows.map Grid.ofRows
private theorem box36640_10_gram40_right_eq : splitChild? row36640Orientation.signs box36640_10_gram40_run0 0 0 5 6 (122872189012700) true = box36640_10_gram40_right := by decide +kernel

private def box36640_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram40_left.bind (run row36640Orientation.signs 5 0xa0523120a26521655061))).map Grid.toRows)
private def box36640_10_gram41_run0 : Option (Grid 11) := box36640_10_gram41_run0Rows.map Grid.ofRows
private theorem box36640_10_gram41_run0_eq : (box36640_10_gram40_left.bind (run row36640Orientation.signs 5 0xa0523120a26521655061)) = box36640_10_gram41_run0 := by decide +kernel

private theorem box36640_10_gram41_run : box36640_10_gram40_left.bind (run row36640Orientation.signs 5 0xa0523120a26521655061) = box36640_10_gram41_run0 :=
  box36640_10_gram41_run0_eq

private def box36640_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram41_run0 0 0 4 5 (88105005104083) false).map Grid.toRows)
private def box36640_10_gram41_left : Option (Grid 11) := box36640_10_gram41_leftRows.map Grid.ofRows
private theorem box36640_10_gram41_left_eq : splitChild? row36640Orientation.signs box36640_10_gram41_run0 0 0 4 5 (88105005104083) false = box36640_10_gram41_left := by decide +kernel

private def box36640_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram41_run0 0 0 4 5 (88105005104083) true).map Grid.toRows)
private def box36640_10_gram41_right : Option (Grid 11) := box36640_10_gram41_rightRows.map Grid.ofRows
private theorem box36640_10_gram41_right_eq : splitChild? row36640Orientation.signs box36640_10_gram41_run0 0 0 4 5 (88105005104083) true = box36640_10_gram41_right := by decide +kernel

private def box36640_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram41_left.bind (run row36640Orientation.signs 8 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083a392809293826052a96150619651905131203210a387938782a6a9757465a16575948764965486548254915461542154))).map Grid.toRows)
private def box36640_10_gram42_run0 : Option (Grid 11) := box36640_10_gram42_run0Rows.map Grid.ofRows
private theorem box36640_10_gram42_run0_eq : (box36640_10_gram41_left.bind (run row36640Orientation.signs 8 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083a392809293826052a96150619651905131203210a387938782a6a9757465a16575948764965486548254915461542154)) = box36640_10_gram42_run0 := by decide +kernel

private def box36640_10_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram42_run0.bind (run row36640Orientation.signs 8 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083a392809293826052a96150619651905131203210a387938782a6a9757465a165))).map Grid.toRows)
private def box36640_10_gram42_run8 : Option (Grid 11) := box36640_10_gram42_run8Rows.map Grid.ofRows
private theorem box36640_10_gram42_run8_eq : (box36640_10_gram42_run0.bind (run row36640Orientation.signs 8 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083a392809293826052a96150619651905131203210a387938782a6a9757465a165)) = box36640_10_gram42_run8 := by decide +kernel

private def box36640_10_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram42_run8.bind (run row36640Orientation.signs 8 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083a392809293826052a961506196519051))).map Grid.toRows)
private def box36640_10_gram42_run16 : Option (Grid 11) := box36640_10_gram42_run16Rows.map Grid.ofRows
private theorem box36640_10_gram42_run16_eq : (box36640_10_gram42_run8.bind (run row36640Orientation.signs 8 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083a392809293826052a961506196519051)) = box36640_10_gram42_run16 := by decide +kernel

private def box36640_10_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram42_run16.bind (run row36640Orientation.signs 8 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083))).map Grid.toRows)
private def box36640_10_gram42_run24 : Option (Grid 11) := box36640_10_gram42_run24Rows.map Grid.ofRows
private theorem box36640_10_gram42_run24_eq : (box36640_10_gram42_run16.bind (run row36640Orientation.signs 8 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083)) = box36640_10_gram42_run24 := by decide +kernel

private def box36640_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram42_run24.bind (run row36640Orientation.signs 8 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a1))).map Grid.toRows)
private def box36640_10_gram42_run32 : Option (Grid 11) := box36640_10_gram42_run32Rows.map Grid.ofRows
private theorem box36640_10_gram42_run32_eq : (box36640_10_gram42_run24.bind (run row36640Orientation.signs 8 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a1)) = box36640_10_gram42_run32 := by decide +kernel

private def box36640_10_gram42_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram42_run32.bind (run row36640Orientation.signs 8 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083))).map Grid.toRows)
private def box36640_10_gram42_run40 : Option (Grid 11) := box36640_10_gram42_run40Rows.map Grid.ofRows
private theorem box36640_10_gram42_run40_eq : (box36640_10_gram42_run32.bind (run row36640Orientation.signs 8 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083)) = box36640_10_gram42_run40 := by decide +kernel

private def box36640_10_gram42_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram42_run40.bind (run row36640Orientation.signs 8 0x9371936171303120329831966354708380925362829032903210))).map Grid.toRows)
private def box36640_10_gram42_run48 : Option (Grid 11) := box36640_10_gram42_run48Rows.map Grid.ofRows
private theorem box36640_10_gram42_run48_eq : (box36640_10_gram42_run40.bind (run row36640Orientation.signs 8 0x9371936171303120329831966354708380925362829032903210)) = box36640_10_gram42_run48 := by decide +kernel

private def box36640_10_gram42_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram42_run48.bind (run row36640Orientation.signs 5 0x93719361713031203298))).map Grid.toRows)
private def box36640_10_gram42_run56 : Option (Grid 11) := box36640_10_gram42_run56Rows.map Grid.ofRows
private theorem box36640_10_gram42_run56_eq : (box36640_10_gram42_run48.bind (run row36640Orientation.signs 5 0x93719361713031203298)) = box36640_10_gram42_run56 := by decide +kernel

private theorem box36640_10_gram42_run : box36640_10_gram41_left.bind (run row36640Orientation.signs 61 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083a392809293826052a96150619651905131203210a387938782a6a9757465a16575948764965486548254915461542154) = box36640_10_gram42_run56 :=
  run_from_eq row36640Orientation.signs 8 53 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083a392809293826052a96150619651905131203210a387938782a6a9757465a16575948764965486548254915461542154 box36640_10_gram42_run0_eq (run_from_eq row36640Orientation.signs 8 45 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083a392809293826052a96150619651905131203210a387938782a6a9757465a165 box36640_10_gram42_run8_eq (run_from_eq row36640Orientation.signs 8 37 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083a392809293826052a961506196519051 box36640_10_gram42_run16_eq (run_from_eq row36640Orientation.signs 8 29 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083 box36640_10_gram42_run24_eq (run_from_eq row36640Orientation.signs 8 21 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a1 box36640_10_gram42_run32_eq (run_from_eq row36640Orientation.signs 8 13 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083 box36640_10_gram42_run40_eq (run_from_eq row36640Orientation.signs 8 5 0x9371936171303120329831966354708380925362829032903210 box36640_10_gram42_run48_eq (box36640_10_gram42_run56_eq)))))))

def box36640_10_gram42 : Tree 11 := .close 61 0x93719361713031203298319663547083809253628290329032109083809270a1829031203210a0839083809231203210908380929073938263a170a1906131203210938771948764a083a392809293826052a96150619651905131203210a387938782a6a9757465a16575948764965486548254915461542154
private theorem box36640_10_gram42_checked : box36640_10_gram42.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram42_run (by decide +kernel)

private def box36640_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram41_right.bind (run row36640Orientation.signs 8 0x639163713120329882a671949654865482549154))).map Grid.toRows)
private def box36640_10_gram43_run0 : Option (Grid 11) := box36640_10_gram43_run0Rows.map Grid.ofRows
private theorem box36640_10_gram43_run0_eq : (box36640_10_gram41_right.bind (run row36640Orientation.signs 8 0x639163713120329882a671949654865482549154)) = box36640_10_gram43_run0 := by decide +kernel

private def box36640_10_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram43_run0.bind (run row36640Orientation.signs 2 0x63916371))).map Grid.toRows)
private def box36640_10_gram43_run8 : Option (Grid 11) := box36640_10_gram43_run8Rows.map Grid.ofRows
private theorem box36640_10_gram43_run8_eq : (box36640_10_gram43_run0.bind (run row36640Orientation.signs 2 0x63916371)) = box36640_10_gram43_run8 := by decide +kernel

private theorem box36640_10_gram43_run : box36640_10_gram41_right.bind (run row36640Orientation.signs 10 0x639163713120329882a671949654865482549154) = box36640_10_gram43_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x639163713120329882a671949654865482549154 box36640_10_gram43_run0_eq (box36640_10_gram43_run8_eq)

def box36640_10_gram43 : Tree 11 := .close 10 0x639163713120329882a671949654865482549154
private theorem box36640_10_gram43_checked : box36640_10_gram43.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram43_run (by decide +kernel)

def box36640_10_gram41 : Tree 11 := .split 5 0xa0523120a26521655061 4 5 (88105005104083) box36640_10_gram42 box36640_10_gram43
private theorem box36640_10_gram41_checked : box36640_10_gram41.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram41_run box36640_10_gram41_left_eq box36640_10_gram41_right_eq box36640_10_gram42_checked box36640_10_gram43_checked

private def box36640_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram40_right.bind (run row36640Orientation.signs 8 0x92319321213031203210329882a79387319632a461848764635482549382536263a882a78697639743979687a387938782a681a6a4657465a265876496548654a392a9619651))).map Grid.toRows)
private def box36640_10_gram44_run0 : Option (Grid 11) := box36640_10_gram44_run0Rows.map Grid.ofRows
private theorem box36640_10_gram44_run0_eq : (box36640_10_gram40_right.bind (run row36640Orientation.signs 8 0x92319321213031203210329882a79387319632a461848764635482549382536263a882a78697639743979687a387938782a681a6a4657465a265876496548654a392a9619651)) = box36640_10_gram44_run0 := by decide +kernel

private def box36640_10_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram44_run0.bind (run row36640Orientation.signs 8 0x92319321213031203210329882a79387319632a461848764635482549382536263a882a78697639743979687a387938782a681a6a465))).map Grid.toRows)
private def box36640_10_gram44_run8 : Option (Grid 11) := box36640_10_gram44_run8Rows.map Grid.ofRows
private theorem box36640_10_gram44_run8_eq : (box36640_10_gram44_run0.bind (run row36640Orientation.signs 8 0x92319321213031203210329882a79387319632a461848764635482549382536263a882a78697639743979687a387938782a681a6a465)) = box36640_10_gram44_run8 := by decide +kernel

private def box36640_10_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram44_run8.bind (run row36640Orientation.signs 8 0x92319321213031203210329882a79387319632a461848764635482549382536263a882a78697))).map Grid.toRows)
private def box36640_10_gram44_run16 : Option (Grid 11) := box36640_10_gram44_run16Rows.map Grid.ofRows
private theorem box36640_10_gram44_run16_eq : (box36640_10_gram44_run8.bind (run row36640Orientation.signs 8 0x92319321213031203210329882a79387319632a461848764635482549382536263a882a78697)) = box36640_10_gram44_run16 := by decide +kernel

private def box36640_10_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram44_run16.bind (run row36640Orientation.signs 8 0x92319321213031203210329882a79387319632a46184))).map Grid.toRows)
private def box36640_10_gram44_run24 : Option (Grid 11) := box36640_10_gram44_run24Rows.map Grid.ofRows
private theorem box36640_10_gram44_run24_eq : (box36640_10_gram44_run16.bind (run row36640Orientation.signs 8 0x92319321213031203210329882a79387319632a46184)) = box36640_10_gram44_run24 := by decide +kernel

private def box36640_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram44_run24.bind (run row36640Orientation.signs 3 0x923193212130))).map Grid.toRows)
private def box36640_10_gram44_run32 : Option (Grid 11) := box36640_10_gram44_run32Rows.map Grid.ofRows
private theorem box36640_10_gram44_run32_eq : (box36640_10_gram44_run24.bind (run row36640Orientation.signs 3 0x923193212130)) = box36640_10_gram44_run32 := by decide +kernel

private theorem box36640_10_gram44_run : box36640_10_gram40_right.bind (run row36640Orientation.signs 35 0x92319321213031203210329882a79387319632a461848764635482549382536263a882a78697639743979687a387938782a681a6a4657465a265876496548654a392a9619651) = box36640_10_gram44_run32 :=
  run_from_eq row36640Orientation.signs 8 27 0x92319321213031203210329882a79387319632a461848764635482549382536263a882a78697639743979687a387938782a681a6a4657465a265876496548654a392a9619651 box36640_10_gram44_run0_eq (run_from_eq row36640Orientation.signs 8 19 0x92319321213031203210329882a79387319632a461848764635482549382536263a882a78697639743979687a387938782a681a6a465 box36640_10_gram44_run8_eq (run_from_eq row36640Orientation.signs 8 11 0x92319321213031203210329882a79387319632a461848764635482549382536263a882a78697 box36640_10_gram44_run16_eq (run_from_eq row36640Orientation.signs 8 3 0x92319321213031203210329882a79387319632a46184 box36640_10_gram44_run24_eq (box36640_10_gram44_run32_eq))))

def box36640_10_gram44 : Tree 11 := .close 35 0x92319321213031203210329882a79387319632a461848764635482549382536263a882a78697639743979687a387938782a681a6a4657465a265876496548654a392a9619651
private theorem box36640_10_gram44_checked : box36640_10_gram44.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram44_run (by decide +kernel)

def box36640_10_gram40 : Tree 11 := .split 6 0x3210a9757465759421949154 5 6 (122872189012700) box36640_10_gram41 box36640_10_gram44
private theorem box36640_10_gram40_checked : box36640_10_gram40.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram40_run box36640_10_gram40_left_eq box36640_10_gram40_right_eq box36640_10_gram41_checked box36640_10_gram44_checked

def box36640_10_gram34 : Tree 11 := .split 1 0xa265 4 5 (75789311264948) box36640_10_gram35 box36640_10_gram40
private theorem box36640_10_gram34_checked : box36640_10_gram34.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram34_run box36640_10_gram34_left_eq box36640_10_gram34_right_eq box36640_10_gram35_checked box36640_10_gram40_checked

private def box36640_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram33_right.bind (run row36640Orientation.signs 8 0x9063605263a165716371906193519341534131606320321031a763979687a38793874387a1757194876453646052a761905174657165965486545062605275615061))).map Grid.toRows)
private def box36640_10_gram45_run0 : Option (Grid 11) := box36640_10_gram45_run0Rows.map Grid.ofRows
private theorem box36640_10_gram45_run0_eq : (box36640_10_gram33_right.bind (run row36640Orientation.signs 8 0x9063605263a165716371906193519341534131606320321031a763979687a38793874387a1757194876453646052a761905174657165965486545062605275615061)) = box36640_10_gram45_run0 := by decide +kernel

private def box36640_10_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram45_run0.bind (run row36640Orientation.signs 8 0x9063605263a165716371906193519341534131606320321031a763979687a38793874387a1757194876453646052a7619051))).map Grid.toRows)
private def box36640_10_gram45_run8 : Option (Grid 11) := box36640_10_gram45_run8Rows.map Grid.ofRows
private theorem box36640_10_gram45_run8_eq : (box36640_10_gram45_run0.bind (run row36640Orientation.signs 8 0x9063605263a165716371906193519341534131606320321031a763979687a38793874387a1757194876453646052a7619051)) = box36640_10_gram45_run8 := by decide +kernel

private def box36640_10_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram45_run8.bind (run row36640Orientation.signs 8 0x9063605263a165716371906193519341534131606320321031a763979687a3879387))).map Grid.toRows)
private def box36640_10_gram45_run16 : Option (Grid 11) := box36640_10_gram45_run16Rows.map Grid.ofRows
private theorem box36640_10_gram45_run16_eq : (box36640_10_gram45_run8.bind (run row36640Orientation.signs 8 0x9063605263a165716371906193519341534131606320321031a763979687a3879387)) = box36640_10_gram45_run16 := by decide +kernel

private def box36640_10_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram45_run16.bind (run row36640Orientation.signs 8 0x9063605263a1657163719061935193415341))).map Grid.toRows)
private def box36640_10_gram45_run24 : Option (Grid 11) := box36640_10_gram45_run24Rows.map Grid.ofRows
private theorem box36640_10_gram45_run24_eq : (box36640_10_gram45_run16.bind (run row36640Orientation.signs 8 0x9063605263a1657163719061935193415341)) = box36640_10_gram45_run24 := by decide +kernel

private def box36640_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram45_run24.bind (run row36640Orientation.signs 1 0x9063))).map Grid.toRows)
private def box36640_10_gram45_run32 : Option (Grid 11) := box36640_10_gram45_run32Rows.map Grid.ofRows
private theorem box36640_10_gram45_run32_eq : (box36640_10_gram45_run24.bind (run row36640Orientation.signs 1 0x9063)) = box36640_10_gram45_run32 := by decide +kernel

private theorem box36640_10_gram45_run : box36640_10_gram33_right.bind (run row36640Orientation.signs 33 0x9063605263a165716371906193519341534131606320321031a763979687a38793874387a1757194876453646052a761905174657165965486545062605275615061) = box36640_10_gram45_run32 :=
  run_from_eq row36640Orientation.signs 8 25 0x9063605263a165716371906193519341534131606320321031a763979687a38793874387a1757194876453646052a761905174657165965486545062605275615061 box36640_10_gram45_run0_eq (run_from_eq row36640Orientation.signs 8 17 0x9063605263a165716371906193519341534131606320321031a763979687a38793874387a1757194876453646052a7619051 box36640_10_gram45_run8_eq (run_from_eq row36640Orientation.signs 8 9 0x9063605263a165716371906193519341534131606320321031a763979687a3879387 box36640_10_gram45_run16_eq (run_from_eq row36640Orientation.signs 8 1 0x9063605263a1657163719061935193415341 box36640_10_gram45_run24_eq (box36640_10_gram45_run32_eq))))

def box36640_10_gram45 : Tree 11 := .close 33 0x9063605263a165716371906193519341534131606320321031a763979687a38793874387a1757194876453646052a761905174657165965486545062605275615061
private theorem box36640_10_gram45_checked : box36640_10_gram45.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram45_run (by decide +kernel)

def box36640_10_gram33 : Tree 11 := .split 5 0x71943120746521949154 5 6 (145323679082182) box36640_10_gram34 box36640_10_gram45
private theorem box36640_10_gram33_checked : box36640_10_gram33.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram27_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram33_run box36640_10_gram33_left_eq box36640_10_gram33_right_eq box36640_10_gram34_checked box36640_10_gram45_checked

def box36640_10_gram27 : Tree 11 := .split 0 0x0 4 5 (51157923586678) box36640_10_gram28 box36640_10_gram33
private theorem box36640_10_gram27_checked : box36640_10_gram27.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram27_run box36640_10_gram27_left_eq box36640_10_gram27_right_eq box36640_10_gram28_checked box36640_10_gram33_checked

def box36640_10_gram1 : Tree 11 := .split 0 0x0 5 6 (100420698943219) box36640_10_gram2 box36640_10_gram27
private theorem box36640_10_gram1_checked : box36640_10_gram1.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram1_run box36640_10_gram1_left_eq box36640_10_gram1_right_eq box36640_10_gram2_checked box36640_10_gram27_checked

private def box36640_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram0_right.bind (run row36640Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36640_10_gram46_run0 : Option (Grid 11) := box36640_10_gram46_run0Rows.map Grid.ofRows
private theorem box36640_10_gram46_run0_eq : (box36640_10_gram0_right.bind (run row36640Orientation.signs 1 0x5042)) = box36640_10_gram46_run0 := by decide +kernel

private theorem box36640_10_gram46_run : box36640_10_gram0_right.bind (run row36640Orientation.signs 1 0x5042) = box36640_10_gram46_run0 :=
  box36640_10_gram46_run0_eq

private def box36640_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram46_run0 0 0 5 6 (77074628289041) false).map Grid.toRows)
private def box36640_10_gram46_left : Option (Grid 11) := box36640_10_gram46_leftRows.map Grid.ofRows
private theorem box36640_10_gram46_left_eq : splitChild? row36640Orientation.signs box36640_10_gram46_run0 0 0 5 6 (77074628289041) false = box36640_10_gram46_left := by decide +kernel

private def box36640_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram46_run0 0 0 5 6 (77074628289041) true).map Grid.toRows)
private def box36640_10_gram46_right : Option (Grid 11) := box36640_10_gram46_rightRows.map Grid.ofRows
private theorem box36640_10_gram46_right_eq : splitChild? row36640Orientation.signs box36640_10_gram46_run0 0 0 5 6 (77074628289041) true = box36640_10_gram46_right := by decide +kernel

private def box36640_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram46_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265))).map Grid.toRows)
private def box36640_10_gram47_run0 : Option (Grid 11) := box36640_10_gram47_run0Rows.map Grid.ofRows
private theorem box36640_10_gram47_run0_eq : (box36640_10_gram46_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265)) = box36640_10_gram47_run0 := by decide +kernel

private theorem box36640_10_gram47_run : box36640_10_gram46_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265) = box36640_10_gram47_run0 :=
  box36640_10_gram47_run0_eq

private def box36640_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram47_run0 0 0 4 5 (149683474299759) false).map Grid.toRows)
private def box36640_10_gram47_left : Option (Grid 11) := box36640_10_gram47_leftRows.map Grid.ofRows
private theorem box36640_10_gram47_left_eq : splitChild? row36640Orientation.signs box36640_10_gram47_run0 0 0 4 5 (149683474299759) false = box36640_10_gram47_left := by decide +kernel

private def box36640_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram47_run0 0 0 4 5 (149683474299759) true).map Grid.toRows)
private def box36640_10_gram47_right : Option (Grid 11) := box36640_10_gram47_rightRows.map Grid.ofRows
private theorem box36640_10_gram47_right_eq : splitChild? row36640Orientation.signs box36640_10_gram47_run0 0 0 4 5 (149683474299759) true = box36640_10_gram47_right := by decide +kernel

private def box36640_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram47_left.bind (run row36640Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36640_10_gram48_run0 : Option (Grid 11) := box36640_10_gram48_run0Rows.map Grid.ofRows
private theorem box36640_10_gram48_run0_eq : (box36640_10_gram47_left.bind (run row36640Orientation.signs 1 0x9154)) = box36640_10_gram48_run0 := by decide +kernel

private theorem box36640_10_gram48_run : box36640_10_gram47_left.bind (run row36640Orientation.signs 1 0x9154) = box36640_10_gram48_run0 :=
  box36640_10_gram48_run0_eq

private def box36640_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram48_run0 0 0 5 6 (39484888259589) false).map Grid.toRows)
private def box36640_10_gram48_left : Option (Grid 11) := box36640_10_gram48_leftRows.map Grid.ofRows
private theorem box36640_10_gram48_left_eq : splitChild? row36640Orientation.signs box36640_10_gram48_run0 0 0 5 6 (39484888259589) false = box36640_10_gram48_left := by decide +kernel

private def box36640_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram48_run0 0 0 5 6 (39484888259589) true).map Grid.toRows)
private def box36640_10_gram48_right : Option (Grid 11) := box36640_10_gram48_rightRows.map Grid.ofRows
private theorem box36640_10_gram48_right_eq : splitChild? row36640Orientation.signs box36640_10_gram48_run0 0 0 5 6 (39484888259589) true = box36640_10_gram48_right := by decide +kernel

private def box36640_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram48_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_10_gram49_run0 : Option (Grid 11) := box36640_10_gram49_run0Rows.map Grid.ofRows
private theorem box36640_10_gram49_run0_eq : (box36640_10_gram48_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_10_gram49_run0 := by decide +kernel

private theorem box36640_10_gram49_run : box36640_10_gram48_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_10_gram49_run0 :=
  box36640_10_gram49_run0_eq

def box36640_10_gram49 : Tree 11 := .close 1 0xa265
private theorem box36640_10_gram49_checked : box36640_10_gram49.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram48_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram49_run (by decide +kernel)

private def box36640_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram48_right.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_10_gram50_run0 : Option (Grid 11) := box36640_10_gram50_run0Rows.map Grid.ofRows
private theorem box36640_10_gram50_run0_eq : (box36640_10_gram48_right.bind (run row36640Orientation.signs 1 0xa265)) = box36640_10_gram50_run0 := by decide +kernel

private theorem box36640_10_gram50_run : box36640_10_gram48_right.bind (run row36640Orientation.signs 1 0xa265) = box36640_10_gram50_run0 :=
  box36640_10_gram50_run0_eq

private def box36640_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram50_run0 0 0 4 5 (125052086621489) false).map Grid.toRows)
private def box36640_10_gram50_left : Option (Grid 11) := box36640_10_gram50_leftRows.map Grid.ofRows
private theorem box36640_10_gram50_left_eq : splitChild? row36640Orientation.signs box36640_10_gram50_run0 0 0 4 5 (125052086621489) false = box36640_10_gram50_left := by decide +kernel

private def box36640_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram50_run0 0 0 4 5 (125052086621489) true).map Grid.toRows)
private def box36640_10_gram50_right : Option (Grid 11) := box36640_10_gram50_rightRows.map Grid.ofRows
private theorem box36640_10_gram50_right_eq : splitChild? row36640Orientation.signs box36640_10_gram50_run0 0 0 4 5 (125052086621489) true = box36640_10_gram50_right := by decide +kernel

private def box36640_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram50_left.bind (run row36640Orientation.signs 5 0x7194905182a686549154))).map Grid.toRows)
private def box36640_10_gram51_run0 : Option (Grid 11) := box36640_10_gram51_run0Rows.map Grid.ofRows
private theorem box36640_10_gram51_run0_eq : (box36640_10_gram50_left.bind (run row36640Orientation.signs 5 0x7194905182a686549154)) = box36640_10_gram51_run0 := by decide +kernel

private theorem box36640_10_gram51_run : box36640_10_gram50_left.bind (run row36640Orientation.signs 5 0x7194905182a686549154) = box36640_10_gram51_run0 :=
  box36640_10_gram51_run0_eq

private def box36640_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram51_run0 0 0 5 6 (58279758274315) false).map Grid.toRows)
private def box36640_10_gram51_left : Option (Grid 11) := box36640_10_gram51_leftRows.map Grid.ofRows
private theorem box36640_10_gram51_left_eq : splitChild? row36640Orientation.signs box36640_10_gram51_run0 0 0 5 6 (58279758274315) false = box36640_10_gram51_left := by decide +kernel

private def box36640_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram51_run0 0 0 5 6 (58279758274315) true).map Grid.toRows)
private def box36640_10_gram51_right : Option (Grid 11) := box36640_10_gram51_rightRows.map Grid.ofRows
private theorem box36640_10_gram51_right_eq : splitChild? row36640Orientation.signs box36640_10_gram51_run0 0 0 5 6 (58279758274315) true = box36640_10_gram51_right := by decide +kernel

private def box36640_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram51_left.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052504270a1a451405150213120321071a97496a16521656194a052a9519651a9657465a2654265a1657165619496549651))).map Grid.toRows)
private def box36640_10_gram52_run0 : Option (Grid 11) := box36640_10_gram52_run0Rows.map Grid.ofRows
private theorem box36640_10_gram52_run0_eq : (box36640_10_gram51_left.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052504270a1a451405150213120321071a97496a16521656194a052a9519651a9657465a2654265a1657165619496549651)) = box36640_10_gram52_run0 := by decide +kernel

private def box36640_10_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram52_run0.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052504270a1a451405150213120321071a97496a16521656194a052a9519651a965))).map Grid.toRows)
private def box36640_10_gram52_run8 : Option (Grid 11) := box36640_10_gram52_run8Rows.map Grid.ofRows
private theorem box36640_10_gram52_run8_eq : (box36640_10_gram52_run0.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052504270a1a451405150213120321071a97496a16521656194a052a9519651a965)) = box36640_10_gram52_run8 := by decide +kernel

private def box36640_10_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram52_run8.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052504270a1a451405150213120321071a9))).map Grid.toRows)
private def box36640_10_gram52_run16 : Option (Grid 11) := box36640_10_gram52_run16Rows.map Grid.ofRows
private theorem box36640_10_gram52_run16_eq : (box36640_10_gram52_run8.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052504270a1a451405150213120321071a9)) = box36640_10_gram52_run16 := by decide +kernel

private def box36640_10_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram52_run16.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052))).map Grid.toRows)
private def box36640_10_gram52_run24 : Option (Grid 11) := box36640_10_gram52_run24Rows.map Grid.ofRows
private theorem box36640_10_gram52_run24_eq : (box36640_10_gram52_run16.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052)) = box36640_10_gram52_run24 := by decide +kernel

private def box36640_10_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram52_run24.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a0))).map Grid.toRows)
private def box36640_10_gram52_run32 : Option (Grid 11) := box36640_10_gram52_run32Rows.map Grid.ofRows
private theorem box36640_10_gram52_run32_eq : (box36640_10_gram52_run24.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a0)) = box36640_10_gram52_run32 := by decide +kernel

private def box36640_10_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram52_run32.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a0324031203210))).map Grid.toRows)
private def box36640_10_gram52_run40 : Option (Grid 11) := box36640_10_gram52_run40Rows.map Grid.ofRows
private theorem box36640_10_gram52_run40_eq : (box36640_10_gram52_run32.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a0324031203210)) = box36640_10_gram52_run40 := by decide +kernel

private def box36640_10_gram52_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram52_run40.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342))).map Grid.toRows)
private def box36640_10_gram52_run48 : Option (Grid 11) := box36640_10_gram52_run48Rows.map Grid.ofRows
private theorem box36640_10_gram52_run48_eq : (box36640_10_gram52_run40.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342)) = box36640_10_gram52_run48 := by decide +kernel

private def box36640_10_gram52_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram52_run48.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a76182903290))).map Grid.toRows)
private def box36640_10_gram52_run56 : Option (Grid 11) := box36640_10_gram52_run56Rows.map Grid.ofRows
private theorem box36640_10_gram52_run56_eq : (box36640_10_gram52_run48.bind (run row36640Orientation.signs 8 0x9671965171a09120a098619480939073a0929842934290a1a76182903290)) = box36640_10_gram52_run56 := by decide +kernel

private def box36640_10_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram52_run56.bind (run row36640Orientation.signs 7 0x9671965171a09120a09861948093))).map Grid.toRows)
private def box36640_10_gram52_run64 : Option (Grid 11) := box36640_10_gram52_run64Rows.map Grid.ofRows
private theorem box36640_10_gram52_run64_eq : (box36640_10_gram52_run56.bind (run row36640Orientation.signs 7 0x9671965171a09120a09861948093)) = box36640_10_gram52_run64 := by decide +kernel

private theorem box36640_10_gram52_run : box36640_10_gram51_left.bind (run row36640Orientation.signs 71 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052504270a1a451405150213120321071a97496a16521656194a052a9519651a9657465a2654265a1657165619496549651) = box36640_10_gram52_run64 :=
  run_from_eq row36640Orientation.signs 8 63 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052504270a1a451405150213120321071a97496a16521656194a052a9519651a9657465a2654265a1657165619496549651 box36640_10_gram52_run0_eq (run_from_eq row36640Orientation.signs 8 55 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052504270a1a451405150213120321071a97496a16521656194a052a9519651a965 box36640_10_gram52_run8_eq (run_from_eq row36640Orientation.signs 8 47 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052504270a1a451405150213120321071a9 box36640_10_gram52_run16_eq (run_from_eq row36640Orientation.signs 8 39 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052 box36640_10_gram52_run24_eq (run_from_eq row36640Orientation.signs 8 31 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a0 box36640_10_gram52_run32_eq (run_from_eq row36640Orientation.signs 8 23 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a0324031203210 box36640_10_gram52_run40_eq (run_from_eq row36640Orientation.signs 8 15 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342 box36640_10_gram52_run48_eq (run_from_eq row36640Orientation.signs 8 7 0x9671965171a09120a098619480939073a0929842934290a1a76182903290 box36640_10_gram52_run56_eq (box36640_10_gram52_run64_eq))))))))

def box36640_10_gram52 : Tree 11 := .close 71 0x9671965171a09120a098619480939073a0929842934290a1a7618290329043a89387917661948793907380739342a04290a170a1a37171a032403120321071a943a89176a371a7619651405171a03120321042a6a4657194a062a0526052504270a1a451405150213120321071a97496a16521656194a052a9519651a9657465a2654265a1657165619496549651
private theorem box36640_10_gram52_checked : box36640_10_gram52.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram52_run (by decide +kernel)

private def box36640_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram51_right.bind (run row36640Orientation.signs 5 0x3210a265426571659651))).map Grid.toRows)
private def box36640_10_gram53_run0 : Option (Grid 11) := box36640_10_gram53_run0Rows.map Grid.ofRows
private theorem box36640_10_gram53_run0_eq : (box36640_10_gram51_right.bind (run row36640Orientation.signs 5 0x3210a265426571659651)) = box36640_10_gram53_run0 := by decide +kernel

private theorem box36640_10_gram53_run : box36640_10_gram51_right.bind (run row36640Orientation.signs 5 0x3210a265426571659651) = box36640_10_gram53_run0 :=
  box36640_10_gram53_run0_eq

private def box36640_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram53_run0 0 0 4 5 (112736392782354) false).map Grid.toRows)
private def box36640_10_gram53_left : Option (Grid 11) := box36640_10_gram53_leftRows.map Grid.ofRows
private theorem box36640_10_gram53_left_eq : splitChild? row36640Orientation.signs box36640_10_gram53_run0 0 0 4 5 (112736392782354) false = box36640_10_gram53_left := by decide +kernel

private def box36640_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram53_run0 0 0 4 5 (112736392782354) true).map Grid.toRows)
private def box36640_10_gram53_right : Option (Grid 11) := box36640_10_gram53_rightRows.map Grid.ofRows
private theorem box36640_10_gram53_right_eq : splitChild? row36640Orientation.signs box36640_10_gram53_run0 0 0 4 5 (112736392782354) true = box36640_10_gram53_right := by decide +kernel

private def box36640_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram53_left.bind (run row36640Orientation.signs 8 0x51949163639163713120321031a9a398329882a67196a965a1652165619498649654865492549154))).map Grid.toRows)
private def box36640_10_gram54_run0 : Option (Grid 11) := box36640_10_gram54_run0Rows.map Grid.ofRows
private theorem box36640_10_gram54_run0_eq : (box36640_10_gram53_left.bind (run row36640Orientation.signs 8 0x51949163639163713120321031a9a398329882a67196a965a1652165619498649654865492549154)) = box36640_10_gram54_run0 := by decide +kernel

private def box36640_10_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram54_run0.bind (run row36640Orientation.signs 8 0x51949163639163713120321031a9a398329882a67196a965))).map Grid.toRows)
private def box36640_10_gram54_run8 : Option (Grid 11) := box36640_10_gram54_run8Rows.map Grid.ofRows
private theorem box36640_10_gram54_run8_eq : (box36640_10_gram54_run0.bind (run row36640Orientation.signs 8 0x51949163639163713120321031a9a398329882a67196a965)) = box36640_10_gram54_run8 := by decide +kernel

private def box36640_10_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram54_run8.bind (run row36640Orientation.signs 4 0x5194916363916371))).map Grid.toRows)
private def box36640_10_gram54_run16 : Option (Grid 11) := box36640_10_gram54_run16Rows.map Grid.ofRows
private theorem box36640_10_gram54_run16_eq : (box36640_10_gram54_run8.bind (run row36640Orientation.signs 4 0x5194916363916371)) = box36640_10_gram54_run16 := by decide +kernel

private theorem box36640_10_gram54_run : box36640_10_gram53_left.bind (run row36640Orientation.signs 20 0x51949163639163713120321031a9a398329882a67196a965a1652165619498649654865492549154) = box36640_10_gram54_run16 :=
  run_from_eq row36640Orientation.signs 8 12 0x51949163639163713120321031a9a398329882a67196a965a1652165619498649654865492549154 box36640_10_gram54_run0_eq (run_from_eq row36640Orientation.signs 8 4 0x51949163639163713120321031a9a398329882a67196a965 box36640_10_gram54_run8_eq (box36640_10_gram54_run16_eq))

def box36640_10_gram54 : Tree 11 := .close 20 0x51949163639163713120321031a9a398329882a67196a965a1652165619498649654865492549154
private theorem box36640_10_gram54_checked : box36640_10_gram54.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram54_run (by decide +kernel)

private def box36640_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram53_right.bind (run row36640Orientation.signs 8 0x6391637131203298639782a6719621657194619498649654865492549154))).map Grid.toRows)
private def box36640_10_gram55_run0 : Option (Grid 11) := box36640_10_gram55_run0Rows.map Grid.ofRows
private theorem box36640_10_gram55_run0_eq : (box36640_10_gram53_right.bind (run row36640Orientation.signs 8 0x6391637131203298639782a6719621657194619498649654865492549154)) = box36640_10_gram55_run0 := by decide +kernel

private def box36640_10_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram55_run0.bind (run row36640Orientation.signs 7 0x6391637131203298639782a67196))).map Grid.toRows)
private def box36640_10_gram55_run8 : Option (Grid 11) := box36640_10_gram55_run8Rows.map Grid.ofRows
private theorem box36640_10_gram55_run8_eq : (box36640_10_gram55_run0.bind (run row36640Orientation.signs 7 0x6391637131203298639782a67196)) = box36640_10_gram55_run8 := by decide +kernel

private theorem box36640_10_gram55_run : box36640_10_gram53_right.bind (run row36640Orientation.signs 15 0x6391637131203298639782a6719621657194619498649654865492549154) = box36640_10_gram55_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x6391637131203298639782a6719621657194619498649654865492549154 box36640_10_gram55_run0_eq (box36640_10_gram55_run8_eq)

def box36640_10_gram55 : Tree 11 := .close 15 0x6391637131203298639782a6719621657194619498649654865492549154
private theorem box36640_10_gram55_checked : box36640_10_gram55.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram55_run (by decide +kernel)

def box36640_10_gram53 : Tree 11 := .split 5 0x3210a265426571659651 4 5 (112736392782354) box36640_10_gram54 box36640_10_gram55
private theorem box36640_10_gram53_checked : box36640_10_gram53.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram53_run box36640_10_gram53_left_eq box36640_10_gram53_right_eq box36640_10_gram54_checked box36640_10_gram55_checked

def box36640_10_gram51 : Tree 11 := .split 5 0x7194905182a686549154 5 6 (58279758274315) box36640_10_gram52 box36640_10_gram53
private theorem box36640_10_gram51_checked : box36640_10_gram51.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram51_run box36640_10_gram51_left_eq box36640_10_gram51_right_eq box36640_10_gram52_checked box36640_10_gram53_checked

private def box36640_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram50_right.bind (run row36640Orientation.signs 8 0x71949842405182a67465865482549154a052504290515041))).map Grid.toRows)
private def box36640_10_gram56_run0 : Option (Grid 11) := box36640_10_gram56_run0Rows.map Grid.ofRows
private theorem box36640_10_gram56_run0_eq : (box36640_10_gram50_right.bind (run row36640Orientation.signs 8 0x71949842405182a67465865482549154a052504290515041)) = box36640_10_gram56_run0 := by decide +kernel

private def box36640_10_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram56_run0.bind (run row36640Orientation.signs 4 0x71949842405182a6))).map Grid.toRows)
private def box36640_10_gram56_run8 : Option (Grid 11) := box36640_10_gram56_run8Rows.map Grid.ofRows
private theorem box36640_10_gram56_run8_eq : (box36640_10_gram56_run0.bind (run row36640Orientation.signs 4 0x71949842405182a6)) = box36640_10_gram56_run8 := by decide +kernel

private theorem box36640_10_gram56_run : box36640_10_gram50_right.bind (run row36640Orientation.signs 12 0x71949842405182a67465865482549154a052504290515041) = box36640_10_gram56_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x71949842405182a67465865482549154a052504290515041 box36640_10_gram56_run0_eq (box36640_10_gram56_run8_eq)

private def box36640_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram56_run8 0 0 5 6 (58279758274315) false).map Grid.toRows)
private def box36640_10_gram56_left : Option (Grid 11) := box36640_10_gram56_leftRows.map Grid.ofRows
private theorem box36640_10_gram56_left_eq : splitChild? row36640Orientation.signs box36640_10_gram56_run8 0 0 5 6 (58279758274315) false = box36640_10_gram56_left := by decide +kernel

private def box36640_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram56_run8 0 0 5 6 (58279758274315) true).map Grid.toRows)
private def box36640_10_gram56_right : Option (Grid 11) := box36640_10_gram56_rightRows.map Grid.ofRows
private theorem box36640_10_gram56_right_eq : splitChild? row36640Orientation.signs box36640_10_gram56_run8 0 0 5 6 (58279758274315) true = box36640_10_gram56_right := by decide +kernel

private def box36640_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram56_left.bind (run row36640Orientation.signs 8 0x20949254905490734263639243829362967163714051713031203210639750949073319293823240436553413120321043655341436570a15341312043103210a06231203210a265716521659651))).map Grid.toRows)
private def box36640_10_gram57_run0 : Option (Grid 11) := box36640_10_gram57_run0Rows.map Grid.ofRows
private theorem box36640_10_gram57_run0_eq : (box36640_10_gram56_left.bind (run row36640Orientation.signs 8 0x20949254905490734263639243829362967163714051713031203210639750949073319293823240436553413120321043655341436570a15341312043103210a06231203210a265716521659651)) = box36640_10_gram57_run0 := by decide +kernel

private def box36640_10_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram57_run0.bind (run row36640Orientation.signs 8 0x20949254905490734263639243829362967163714051713031203210639750949073319293823240436553413120321043655341436570a1534131204310))).map Grid.toRows)
private def box36640_10_gram57_run8 : Option (Grid 11) := box36640_10_gram57_run8Rows.map Grid.ofRows
private theorem box36640_10_gram57_run8_eq : (box36640_10_gram57_run0.bind (run row36640Orientation.signs 8 0x20949254905490734263639243829362967163714051713031203210639750949073319293823240436553413120321043655341436570a1534131204310)) = box36640_10_gram57_run8 := by decide +kernel

private def box36640_10_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram57_run8.bind (run row36640Orientation.signs 8 0x20949254905490734263639243829362967163714051713031203210639750949073319293823240436553413120))).map Grid.toRows)
private def box36640_10_gram57_run16 : Option (Grid 11) := box36640_10_gram57_run16Rows.map Grid.ofRows
private theorem box36640_10_gram57_run16_eq : (box36640_10_gram57_run8.bind (run row36640Orientation.signs 8 0x20949254905490734263639243829362967163714051713031203210639750949073319293823240436553413120)) = box36640_10_gram57_run16 := by decide +kernel

private def box36640_10_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram57_run16.bind (run row36640Orientation.signs 8 0x209492549054907342636392438293629671637140517130312032106397))).map Grid.toRows)
private def box36640_10_gram57_run24 : Option (Grid 11) := box36640_10_gram57_run24Rows.map Grid.ofRows
private theorem box36640_10_gram57_run24_eq : (box36640_10_gram57_run16.bind (run row36640Orientation.signs 8 0x209492549054907342636392438293629671637140517130312032106397)) = box36640_10_gram57_run24 := by decide +kernel

private def box36640_10_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram57_run24.bind (run row36640Orientation.signs 7 0x2094925490549073426363924382))).map Grid.toRows)
private def box36640_10_gram57_run32 : Option (Grid 11) := box36640_10_gram57_run32Rows.map Grid.ofRows
private theorem box36640_10_gram57_run32_eq : (box36640_10_gram57_run24.bind (run row36640Orientation.signs 7 0x2094925490549073426363924382)) = box36640_10_gram57_run32 := by decide +kernel

private theorem box36640_10_gram57_run : box36640_10_gram56_left.bind (run row36640Orientation.signs 39 0x20949254905490734263639243829362967163714051713031203210639750949073319293823240436553413120321043655341436570a15341312043103210a06231203210a265716521659651) = box36640_10_gram57_run32 :=
  run_from_eq row36640Orientation.signs 8 31 0x20949254905490734263639243829362967163714051713031203210639750949073319293823240436553413120321043655341436570a15341312043103210a06231203210a265716521659651 box36640_10_gram57_run0_eq (run_from_eq row36640Orientation.signs 8 23 0x20949254905490734263639243829362967163714051713031203210639750949073319293823240436553413120321043655341436570a1534131204310 box36640_10_gram57_run8_eq (run_from_eq row36640Orientation.signs 8 15 0x20949254905490734263639243829362967163714051713031203210639750949073319293823240436553413120 box36640_10_gram57_run16_eq (run_from_eq row36640Orientation.signs 8 7 0x209492549054907342636392438293629671637140517130312032106397 box36640_10_gram57_run24_eq (box36640_10_gram57_run32_eq))))

def box36640_10_gram57 : Tree 11 := .close 39 0x20949254905490734263639243829362967163714051713031203210639750949073319293823240436553413120321043655341436570a15341312043103210a06231203210a265716521659651
private theorem box36640_10_gram57_checked : box36640_10_gram57.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram57_run (by decide +kernel)

private def box36640_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram56_right.bind (run row36640Orientation.signs 8 0x92109054907370a19361312032103298938782a6a2657165216563848764965486549651))).map Grid.toRows)
private def box36640_10_gram58_run0 : Option (Grid 11) := box36640_10_gram58_run0Rows.map Grid.ofRows
private theorem box36640_10_gram58_run0_eq : (box36640_10_gram56_right.bind (run row36640Orientation.signs 8 0x92109054907370a19361312032103298938782a6a2657165216563848764965486549651)) = box36640_10_gram58_run0 := by decide +kernel

private def box36640_10_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram58_run0.bind (run row36640Orientation.signs 8 0x92109054907370a19361312032103298938782a6))).map Grid.toRows)
private def box36640_10_gram58_run8 : Option (Grid 11) := box36640_10_gram58_run8Rows.map Grid.ofRows
private theorem box36640_10_gram58_run8_eq : (box36640_10_gram58_run0.bind (run row36640Orientation.signs 8 0x92109054907370a19361312032103298938782a6)) = box36640_10_gram58_run8 := by decide +kernel

private def box36640_10_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram58_run8.bind (run row36640Orientation.signs 2 0x92109054))).map Grid.toRows)
private def box36640_10_gram58_run16 : Option (Grid 11) := box36640_10_gram58_run16Rows.map Grid.ofRows
private theorem box36640_10_gram58_run16_eq : (box36640_10_gram58_run8.bind (run row36640Orientation.signs 2 0x92109054)) = box36640_10_gram58_run16 := by decide +kernel

private theorem box36640_10_gram58_run : box36640_10_gram56_right.bind (run row36640Orientation.signs 18 0x92109054907370a19361312032103298938782a6a2657165216563848764965486549651) = box36640_10_gram58_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0x92109054907370a19361312032103298938782a6a2657165216563848764965486549651 box36640_10_gram58_run0_eq (run_from_eq row36640Orientation.signs 8 2 0x92109054907370a19361312032103298938782a6 box36640_10_gram58_run8_eq (box36640_10_gram58_run16_eq))

def box36640_10_gram58 : Tree 11 := .close 18 0x92109054907370a19361312032103298938782a6a2657165216563848764965486549651
private theorem box36640_10_gram58_checked : box36640_10_gram58.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram58_run (by decide +kernel)

def box36640_10_gram56 : Tree 11 := .split 12 0x71949842405182a67465865482549154a052504290515041 5 6 (58279758274315) box36640_10_gram57 box36640_10_gram58
private theorem box36640_10_gram56_checked : box36640_10_gram56.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram56_run box36640_10_gram56_left_eq box36640_10_gram56_right_eq box36640_10_gram57_checked box36640_10_gram58_checked

def box36640_10_gram50 : Tree 11 := .split 1 0xa265 4 5 (125052086621489) box36640_10_gram51 box36640_10_gram56
private theorem box36640_10_gram50_checked : box36640_10_gram50.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram48_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram50_run box36640_10_gram50_left_eq box36640_10_gram50_right_eq box36640_10_gram51_checked box36640_10_gram56_checked

def box36640_10_gram48 : Tree 11 := .split 1 0x9154 5 6 (39484888259589) box36640_10_gram49 box36640_10_gram50
private theorem box36640_10_gram48_checked : box36640_10_gram48.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram47_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram48_run box36640_10_gram48_left_eq box36640_10_gram48_right_eq box36640_10_gram49_checked box36640_10_gram50_checked

private def box36640_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram47_right.bind (run row36640Orientation.signs 8 0x4130432031203298938792858764984285424051504174a682a686a482545042a4514051))).map Grid.toRows)
private def box36640_10_gram59_run0 : Option (Grid 11) := box36640_10_gram59_run0Rows.map Grid.ofRows
private theorem box36640_10_gram59_run0_eq : (box36640_10_gram47_right.bind (run row36640Orientation.signs 8 0x4130432031203298938792858764984285424051504174a682a686a482545042a4514051)) = box36640_10_gram59_run0 := by decide +kernel

private def box36640_10_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram59_run0.bind (run row36640Orientation.signs 8 0x4130432031203298938792858764984285424051))).map Grid.toRows)
private def box36640_10_gram59_run8 : Option (Grid 11) := box36640_10_gram59_run8Rows.map Grid.ofRows
private theorem box36640_10_gram59_run8_eq : (box36640_10_gram59_run0.bind (run row36640Orientation.signs 8 0x4130432031203298938792858764984285424051)) = box36640_10_gram59_run8 := by decide +kernel

private def box36640_10_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram59_run8.bind (run row36640Orientation.signs 2 0x41304320))).map Grid.toRows)
private def box36640_10_gram59_run16 : Option (Grid 11) := box36640_10_gram59_run16Rows.map Grid.ofRows
private theorem box36640_10_gram59_run16_eq : (box36640_10_gram59_run8.bind (run row36640Orientation.signs 2 0x41304320)) = box36640_10_gram59_run16 := by decide +kernel

private theorem box36640_10_gram59_run : box36640_10_gram47_right.bind (run row36640Orientation.signs 18 0x4130432031203298938792858764984285424051504174a682a686a482545042a4514051) = box36640_10_gram59_run16 :=
  run_from_eq row36640Orientation.signs 8 10 0x4130432031203298938792858764984285424051504174a682a686a482545042a4514051 box36640_10_gram59_run0_eq (run_from_eq row36640Orientation.signs 8 2 0x4130432031203298938792858764984285424051 box36640_10_gram59_run8_eq (box36640_10_gram59_run16_eq))

def box36640_10_gram59 : Tree 11 := .close 18 0x4130432031203298938792858764984285424051504174a682a686a482545042a4514051
private theorem box36640_10_gram59_checked : box36640_10_gram59.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram59_run (by decide +kernel)

def box36640_10_gram47 : Tree 11 := .split 4 0x3120321021a6a265 4 5 (149683474299759) box36640_10_gram48 box36640_10_gram59
private theorem box36640_10_gram47_checked : box36640_10_gram47.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram47_run box36640_10_gram47_left_eq box36640_10_gram47_right_eq box36640_10_gram48_checked box36640_10_gram59_checked

private def box36640_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram46_right.bind (run row36640Orientation.signs 1 0x5461))).map Grid.toRows)
private def box36640_10_gram60_run0 : Option (Grid 11) := box36640_10_gram60_run0Rows.map Grid.ofRows
private theorem box36640_10_gram60_run0_eq : (box36640_10_gram46_right.bind (run row36640Orientation.signs 1 0x5461)) = box36640_10_gram60_run0 := by decide +kernel

private theorem box36640_10_gram60_run : box36640_10_gram46_right.bind (run row36640Orientation.signs 1 0x5461) = box36640_10_gram60_run0 :=
  box36640_10_gram60_run0_eq

private def box36640_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram60_run0 0 0 5 6 (114664368318493) false).map Grid.toRows)
private def box36640_10_gram60_left : Option (Grid 11) := box36640_10_gram60_leftRows.map Grid.ofRows
private theorem box36640_10_gram60_left_eq : splitChild? row36640Orientation.signs box36640_10_gram60_run0 0 0 5 6 (114664368318493) false = box36640_10_gram60_left := by decide +kernel

private def box36640_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram60_run0 0 0 5 6 (114664368318493) true).map Grid.toRows)
private def box36640_10_gram60_right : Option (Grid 11) := box36640_10_gram60_rightRows.map Grid.ofRows
private theorem box36640_10_gram60_right_eq : splitChild? row36640Orientation.signs box36640_10_gram60_run0 0 0 5 6 (114664368318493) true = box36640_10_gram60_right := by decide +kernel

private def box36640_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram60_left.bind (run row36640Orientation.signs 5 0x3210216521a67465a265))).map Grid.toRows)
private def box36640_10_gram61_run0 : Option (Grid 11) := box36640_10_gram61_run0Rows.map Grid.ofRows
private theorem box36640_10_gram61_run0_eq : (box36640_10_gram60_left.bind (run row36640Orientation.signs 5 0x3210216521a67465a265)) = box36640_10_gram61_run0 := by decide +kernel

private theorem box36640_10_gram61_run : box36640_10_gram60_left.bind (run row36640Orientation.signs 5 0x3210216521a67465a265) = box36640_10_gram61_run0 :=
  box36640_10_gram61_run0_eq

private def box36640_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram61_run0 0 0 4 5 (135732429166806) false).map Grid.toRows)
private def box36640_10_gram61_left : Option (Grid 11) := box36640_10_gram61_leftRows.map Grid.ofRows
private theorem box36640_10_gram61_left_eq : splitChild? row36640Orientation.signs box36640_10_gram61_run0 0 0 4 5 (135732429166806) false = box36640_10_gram61_left := by decide +kernel

private def box36640_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram61_run0 0 0 4 5 (135732429166806) true).map Grid.toRows)
private def box36640_10_gram61_right : Option (Grid 11) := box36640_10_gram61_rightRows.map Grid.ofRows
private theorem box36640_10_gram61_right_eq : splitChild? row36640Orientation.signs box36640_10_gram61_run0 0 0 4 5 (135732429166806) true = box36640_10_gram61_right := by decide +kernel

private def box36640_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram61_left.bind (run row36640Orientation.signs 8 0x319663719361635453414365534143655341436553414365534143655341436553414365534143a8a37131203298a4879387729471948764718331203298938782a681a6746587649654865482549154))).map Grid.toRows)
private def box36640_10_gram62_run0 : Option (Grid 11) := box36640_10_gram62_run0Rows.map Grid.ofRows
private theorem box36640_10_gram62_run0_eq : (box36640_10_gram61_left.bind (run row36640Orientation.signs 8 0x319663719361635453414365534143655341436553414365534143655341436553414365534143a8a37131203298a4879387729471948764718331203298938782a681a6746587649654865482549154)) = box36640_10_gram62_run0 := by decide +kernel

private def box36640_10_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram62_run0.bind (run row36640Orientation.signs 8 0x319663719361635453414365534143655341436553414365534143655341436553414365534143a8a37131203298a48793877294719487647183312032989387))).map Grid.toRows)
private def box36640_10_gram62_run8 : Option (Grid 11) := box36640_10_gram62_run8Rows.map Grid.ofRows
private theorem box36640_10_gram62_run8_eq : (box36640_10_gram62_run0.bind (run row36640Orientation.signs 8 0x319663719361635453414365534143655341436553414365534143655341436553414365534143a8a37131203298a48793877294719487647183312032989387)) = box36640_10_gram62_run8 := by decide +kernel

private def box36640_10_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram62_run8.bind (run row36640Orientation.signs 8 0x319663719361635453414365534143655341436553414365534143655341436553414365534143a8a37131203298a487))).map Grid.toRows)
private def box36640_10_gram62_run16 : Option (Grid 11) := box36640_10_gram62_run16Rows.map Grid.ofRows
private theorem box36640_10_gram62_run16_eq : (box36640_10_gram62_run8.bind (run row36640Orientation.signs 8 0x319663719361635453414365534143655341436553414365534143655341436553414365534143a8a37131203298a487)) = box36640_10_gram62_run16 := by decide +kernel

private def box36640_10_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram62_run16.bind (run row36640Orientation.signs 8 0x3196637193616354534143655341436553414365534143655341436553414365))).map Grid.toRows)
private def box36640_10_gram62_run24 : Option (Grid 11) := box36640_10_gram62_run24Rows.map Grid.ofRows
private theorem box36640_10_gram62_run24_eq : (box36640_10_gram62_run16.bind (run row36640Orientation.signs 8 0x3196637193616354534143655341436553414365534143655341436553414365)) = box36640_10_gram62_run24 := by decide +kernel

private def box36640_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram62_run24.bind (run row36640Orientation.signs 8 0x31966371936163545341436553414365))).map Grid.toRows)
private def box36640_10_gram62_run32 : Option (Grid 11) := box36640_10_gram62_run32Rows.map Grid.ofRows
private theorem box36640_10_gram62_run32_eq : (box36640_10_gram62_run24.bind (run row36640Orientation.signs 8 0x31966371936163545341436553414365)) = box36640_10_gram62_run32 := by decide +kernel

private theorem box36640_10_gram62_run : box36640_10_gram61_left.bind (run row36640Orientation.signs 40 0x319663719361635453414365534143655341436553414365534143655341436553414365534143a8a37131203298a4879387729471948764718331203298938782a681a6746587649654865482549154) = box36640_10_gram62_run32 :=
  run_from_eq row36640Orientation.signs 8 32 0x319663719361635453414365534143655341436553414365534143655341436553414365534143a8a37131203298a4879387729471948764718331203298938782a681a6746587649654865482549154 box36640_10_gram62_run0_eq (run_from_eq row36640Orientation.signs 8 24 0x319663719361635453414365534143655341436553414365534143655341436553414365534143a8a37131203298a48793877294719487647183312032989387 box36640_10_gram62_run8_eq (run_from_eq row36640Orientation.signs 8 16 0x319663719361635453414365534143655341436553414365534143655341436553414365534143a8a37131203298a487 box36640_10_gram62_run16_eq (run_from_eq row36640Orientation.signs 8 8 0x3196637193616354534143655341436553414365534143655341436553414365 box36640_10_gram62_run24_eq (box36640_10_gram62_run32_eq))))

private def box36640_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram62_run32 0 0 5 6 (95869498303767) false).map Grid.toRows)
private def box36640_10_gram62_left : Option (Grid 11) := box36640_10_gram62_leftRows.map Grid.ofRows
private theorem box36640_10_gram62_left_eq : splitChild? row36640Orientation.signs box36640_10_gram62_run32 0 0 5 6 (95869498303767) false = box36640_10_gram62_left := by decide +kernel

private def box36640_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_10_gram62_run32 0 0 5 6 (95869498303767) true).map Grid.toRows)
private def box36640_10_gram62_right : Option (Grid 11) := box36640_10_gram62_rightRows.map Grid.ofRows
private theorem box36640_10_gram62_right_eq : splitChild? row36640Orientation.signs box36640_10_gram62_run32 0 0 5 6 (95869498303767) true = box36640_10_gram62_right := by decide +kernel

private def box36640_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram62_left.bind (run row36640Orientation.signs 8 0x51949154546391636143439243826391637153419631312032103298938782a63196a2652165879382734382963293613210))).map Grid.toRows)
private def box36640_10_gram63_run0 : Option (Grid 11) := box36640_10_gram63_run0Rows.map Grid.ofRows
private theorem box36640_10_gram63_run0_eq : (box36640_10_gram62_left.bind (run row36640Orientation.signs 8 0x51949154546391636143439243826391637153419631312032103298938782a63196a2652165879382734382963293613210)) = box36640_10_gram63_run0 := by decide +kernel

private def box36640_10_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram63_run0.bind (run row36640Orientation.signs 8 0x51949154546391636143439243826391637153419631312032103298938782a63196))).map Grid.toRows)
private def box36640_10_gram63_run8 : Option (Grid 11) := box36640_10_gram63_run8Rows.map Grid.ofRows
private theorem box36640_10_gram63_run8_eq : (box36640_10_gram63_run0.bind (run row36640Orientation.signs 8 0x51949154546391636143439243826391637153419631312032103298938782a63196)) = box36640_10_gram63_run8 := by decide +kernel

private def box36640_10_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram63_run8.bind (run row36640Orientation.signs 8 0x519491545463916361434392438263916371))).map Grid.toRows)
private def box36640_10_gram63_run16 : Option (Grid 11) := box36640_10_gram63_run16Rows.map Grid.ofRows
private theorem box36640_10_gram63_run16_eq : (box36640_10_gram63_run8.bind (run row36640Orientation.signs 8 0x519491545463916361434392438263916371)) = box36640_10_gram63_run16 := by decide +kernel

private def box36640_10_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram63_run16.bind (run row36640Orientation.signs 1 0x5194))).map Grid.toRows)
private def box36640_10_gram63_run24 : Option (Grid 11) := box36640_10_gram63_run24Rows.map Grid.ofRows
private theorem box36640_10_gram63_run24_eq : (box36640_10_gram63_run16.bind (run row36640Orientation.signs 1 0x5194)) = box36640_10_gram63_run24 := by decide +kernel

private theorem box36640_10_gram63_run : box36640_10_gram62_left.bind (run row36640Orientation.signs 25 0x51949154546391636143439243826391637153419631312032103298938782a63196a2652165879382734382963293613210) = box36640_10_gram63_run24 :=
  run_from_eq row36640Orientation.signs 8 17 0x51949154546391636143439243826391637153419631312032103298938782a63196a2652165879382734382963293613210 box36640_10_gram63_run0_eq (run_from_eq row36640Orientation.signs 8 9 0x51949154546391636143439243826391637153419631312032103298938782a63196 box36640_10_gram63_run8_eq (run_from_eq row36640Orientation.signs 8 1 0x519491545463916361434392438263916371 box36640_10_gram63_run16_eq (box36640_10_gram63_run24_eq)))

def box36640_10_gram63 : Tree 11 := .close 25 0x51949154546391636143439243826391637153419631312032103298938782a63196a2652165879382734382963293613210
private theorem box36640_10_gram63_checked : box36640_10_gram63.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box36640_10_gram63_run (by decide +kernel)

private def box36640_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram62_right.bind (run row36640Orientation.signs 8 0x2130329882a63196a26521659654635453623210))).map Grid.toRows)
private def box36640_10_gram64_run0 : Option (Grid 11) := box36640_10_gram64_run0Rows.map Grid.ofRows
private theorem box36640_10_gram64_run0_eq : (box36640_10_gram62_right.bind (run row36640Orientation.signs 8 0x2130329882a63196a26521659654635453623210)) = box36640_10_gram64_run0 := by decide +kernel

private def box36640_10_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram64_run0.bind (run row36640Orientation.signs 2 0x21303298))).map Grid.toRows)
private def box36640_10_gram64_run8 : Option (Grid 11) := box36640_10_gram64_run8Rows.map Grid.ofRows
private theorem box36640_10_gram64_run8_eq : (box36640_10_gram64_run0.bind (run row36640Orientation.signs 2 0x21303298)) = box36640_10_gram64_run8 := by decide +kernel

private theorem box36640_10_gram64_run : box36640_10_gram62_right.bind (run row36640Orientation.signs 10 0x2130329882a63196a26521659654635453623210) = box36640_10_gram64_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x2130329882a63196a26521659654635453623210 box36640_10_gram64_run0_eq (box36640_10_gram64_run8_eq)

def box36640_10_gram64 : Tree 11 := .close 10 0x2130329882a63196a26521659654635453623210
private theorem box36640_10_gram64_checked : box36640_10_gram64.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram64_run (by decide +kernel)

def box36640_10_gram62 : Tree 11 := .split 40 0x319663719361635453414365534143655341436553414365534143655341436553414365534143a8a37131203298a4879387729471948764718331203298938782a681a6746587649654865482549154 5 6 (95869498303767) box36640_10_gram63 box36640_10_gram64
private theorem box36640_10_gram62_checked : box36640_10_gram62.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram61_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram62_run box36640_10_gram62_left_eq box36640_10_gram62_right_eq box36640_10_gram63_checked box36640_10_gram64_checked

private def box36640_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram61_right.bind (run row36640Orientation.signs 3 0x847674658654))).map Grid.toRows)
private def box36640_10_gram65_run0 : Option (Grid 11) := box36640_10_gram65_run0Rows.map Grid.ofRows
private theorem box36640_10_gram65_run0_eq : (box36640_10_gram61_right.bind (run row36640Orientation.signs 3 0x847674658654)) = box36640_10_gram65_run0 := by decide +kernel

private theorem box36640_10_gram65_run : box36640_10_gram61_right.bind (run row36640Orientation.signs 3 0x847674658654) = box36640_10_gram65_run0 :=
  box36640_10_gram65_run0_eq

def box36640_10_gram65 : Tree 11 := .close 3 0x847674658654
private theorem box36640_10_gram65_checked : box36640_10_gram65.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram65_run (by decide +kernel)

def box36640_10_gram61 : Tree 11 := .split 5 0x3210216521a67465a265 4 5 (135732429166806) box36640_10_gram62 box36640_10_gram65
private theorem box36640_10_gram61_checked : box36640_10_gram61.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram60_left = true :=
  Tree.checkToFrom_split_eq box36640_10_gram61_run box36640_10_gram61_left_eq box36640_10_gram61_right_eq box36640_10_gram62_checked box36640_10_gram65_checked

private def box36640_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_10_gram60_right.bind (run row36640Orientation.signs 3 0x847674658654))).map Grid.toRows)
private def box36640_10_gram66_run0 : Option (Grid 11) := box36640_10_gram66_run0Rows.map Grid.ofRows
private theorem box36640_10_gram66_run0_eq : (box36640_10_gram60_right.bind (run row36640Orientation.signs 3 0x847674658654)) = box36640_10_gram66_run0 := by decide +kernel

private theorem box36640_10_gram66_run : box36640_10_gram60_right.bind (run row36640Orientation.signs 3 0x847674658654) = box36640_10_gram66_run0 :=
  box36640_10_gram66_run0_eq

def box36640_10_gram66 : Tree 11 := .close 3 0x847674658654
private theorem box36640_10_gram66_checked : box36640_10_gram66.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box36640_10_gram66_run (by decide +kernel)

def box36640_10_gram60 : Tree 11 := .split 1 0x5461 5 6 (114664368318493) box36640_10_gram61 box36640_10_gram66
private theorem box36640_10_gram60_checked : box36640_10_gram60.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram60_run box36640_10_gram60_left_eq box36640_10_gram60_right_eq box36640_10_gram61_checked box36640_10_gram66_checked

def box36640_10_gram46 : Tree 11 := .split 1 0x5042 5 6 (77074628289041) box36640_10_gram47 box36640_10_gram60
private theorem box36640_10_gram46_checked : box36640_10_gram46.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box36640_10_gram46_run box36640_10_gram46_left_eq box36640_10_gram46_right_eq box36640_10_gram47_checked box36640_10_gram60_checked

def box36640_10_gram0 : Tree 11 := .split 2 0x93878793 4 5 (100420698943219) box36640_10_gram1 box36640_10_gram46
private theorem box36640_10_gram0_checked : box36640_10_gram0.checkToFrom row36640Orientation.signs (fun _ => false) box36640_10_start = true :=
  Tree.checkToFrom_split_eq box36640_10_gram0_run box36640_10_gram0_left_eq box36640_10_gram0_right_eq box36640_10_gram1_checked box36640_10_gram46_checked

def box36640_10 : CoherenceTree 11 := .box box36640_10_gram0

theorem box36640_10_checked : box36640_10.withAngles row36640Pattern row36640Orientation.signs row36640Cuts
    (fun _ _ => false) (198516384590305, 198946249656300) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36640Pattern) (s := row36640Orientation.signs) (cuts := row36640Cuts)
    (finish := (fun _ _ => false)) (b := (198516384590305, 198946249656300)) (t := box36640_10_gram0)
    box36640_10_start_eq box36640_10_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
