module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12286 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12286_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12286Pattern row12286Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12286_4_start : Option (Grid 12) := box12286_4_startRows.map Grid.ofRows
private theorem box12286_4_start_eq : (some (angleStart row12286Pattern row12286Cuts (205265626766245, 205635062673177))) = box12286_4_start := by decide +kernel

private def box12286_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_4_start.bind (run row12286Orientation.signs 14 0x213032102130321021303210213032102130b0623260b2a565826082))).map Grid.toRows)
private def box12286_4_gram0_run0 : Option (Grid 12) := box12286_4_gram0_run0Rows.map Grid.ofRows
private theorem box12286_4_gram0_run0_eq : (box12286_4_start.bind (run row12286Orientation.signs 14 0x213032102130321021303210213032102130b0623260b2a565826082)) = box12286_4_gram0_run0 := by decide +kernel

private theorem box12286_4_gram0_run : box12286_4_start.bind (run row12286Orientation.signs 14 0x213032102130321021303210213032102130b0623260b2a565826082) = box12286_4_gram0_run0 :=
  box12286_4_gram0_run0_eq

private def box12286_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_4_gram0_run0 0 0 6 11 (-111770001300544) false).map Grid.toRows)
private def box12286_4_gram0_left : Option (Grid 12) := box12286_4_gram0_leftRows.map Grid.ofRows
private theorem box12286_4_gram0_left_eq : splitChild? row12286Orientation.signs box12286_4_gram0_run0 0 0 6 11 (-111770001300544) false = box12286_4_gram0_left := by decide +kernel

private def box12286_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_4_gram0_run0 0 0 6 11 (-111770001300544) true).map Grid.toRows)
private def box12286_4_gram0_right : Option (Grid 12) := box12286_4_gram0_rightRows.map Grid.ofRows
private theorem box12286_4_gram0_right_eq : splitChild? row12286Orientation.signs box12286_4_gram0_run0 0 0 6 11 (-111770001300544) true = box12286_4_gram0_right := by decide +kernel

private def box12286_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_4_gram0_left.bind (run row12286Orientation.signs 21 0x402161a4a14242515142425151424251514242515142512042965086926564ba65b964b9613063203210))).map Grid.toRows)
private def box12286_4_gram1_run0 : Option (Grid 12) := box12286_4_gram1_run0Rows.map Grid.ofRows
private theorem box12286_4_gram1_run0_eq : (box12286_4_gram0_left.bind (run row12286Orientation.signs 21 0x402161a4a14242515142425151424251514242515142512042965086926564ba65b964b9613063203210)) = box12286_4_gram1_run0 := by decide +kernel

private theorem box12286_4_gram1_run : box12286_4_gram0_left.bind (run row12286Orientation.signs 21 0x402161a4a14242515142425151424251514242515142512042965086926564ba65b964b9613063203210) = box12286_4_gram1_run0 :=
  box12286_4_gram1_run0_eq

private def box12286_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_4_gram1_run0 0 0 5 6 (92942803963021) false).map Grid.toRows)
private def box12286_4_gram1_left : Option (Grid 12) := box12286_4_gram1_leftRows.map Grid.ofRows
private theorem box12286_4_gram1_left_eq : splitChild? row12286Orientation.signs box12286_4_gram1_run0 0 0 5 6 (92942803963021) false = box12286_4_gram1_left := by decide +kernel

private def box12286_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_4_gram1_run0 0 0 5 6 (92942803963021) true).map Grid.toRows)
private def box12286_4_gram1_right : Option (Grid 12) := box12286_4_gram1_rightRows.map Grid.ofRows
private theorem box12286_4_gram1_right_eq : splitChild? row12286Orientation.signs box12286_4_gram1_run0 0 0 5 6 (92942803963021) true = box12286_4_gram1_right := by decide +kernel

private def box12286_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_4_gram1_left.bind (run row12286Orientation.signs 14 0x61546453514242514321512043104296538650866495926540655360))).map Grid.toRows)
private def box12286_4_gram2_run0 : Option (Grid 12) := box12286_4_gram2_run0Rows.map Grid.ofRows
private theorem box12286_4_gram2_run0_eq : (box12286_4_gram1_left.bind (run row12286Orientation.signs 14 0x61546453514242514321512043104296538650866495926540655360)) = box12286_4_gram2_run0 := by decide +kernel

private theorem box12286_4_gram2_run : box12286_4_gram1_left.bind (run row12286Orientation.signs 14 0x61546453514242514321512043104296538650866495926540655360) = box12286_4_gram2_run0 :=
  box12286_4_gram2_run0_eq

def box12286_4_gram2 : Tree 12 := .close 14 0x61546453514242514321512043104296538650866495926540655360
private theorem box12286_4_gram2_checked : box12286_4_gram2.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box12286_4_gram2_run (by decide +kernel)

private def box12286_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_4_gram1_right.bind (run row12286Orientation.signs 21 0xb1a6b176b685b1656194b154b4a264529152a142514242512130512042963286508686958295b2659265))).map Grid.toRows)
private def box12286_4_gram3_run0 : Option (Grid 12) := box12286_4_gram3_run0Rows.map Grid.ofRows
private theorem box12286_4_gram3_run0_eq : (box12286_4_gram1_right.bind (run row12286Orientation.signs 21 0xb1a6b176b685b1656194b154b4a264529152a142514242512130512042963286508686958295b2659265)) = box12286_4_gram3_run0 := by decide +kernel

private theorem box12286_4_gram3_run : box12286_4_gram1_right.bind (run row12286Orientation.signs 21 0xb1a6b176b685b1656194b154b4a264529152a142514242512130512042963286508686958295b2659265) = box12286_4_gram3_run0 :=
  box12286_4_gram3_run0_eq

def box12286_4_gram3 : Tree 12 := .close 21 0xb1a6b176b685b1656194b154b4a264529152a142514242512130512042963286508686958295b2659265
private theorem box12286_4_gram3_checked : box12286_4_gram3.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12286_4_gram3_run (by decide +kernel)

def box12286_4_gram1 : Tree 12 := .split 21 0x402161a4a14242515142425151424251514242515142512042965086926564ba65b964b9613063203210 5 6 (92942803963021) box12286_4_gram2 box12286_4_gram3
private theorem box12286_4_gram1_checked : box12286_4_gram1.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12286_4_gram1_run box12286_4_gram1_left_eq box12286_4_gram1_right_eq box12286_4_gram2_checked box12286_4_gram3_checked

private def box12286_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_4_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210))).map Grid.toRows)
private def box12286_4_gram4_run0 : Option (Grid 12) := box12286_4_gram4_run0Rows.map Grid.ofRows
private theorem box12286_4_gram4_run0_eq : (box12286_4_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210)) = box12286_4_gram4_run0 := by decide +kernel

private theorem box12286_4_gram4_run : box12286_4_gram0_right.bind (run row12286Orientation.signs 3 0x613063203210) = box12286_4_gram4_run0 :=
  box12286_4_gram4_run0_eq

private def box12286_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_4_gram4_run0 0 0 5 6 (126825762067798) false).map Grid.toRows)
private def box12286_4_gram4_left : Option (Grid 12) := box12286_4_gram4_leftRows.map Grid.ofRows
private theorem box12286_4_gram4_left_eq : splitChild? row12286Orientation.signs box12286_4_gram4_run0 0 0 5 6 (126825762067798) false = box12286_4_gram4_left := by decide +kernel

private def box12286_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_4_gram4_run0 0 0 5 6 (126825762067798) true).map Grid.toRows)
private def box12286_4_gram4_right : Option (Grid 12) := box12286_4_gram4_rightRows.map Grid.ofRows
private theorem box12286_4_gram4_right_eq : splitChild? row12286Orientation.signs box12286_4_gram4_run0 0 0 5 6 (126825762067798) true = box12286_4_gram4_right := by decide +kernel

private def box12286_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_4_gram4_left.bind (run row12286Orientation.signs 3 0x508664959265))).map Grid.toRows)
private def box12286_4_gram5_run0 : Option (Grid 12) := box12286_4_gram5_run0Rows.map Grid.ofRows
private theorem box12286_4_gram5_run0_eq : (box12286_4_gram4_left.bind (run row12286Orientation.signs 3 0x508664959265)) = box12286_4_gram5_run0 := by decide +kernel

private theorem box12286_4_gram5_run : box12286_4_gram4_left.bind (run row12286Orientation.signs 3 0x508664959265) = box12286_4_gram5_run0 :=
  box12286_4_gram5_run0_eq

private def box12286_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_4_gram5_run0 0 0 6 11 (-64837470614227) false).map Grid.toRows)
private def box12286_4_gram5_left : Option (Grid 12) := box12286_4_gram5_leftRows.map Grid.ofRows
private theorem box12286_4_gram5_left_eq : splitChild? row12286Orientation.signs box12286_4_gram5_run0 0 0 6 11 (-64837470614227) false = box12286_4_gram5_left := by decide +kernel

private def box12286_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_4_gram5_run0 0 0 6 11 (-64837470614227) true).map Grid.toRows)
private def box12286_4_gram5_right : Option (Grid 12) := box12286_4_gram5_rightRows.map Grid.ofRows
private theorem box12286_4_gram5_right_eq : splitChild? row12286Orientation.signs box12286_4_gram5_run0 0 0 6 11 (-64837470614227) true = box12286_4_gram5_right := by decide +kernel

private theorem box12286_4_gram6_run : box12286_4_gram5_left.bind (run row12286Orientation.signs 0 0x0) = box12286_4_gram5_left :=
  run_from_zero row12286Orientation.signs 0 box12286_4_gram5_left

private def box12286_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_4_gram5_left 0 0 5 6 (87421111765109) false).map Grid.toRows)
private def box12286_4_gram6_left : Option (Grid 12) := box12286_4_gram6_leftRows.map Grid.ofRows
private theorem box12286_4_gram6_left_eq : splitChild? row12286Orientation.signs box12286_4_gram5_left 0 0 5 6 (87421111765109) false = box12286_4_gram6_left := by decide +kernel

private def box12286_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_4_gram5_left 0 0 5 6 (87421111765109) true).map Grid.toRows)
private def box12286_4_gram6_right : Option (Grid 12) := box12286_4_gram6_rightRows.map Grid.ofRows
private theorem box12286_4_gram6_right_eq : splitChild? row12286Orientation.signs box12286_4_gram5_left 0 0 5 6 (87421111765109) true = box12286_4_gram6_right := by decide +kernel

private def box12286_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_4_gram6_left.bind (run row12286Orientation.signs 28 0x6054504264514251654140314321613063204310436540656194658260825082915251424031512042965386508686956495829592655360))).map Grid.toRows)
private def box12286_4_gram7_run0 : Option (Grid 12) := box12286_4_gram7_run0Rows.map Grid.ofRows
private theorem box12286_4_gram7_run0_eq : (box12286_4_gram6_left.bind (run row12286Orientation.signs 28 0x6054504264514251654140314321613063204310436540656194658260825082915251424031512042965386508686956495829592655360)) = box12286_4_gram7_run0 := by decide +kernel

private theorem box12286_4_gram7_run : box12286_4_gram6_left.bind (run row12286Orientation.signs 28 0x6054504264514251654140314321613063204310436540656194658260825082915251424031512042965386508686956495829592655360) = box12286_4_gram7_run0 :=
  box12286_4_gram7_run0_eq

def box12286_4_gram7 : Tree 12 := .close 28 0x6054504264514251654140314321613063204310436540656194658260825082915251424031512042965386508686956495829592655360
private theorem box12286_4_gram7_checked : box12286_4_gram7.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box12286_4_gram7_run (by decide +kernel)

private def box12286_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_4_gram6_right.bind (run row12286Orientation.signs 15 0x863232866395938553626320321060822130538632868695829592655360))).map Grid.toRows)
private def box12286_4_gram8_run0 : Option (Grid 12) := box12286_4_gram8_run0Rows.map Grid.ofRows
private theorem box12286_4_gram8_run0_eq : (box12286_4_gram6_right.bind (run row12286Orientation.signs 15 0x863232866395938553626320321060822130538632868695829592655360)) = box12286_4_gram8_run0 := by decide +kernel

private theorem box12286_4_gram8_run : box12286_4_gram6_right.bind (run row12286Orientation.signs 15 0x863232866395938553626320321060822130538632868695829592655360) = box12286_4_gram8_run0 :=
  box12286_4_gram8_run0_eq

def box12286_4_gram8 : Tree 12 := .close 15 0x863232866395938553626320321060822130538632868695829592655360
private theorem box12286_4_gram8_checked : box12286_4_gram8.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box12286_4_gram8_run (by decide +kernel)

def box12286_4_gram6 : Tree 12 := .split 0 0x0 5 6 (87421111765109) box12286_4_gram7 box12286_4_gram8
private theorem box12286_4_gram6_checked : box12286_4_gram6.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box12286_4_gram6_run box12286_4_gram6_left_eq box12286_4_gram6_right_eq box12286_4_gram7_checked box12286_4_gram8_checked

private def box12286_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_4_gram5_right.bind (run row12286Orientation.signs 14 0xa19691a461a4a19491b2a132b120a9b7a3b7a7b6b296b086b376b176))).map Grid.toRows)
private def box12286_4_gram9_run0 : Option (Grid 12) := box12286_4_gram9_run0Rows.map Grid.ofRows
private theorem box12286_4_gram9_run0_eq : (box12286_4_gram5_right.bind (run row12286Orientation.signs 14 0xa19691a461a4a19491b2a132b120a9b7a3b7a7b6b296b086b376b176)) = box12286_4_gram9_run0 := by decide +kernel

private theorem box12286_4_gram9_run : box12286_4_gram5_right.bind (run row12286Orientation.signs 14 0xa19691a461a4a19491b2a132b120a9b7a3b7a7b6b296b086b376b176) = box12286_4_gram9_run0 :=
  box12286_4_gram9_run0_eq

def box12286_4_gram9 : Tree 12 := .close 14 0xa19691a461a4a19491b2a132b120a9b7a3b7a7b6b296b086b376b176
private theorem box12286_4_gram9_checked : box12286_4_gram9.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box12286_4_gram9_run (by decide +kernel)

def box12286_4_gram5 : Tree 12 := .split 3 0x508664959265 6 11 (-64837470614227) box12286_4_gram6 box12286_4_gram9
private theorem box12286_4_gram5_checked : box12286_4_gram5.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box12286_4_gram5_run box12286_4_gram5_left_eq box12286_4_gram5_right_eq box12286_4_gram6_checked box12286_4_gram9_checked

private def box12286_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_4_gram4_right.bind (run row12286Orientation.signs 14 0x5398938553989385539893855398938592b564a5b2a542a5a5625362))).map Grid.toRows)
private def box12286_4_gram10_run0 : Option (Grid 12) := box12286_4_gram10_run0Rows.map Grid.ofRows
private theorem box12286_4_gram10_run0_eq : (box12286_4_gram4_right.bind (run row12286Orientation.signs 14 0x5398938553989385539893855398938592b564a5b2a542a5a5625362)) = box12286_4_gram10_run0 := by decide +kernel

private theorem box12286_4_gram10_run : box12286_4_gram4_right.bind (run row12286Orientation.signs 14 0x5398938553989385539893855398938592b564a5b2a542a5a5625362) = box12286_4_gram10_run0 :=
  box12286_4_gram10_run0_eq

private def box12286_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_4_gram10_run0 0 0 6 11 (-64837470614227) false).map Grid.toRows)
private def box12286_4_gram10_left : Option (Grid 12) := box12286_4_gram10_leftRows.map Grid.ofRows
private theorem box12286_4_gram10_left_eq : splitChild? row12286Orientation.signs box12286_4_gram10_run0 0 0 6 11 (-64837470614227) false = box12286_4_gram10_left := by decide +kernel

private def box12286_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12286Orientation.signs box12286_4_gram10_run0 0 0 6 11 (-64837470614227) true).map Grid.toRows)
private def box12286_4_gram10_right : Option (Grid 12) := box12286_4_gram10_rightRows.map Grid.ofRows
private theorem box12286_4_gram10_right_eq : splitChild? row12286Orientation.signs box12286_4_gram10_run0 0 0 6 11 (-64837470614227) true = box12286_4_gram10_right := by decide +kernel

private def box12286_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_4_gram10_left.bind (run row12286Orientation.signs 32 0x321021b9b197b1a6a196b17691a461a4a1545183a563816353625142a932a13232605398a3b763b7b3974296b3859385b8659265536265b95398a9b7a7b69385))).map Grid.toRows)
private def box12286_4_gram11_run0 : Option (Grid 12) := box12286_4_gram11_run0Rows.map Grid.ofRows
private theorem box12286_4_gram11_run0_eq : (box12286_4_gram10_left.bind (run row12286Orientation.signs 32 0x321021b9b197b1a6a196b17691a461a4a1545183a563816353625142a932a13232605398a3b763b7b3974296b3859385b8659265536265b95398a9b7a7b69385)) = box12286_4_gram11_run0 := by decide +kernel

private theorem box12286_4_gram11_run : box12286_4_gram10_left.bind (run row12286Orientation.signs 32 0x321021b9b197b1a6a196b17691a461a4a1545183a563816353625142a932a13232605398a3b763b7b3974296b3859385b8659265536265b95398a9b7a7b69385) = box12286_4_gram11_run0 :=
  box12286_4_gram11_run0_eq

def box12286_4_gram11 : Tree 12 := .close 32 0x321021b9b197b1a6a196b17691a461a4a1545183a563816353625142a932a13232605398a3b763b7b3974296b3859385b8659265536265b95398a9b7a7b69385
private theorem box12286_4_gram11_checked : box12286_4_gram11.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box12286_4_gram11_run (by decide +kernel)

private def box12286_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12286_4_gram10_right.bind (run row12286Orientation.signs 13 0xa19691a461a4a19491b2a132b120a9b7a3b7a7b6b086b376b176))).map Grid.toRows)
private def box12286_4_gram12_run0 : Option (Grid 12) := box12286_4_gram12_run0Rows.map Grid.ofRows
private theorem box12286_4_gram12_run0_eq : (box12286_4_gram10_right.bind (run row12286Orientation.signs 13 0xa19691a461a4a19491b2a132b120a9b7a3b7a7b6b086b376b176)) = box12286_4_gram12_run0 := by decide +kernel

private theorem box12286_4_gram12_run : box12286_4_gram10_right.bind (run row12286Orientation.signs 13 0xa19691a461a4a19491b2a132b120a9b7a3b7a7b6b086b376b176) = box12286_4_gram12_run0 :=
  box12286_4_gram12_run0_eq

def box12286_4_gram12 : Tree 12 := .close 13 0xa19691a461a4a19491b2a132b120a9b7a3b7a7b6b086b376b176
private theorem box12286_4_gram12_checked : box12286_4_gram12.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box12286_4_gram12_run (by decide +kernel)

def box12286_4_gram10 : Tree 12 := .split 14 0x5398938553989385539893855398938592b564a5b2a542a5a5625362 6 11 (-64837470614227) box12286_4_gram11 box12286_4_gram12
private theorem box12286_4_gram10_checked : box12286_4_gram10.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box12286_4_gram10_run box12286_4_gram10_left_eq box12286_4_gram10_right_eq box12286_4_gram11_checked box12286_4_gram12_checked

def box12286_4_gram4 : Tree 12 := .split 3 0x613063203210 5 6 (126825762067798) box12286_4_gram5 box12286_4_gram10
private theorem box12286_4_gram4_checked : box12286_4_gram4.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12286_4_gram4_run box12286_4_gram4_left_eq box12286_4_gram4_right_eq box12286_4_gram5_checked box12286_4_gram10_checked

def box12286_4_gram0 : Tree 12 := .split 14 0x213032102130321021303210213032102130b0623260b2a565826082 6 11 (-111770001300544) box12286_4_gram1 box12286_4_gram4
private theorem box12286_4_gram0_checked : box12286_4_gram0.checkToFrom row12286Orientation.signs (fun _ => false) box12286_4_start = true :=
  Tree.checkToFrom_split_eq box12286_4_gram0_run box12286_4_gram0_left_eq box12286_4_gram0_right_eq box12286_4_gram1_checked box12286_4_gram4_checked

def box12286_4 : CoherenceTree 12 := .box box12286_4_gram0

theorem box12286_4_checked : box12286_4.withAngles row12286Pattern row12286Orientation.signs row12286Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12286Pattern) (s := row12286Orientation.signs) (cuts := row12286Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12286_4_gram0)
    box12286_4_start_eq box12286_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
