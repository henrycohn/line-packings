module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram301_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_14_gram302_run0 : Option (Grid 11) := box17503_14_gram302_run0Rows.map Grid.ofRows
private theorem box17503_14_gram302_run0_eq : (box17503_14_gram301_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_14_gram302_run0 := by decide +kernel

private theorem box17503_14_gram302_run : box17503_14_gram301_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_14_gram302_run0 :=
  box17503_14_gram302_run0_eq

private def box17503_14_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram302_run0 0 0 8 10 (-126695877778564) false).map Grid.toRows)
private def box17503_14_gram302_left : Option (Grid 11) := box17503_14_gram302_leftRows.map Grid.ofRows
private theorem box17503_14_gram302_left_eq : splitChild? row17503Orientation.signs box17503_14_gram302_run0 0 0 8 10 (-126695877778564) false = box17503_14_gram302_left := by decide +kernel

private def box17503_14_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram302_run0 0 0 8 10 (-126695877778564) true).map Grid.toRows)
private def box17503_14_gram302_right : Option (Grid 11) := box17503_14_gram302_rightRows.map Grid.ofRows
private theorem box17503_14_gram302_right_eq : splitChild? row17503Orientation.signs box17503_14_gram302_run0 0 0 8 10 (-126695877778564) true = box17503_14_gram302_right := by decide +kernel

private def box17503_14_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram302_left.bind (run row17503Orientation.signs 3 0x53a882a5a285))).map Grid.toRows)
private def box17503_14_gram303_run0 : Option (Grid 11) := box17503_14_gram303_run0Rows.map Grid.ofRows
private theorem box17503_14_gram303_run0_eq : (box17503_14_gram302_left.bind (run row17503Orientation.signs 3 0x53a882a5a285)) = box17503_14_gram303_run0 := by decide +kernel

private theorem box17503_14_gram303_run : box17503_14_gram302_left.bind (run row17503Orientation.signs 3 0x53a882a5a285) = box17503_14_gram303_run0 :=
  box17503_14_gram303_run0_eq

private def box17503_14_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram303_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram303_left : Option (Grid 11) := box17503_14_gram303_leftRows.map Grid.ofRows
private theorem box17503_14_gram303_left_eq : splitChild? row17503Orientation.signs box17503_14_gram303_run0 0 0 1 8 (128795131357800) false = box17503_14_gram303_left := by decide +kernel

private def box17503_14_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram303_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram303_right : Option (Grid 11) := box17503_14_gram303_rightRows.map Grid.ofRows
private theorem box17503_14_gram303_right_eq : splitChild? row17503Orientation.signs box17503_14_gram303_run0 0 0 1 8 (128795131357800) true = box17503_14_gram303_right := by decide +kernel

private def box17503_14_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram303_left.bind (run row17503Orientation.signs 5 0x75a851a8518387318031))).map Grid.toRows)
private def box17503_14_gram304_run0 : Option (Grid 11) := box17503_14_gram304_run0Rows.map Grid.ofRows
private theorem box17503_14_gram304_run0_eq : (box17503_14_gram303_left.bind (run row17503Orientation.signs 5 0x75a851a8518387318031)) = box17503_14_gram304_run0 := by decide +kernel

private theorem box17503_14_gram304_run : box17503_14_gram303_left.bind (run row17503Orientation.signs 5 0x75a851a8518387318031) = box17503_14_gram304_run0 :=
  box17503_14_gram304_run0_eq

private def box17503_14_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram304_run0 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram304_left : Option (Grid 11) := box17503_14_gram304_leftRows.map Grid.ofRows
private theorem box17503_14_gram304_left_eq : splitChild? row17503Orientation.signs box17503_14_gram304_run0 0 0 1 10 (65054350993799) false = box17503_14_gram304_left := by decide +kernel

private def box17503_14_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram304_run0 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram304_right : Option (Grid 11) := box17503_14_gram304_rightRows.map Grid.ofRows
private theorem box17503_14_gram304_right_eq : splitChild? row17503Orientation.signs box17503_14_gram304_run0 0 0 1 10 (65054350993799) true = box17503_14_gram304_right := by decide +kernel

private def box17503_14_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram304_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728597818731703182a0a980a087a28590847183708387a175a184a182a1a081))).map Grid.toRows)
private def box17503_14_gram305_run0 : Option (Grid 11) := box17503_14_gram305_run0Rows.map Grid.ofRows
private theorem box17503_14_gram305_run0_eq : (box17503_14_gram304_left.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728597818731703182a0a980a087a28590847183708387a175a184a182a1a081)) = box17503_14_gram305_run0 := by decide +kernel

private def box17503_14_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram305_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728597818731703182a0a980a087a285))).map Grid.toRows)
private def box17503_14_gram305_run8 : Option (Grid 11) := box17503_14_gram305_run8Rows.map Grid.ofRows
private theorem box17503_14_gram305_run8_eq : (box17503_14_gram305_run0.bind (run row17503Orientation.signs 8 0xa21021a9a0879276a285728597818731703182a0a980a087a285)) = box17503_14_gram305_run8 := by decide +kernel

private def box17503_14_gram305_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram305_run8.bind (run row17503Orientation.signs 5 0xa21021a9a0879276a285))).map Grid.toRows)
private def box17503_14_gram305_run16 : Option (Grid 11) := box17503_14_gram305_run16Rows.map Grid.ofRows
private theorem box17503_14_gram305_run16_eq : (box17503_14_gram305_run8.bind (run row17503Orientation.signs 5 0xa21021a9a0879276a285)) = box17503_14_gram305_run16 := by decide +kernel

private theorem box17503_14_gram305_run : box17503_14_gram304_left.bind (run row17503Orientation.signs 21 0xa21021a9a0879276a285728597818731703182a0a980a087a28590847183708387a175a184a182a1a081) = box17503_14_gram305_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa21021a9a0879276a285728597818731703182a0a980a087a28590847183708387a175a184a182a1a081 box17503_14_gram305_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a9a0879276a285728597818731703182a0a980a087a285 box17503_14_gram305_run8_eq (box17503_14_gram305_run16_eq))

def box17503_14_gram305 : Tree 11 := .close 21 0xa21021a9a0879276a285728597818731703182a0a980a087a28590847183708387a175a184a182a1a081
private theorem box17503_14_gram305_checked : box17503_14_gram305.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram304_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram305_run (by decide +kernel)

private def box17503_14_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram304_right.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a2857285978182a0a285a07375a182a1a371a251518791847183708387a175a184a1a381a081))).map Grid.toRows)
private def box17503_14_gram306_run0 : Option (Grid 11) := box17503_14_gram306_run0Rows.map Grid.ofRows
private theorem box17503_14_gram306_run0_eq : (box17503_14_gram304_right.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a2857285978182a0a285a07375a182a1a371a251518791847183708387a175a184a1a381a081)) = box17503_14_gram306_run0 := by decide +kernel

private def box17503_14_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram306_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a2857285978182a0a285a07375a182a1a371a2515187))).map Grid.toRows)
private def box17503_14_gram306_run8 : Option (Grid 11) := box17503_14_gram306_run8Rows.map Grid.ofRows
private theorem box17503_14_gram306_run8_eq : (box17503_14_gram306_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a2857285978182a0a285a07375a182a1a371a2515187)) = box17503_14_gram306_run8 := by decide +kernel

private def box17503_14_gram306_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram306_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a28572859781))).map Grid.toRows)
private def box17503_14_gram306_run16 : Option (Grid 11) := box17503_14_gram306_run16Rows.map Grid.ofRows
private theorem box17503_14_gram306_run16_eq : (box17503_14_gram306_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92142a021a042989276a28572859781)) = box17503_14_gram306_run16 := by decide +kernel

private def box17503_14_gram306_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram306_run16.bind (run row17503Orientation.signs 2 0xa94242a1))).map Grid.toRows)
private def box17503_14_gram306_run24 : Option (Grid 11) := box17503_14_gram306_run24Rows.map Grid.ofRows
private theorem box17503_14_gram306_run24_eq : (box17503_14_gram306_run16.bind (run row17503Orientation.signs 2 0xa94242a1)) = box17503_14_gram306_run24 := by decide +kernel

private theorem box17503_14_gram306_run : box17503_14_gram304_right.bind (run row17503Orientation.signs 26 0xa94242a1a92142a021a042989276a2857285978182a0a285a07375a182a1a371a251518791847183708387a175a184a1a381a081) = box17503_14_gram306_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa94242a1a92142a021a042989276a2857285978182a0a285a07375a182a1a371a251518791847183708387a175a184a1a381a081 box17503_14_gram306_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa94242a1a92142a021a042989276a2857285978182a0a285a07375a182a1a371a2515187 box17503_14_gram306_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa94242a1a92142a021a042989276a28572859781 box17503_14_gram306_run16_eq (box17503_14_gram306_run24_eq)))

def box17503_14_gram306 : Tree 11 := .close 26 0xa94242a1a92142a021a042989276a2857285978182a0a285a07375a182a1a371a251518791847183708387a175a184a1a381a081
private theorem box17503_14_gram306_checked : box17503_14_gram306.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram304_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram306_run (by decide +kernel)

def box17503_14_gram304 : Tree 11 := .split 5 0x75a851a8518387318031 1 10 (65054350993799) box17503_14_gram305 box17503_14_gram306
private theorem box17503_14_gram304_checked : box17503_14_gram304.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram303_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram304_run box17503_14_gram304_left_eq box17503_14_gram304_right_eq box17503_14_gram305_checked box17503_14_gram306_checked

private def box17503_14_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram303_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_14_gram307_run0 : Option (Grid 11) := box17503_14_gram307_run0Rows.map Grid.ofRows
private theorem box17503_14_gram307_run0_eq : (box17503_14_gram303_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_14_gram307_run0 := by decide +kernel

private theorem box17503_14_gram307_run : box17503_14_gram303_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_14_gram307_run0 :=
  box17503_14_gram307_run0_eq

private def box17503_14_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram307_run0 0 0 1 10 (65054350993799) false).map Grid.toRows)
private def box17503_14_gram307_left : Option (Grid 11) := box17503_14_gram307_leftRows.map Grid.ofRows
private theorem box17503_14_gram307_left_eq : splitChild? row17503Orientation.signs box17503_14_gram307_run0 0 0 1 10 (65054350993799) false = box17503_14_gram307_left := by decide +kernel

private def box17503_14_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram307_run0 0 0 1 10 (65054350993799) true).map Grid.toRows)
private def box17503_14_gram307_right : Option (Grid 11) := box17503_14_gram307_rightRows.map Grid.ofRows
private theorem box17503_14_gram307_right_eq : splitChild? row17503Orientation.signs box17503_14_gram307_run0 0 0 1 10 (65054350993799) true = box17503_14_gram307_right := by decide +kernel

private def box17503_14_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram307_left.bind (run row17503Orientation.signs 3 0x51a050a8a081))).map Grid.toRows)
private def box17503_14_gram308_run0 : Option (Grid 11) := box17503_14_gram308_run0Rows.map Grid.ofRows
private theorem box17503_14_gram308_run0_eq : (box17503_14_gram307_left.bind (run row17503Orientation.signs 3 0x51a050a8a081)) = box17503_14_gram308_run0 := by decide +kernel

private theorem box17503_14_gram308_run : box17503_14_gram307_left.bind (run row17503Orientation.signs 3 0x51a050a8a081) = box17503_14_gram308_run0 :=
  box17503_14_gram308_run0_eq

private def box17503_14_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram308_run0 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram308_left : Option (Grid 11) := box17503_14_gram308_leftRows.map Grid.ofRows
private theorem box17503_14_gram308_left_eq : splitChild? row17503Orientation.signs box17503_14_gram308_run0 0 0 8 10 (-139024183135517) false = box17503_14_gram308_left := by decide +kernel

private def box17503_14_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram308_run0 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram308_right : Option (Grid 11) := box17503_14_gram308_rightRows.map Grid.ofRows
private theorem box17503_14_gram308_right_eq : splitChild? row17503Orientation.signs box17503_14_gram308_run0 0 0 8 10 (-139024183135517) true = box17503_14_gram308_right := by decide +kernel

private def box17503_14_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram308_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a021a0a28597a182a0a98090434381a251904151a8918484a1a081))).map Grid.toRows)
private def box17503_14_gram309_run0 : Option (Grid 11) := box17503_14_gram309_run0Rows.map Grid.ofRows
private theorem box17503_14_gram309_run0_eq : (box17503_14_gram308_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a021a0a28597a182a0a98090434381a251904151a8918484a1a081)) = box17503_14_gram309_run0 := by decide +kernel

private def box17503_14_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram309_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a021a0a28597a182a0a980))).map Grid.toRows)
private def box17503_14_gram309_run8 : Option (Grid 11) := box17503_14_gram309_run8Rows.map Grid.ofRows
private theorem box17503_14_gram309_run8_eq : (box17503_14_gram309_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a021a0a28597a182a0a980)) = box17503_14_gram309_run8 := by decide +kernel

private def box17503_14_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram309_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_14_gram309_run16 : Option (Grid 11) := box17503_14_gram309_run16Rows.map Grid.ofRows
private theorem box17503_14_gram309_run16_eq : (box17503_14_gram309_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_14_gram309_run16 := by decide +kernel

private theorem box17503_14_gram309_run : box17503_14_gram308_left.bind (run row17503Orientation.signs 18 0x21a77296a28592a182a021a0a28597a182a0a98090434381a251904151a8918484a1a081) = box17503_14_gram309_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a77296a28592a182a021a0a28597a182a0a98090434381a251904151a8918484a1a081 box17503_14_gram309_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28592a182a021a0a28597a182a0a980 box17503_14_gram309_run8_eq (box17503_14_gram309_run16_eq))

def box17503_14_gram309 : Tree 11 := .close 18 0x21a77296a28592a182a021a0a28597a182a0a98090434381a251904151a8918484a1a081
private theorem box17503_14_gram309_checked : box17503_14_gram309.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram308_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram309_run (by decide +kernel)

private def box17503_14_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram308_right.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a285728575a182a0a28582a19781a25151a8a087a9849184708387a184a1a081))).map Grid.toRows)
private def box17503_14_gram310_run0 : Option (Grid 11) := box17503_14_gram310_run0Rows.map Grid.ofRows
private theorem box17503_14_gram310_run0_eq : (box17503_14_gram308_right.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a285728575a182a0a28582a19781a25151a8a087a9849184708387a184a1a081)) = box17503_14_gram310_run0 := by decide +kernel

private def box17503_14_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram310_run0.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a285728575a182a0a28582a19781a251))).map Grid.toRows)
private def box17503_14_gram310_run8 : Option (Grid 11) := box17503_14_gram310_run8Rows.map Grid.ofRows
private theorem box17503_14_gram310_run8_eq : (box17503_14_gram310_run0.bind (run row17503Orientation.signs 8 0xa24142a021a021a942989276a285728575a182a0a28582a19781a251)) = box17503_14_gram310_run8 := by decide +kernel

private def box17503_14_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram310_run8.bind (run row17503Orientation.signs 6 0xa24142a021a021a942989276))).map Grid.toRows)
private def box17503_14_gram310_run16 : Option (Grid 11) := box17503_14_gram310_run16Rows.map Grid.ofRows
private theorem box17503_14_gram310_run16_eq : (box17503_14_gram310_run8.bind (run row17503Orientation.signs 6 0xa24142a021a021a942989276)) = box17503_14_gram310_run16 := by decide +kernel

private theorem box17503_14_gram310_run : box17503_14_gram308_right.bind (run row17503Orientation.signs 22 0xa24142a021a021a942989276a285728575a182a0a28582a19781a25151a8a087a9849184708387a184a1a081) = box17503_14_gram310_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa24142a021a021a942989276a285728575a182a0a28582a19781a25151a8a087a9849184708387a184a1a081 box17503_14_gram310_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa24142a021a021a942989276a285728575a182a0a28582a19781a251 box17503_14_gram310_run8_eq (box17503_14_gram310_run16_eq))

def box17503_14_gram310 : Tree 11 := .close 22 0xa24142a021a021a942989276a285728575a182a0a28582a19781a25151a8a087a9849184708387a184a1a081
private theorem box17503_14_gram310_checked : box17503_14_gram310.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram308_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram310_run (by decide +kernel)

def box17503_14_gram308 : Tree 11 := .split 3 0x51a050a8a081 8 10 (-139024183135517) box17503_14_gram309 box17503_14_gram310
private theorem box17503_14_gram308_checked : box17503_14_gram308.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram307_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram308_run box17503_14_gram308_left_eq box17503_14_gram308_right_eq box17503_14_gram309_checked box17503_14_gram310_checked

private theorem box17503_14_gram311_run : box17503_14_gram307_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram307_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram307_right

private def box17503_14_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram307_right 0 0 8 10 (-139024183135517) false).map Grid.toRows)
private def box17503_14_gram311_left : Option (Grid 11) := box17503_14_gram311_leftRows.map Grid.ofRows
private theorem box17503_14_gram311_left_eq : splitChild? row17503Orientation.signs box17503_14_gram307_right 0 0 8 10 (-139024183135517) false = box17503_14_gram311_left := by decide +kernel

private def box17503_14_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram307_right 0 0 8 10 (-139024183135517) true).map Grid.toRows)
private def box17503_14_gram311_right : Option (Grid 11) := box17503_14_gram311_rightRows.map Grid.ofRows
private theorem box17503_14_gram311_right_eq : splitChild? row17503Orientation.signs box17503_14_gram307_right 0 0 8 10 (-139024183135517) true = box17503_14_gram311_right := by decide +kernel

private def box17503_14_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram311_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a285a08272a182a042a021a0a28582a097a1a251a98051a89041512050a882a5918484a1a081))).map Grid.toRows)
private def box17503_14_gram312_run0 : Option (Grid 11) := box17503_14_gram312_run0Rows.map Grid.ofRows
private theorem box17503_14_gram312_run0_eq : (box17503_14_gram311_left.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a285a08272a182a042a021a0a28582a097a1a251a98051a89041512050a882a5918484a1a081)) = box17503_14_gram312_run0 := by decide +kernel

private def box17503_14_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram312_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a285a08272a182a042a021a0a28582a097a1a251a980))).map Grid.toRows)
private def box17503_14_gram312_run8 : Option (Grid 11) := box17503_14_gram312_run8Rows.map Grid.ofRows
private theorem box17503_14_gram312_run8_eq : (box17503_14_gram312_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a285a08272a182a042a021a0a28582a097a1a251a980)) = box17503_14_gram312_run8 := by decide +kernel

private def box17503_14_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram312_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a285a08272a1))).map Grid.toRows)
private def box17503_14_gram312_run16 : Option (Grid 11) := box17503_14_gram312_run16Rows.map Grid.ofRows
private theorem box17503_14_gram312_run16_eq : (box17503_14_gram312_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a92121a042989276a285a08272a1)) = box17503_14_gram312_run16 := by decide +kernel

private def box17503_14_gram312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram312_run16.bind (run row17503Orientation.signs 2 0xa94292a1))).map Grid.toRows)
private def box17503_14_gram312_run24 : Option (Grid 11) := box17503_14_gram312_run24Rows.map Grid.ofRows
private theorem box17503_14_gram312_run24_eq : (box17503_14_gram312_run16.bind (run row17503Orientation.signs 2 0xa94292a1)) = box17503_14_gram312_run24 := by decide +kernel

private theorem box17503_14_gram312_run : box17503_14_gram311_left.bind (run row17503Orientation.signs 26 0xa94292a142a1a92121a042989276a285a08272a182a042a021a0a28582a097a1a251a98051a89041512050a882a5918484a1a081) = box17503_14_gram312_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa94292a142a1a92121a042989276a285a08272a182a042a021a0a28582a097a1a251a98051a89041512050a882a5918484a1a081 box17503_14_gram312_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa94292a142a1a92121a042989276a285a08272a182a042a021a0a28582a097a1a251a980 box17503_14_gram312_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa94292a142a1a92121a042989276a285a08272a1 box17503_14_gram312_run16_eq (box17503_14_gram312_run24_eq)))

def box17503_14_gram312 : Tree 11 := .close 26 0xa94292a142a1a92121a042989276a285a08272a182a042a021a0a28582a097a1a251a98051a89041512050a882a5918484a1a081
private theorem box17503_14_gram312_checked : box17503_14_gram312.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram311_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram312_run (by decide +kernel)

private def box17503_14_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram311_right.bind (run row17503Orientation.signs 8 0xa24121a042989276a285728592a182a042a021a0a28582a0a98075a19781a25151a887a151a050a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram313_run0 : Option (Grid 11) := box17503_14_gram313_run0Rows.map Grid.ofRows
private theorem box17503_14_gram313_run0_eq : (box17503_14_gram311_right.bind (run row17503Orientation.signs 8 0xa24121a042989276a285728592a182a042a021a0a28582a0a98075a19781a25151a887a151a050a8918487a384a1a381a081)) = box17503_14_gram313_run0 := by decide +kernel

private def box17503_14_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram313_run0.bind (run row17503Orientation.signs 8 0xa24121a042989276a285728592a182a042a021a0a28582a0a98075a19781a25151a8))).map Grid.toRows)
private def box17503_14_gram313_run8 : Option (Grid 11) := box17503_14_gram313_run8Rows.map Grid.ofRows
private theorem box17503_14_gram313_run8_eq : (box17503_14_gram313_run0.bind (run row17503Orientation.signs 8 0xa24121a042989276a285728592a182a042a021a0a28582a0a98075a19781a25151a8)) = box17503_14_gram313_run8 := by decide +kernel

private def box17503_14_gram313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram313_run8.bind (run row17503Orientation.signs 8 0xa24121a042989276a285728592a182a042a0))).map Grid.toRows)
private def box17503_14_gram313_run16 : Option (Grid 11) := box17503_14_gram313_run16Rows.map Grid.ofRows
private theorem box17503_14_gram313_run16_eq : (box17503_14_gram313_run8.bind (run row17503Orientation.signs 8 0xa24121a042989276a285728592a182a042a0)) = box17503_14_gram313_run16 := by decide +kernel

private def box17503_14_gram313_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram313_run16.bind (run row17503Orientation.signs 1 0xa241))).map Grid.toRows)
private def box17503_14_gram313_run24 : Option (Grid 11) := box17503_14_gram313_run24Rows.map Grid.ofRows
private theorem box17503_14_gram313_run24_eq : (box17503_14_gram313_run16.bind (run row17503Orientation.signs 1 0xa241)) = box17503_14_gram313_run24 := by decide +kernel

private theorem box17503_14_gram313_run : box17503_14_gram311_right.bind (run row17503Orientation.signs 25 0xa24121a042989276a285728592a182a042a021a0a28582a0a98075a19781a25151a887a151a050a8918487a384a1a381a081) = box17503_14_gram313_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa24121a042989276a285728592a182a042a021a0a28582a0a98075a19781a25151a887a151a050a8918487a384a1a381a081 box17503_14_gram313_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa24121a042989276a285728592a182a042a021a0a28582a0a98075a19781a25151a8 box17503_14_gram313_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa24121a042989276a285728592a182a042a0 box17503_14_gram313_run16_eq (box17503_14_gram313_run24_eq)))

def box17503_14_gram313 : Tree 11 := .close 25 0xa24121a042989276a285728592a182a042a021a0a28582a0a98075a19781a25151a887a151a050a8918487a384a1a381a081
private theorem box17503_14_gram313_checked : box17503_14_gram313.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram311_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram313_run (by decide +kernel)

def box17503_14_gram311 : Tree 11 := .split 0 0x0 8 10 (-139024183135517) box17503_14_gram312 box17503_14_gram313
private theorem box17503_14_gram311_checked : box17503_14_gram311.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram307_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram311_run box17503_14_gram311_left_eq box17503_14_gram311_right_eq box17503_14_gram312_checked box17503_14_gram313_checked

def box17503_14_gram307 : Tree 11 := .split 1 0x8031 1 10 (65054350993799) box17503_14_gram308 box17503_14_gram311
private theorem box17503_14_gram307_checked : box17503_14_gram307.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram303_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram307_run box17503_14_gram307_left_eq box17503_14_gram307_right_eq box17503_14_gram308_checked box17503_14_gram311_checked

def box17503_14_gram303 : Tree 11 := .split 3 0x53a882a5a285 1 8 (128795131357800) box17503_14_gram304 box17503_14_gram307
private theorem box17503_14_gram303_checked : box17503_14_gram303.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram302_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram303_run box17503_14_gram303_left_eq box17503_14_gram303_right_eq box17503_14_gram304_checked box17503_14_gram307_checked

private def box17503_14_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram302_right.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_14_gram314_run0 : Option (Grid 11) := box17503_14_gram314_run0Rows.map Grid.ofRows
private theorem box17503_14_gram314_run0_eq : (box17503_14_gram302_right.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_14_gram314_run0 := by decide +kernel

private theorem box17503_14_gram314_run : box17503_14_gram302_right.bind (run row17503Orientation.signs 1 0x75a8) = box17503_14_gram314_run0 :=
  box17503_14_gram314_run0_eq

private def box17503_14_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram314_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram314_left : Option (Grid 11) := box17503_14_gram314_leftRows.map Grid.ofRows
private theorem box17503_14_gram314_left_eq : splitChild? row17503Orientation.signs box17503_14_gram314_run0 0 0 1 8 (128795131357800) false = box17503_14_gram314_left := by decide +kernel

private def box17503_14_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram314_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram314_right : Option (Grid 11) := box17503_14_gram314_rightRows.map Grid.ofRows
private theorem box17503_14_gram314_right_eq : splitChild? row17503Orientation.signs box17503_14_gram314_run0 0 0 1 8 (128795131357800) true = box17503_14_gram314_right := by decide +kernel

private def box17503_14_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram314_left.bind (run row17503Orientation.signs 8 0x429884a7927682a5728575a142a197817481a871a251873184a082a042a021a0a25051a850a85187a087718351837083817387a1408187a350a284a1a381a08187318031))).map Grid.toRows)
private def box17503_14_gram315_run0 : Option (Grid 11) := box17503_14_gram315_run0Rows.map Grid.ofRows
private theorem box17503_14_gram315_run0_eq : (box17503_14_gram314_left.bind (run row17503Orientation.signs 8 0x429884a7927682a5728575a142a197817481a871a251873184a082a042a021a0a25051a850a85187a087718351837083817387a1408187a350a284a1a381a08187318031)) = box17503_14_gram315_run0 := by decide +kernel

private def box17503_14_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram315_run0.bind (run row17503Orientation.signs 8 0x429884a7927682a5728575a142a197817481a871a251873184a082a042a021a0a25051a850a85187a087718351837083817387a1))).map Grid.toRows)
private def box17503_14_gram315_run8 : Option (Grid 11) := box17503_14_gram315_run8Rows.map Grid.ofRows
private theorem box17503_14_gram315_run8_eq : (box17503_14_gram315_run0.bind (run row17503Orientation.signs 8 0x429884a7927682a5728575a142a197817481a871a251873184a082a042a021a0a25051a850a85187a087718351837083817387a1)) = box17503_14_gram315_run8 := by decide +kernel

private def box17503_14_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram315_run8.bind (run row17503Orientation.signs 8 0x429884a7927682a5728575a142a197817481a871a251873184a082a042a021a0a25051a8))).map Grid.toRows)
private def box17503_14_gram315_run16 : Option (Grid 11) := box17503_14_gram315_run16Rows.map Grid.ofRows
private theorem box17503_14_gram315_run16_eq : (box17503_14_gram315_run8.bind (run row17503Orientation.signs 8 0x429884a7927682a5728575a142a197817481a871a251873184a082a042a021a0a25051a8)) = box17503_14_gram315_run16 := by decide +kernel

private def box17503_14_gram315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram315_run16.bind (run row17503Orientation.signs 8 0x429884a7927682a5728575a142a197817481a871))).map Grid.toRows)
private def box17503_14_gram315_run24 : Option (Grid 11) := box17503_14_gram315_run24Rows.map Grid.ofRows
private theorem box17503_14_gram315_run24_eq : (box17503_14_gram315_run16.bind (run row17503Orientation.signs 8 0x429884a7927682a5728575a142a197817481a871)) = box17503_14_gram315_run24 := by decide +kernel

private def box17503_14_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram315_run24.bind (run row17503Orientation.signs 2 0x429884a7))).map Grid.toRows)
private def box17503_14_gram315_run32 : Option (Grid 11) := box17503_14_gram315_run32Rows.map Grid.ofRows
private theorem box17503_14_gram315_run32_eq : (box17503_14_gram315_run24.bind (run row17503Orientation.signs 2 0x429884a7)) = box17503_14_gram315_run32 := by decide +kernel

private theorem box17503_14_gram315_run : box17503_14_gram314_left.bind (run row17503Orientation.signs 34 0x429884a7927682a5728575a142a197817481a871a251873184a082a042a021a0a25051a850a85187a087718351837083817387a1408187a350a284a1a381a08187318031) = box17503_14_gram315_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x429884a7927682a5728575a142a197817481a871a251873184a082a042a021a0a25051a850a85187a087718351837083817387a1408187a350a284a1a381a08187318031 box17503_14_gram315_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x429884a7927682a5728575a142a197817481a871a251873184a082a042a021a0a25051a850a85187a087718351837083817387a1 box17503_14_gram315_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x429884a7927682a5728575a142a197817481a871a251873184a082a042a021a0a25051a8 box17503_14_gram315_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x429884a7927682a5728575a142a197817481a871 box17503_14_gram315_run24_eq (box17503_14_gram315_run32_eq))))

def box17503_14_gram315 : Tree 11 := .close 34 0x429884a7927682a5728575a142a197817481a871a251873184a082a042a021a0a25051a850a85187a087718351837083817387a1408187a350a284a1a381a08187318031
private theorem box17503_14_gram315_checked : box17503_14_gram315.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram314_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram315_run (by decide +kernel)

private def box17503_14_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram314_right.bind (run row17503Orientation.signs 8 0xa94242a1a92121a0a98042989276a285728582a042a0a28575a1978182a0a2515187a087708387a187a575a151a85183408153a884a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram316_run0 : Option (Grid 11) := box17503_14_gram316_run0Rows.map Grid.ofRows
private theorem box17503_14_gram316_run0_eq : (box17503_14_gram314_right.bind (run row17503Orientation.signs 8 0xa94242a1a92121a0a98042989276a285728582a042a0a28575a1978182a0a2515187a087708387a187a575a151a85183408153a884a1a381a0818031)) = box17503_14_gram316_run0 := by decide +kernel

private def box17503_14_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram316_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92121a0a98042989276a285728582a042a0a28575a1978182a0a2515187a087708387a187a575a1))).map Grid.toRows)
private def box17503_14_gram316_run8 : Option (Grid 11) := box17503_14_gram316_run8Rows.map Grid.ofRows
private theorem box17503_14_gram316_run8_eq : (box17503_14_gram316_run0.bind (run row17503Orientation.signs 8 0xa94242a1a92121a0a98042989276a285728582a042a0a28575a1978182a0a2515187a087708387a187a575a1)) = box17503_14_gram316_run8 := by decide +kernel

private def box17503_14_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram316_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92121a0a98042989276a285728582a042a0a28575a19781))).map Grid.toRows)
private def box17503_14_gram316_run16 : Option (Grid 11) := box17503_14_gram316_run16Rows.map Grid.ofRows
private theorem box17503_14_gram316_run16_eq : (box17503_14_gram316_run8.bind (run row17503Orientation.signs 8 0xa94242a1a92121a0a98042989276a285728582a042a0a28575a19781)) = box17503_14_gram316_run16 := by decide +kernel

private def box17503_14_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram316_run16.bind (run row17503Orientation.signs 6 0xa94242a1a92121a0a9804298))).map Grid.toRows)
private def box17503_14_gram316_run24 : Option (Grid 11) := box17503_14_gram316_run24Rows.map Grid.ofRows
private theorem box17503_14_gram316_run24_eq : (box17503_14_gram316_run16.bind (run row17503Orientation.signs 6 0xa94242a1a92121a0a9804298)) = box17503_14_gram316_run24 := by decide +kernel

private theorem box17503_14_gram316_run : box17503_14_gram314_right.bind (run row17503Orientation.signs 30 0xa94242a1a92121a0a98042989276a285728582a042a0a28575a1978182a0a2515187a087708387a187a575a151a85183408153a884a1a381a0818031) = box17503_14_gram316_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa94242a1a92121a0a98042989276a285728582a042a0a28575a1978182a0a2515187a087708387a187a575a151a85183408153a884a1a381a0818031 box17503_14_gram316_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa94242a1a92121a0a98042989276a285728582a042a0a28575a1978182a0a2515187a087708387a187a575a1 box17503_14_gram316_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa94242a1a92121a0a98042989276a285728582a042a0a28575a19781 box17503_14_gram316_run16_eq (box17503_14_gram316_run24_eq)))

def box17503_14_gram316 : Tree 11 := .close 30 0xa94242a1a92121a0a98042989276a285728582a042a0a28575a1978182a0a2515187a087708387a187a575a151a85183408153a884a1a381a0818031
private theorem box17503_14_gram316_checked : box17503_14_gram316.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram314_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram316_run (by decide +kernel)

def box17503_14_gram314 : Tree 11 := .split 1 0x75a8 1 8 (128795131357800) box17503_14_gram315 box17503_14_gram316
private theorem box17503_14_gram314_checked : box17503_14_gram314.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram302_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram314_run box17503_14_gram314_left_eq box17503_14_gram314_right_eq box17503_14_gram315_checked box17503_14_gram316_checked

def box17503_14_gram302 : Tree 11 := .split 3 0xa041408184a1 8 10 (-126695877778564) box17503_14_gram303 box17503_14_gram314
theorem box17503_14_gram302_checked : box17503_14_gram302.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram301_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram302_run box17503_14_gram302_left_eq box17503_14_gram302_right_eq box17503_14_gram303_checked box17503_14_gram314_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
