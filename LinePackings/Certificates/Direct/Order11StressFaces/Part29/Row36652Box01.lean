module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36652Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36652Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36652 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36652_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36652Pattern row36652Cuts (194647598996347, 195077464062342)))).map Grid.toRows)
private def box36652_1_start : Option (Grid 11) := box36652_1_startRows.map Grid.ofRows
private theorem box36652_1_start_eq : (some (angleStart row36652Pattern row36652Cuts (194647598996347, 195077464062342))) = box36652_1_start := by decide +kernel

private def box36652_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_start.bind (run row36652Orientation.signs 8 0xa0734081a38793766184a154915474838073706395a2a692a45142515041))).map Grid.toRows)
private def box36652_1_gram0_run0 : Option (Grid 11) := box36652_1_gram0_run0Rows.map Grid.ofRows
private theorem box36652_1_gram0_run0_eq : (box36652_1_start.bind (run row36652Orientation.signs 8 0xa0734081a38793766184a154915474838073706395a2a692a45142515041)) = box36652_1_gram0_run0 := by decide +kernel

private def box36652_1_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram0_run0.bind (run row36652Orientation.signs 7 0xa0734081a38793766184a1549154))).map Grid.toRows)
private def box36652_1_gram0_run8 : Option (Grid 11) := box36652_1_gram0_run8Rows.map Grid.ofRows
private theorem box36652_1_gram0_run8_eq : (box36652_1_gram0_run0.bind (run row36652Orientation.signs 7 0xa0734081a38793766184a1549154)) = box36652_1_gram0_run8 := by decide +kernel

private theorem box36652_1_gram0_run : box36652_1_start.bind (run row36652Orientation.signs 15 0xa0734081a38793766184a154915474838073706395a2a692a45142515041) = box36652_1_gram0_run8 :=
  run_from_eq row36652Orientation.signs 8 7 0xa0734081a38793766184a154915474838073706395a2a692a45142515041 box36652_1_gram0_run0_eq (box36652_1_gram0_run8_eq)

private def box36652_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_1_gram0_run8 0 0 5 6 (100261035158283) false).map Grid.toRows)
private def box36652_1_gram0_left : Option (Grid 11) := box36652_1_gram0_leftRows.map Grid.ofRows
private theorem box36652_1_gram0_left_eq : splitChild? row36652Orientation.signs box36652_1_gram0_run8 0 0 5 6 (100261035158283) false = box36652_1_gram0_left := by decide +kernel

private def box36652_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_1_gram0_run8 0 0 5 6 (100261035158283) true).map Grid.toRows)
private def box36652_1_gram0_right : Option (Grid 11) := box36652_1_gram0_rightRows.map Grid.ofRows
private theorem box36652_1_gram0_right_eq : splitChild? row36652Orientation.signs box36652_1_gram0_run8 0 0 5 6 (100261035158283) true = box36652_1_gram0_right := by decide +kernel

private def box36652_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram0_left.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073986393a243a240a2a492a041a38774a532856194a8549854a254a1549154a49295424210538642862186648561858265))).map Grid.toRows)
private def box36652_1_gram1_run0 : Option (Grid 11) := box36652_1_gram1_run0Rows.map Grid.ofRows
private theorem box36652_1_gram1_run0_eq : (box36652_1_gram0_left.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073986393a243a240a2a492a041a38774a532856194a8549854a254a1549154a49295424210538642862186648561858265)) = box36652_1_gram1_run0 := by decide +kernel

private def box36652_1_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram1_run0.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073986393a243a240a2a492a041a38774a532856194a8549854a254a1549154a492))).map Grid.toRows)
private def box36652_1_gram1_run8 : Option (Grid 11) := box36652_1_gram1_run8Rows.map Grid.ofRows
private theorem box36652_1_gram1_run8_eq : (box36652_1_gram1_run0.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073986393a243a240a2a492a041a38774a532856194a8549854a254a1549154a492)) = box36652_1_gram1_run8 := by decide +kernel

private def box36652_1_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram1_run8.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073986393a243a240a2a492a041a38774a5))).map Grid.toRows)
private def box36652_1_gram1_run16 : Option (Grid 11) := box36652_1_gram1_run16Rows.map Grid.ofRows
private theorem box36652_1_gram1_run16_eq : (box36652_1_gram1_run8.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073986393a243a240a2a492a041a38774a5)) = box36652_1_gram1_run16 := by decide +kernel

private def box36652_1_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram1_run16.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073))).map Grid.toRows)
private def box36652_1_gram1_run24 : Option (Grid 11) := box36652_1_gram1_run24Rows.map Grid.ofRows
private theorem box36652_1_gram1_run24_eq : (box36652_1_gram1_run16.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073)) = box36652_1_gram1_run24 := by decide +kernel

private def box36652_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram1_run24.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a387428621863276))).map Grid.toRows)
private def box36652_1_gram1_run32 : Option (Grid 11) := box36652_1_gram1_run32Rows.map Grid.ofRows
private theorem box36652_1_gram1_run32_eq : (box36652_1_gram1_run24.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a387428621863276)) = box36652_1_gram1_run32 := by decide +kernel

private def box36652_1_gram1_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram1_run32.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0))).map Grid.toRows)
private def box36652_1_gram1_run40 : Option (Grid 11) := box36652_1_gram1_run40Rows.map Grid.ofRows
private theorem box36652_1_gram1_run40_eq : (box36652_1_gram1_run32.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0)) = box36652_1_gram1_run40 := by decide +kernel

private def box36652_1_gram1_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram1_run40.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a2))).map Grid.toRows)
private def box36652_1_gram1_run48 : Option (Grid 11) := box36652_1_gram1_run48Rows.map Grid.ofRows
private theorem box36652_1_gram1_run48_eq : (box36652_1_gram1_run40.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a2)) = box36652_1_gram1_run48 := by decide +kernel

private def box36652_1_gram1_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram1_run48.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a4))).map Grid.toRows)
private def box36652_1_gram1_run56 : Option (Grid 11) := box36652_1_gram1_run56Rows.map Grid.ofRows
private theorem box36652_1_gram1_run56_eq : (box36652_1_gram1_run48.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a4)) = box36652_1_gram1_run56 := by decide +kernel

private def box36652_1_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram1_run56.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a032903120))).map Grid.toRows)
private def box36652_1_gram1_run64 : Option (Grid 11) := box36652_1_gram1_run64Rows.map Grid.ofRows
private theorem box36652_1_gram1_run64_eq : (box36652_1_gram1_run56.bind (run row36652Orientation.signs 8 0xa0737063a392a0929062605293424381a0517051904142a032903120)) = box36652_1_gram1_run64 := by decide +kernel

private def box36652_1_gram1_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram1_run64.bind (run row36652Orientation.signs 6 0xa0737063a392a09290626052))).map Grid.toRows)
private def box36652_1_gram1_run72 : Option (Grid 11) := box36652_1_gram1_run72Rows.map Grid.ofRows
private theorem box36652_1_gram1_run72_eq : (box36652_1_gram1_run64.bind (run row36652Orientation.signs 6 0xa0737063a392a09290626052)) = box36652_1_gram1_run72 := by decide +kernel

private theorem box36652_1_gram1_run : box36652_1_gram0_left.bind (run row36652Orientation.signs 78 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073986393a243a240a2a492a041a38774a532856194a8549854a254a1549154a49295424210538642862186648561858265) = box36652_1_gram1_run72 :=
  run_from_eq row36652Orientation.signs 8 70 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073986393a243a240a2a492a041a38774a532856194a8549854a254a1549154a49295424210538642862186648561858265 box36652_1_gram1_run0_eq (run_from_eq row36652Orientation.signs 8 62 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073986393a243a240a2a492a041a38774a532856194a8549854a254a1549154a492 box36652_1_gram1_run8_eq (run_from_eq row36652Orientation.signs 8 54 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073986393a243a240a2a492a041a38774a5 box36652_1_gram1_run16_eq (run_from_eq row36652Orientation.signs 8 46 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073 box36652_1_gram1_run24_eq (run_from_eq row36652Orientation.signs 8 38 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a387428621863276 box36652_1_gram1_run32_eq (run_from_eq row36652Orientation.signs 8 30 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0 box36652_1_gram1_run40_eq (run_from_eq row36652Orientation.signs 8 22 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a2 box36652_1_gram1_run48_eq (run_from_eq row36652Orientation.signs 8 14 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a4 box36652_1_gram1_run56_eq (run_from_eq row36652Orientation.signs 8 6 0xa0737063a392a0929062605293424381a0517051904142a032903120 box36652_1_gram1_run64_eq (box36652_1_gram1_run72_eq)))))))))

def box36652_1_gram1 : Tree 11 := .close 78 0xa0737063a392a0929062605293424381a0517051904142a03290312021a9658732767285716575a490a450a493849854a254a154a0739863916393a243a240a2a49261529542a041904142a0a120712031206587a38742862186327671a57285647575a49384a854a254a073986393a243a240a2a492a041a38774a532856194a8549854a254a1549154a49295424210538642862186648561858265
private theorem box36652_1_gram1_checked : box36652_1_gram1.checkToFrom row36652Orientation.signs (fun _ => false) box36652_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box36652_1_gram1_run (by decide +kernel)

private def box36652_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram0_right.bind (run row36652Orientation.signs 3 0xa05150626052))).map Grid.toRows)
private def box36652_1_gram2_run0 : Option (Grid 11) := box36652_1_gram2_run0Rows.map Grid.ofRows
private theorem box36652_1_gram2_run0_eq : (box36652_1_gram0_right.bind (run row36652Orientation.signs 3 0xa05150626052)) = box36652_1_gram2_run0 := by decide +kernel

private theorem box36652_1_gram2_run : box36652_1_gram0_right.bind (run row36652Orientation.signs 3 0xa05150626052) = box36652_1_gram2_run0 :=
  box36652_1_gram2_run0_eq

private def box36652_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_1_gram2_run0 0 0 6 10 (-87465284641351) false).map Grid.toRows)
private def box36652_1_gram2_left : Option (Grid 11) := box36652_1_gram2_leftRows.map Grid.ofRows
private theorem box36652_1_gram2_left_eq : splitChild? row36652Orientation.signs box36652_1_gram2_run0 0 0 6 10 (-87465284641351) false = box36652_1_gram2_left := by decide +kernel

private def box36652_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_1_gram2_run0 0 0 6 10 (-87465284641351) true).map Grid.toRows)
private def box36652_1_gram2_right : Option (Grid 11) := box36652_1_gram2_rightRows.map Grid.ofRows
private theorem box36652_1_gram2_right_eq : splitChild? row36652Orientation.signs box36652_1_gram2_run0 0 0 6 10 (-87465284641351) true = box36652_1_gram2_right := by decide +kernel

private def box36652_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram2_left.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0519041a387a37650a4a854a254a07340a2a492a041421021a9a387a854a654a254a1549154a492645295424286645264a942866485826565a2))).map Grid.toRows)
private def box36652_1_gram3_run0 : Option (Grid 11) := box36652_1_gram3_run0Rows.map Grid.ofRows
private theorem box36652_1_gram3_run0_eq : (box36652_1_gram2_left.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0519041a387a37650a4a854a254a07340a2a492a041421021a9a387a854a654a254a1549154a492645295424286645264a942866485826565a2)) = box36652_1_gram3_run0 := by decide +kernel

private def box36652_1_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram3_run0.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0519041a387a37650a4a854a254a07340a2a492a041421021a9a387a854a654a254a1549154a4926452))).map Grid.toRows)
private def box36652_1_gram3_run8 : Option (Grid 11) := box36652_1_gram3_run8Rows.map Grid.ofRows
private theorem box36652_1_gram3_run8_eq : (box36652_1_gram3_run0.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0519041a387a37650a4a854a254a07340a2a492a041421021a9a387a854a654a254a1549154a4926452)) = box36652_1_gram3_run8 := by decide +kernel

private def box36652_1_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram3_run8.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0519041a387a37650a4a854a254a07340a2a492a041421021a9))).map Grid.toRows)
private def box36652_1_gram3_run16 : Option (Grid 11) := box36652_1_gram3_run16Rows.map Grid.ofRows
private theorem box36652_1_gram3_run16_eq : (box36652_1_gram3_run8.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0519041a387a37650a4a854a254a07340a2a492a041421021a9)) = box36652_1_gram3_run16 := by decide +kernel

private def box36652_1_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram3_run16.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0519041a387a37650a4))).map Grid.toRows)
private def box36652_1_gram3_run24 : Option (Grid 11) := box36652_1_gram3_run24Rows.map Grid.ofRows
private theorem box36652_1_gram3_run24_eq : (box36652_1_gram3_run16.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0519041a387a37650a4)) = box36652_1_gram3_run24 := by decide +kernel

private def box36652_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram3_run24.bind (run row36652Orientation.signs 4 0xa096a073706360a2))).map Grid.toRows)
private def box36652_1_gram3_run32 : Option (Grid 11) := box36652_1_gram3_run32Rows.map Grid.ofRows
private theorem box36652_1_gram3_run32_eq : (box36652_1_gram3_run24.bind (run row36652Orientation.signs 4 0xa096a073706360a2)) = box36652_1_gram3_run32 := by decide +kernel

private theorem box36652_1_gram3_run : box36652_1_gram2_left.bind (run row36652Orientation.signs 36 0xa096a073706360a2a09290626052a0519041a387a37650a4a854a254a07340a2a492a041421021a9a387a854a654a254a1549154a492645295424286645264a942866485826565a2) = box36652_1_gram3_run32 :=
  run_from_eq row36652Orientation.signs 8 28 0xa096a073706360a2a09290626052a0519041a387a37650a4a854a254a07340a2a492a041421021a9a387a854a654a254a1549154a492645295424286645264a942866485826565a2 box36652_1_gram3_run0_eq (run_from_eq row36652Orientation.signs 8 20 0xa096a073706360a2a09290626052a0519041a387a37650a4a854a254a07340a2a492a041421021a9a387a854a654a254a1549154a4926452 box36652_1_gram3_run8_eq (run_from_eq row36652Orientation.signs 8 12 0xa096a073706360a2a09290626052a0519041a387a37650a4a854a254a07340a2a492a041421021a9 box36652_1_gram3_run16_eq (run_from_eq row36652Orientation.signs 8 4 0xa096a073706360a2a09290626052a0519041a387a37650a4 box36652_1_gram3_run24_eq (box36652_1_gram3_run32_eq))))

def box36652_1_gram3 : Tree 11 := .close 36 0xa096a073706360a2a09290626052a0519041a387a37650a4a854a254a07340a2a492a041421021a9a387a854a654a254a1549154a492645295424286645264a942866485826565a2
private theorem box36652_1_gram3_checked : box36652_1_gram3.checkToFrom row36652Orientation.signs (fun _ => false) box36652_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box36652_1_gram3_run (by decide +kernel)

private def box36652_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram2_right.bind (run row36652Orientation.signs 8 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260316060a29062408190416130a063806360a24081a063806360a2318021858263a06360a293a797a632a6a376a06360a2))).map Grid.toRows)
private def box36652_1_gram4_run0 : Option (Grid 11) := box36652_1_gram4_run0Rows.map Grid.ofRows
private theorem box36652_1_gram4_run0_eq : (box36652_1_gram2_right.bind (run row36652Orientation.signs 8 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260316060a29062408190416130a063806360a24081a063806360a2318021858263a06360a293a797a632a6a376a06360a2)) = box36652_1_gram4_run0 := by decide +kernel

private def box36652_1_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram4_run0.bind (run row36652Orientation.signs 8 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260316060a29062408190416130a063806360a24081a063806360a2318021858263))).map Grid.toRows)
private def box36652_1_gram4_run8 : Option (Grid 11) := box36652_1_gram4_run8Rows.map Grid.ofRows
private theorem box36652_1_gram4_run8_eq : (box36652_1_gram4_run0.bind (run row36652Orientation.signs 8 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260316060a29062408190416130a063806360a24081a063806360a2318021858263)) = box36652_1_gram4_run8 := by decide +kernel

private def box36652_1_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram4_run8.bind (run row36652Orientation.signs 8 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260316060a29062408190416130a0638063))).map Grid.toRows)
private def box36652_1_gram4_run16 : Option (Grid 11) := box36652_1_gram4_run16Rows.map Grid.ofRows
private theorem box36652_1_gram4_run16_eq : (box36652_1_gram4_run8.bind (run row36652Orientation.signs 8 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260316060a29062408190416130a0638063)) = box36652_1_gram4_run16 := by decide +kernel

private def box36652_1_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram4_run16.bind (run row36652Orientation.signs 8 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260))).map Grid.toRows)
private def box36652_1_gram4_run24 : Option (Grid 11) := box36652_1_gram4_run24Rows.map Grid.ofRows
private theorem box36652_1_gram4_run24_eq : (box36652_1_gram4_run16.bind (run row36652Orientation.signs 8 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260)) = box36652_1_gram4_run24 := by decide +kernel

private def box36652_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram4_run24.bind (run row36652Orientation.signs 8 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a7))).map Grid.toRows)
private def box36652_1_gram4_run32 : Option (Grid 11) := box36652_1_gram4_run32Rows.map Grid.ofRows
private theorem box36652_1_gram4_run32_eq : (box36652_1_gram4_run24.bind (run row36652Orientation.signs 8 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a7)) = box36652_1_gram4_run32 := by decide +kernel

private def box36652_1_gram4_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram4_run32.bind (run row36652Orientation.signs 8 0x20a99263a063906393a260a290629041329093a797a6a06393a2))).map Grid.toRows)
private def box36652_1_gram4_run40 : Option (Grid 11) := box36652_1_gram4_run40Rows.map Grid.ofRows
private theorem box36652_1_gram4_run40_eq : (box36652_1_gram4_run32.bind (run row36652Orientation.signs 8 0x20a99263a063906393a260a290629041329093a797a6a06393a2)) = box36652_1_gram4_run40 := by decide +kernel

private def box36652_1_gram4_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_1_gram4_run40.bind (run row36652Orientation.signs 5 0x20a99263a063906393a2))).map Grid.toRows)
private def box36652_1_gram4_run48 : Option (Grid 11) := box36652_1_gram4_run48Rows.map Grid.ofRows
private theorem box36652_1_gram4_run48_eq : (box36652_1_gram4_run40.bind (run row36652Orientation.signs 5 0x20a99263a063906393a2)) = box36652_1_gram4_run48 := by decide +kernel

private theorem box36652_1_gram4_run : box36652_1_gram2_right.bind (run row36652Orientation.signs 53 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260316060a29062408190416130a063806360a24081a063806360a2318021858263a06360a293a797a632a6a376a06360a2) = box36652_1_gram4_run48 :=
  run_from_eq row36652Orientation.signs 8 45 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260316060a29062408190416130a063806360a24081a063806360a2318021858263a06360a293a797a632a6a376a06360a2 box36652_1_gram4_run0_eq (run_from_eq row36652Orientation.signs 8 37 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260316060a29062408190416130a063806360a24081a063806360a2318021858263 box36652_1_gram4_run8_eq (run_from_eq row36652Orientation.signs 8 29 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260316060a29062408190416130a0638063 box36652_1_gram4_run16_eq (run_from_eq row36652Orientation.signs 8 21 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260 box36652_1_gram4_run24_eq (run_from_eq row36652Orientation.signs 8 13 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a7 box36652_1_gram4_run32_eq (run_from_eq row36652Orientation.signs 8 5 0x20a99263a063906393a260a290629041329093a797a6a06393a2 box36652_1_gram4_run40_eq (box36652_1_gram4_run48_eq))))))

def box36652_1_gram4 : Tree 11 := .close 53 0x20a99263a063906393a260a290629041329093a797a6a06393a260a2a3629062a63291326032329093a72163a06393a2a3629062904132903260316060a29062408190416130a063806360a24081a063806360a2318021858263a06360a293a797a632a6a376a06360a2
private theorem box36652_1_gram4_checked : box36652_1_gram4.checkToFrom row36652Orientation.signs (fun _ => false) box36652_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box36652_1_gram4_run (by decide +kernel)

def box36652_1_gram2 : Tree 11 := .split 3 0xa05150626052 6 10 (-87465284641351) box36652_1_gram3 box36652_1_gram4
private theorem box36652_1_gram2_checked : box36652_1_gram2.checkToFrom row36652Orientation.signs (fun _ => false) box36652_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box36652_1_gram2_run box36652_1_gram2_left_eq box36652_1_gram2_right_eq box36652_1_gram3_checked box36652_1_gram4_checked

def box36652_1_gram0 : Tree 11 := .split 15 0xa0734081a38793766184a154915474838073706395a2a692a45142515041 5 6 (100261035158283) box36652_1_gram1 box36652_1_gram2
private theorem box36652_1_gram0_checked : box36652_1_gram0.checkToFrom row36652Orientation.signs (fun _ => false) box36652_1_start = true :=
  Tree.checkToFrom_split_eq box36652_1_gram0_run box36652_1_gram0_left_eq box36652_1_gram0_right_eq box36652_1_gram1_checked box36652_1_gram2_checked

def box36652_1 : CoherenceTree 11 := .box box36652_1_gram0

theorem box36652_1_checked : box36652_1.withAngles row36652Pattern row36652Orientation.signs row36652Cuts
    (fun _ _ => false) (194647598996347, 195077464062342) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36652Pattern) (s := row36652Orientation.signs) (cuts := row36652Cuts)
    (finish := (fun _ _ => false)) (b := (194647598996347, 195077464062342)) (t := box36652_1_gram0)
    box36652_1_start_eq box36652_1_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
