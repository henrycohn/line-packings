module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36652Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36652Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36652 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36652_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36652Pattern row36652Cuts (195077464062342, 195507329128337)))).map Grid.toRows)
private def box36652_2_start : Option (Grid 11) := box36652_2_startRows.map Grid.ofRows
private theorem box36652_2_start_eq : (some (angleStart row36652Pattern row36652Cuts (195077464062342, 195507329128337))) = box36652_2_start := by decide +kernel

private def box36652_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_start.bind (run row36652Orientation.signs 8 0x40816184a154915474838073706395a2a69242515041))).map Grid.toRows)
private def box36652_2_gram0_run0 : Option (Grid 11) := box36652_2_gram0_run0Rows.map Grid.ofRows
private theorem box36652_2_gram0_run0_eq : (box36652_2_start.bind (run row36652Orientation.signs 8 0x40816184a154915474838073706395a2a69242515041)) = box36652_2_gram0_run0 := by decide +kernel

private def box36652_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram0_run0.bind (run row36652Orientation.signs 3 0x40816184a154))).map Grid.toRows)
private def box36652_2_gram0_run8 : Option (Grid 11) := box36652_2_gram0_run8Rows.map Grid.ofRows
private theorem box36652_2_gram0_run8_eq : (box36652_2_gram0_run0.bind (run row36652Orientation.signs 3 0x40816184a154)) = box36652_2_gram0_run8 := by decide +kernel

private theorem box36652_2_gram0_run : box36652_2_start.bind (run row36652Orientation.signs 11 0x40816184a154915474838073706395a2a69242515041) = box36652_2_gram0_run8 :=
  run_from_eq row36652Orientation.signs 8 3 0x40816184a154915474838073706395a2a69242515041 box36652_2_gram0_run0_eq (box36652_2_gram0_run8_eq)

private def box36652_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_2_gram0_run8 0 0 6 10 (-100878046623140) false).map Grid.toRows)
private def box36652_2_gram0_left : Option (Grid 11) := box36652_2_gram0_leftRows.map Grid.ofRows
private theorem box36652_2_gram0_left_eq : splitChild? row36652Orientation.signs box36652_2_gram0_run8 0 0 6 10 (-100878046623140) false = box36652_2_gram0_left := by decide +kernel

private def box36652_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_2_gram0_run8 0 0 6 10 (-100878046623140) true).map Grid.toRows)
private def box36652_2_gram0_right : Option (Grid 11) := box36652_2_gram0_rightRows.map Grid.ofRows
private theorem box36652_2_gram0_right_eq : splitChild? row36652Orientation.signs box36652_2_gram0_run8 0 0 6 10 (-100878046623140) true = box36652_2_gram0_right := by decide +kernel

private def box36652_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram0_left.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a3874286a37682a575a4a854a254a154a863a492428664a7a687a387a37674a5a854a492428682a5618464a9a876648565a2))).map Grid.toRows)
private def box36652_2_gram1_run0 : Option (Grid 11) := box36652_2_gram1_run0Rows.map Grid.ofRows
private theorem box36652_2_gram1_run0_eq : (box36652_2_gram0_left.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a3874286a37682a575a4a854a254a154a863a492428664a7a687a387a37674a5a854a492428682a5618464a9a876648565a2)) = box36652_2_gram1_run0 := by decide +kernel

private def box36652_2_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram1_run0.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a3874286a37682a575a4a854a254a154a863a492428664a7a687a387a37674a5a854))).map Grid.toRows)
private def box36652_2_gram1_run8 : Option (Grid 11) := box36652_2_gram1_run8Rows.map Grid.ofRows
private theorem box36652_2_gram1_run8_eq : (box36652_2_gram1_run0.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a3874286a37682a575a4a854a254a154a863a492428664a7a687a387a37674a5a854)) = box36652_2_gram1_run8 := by decide +kernel

private def box36652_2_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram1_run8.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a3874286a37682a575a4a854a254a154a863))).map Grid.toRows)
private def box36652_2_gram1_run16 : Option (Grid 11) := box36652_2_gram1_run16Rows.map Grid.ofRows
private theorem box36652_2_gram1_run16_eq : (box36652_2_gram1_run8.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a3874286a37682a575a4a854a254a154a863)) = box36652_2_gram1_run16 := by decide +kernel

private def box36652_2_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram1_run16.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a387))).map Grid.toRows)
private def box36652_2_gram1_run24 : Option (Grid 11) := box36652_2_gram1_run24Rows.map Grid.ofRows
private theorem box36652_2_gram1_run24_eq : (box36652_2_gram1_run16.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a387)) = box36652_2_gram1_run24 := by decide +kernel

private def box36652_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram1_run24.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863))).map Grid.toRows)
private def box36652_2_gram1_run32 : Option (Grid 11) := box36652_2_gram1_run32Rows.map Grid.ofRows
private theorem box36652_2_gram1_run32_eq : (box36652_2_gram1_run24.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863)) = box36652_2_gram1_run32 := by decide +kernel

private def box36652_2_gram1_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram1_run32.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542))).map Grid.toRows)
private def box36652_2_gram1_run40 : Option (Grid 11) := box36652_2_gram1_run40Rows.map Grid.ofRows
private theorem box36652_2_gram1_run40_eq : (box36652_2_gram1_run32.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542)) = box36652_2_gram1_run40 := by decide +kernel

private def box36652_2_gram1_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram1_run40.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a4))).map Grid.toRows)
private def box36652_2_gram1_run48 : Option (Grid 11) := box36652_2_gram1_run48Rows.map Grid.ofRows
private theorem box36652_2_gram1_run48_eq : (box36652_2_gram1_run40.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a4)) = box36652_2_gram1_run48 := by decide +kernel

private def box36652_2_gram1_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram1_run48.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0))).map Grid.toRows)
private def box36652_2_gram1_run56 : Option (Grid 11) := box36652_2_gram1_run56Rows.map Grid.ofRows
private theorem box36652_2_gram1_run56_eq : (box36652_2_gram1_run48.bind (run row36652Orientation.signs 8 0x20a9a254a073706360a2a492a09290626052a0519041504142a0)) = box36652_2_gram1_run56 := by decide +kernel

private def box36652_2_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram1_run56.bind (run row36652Orientation.signs 5 0x20a9a254a073706360a2))).map Grid.toRows)
private def box36652_2_gram1_run64 : Option (Grid 11) := box36652_2_gram1_run64Rows.map Grid.ofRows
private theorem box36652_2_gram1_run64_eq : (box36652_2_gram1_run56.bind (run row36652Orientation.signs 5 0x20a9a254a073706360a2)) = box36652_2_gram1_run64 := by decide +kernel

private theorem box36652_2_gram1_run : box36652_2_gram0_left.bind (run row36652Orientation.signs 69 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a3874286a37682a575a4a854a254a154a863a492428664a7a687a387a37674a5a854a492428682a5618464a9a876648565a2) = box36652_2_gram1_run64 :=
  run_from_eq row36652Orientation.signs 8 61 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a3874286a37682a575a4a854a254a154a863a492428664a7a687a387a37674a5a854a492428682a5618464a9a876648565a2 box36652_2_gram1_run0_eq (run_from_eq row36652Orientation.signs 8 53 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a3874286a37682a575a4a854a254a154a863a492428664a7a687a387a37674a5a854 box36652_2_gram1_run8_eq (run_from_eq row36652Orientation.signs 8 45 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a3874286a37682a575a4a854a254a154a863 box36652_2_gram1_run16_eq (run_from_eq row36652Orientation.signs 8 37 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a387 box36652_2_gram1_run24_eq (run_from_eq row36652Orientation.signs 8 29 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863 box36652_2_gram1_run32_eq (run_from_eq row36652Orientation.signs 8 21 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542 box36652_2_gram1_run40_eq (run_from_eq row36652Orientation.signs 8 13 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a4 box36652_2_gram1_run48_eq (run_from_eq row36652Orientation.signs 8 5 0x20a9a254a073706360a2a492a09290626052a0519041504142a0 box36652_2_gram1_run56_eq (box36652_2_gram1_run64_eq))))))))

def box36652_2_gram1 : Tree 11 := .close 69 0x20a9a254a073706360a2a492a09290626052a0519041504142a0a1206587a38742862186a37675a482a450a4a854a254a154915440a2a4929542a05142a0428682a550a4a254a073a863a4926152a04121a964a7a6876587a3874286a37682a575a4a854a254a154a863a492428664a7a687a387a37674a5a854a492428682a5618464a9a876648565a2
private theorem box36652_2_gram1_checked : box36652_2_gram1.checkToFrom row36652Orientation.signs (fun _ => false) box36652_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box36652_2_gram1_run (by decide +kernel)

private def box36652_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram0_right.bind (run row36652Orientation.signs 5 0xa073986393a797a6a376))).map Grid.toRows)
private def box36652_2_gram2_run0 : Option (Grid 11) := box36652_2_gram2_run0Rows.map Grid.ofRows
private theorem box36652_2_gram2_run0_eq : (box36652_2_gram0_right.bind (run row36652Orientation.signs 5 0xa073986393a797a6a376)) = box36652_2_gram2_run0 := by decide +kernel

private theorem box36652_2_gram2_run : box36652_2_gram0_right.bind (run row36652Orientation.signs 5 0xa073986393a797a6a376) = box36652_2_gram2_run0 :=
  box36652_2_gram2_run0_eq

private def box36652_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_2_gram2_run0 0 0 5 6 (102802239568887) false).map Grid.toRows)
private def box36652_2_gram2_left : Option (Grid 11) := box36652_2_gram2_leftRows.map Grid.ofRows
private theorem box36652_2_gram2_left_eq : splitChild? row36652Orientation.signs box36652_2_gram2_run0 0 0 5 6 (102802239568887) false = box36652_2_gram2_left := by decide +kernel

private def box36652_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_2_gram2_run0 0 0 5 6 (102802239568887) true).map Grid.toRows)
private def box36652_2_gram2_right : Option (Grid 11) := box36652_2_gram2_rightRows.map Grid.ofRows
private theorem box36652_2_gram2_right_eq : splitChild? row36652Orientation.signs box36652_2_gram2_run0 0 0 5 6 (102802239568887) true = box36652_2_gram2_right := by decide +kernel

private def box36652_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram2_left.bind (run row36652Orientation.signs 8 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a0419041312093a797a642a632a64396218665a4619493849854a654a254a154915464a2a49295424381421042862186648561858265))).map Grid.toRows)
private def box36652_2_gram3_run0 : Option (Grid 11) := box36652_2_gram3_run0Rows.map Grid.ofRows
private theorem box36652_2_gram3_run0_eq : (box36652_2_gram2_left.bind (run row36652Orientation.signs 8 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a0419041312093a797a642a632a64396218665a4619493849854a654a254a154915464a2a49295424381421042862186648561858265)) = box36652_2_gram3_run0 := by decide +kernel

private def box36652_2_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram3_run0.bind (run row36652Orientation.signs 8 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a0419041312093a797a642a632a64396218665a4619493849854a654a254a154915464a2a492))).map Grid.toRows)
private def box36652_2_gram3_run8 : Option (Grid 11) := box36652_2_gram3_run8Rows.map Grid.ofRows
private theorem box36652_2_gram3_run8_eq : (box36652_2_gram3_run0.bind (run row36652Orientation.signs 8 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a0419041312093a797a642a632a64396218665a4619493849854a654a254a154915464a2a492)) = box36652_2_gram3_run8 := by decide +kernel

private def box36652_2_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram3_run8.bind (run row36652Orientation.signs 8 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a0419041312093a797a642a632a64396218665a46194))).map Grid.toRows)
private def box36652_2_gram3_run16 : Option (Grid 11) := box36652_2_gram3_run16Rows.map Grid.ofRows
private theorem box36652_2_gram3_run16_eq : (box36652_2_gram3_run8.bind (run row36652Orientation.signs 8 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a0419041312093a797a642a632a64396218665a46194)) = box36652_2_gram3_run16 := by decide +kernel

private def box36652_2_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram3_run16.bind (run row36652Orientation.signs 8 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a04190413120))).map Grid.toRows)
private def box36652_2_gram3_run24 : Option (Grid 11) := box36652_2_gram3_run24Rows.map Grid.ofRows
private theorem box36652_2_gram3_run24_eq : (box36652_2_gram3_run16.bind (run row36652Orientation.signs 8 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a04190413120)) = box36652_2_gram3_run24 := by decide +kernel

private def box36652_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram3_run24.bind (run row36652Orientation.signs 8 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a063))).map Grid.toRows)
private def box36652_2_gram3_run32 : Option (Grid 11) := box36652_2_gram3_run32Rows.map Grid.ofRows
private theorem box36652_2_gram3_run32_eq : (box36652_2_gram3_run24.bind (run row36652Orientation.signs 8 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a063)) = box36652_2_gram3_run32 := by decide +kernel

private def box36652_2_gram3_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram3_run32.bind (run row36652Orientation.signs 8 0x906393a260a2906293424381a041904142a032903120321021a932a6))).map Grid.toRows)
private def box36652_2_gram3_run40 : Option (Grid 11) := box36652_2_gram3_run40Rows.map Grid.ofRows
private theorem box36652_2_gram3_run40_eq : (box36652_2_gram3_run32.bind (run row36652Orientation.signs 8 0x906393a260a2906293424381a041904142a032903120321021a932a6)) = box36652_2_gram3_run40 := by decide +kernel

private def box36652_2_gram3_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram3_run40.bind (run row36652Orientation.signs 6 0x906393a260a2906293424381))).map Grid.toRows)
private def box36652_2_gram3_run48 : Option (Grid 11) := box36652_2_gram3_run48Rows.map Grid.ofRows
private theorem box36652_2_gram3_run48_eq : (box36652_2_gram3_run40.bind (run row36652Orientation.signs 6 0x906393a260a2906293424381)) = box36652_2_gram3_run48 := by decide +kernel

private theorem box36652_2_gram3_run : box36652_2_gram2_left.bind (run row36652Orientation.signs 54 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a0419041312093a797a642a632a64396218665a4619493849854a654a254a154915464a2a49295424381421042862186648561858265) = box36652_2_gram3_run48 :=
  run_from_eq row36652Orientation.signs 8 46 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a0419041312093a797a642a632a64396218665a4619493849854a654a254a154915464a2a49295424381421042862186648561858265 box36652_2_gram3_run0_eq (run_from_eq row36652Orientation.signs 8 38 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a0419041312093a797a642a632a64396218665a4619493849854a654a254a154915464a2a492 box36652_2_gram3_run8_eq (run_from_eq row36652Orientation.signs 8 30 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a0419041312093a797a642a632a64396218665a46194 box36652_2_gram3_run16_eq (run_from_eq row36652Orientation.signs 8 22 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a04190413120 box36652_2_gram3_run24_eq (run_from_eq row36652Orientation.signs 8 14 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a063 box36652_2_gram3_run32_eq (run_from_eq row36652Orientation.signs 8 6 0x906393a260a2906293424381a041904142a032903120321021a932a6 box36652_2_gram3_run40_eq (box36652_2_gram3_run48_eq))))))

def box36652_2_gram3 : Tree 11 := .close 54 0x906393a260a2906293424381a041904142a032903120321021a932a690a49384a254a1549863a1639163a06360a240a2a49261526032a0419041312093a797a642a632a64396218665a4619493849854a654a254a154915464a2a49295424381421042862186648561858265
private theorem box36652_2_gram3_checked : box36652_2_gram3.checkToFrom row36652Orientation.signs (fun _ => false) box36652_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box36652_2_gram3_run (by decide +kernel)

private def box36652_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram2_right.bind (run row36652Orientation.signs 8 0x904190624081806360a2a05150626052))).map Grid.toRows)
private def box36652_2_gram4_run0 : Option (Grid 11) := box36652_2_gram4_run0Rows.map Grid.ofRows
private theorem box36652_2_gram4_run0_eq : (box36652_2_gram2_right.bind (run row36652Orientation.signs 8 0x904190624081806360a2a05150626052)) = box36652_2_gram4_run0 := by decide +kernel

private theorem box36652_2_gram4_run : box36652_2_gram2_right.bind (run row36652Orientation.signs 8 0x904190624081806360a2a05150626052) = box36652_2_gram4_run0 :=
  box36652_2_gram4_run0_eq

private def box36652_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_2_gram4_run0 0 0 6 10 (-53563405370542) false).map Grid.toRows)
private def box36652_2_gram4_left : Option (Grid 11) := box36652_2_gram4_leftRows.map Grid.ofRows
private theorem box36652_2_gram4_left_eq : splitChild? row36652Orientation.signs box36652_2_gram4_run0 0 0 6 10 (-53563405370542) false = box36652_2_gram4_left := by decide +kernel

private def box36652_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_2_gram4_run0 0 0 6 10 (-53563405370542) true).map Grid.toRows)
private def box36652_2_gram4_right : Option (Grid 11) := box36652_2_gram4_rightRows.map Grid.ofRows
private theorem box36652_2_gram4_right_eq : splitChild? row36652Orientation.signs box36652_2_gram4_run0 0 0 6 10 (-53563405370542) true = box36652_2_gram4_right := by decide +kernel

private def box36652_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram4_left.bind (run row36652Orientation.signs 1 0x65a2))).map Grid.toRows)
private def box36652_2_gram5_run0 : Option (Grid 11) := box36652_2_gram5_run0Rows.map Grid.ofRows
private theorem box36652_2_gram5_run0_eq : (box36652_2_gram4_left.bind (run row36652Orientation.signs 1 0x65a2)) = box36652_2_gram5_run0 := by decide +kernel

private theorem box36652_2_gram5_run : box36652_2_gram4_left.bind (run row36652Orientation.signs 1 0x65a2) = box36652_2_gram5_run0 :=
  box36652_2_gram5_run0_eq

private def box36652_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_2_gram5_run0 0 0 5 6 (146115236017934) false).map Grid.toRows)
private def box36652_2_gram5_left : Option (Grid 11) := box36652_2_gram5_leftRows.map Grid.ofRows
private theorem box36652_2_gram5_left_eq : splitChild? row36652Orientation.signs box36652_2_gram5_run0 0 0 5 6 (146115236017934) false = box36652_2_gram5_left := by decide +kernel

private def box36652_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_2_gram5_run0 0 0 5 6 (146115236017934) true).map Grid.toRows)
private def box36652_2_gram5_right : Option (Grid 11) := box36652_2_gram5_rightRows.map Grid.ofRows
private theorem box36652_2_gram5_right_eq : splitChild? row36652Orientation.signs box36652_2_gram5_run0 0 0 5 6 (146115236017934) true = box36652_2_gram5_right := by decide +kernel

private def box36652_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram5_left.bind (run row36652Orientation.signs 8 0xa063a09290626052a051904150a4a2549163a06360a2a4926152a041316042106194219493849854a254a154a49264526152954243814286648521858265))).map Grid.toRows)
private def box36652_2_gram6_run0 : Option (Grid 11) := box36652_2_gram6_run0Rows.map Grid.ofRows
private theorem box36652_2_gram6_run0_eq : (box36652_2_gram5_left.bind (run row36652Orientation.signs 8 0xa063a09290626052a051904150a4a2549163a06360a2a4926152a041316042106194219493849854a254a154a49264526152954243814286648521858265)) = box36652_2_gram6_run0 := by decide +kernel

private def box36652_2_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram6_run0.bind (run row36652Orientation.signs 8 0xa063a09290626052a051904150a4a2549163a06360a2a4926152a041316042106194219493849854a254a154a492))).map Grid.toRows)
private def box36652_2_gram6_run8 : Option (Grid 11) := box36652_2_gram6_run8Rows.map Grid.ofRows
private theorem box36652_2_gram6_run8_eq : (box36652_2_gram6_run0.bind (run row36652Orientation.signs 8 0xa063a09290626052a051904150a4a2549163a06360a2a4926152a041316042106194219493849854a254a154a492)) = box36652_2_gram6_run8 := by decide +kernel

private def box36652_2_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram6_run8.bind (run row36652Orientation.signs 8 0xa063a09290626052a051904150a4a2549163a06360a2a4926152a0413160))).map Grid.toRows)
private def box36652_2_gram6_run16 : Option (Grid 11) := box36652_2_gram6_run16Rows.map Grid.ofRows
private theorem box36652_2_gram6_run16_eq : (box36652_2_gram6_run8.bind (run row36652Orientation.signs 8 0xa063a09290626052a051904150a4a2549163a06360a2a4926152a0413160)) = box36652_2_gram6_run16 := by decide +kernel

private def box36652_2_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram6_run16.bind (run row36652Orientation.signs 7 0xa063a09290626052a051904150a4))).map Grid.toRows)
private def box36652_2_gram6_run24 : Option (Grid 11) := box36652_2_gram6_run24Rows.map Grid.ofRows
private theorem box36652_2_gram6_run24_eq : (box36652_2_gram6_run16.bind (run row36652Orientation.signs 7 0xa063a09290626052a051904150a4)) = box36652_2_gram6_run24 := by decide +kernel

private theorem box36652_2_gram6_run : box36652_2_gram5_left.bind (run row36652Orientation.signs 31 0xa063a09290626052a051904150a4a2549163a06360a2a4926152a041316042106194219493849854a254a154a49264526152954243814286648521858265) = box36652_2_gram6_run24 :=
  run_from_eq row36652Orientation.signs 8 23 0xa063a09290626052a051904150a4a2549163a06360a2a4926152a041316042106194219493849854a254a154a49264526152954243814286648521858265 box36652_2_gram6_run0_eq (run_from_eq row36652Orientation.signs 8 15 0xa063a09290626052a051904150a4a2549163a06360a2a4926152a041316042106194219493849854a254a154a492 box36652_2_gram6_run8_eq (run_from_eq row36652Orientation.signs 8 7 0xa063a09290626052a051904150a4a2549163a06360a2a4926152a0413160 box36652_2_gram6_run16_eq (box36652_2_gram6_run24_eq)))

def box36652_2_gram6 : Tree 11 := .close 31 0xa063a09290626052a051904150a4a2549163a06360a2a4926152a041316042106194219493849854a254a154a49264526152954243814286648521858265
private theorem box36652_2_gram6_checked : box36652_2_gram6.checkToFrom row36652Orientation.signs (fun _ => false) box36652_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box36652_2_gram6_run (by decide +kernel)

private def box36652_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram5_right.bind (run row36652Orientation.signs 8 0x9842983242a032909230932093a797a632a690a6826565a4a654a254a0549054a06360a240a2a4926452a05132604210429542852185826550929562))).map Grid.toRows)
private def box36652_2_gram7_run0 : Option (Grid 11) := box36652_2_gram7_run0Rows.map Grid.ofRows
private theorem box36652_2_gram7_run0_eq : (box36652_2_gram5_right.bind (run row36652Orientation.signs 8 0x9842983242a032909230932093a797a632a690a6826565a4a654a254a0549054a06360a240a2a4926452a05132604210429542852185826550929562)) = box36652_2_gram7_run0 := by decide +kernel

private def box36652_2_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram7_run0.bind (run row36652Orientation.signs 8 0x9842983242a032909230932093a797a632a690a6826565a4a654a254a0549054a06360a240a2a4926452a051))).map Grid.toRows)
private def box36652_2_gram7_run8 : Option (Grid 11) := box36652_2_gram7_run8Rows.map Grid.ofRows
private theorem box36652_2_gram7_run8_eq : (box36652_2_gram7_run0.bind (run row36652Orientation.signs 8 0x9842983242a032909230932093a797a632a690a6826565a4a654a254a0549054a06360a240a2a4926452a051)) = box36652_2_gram7_run8 := by decide +kernel

private def box36652_2_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram7_run8.bind (run row36652Orientation.signs 8 0x9842983242a032909230932093a797a632a690a6826565a4a654a254))).map Grid.toRows)
private def box36652_2_gram7_run16 : Option (Grid 11) := box36652_2_gram7_run16Rows.map Grid.ofRows
private theorem box36652_2_gram7_run16_eq : (box36652_2_gram7_run8.bind (run row36652Orientation.signs 8 0x9842983242a032909230932093a797a632a690a6826565a4a654a254)) = box36652_2_gram7_run16 := by decide +kernel

private def box36652_2_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram7_run16.bind (run row36652Orientation.signs 6 0x9842983242a0329092309320))).map Grid.toRows)
private def box36652_2_gram7_run24 : Option (Grid 11) := box36652_2_gram7_run24Rows.map Grid.ofRows
private theorem box36652_2_gram7_run24_eq : (box36652_2_gram7_run16.bind (run row36652Orientation.signs 6 0x9842983242a0329092309320)) = box36652_2_gram7_run24 := by decide +kernel

private theorem box36652_2_gram7_run : box36652_2_gram5_right.bind (run row36652Orientation.signs 30 0x9842983242a032909230932093a797a632a690a6826565a4a654a254a0549054a06360a240a2a4926452a05132604210429542852185826550929562) = box36652_2_gram7_run24 :=
  run_from_eq row36652Orientation.signs 8 22 0x9842983242a032909230932093a797a632a690a6826565a4a654a254a0549054a06360a240a2a4926452a05132604210429542852185826550929562 box36652_2_gram7_run0_eq (run_from_eq row36652Orientation.signs 8 14 0x9842983242a032909230932093a797a632a690a6826565a4a654a254a0549054a06360a240a2a4926452a051 box36652_2_gram7_run8_eq (run_from_eq row36652Orientation.signs 8 6 0x9842983242a032909230932093a797a632a690a6826565a4a654a254 box36652_2_gram7_run16_eq (box36652_2_gram7_run24_eq)))

def box36652_2_gram7 : Tree 11 := .close 30 0x9842983242a032909230932093a797a632a690a6826565a4a654a254a0549054a06360a240a2a4926452a05132604210429542852185826550929562
private theorem box36652_2_gram7_checked : box36652_2_gram7.checkToFrom row36652Orientation.signs (fun _ => false) box36652_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box36652_2_gram7_run (by decide +kernel)

def box36652_2_gram5 : Tree 11 := .split 1 0x65a2 5 6 (146115236017934) box36652_2_gram6 box36652_2_gram7
private theorem box36652_2_gram5_checked : box36652_2_gram5.checkToFrom row36652Orientation.signs (fun _ => false) box36652_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box36652_2_gram5_run box36652_2_gram5_left_eq box36652_2_gram5_right_eq box36652_2_gram6_checked box36652_2_gram7_checked

private def box36652_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_2_gram4_right.bind (run row36652Orientation.signs 5 0x932093a797a632a6a376))).map Grid.toRows)
private def box36652_2_gram8_run0 : Option (Grid 11) := box36652_2_gram8_run0Rows.map Grid.ofRows
private theorem box36652_2_gram8_run0_eq : (box36652_2_gram4_right.bind (run row36652Orientation.signs 5 0x932093a797a632a6a376)) = box36652_2_gram8_run0 := by decide +kernel

private theorem box36652_2_gram8_run : box36652_2_gram4_right.bind (run row36652Orientation.signs 5 0x932093a797a632a6a376) = box36652_2_gram8_run0 :=
  box36652_2_gram8_run0_eq

def box36652_2_gram8 : Tree 11 := .close 5 0x932093a797a632a6a376
private theorem box36652_2_gram8_checked : box36652_2_gram8.checkToFrom row36652Orientation.signs (fun _ => false) box36652_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box36652_2_gram8_run (by decide +kernel)

def box36652_2_gram4 : Tree 11 := .split 8 0x904190624081806360a2a05150626052 6 10 (-53563405370542) box36652_2_gram5 box36652_2_gram8
private theorem box36652_2_gram4_checked : box36652_2_gram4.checkToFrom row36652Orientation.signs (fun _ => false) box36652_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box36652_2_gram4_run box36652_2_gram4_left_eq box36652_2_gram4_right_eq box36652_2_gram5_checked box36652_2_gram8_checked

def box36652_2_gram2 : Tree 11 := .split 5 0xa073986393a797a6a376 5 6 (102802239568887) box36652_2_gram3 box36652_2_gram4
private theorem box36652_2_gram2_checked : box36652_2_gram2.checkToFrom row36652Orientation.signs (fun _ => false) box36652_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box36652_2_gram2_run box36652_2_gram2_left_eq box36652_2_gram2_right_eq box36652_2_gram3_checked box36652_2_gram4_checked

def box36652_2_gram0 : Tree 11 := .split 11 0x40816184a154915474838073706395a2a69242515041 6 10 (-100878046623140) box36652_2_gram1 box36652_2_gram2
private theorem box36652_2_gram0_checked : box36652_2_gram0.checkToFrom row36652Orientation.signs (fun _ => false) box36652_2_start = true :=
  Tree.checkToFrom_split_eq box36652_2_gram0_run box36652_2_gram0_left_eq box36652_2_gram0_right_eq box36652_2_gram1_checked box36652_2_gram2_checked

def box36652_2 : CoherenceTree 11 := .box box36652_2_gram0

theorem box36652_2_checked : box36652_2.withAngles row36652Pattern row36652Orientation.signs row36652Cuts
    (fun _ _ => false) (195077464062342, 195507329128337) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36652Pattern) (s := row36652Orientation.signs) (cuts := row36652Cuts)
    (finish := (fun _ _ => false)) (b := (195077464062342, 195507329128337)) (t := box36652_2_gram0)
    box36652_2_start_eq box36652_2_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
