module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36652Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36652Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36652 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36652_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36652Pattern row36652Cuts (194217733930352, 194647598996347)))).map Grid.toRows)
private def box36652_0_start : Option (Grid 11) := box36652_0_startRows.map Grid.ofRows
private theorem box36652_0_start_eq : (some (angleStart row36652Pattern row36652Cuts (194217733930352, 194647598996347))) = box36652_0_start := by decide +kernel

private def box36652_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_start.bind (run row36652Orientation.signs 8 0xa0734081a38791547483706395a24251))).map Grid.toRows)
private def box36652_0_gram0_run0 : Option (Grid 11) := box36652_0_gram0_run0Rows.map Grid.ofRows
private theorem box36652_0_gram0_run0_eq : (box36652_0_start.bind (run row36652Orientation.signs 8 0xa0734081a38791547483706395a24251)) = box36652_0_gram0_run0 := by decide +kernel

private theorem box36652_0_gram0_run : box36652_0_start.bind (run row36652Orientation.signs 8 0xa0734081a38791547483706395a24251) = box36652_0_gram0_run0 :=
  box36652_0_gram0_run0_eq

private def box36652_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_0_gram0_run0 0 0 5 6 (97792759561887) false).map Grid.toRows)
private def box36652_0_gram0_left : Option (Grid 11) := box36652_0_gram0_leftRows.map Grid.ofRows
private theorem box36652_0_gram0_left_eq : splitChild? row36652Orientation.signs box36652_0_gram0_run0 0 0 5 6 (97792759561887) false = box36652_0_gram0_left := by decide +kernel

private def box36652_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_0_gram0_run0 0 0 5 6 (97792759561887) true).map Grid.toRows)
private def box36652_0_gram0_right : Option (Grid 11) := box36652_0_gram0_rightRows.map Grid.ofRows
private theorem box36652_0_gram0_right_eq : splitChild? row36652Orientation.signs box36652_0_gram0_run0 0 0 5 6 (97792759561887) true = box36652_0_gram0_right := by decide +kernel

private def box36652_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram0_left.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a04142106587a38753874286218671a5647575a4a85440a2a492a04174a56194a254a1549154a492954253864286648561858265))).map Grid.toRows)
private def box36652_0_gram1_run0 : Option (Grid 11) := box36652_0_gram1_run0Rows.map Grid.ofRows
private theorem box36652_0_gram1_run0_eq : (box36652_0_gram0_left.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a04142106587a38753874286218671a5647575a4a85440a2a492a04174a56194a254a1549154a492954253864286648561858265)) = box36652_0_gram1_run0 := by decide +kernel

private def box36652_0_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram1_run0.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a04142106587a38753874286218671a5647575a4a85440a2a492a04174a56194a254a154))).map Grid.toRows)
private def box36652_0_gram1_run8 : Option (Grid 11) := box36652_0_gram1_run8Rows.map Grid.ofRows
private theorem box36652_0_gram1_run8_eq : (box36652_0_gram1_run0.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a04142106587a38753874286218671a5647575a4a85440a2a492a04174a56194a254a154)) = box36652_0_gram1_run8 := by decide +kernel

private def box36652_0_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram1_run8.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a04142106587a38753874286218671a5647575a4))).map Grid.toRows)
private def box36652_0_gram1_run16 : Option (Grid 11) := box36652_0_gram1_run16Rows.map Grid.ofRows
private theorem box36652_0_gram1_run16_eq : (box36652_0_gram1_run8.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a04142106587a38753874286218671a5647575a4)) = box36652_0_gram1_run16 := by decide +kernel

private def box36652_0_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram1_run16.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a0414210))).map Grid.toRows)
private def box36652_0_gram1_run24 : Option (Grid 11) := box36652_0_gram1_run24Rows.map Grid.ofRows
private theorem box36652_0_gram1_run24_eq : (box36652_0_gram1_run16.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a0414210)) = box36652_0_gram1_run24 := by decide +kernel

private def box36652_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram1_run24.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a4))).map Grid.toRows)
private def box36652_0_gram1_run32 : Option (Grid 11) := box36652_0_gram1_run32Rows.map Grid.ofRows
private theorem box36652_0_gram1_run32_eq : (box36652_0_gram1_run24.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a4)) = box36652_0_gram1_run32 := by decide +kernel

private def box36652_0_gram1_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram1_run32.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a120712031206587428621863276))).map Grid.toRows)
private def box36652_0_gram1_run40 : Option (Grid 11) := box36652_0_gram1_run40Rows.map Grid.ofRows
private theorem box36652_0_gram1_run40_eq : (box36652_0_gram1_run32.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a120712031206587428621863276)) = box36652_0_gram1_run40 := by decide +kernel

private def box36652_0_gram1_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram1_run40.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a051705190415021))).map Grid.toRows)
private def box36652_0_gram1_run48 : Option (Grid 11) := box36652_0_gram1_run48Rows.map Grid.ofRows
private theorem box36652_0_gram1_run48_eq : (box36652_0_gram1_run40.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a051705190415021)) = box36652_0_gram1_run48 := by decide +kernel

private def box36652_0_gram1_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram1_run48.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a092))).map Grid.toRows)
private def box36652_0_gram1_run56 : Option (Grid 11) := box36652_0_gram1_run56Rows.map Grid.ofRows
private theorem box36652_0_gram1_run56_eq : (box36652_0_gram1_run48.bind (run row36652Orientation.signs 8 0x9520951095a450a4a073916393a290a240a2a492a092)) = box36652_0_gram1_run56 := by decide +kernel

private def box36652_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram1_run56.bind (run row36652Orientation.signs 3 0x9520951095a4))).map Grid.toRows)
private def box36652_0_gram1_run64 : Option (Grid 11) := box36652_0_gram1_run64Rows.map Grid.ofRows
private theorem box36652_0_gram1_run64_eq : (box36652_0_gram1_run56.bind (run row36652Orientation.signs 3 0x9520951095a4)) = box36652_0_gram1_run64 := by decide +kernel

private theorem box36652_0_gram1_run : box36652_0_gram0_left.bind (run row36652Orientation.signs 67 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a04142106587a38753874286218671a5647575a4a85440a2a492a04174a56194a254a1549154a492954253864286648561858265) = box36652_0_gram1_run64 :=
  run_from_eq row36652Orientation.signs 8 59 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a04142106587a38753874286218671a5647575a4a85440a2a492a04174a56194a254a1549154a492954253864286648561858265 box36652_0_gram1_run0_eq (run_from_eq row36652Orientation.signs 8 51 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a04142106587a38753874286218671a5647575a4a85440a2a492a04174a56194a254a154 box36652_0_gram1_run8_eq (run_from_eq row36652Orientation.signs 8 43 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a04142106587a38753874286218671a5647575a4 box36652_0_gram1_run16_eq (run_from_eq row36652Orientation.signs 8 35 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a0414210 box36652_0_gram1_run24_eq (run_from_eq row36652Orientation.signs 8 27 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a4 box36652_0_gram1_run32_eq (run_from_eq row36652Orientation.signs 8 19 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a120712031206587428621863276 box36652_0_gram1_run40_eq (run_from_eq row36652Orientation.signs 8 11 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a051705190415021 box36652_0_gram1_run48_eq (run_from_eq row36652Orientation.signs 8 3 0x9520951095a450a4a073916393a290a240a2a492a092 box36652_0_gram1_run56_eq (box36652_0_gram1_run64_eq))))))))

def box36652_0_gram1 : Tree 11 := .close 67 0x9520951095a450a4a073916393a290a240a2a492a0929062615260529342a05170519041502142a0a12071203120658742862186327643a57285328564758265716575a450a46194a354a254a073a4926152a04142106587a38753874286218671a5647575a4a85440a2a492a04174a56194a254a1549154a492954253864286648561858265
private theorem box36652_0_gram1_checked : box36652_0_gram1.checkToFrom row36652Orientation.signs (fun _ => false) box36652_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box36652_0_gram1_run (by decide +kernel)

private theorem box36652_0_gram2_run : box36652_0_gram0_right.bind (run row36652Orientation.signs 0 0x0) = box36652_0_gram0_right :=
  run_from_zero row36652Orientation.signs 0 box36652_0_gram0_right

private def box36652_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_0_gram0_right 0 0 6 10 (-89536464532248) false).map Grid.toRows)
private def box36652_0_gram2_left : Option (Grid 11) := box36652_0_gram2_leftRows.map Grid.ofRows
private theorem box36652_0_gram2_left_eq : splitChild? row36652Orientation.signs box36652_0_gram0_right 0 0 6 10 (-89536464532248) false = box36652_0_gram2_left := by decide +kernel

private def box36652_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_0_gram0_right 0 0 6 10 (-89536464532248) true).map Grid.toRows)
private def box36652_0_gram2_right : Option (Grid 11) := box36652_0_gram2_rightRows.map Grid.ofRows
private theorem box36652_0_gram2_right_eq : splitChild? row36652Orientation.signs box36652_0_gram0_right 0 0 6 10 (-89536464532248) true = box36652_0_gram2_right := by decide +kernel

private def box36652_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram2_left.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0419041a387a37650a4a854a654a254a15440a2a492a041a254a1549154a073a4929542a3874286a376a854a654a492645264a942866485826565a2))).map Grid.toRows)
private def box36652_0_gram3_run0 : Option (Grid 11) := box36652_0_gram3_run0Rows.map Grid.ofRows
private theorem box36652_0_gram3_run0_eq : (box36652_0_gram2_left.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0419041a387a37650a4a854a654a254a15440a2a492a041a254a1549154a073a4929542a3874286a376a854a654a492645264a942866485826565a2)) = box36652_0_gram3_run0 := by decide +kernel

private def box36652_0_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram3_run0.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0419041a387a37650a4a854a654a254a15440a2a492a041a254a1549154a073a4929542a3874286a376a854))).map Grid.toRows)
private def box36652_0_gram3_run8 : Option (Grid 11) := box36652_0_gram3_run8Rows.map Grid.ofRows
private theorem box36652_0_gram3_run8_eq : (box36652_0_gram3_run0.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0419041a387a37650a4a854a654a254a15440a2a492a041a254a1549154a073a4929542a3874286a376a854)) = box36652_0_gram3_run8 := by decide +kernel

private def box36652_0_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram3_run8.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0419041a387a37650a4a854a654a254a15440a2a492a041a254a154))).map Grid.toRows)
private def box36652_0_gram3_run16 : Option (Grid 11) := box36652_0_gram3_run16Rows.map Grid.ofRows
private theorem box36652_0_gram3_run16_eq : (box36652_0_gram3_run8.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0419041a387a37650a4a854a654a254a15440a2a492a041a254a154)) = box36652_0_gram3_run16 := by decide +kernel

private def box36652_0_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram3_run16.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0419041a387a37650a4a854))).map Grid.toRows)
private def box36652_0_gram3_run24 : Option (Grid 11) := box36652_0_gram3_run24Rows.map Grid.ofRows
private theorem box36652_0_gram3_run24_eq : (box36652_0_gram3_run16.bind (run row36652Orientation.signs 8 0xa096a073706360a2a09290626052a0419041a387a37650a4a854)) = box36652_0_gram3_run24 := by decide +kernel

private def box36652_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram3_run24.bind (run row36652Orientation.signs 5 0xa096a073706360a2a092))).map Grid.toRows)
private def box36652_0_gram3_run32 : Option (Grid 11) := box36652_0_gram3_run32Rows.map Grid.ofRows
private theorem box36652_0_gram3_run32_eq : (box36652_0_gram3_run24.bind (run row36652Orientation.signs 5 0xa096a073706360a2a092)) = box36652_0_gram3_run32 := by decide +kernel

private theorem box36652_0_gram3_run : box36652_0_gram2_left.bind (run row36652Orientation.signs 37 0xa096a073706360a2a09290626052a0419041a387a37650a4a854a654a254a15440a2a492a041a254a1549154a073a4929542a3874286a376a854a654a492645264a942866485826565a2) = box36652_0_gram3_run32 :=
  run_from_eq row36652Orientation.signs 8 29 0xa096a073706360a2a09290626052a0419041a387a37650a4a854a654a254a15440a2a492a041a254a1549154a073a4929542a3874286a376a854a654a492645264a942866485826565a2 box36652_0_gram3_run0_eq (run_from_eq row36652Orientation.signs 8 21 0xa096a073706360a2a09290626052a0419041a387a37650a4a854a654a254a15440a2a492a041a254a1549154a073a4929542a3874286a376a854 box36652_0_gram3_run8_eq (run_from_eq row36652Orientation.signs 8 13 0xa096a073706360a2a09290626052a0419041a387a37650a4a854a654a254a15440a2a492a041a254a154 box36652_0_gram3_run16_eq (run_from_eq row36652Orientation.signs 8 5 0xa096a073706360a2a09290626052a0419041a387a37650a4a854 box36652_0_gram3_run24_eq (box36652_0_gram3_run32_eq))))

def box36652_0_gram3 : Tree 11 := .close 37 0xa096a073706360a2a09290626052a0419041a387a37650a4a854a654a254a15440a2a492a041a254a1549154a073a4929542a3874286a376a854a654a492645264a942866485826565a2
private theorem box36652_0_gram3_checked : box36652_0_gram3.checkToFrom row36652Orientation.signs (fun _ => false) box36652_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box36652_0_gram3_run (by decide +kernel)

private def box36652_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram2_right.bind (run row36652Orientation.signs 8 0xa06360a24081a063806360a2a073a063603297a632a6a376))).map Grid.toRows)
private def box36652_0_gram4_run0 : Option (Grid 11) := box36652_0_gram4_run0Rows.map Grid.ofRows
private theorem box36652_0_gram4_run0_eq : (box36652_0_gram2_right.bind (run row36652Orientation.signs 8 0xa06360a24081a063806360a2a073a063603297a632a6a376)) = box36652_0_gram4_run0 := by decide +kernel

private def box36652_0_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram4_run0.bind (run row36652Orientation.signs 4 0xa06360a24081a063))).map Grid.toRows)
private def box36652_0_gram4_run8 : Option (Grid 11) := box36652_0_gram4_run8Rows.map Grid.ofRows
private theorem box36652_0_gram4_run8_eq : (box36652_0_gram4_run0.bind (run row36652Orientation.signs 4 0xa06360a24081a063)) = box36652_0_gram4_run8 := by decide +kernel

private theorem box36652_0_gram4_run : box36652_0_gram2_right.bind (run row36652Orientation.signs 12 0xa06360a24081a063806360a2a073a063603297a632a6a376) = box36652_0_gram4_run8 :=
  run_from_eq row36652Orientation.signs 8 4 0xa06360a24081a063806360a2a073a063603297a632a6a376 box36652_0_gram4_run0_eq (box36652_0_gram4_run8_eq)

private def box36652_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_0_gram4_run8 0 0 5 6 (146220179279117) false).map Grid.toRows)
private def box36652_0_gram4_left : Option (Grid 11) := box36652_0_gram4_leftRows.map Grid.ofRows
private theorem box36652_0_gram4_left_eq : splitChild? row36652Orientation.signs box36652_0_gram4_run8 0 0 5 6 (146220179279117) false = box36652_0_gram4_left := by decide +kernel

private def box36652_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36652Orientation.signs box36652_0_gram4_run8 0 0 5 6 (146220179279117) true).map Grid.toRows)
private def box36652_0_gram4_right : Option (Grid 11) := box36652_0_gram4_rightRows.map Grid.ofRows
private theorem box36652_0_gram4_right_eq : splitChild? row36652Orientation.signs box36652_0_gram4_run8 0 0 5 6 (146220179279117) true = box36652_0_gram4_right := by decide +kernel

private def box36652_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram4_left.bind (run row36652Orientation.signs 8 0xa0929062a04190419163a06360a240a26152a041312093a7a38732a6428661942194a854a254a154a4926452428664858265))).map Grid.toRows)
private def box36652_0_gram5_run0 : Option (Grid 11) := box36652_0_gram5_run0Rows.map Grid.ofRows
private theorem box36652_0_gram5_run0_eq : (box36652_0_gram4_left.bind (run row36652Orientation.signs 8 0xa0929062a04190419163a06360a240a26152a041312093a7a38732a6428661942194a854a254a154a4926452428664858265)) = box36652_0_gram5_run0 := by decide +kernel

private def box36652_0_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram5_run0.bind (run row36652Orientation.signs 8 0xa0929062a04190419163a06360a240a26152a041312093a7a38732a6428661942194))).map Grid.toRows)
private def box36652_0_gram5_run8 : Option (Grid 11) := box36652_0_gram5_run8Rows.map Grid.ofRows
private theorem box36652_0_gram5_run8_eq : (box36652_0_gram5_run0.bind (run row36652Orientation.signs 8 0xa0929062a04190419163a06360a240a26152a041312093a7a38732a6428661942194)) = box36652_0_gram5_run8 := by decide +kernel

private def box36652_0_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram5_run8.bind (run row36652Orientation.signs 8 0xa0929062a04190419163a06360a240a26152))).map Grid.toRows)
private def box36652_0_gram5_run16 : Option (Grid 11) := box36652_0_gram5_run16Rows.map Grid.ofRows
private theorem box36652_0_gram5_run16_eq : (box36652_0_gram5_run8.bind (run row36652Orientation.signs 8 0xa0929062a04190419163a06360a240a26152)) = box36652_0_gram5_run16 := by decide +kernel

private def box36652_0_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram5_run16.bind (run row36652Orientation.signs 1 0xa092))).map Grid.toRows)
private def box36652_0_gram5_run24 : Option (Grid 11) := box36652_0_gram5_run24Rows.map Grid.ofRows
private theorem box36652_0_gram5_run24_eq : (box36652_0_gram5_run16.bind (run row36652Orientation.signs 1 0xa092)) = box36652_0_gram5_run24 := by decide +kernel

private theorem box36652_0_gram5_run : box36652_0_gram4_left.bind (run row36652Orientation.signs 25 0xa0929062a04190419163a06360a240a26152a041312093a7a38732a6428661942194a854a254a154a4926452428664858265) = box36652_0_gram5_run24 :=
  run_from_eq row36652Orientation.signs 8 17 0xa0929062a04190419163a06360a240a26152a041312093a7a38732a6428661942194a854a254a154a4926452428664858265 box36652_0_gram5_run0_eq (run_from_eq row36652Orientation.signs 8 9 0xa0929062a04190419163a06360a240a26152a041312093a7a38732a6428661942194 box36652_0_gram5_run8_eq (run_from_eq row36652Orientation.signs 8 1 0xa0929062a04190419163a06360a240a26152 box36652_0_gram5_run16_eq (box36652_0_gram5_run24_eq)))

def box36652_0_gram5 : Tree 11 := .close 25 0xa0929062a04190419163a06360a240a26152a041312093a7a38732a6428661942194a854a254a154a4926452428664858265
private theorem box36652_0_gram5_checked : box36652_0_gram5.checkToFrom row36652Orientation.signs (fun _ => false) box36652_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box36652_0_gram5_run (by decide +kernel)

private def box36652_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram4_right.bind (run row36652Orientation.signs 8 0xa290a25090a450a4a0549054a06360a240a2a49250929062a0524295428582659054a06360a250929562906250629041))).map Grid.toRows)
private def box36652_0_gram6_run0 : Option (Grid 11) := box36652_0_gram6_run0Rows.map Grid.ofRows
private theorem box36652_0_gram6_run0_eq : (box36652_0_gram4_right.bind (run row36652Orientation.signs 8 0xa290a25090a450a4a0549054a06360a240a2a49250929062a0524295428582659054a06360a250929562906250629041)) = box36652_0_gram6_run0 := by decide +kernel

private def box36652_0_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram6_run0.bind (run row36652Orientation.signs 8 0xa290a25090a450a4a0549054a06360a240a2a49250929062a052429542858265))).map Grid.toRows)
private def box36652_0_gram6_run8 : Option (Grid 11) := box36652_0_gram6_run8Rows.map Grid.ofRows
private theorem box36652_0_gram6_run8_eq : (box36652_0_gram6_run0.bind (run row36652Orientation.signs 8 0xa290a25090a450a4a0549054a06360a240a2a49250929062a052429542858265)) = box36652_0_gram6_run8 := by decide +kernel

private def box36652_0_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36652_0_gram6_run8.bind (run row36652Orientation.signs 8 0xa290a25090a450a4a0549054a06360a2))).map Grid.toRows)
private def box36652_0_gram6_run16 : Option (Grid 11) := box36652_0_gram6_run16Rows.map Grid.ofRows
private theorem box36652_0_gram6_run16_eq : (box36652_0_gram6_run8.bind (run row36652Orientation.signs 8 0xa290a25090a450a4a0549054a06360a2)) = box36652_0_gram6_run16 := by decide +kernel

private theorem box36652_0_gram6_run : box36652_0_gram4_right.bind (run row36652Orientation.signs 24 0xa290a25090a450a4a0549054a06360a240a2a49250929062a0524295428582659054a06360a250929562906250629041) = box36652_0_gram6_run16 :=
  run_from_eq row36652Orientation.signs 8 16 0xa290a25090a450a4a0549054a06360a240a2a49250929062a0524295428582659054a06360a250929562906250629041 box36652_0_gram6_run0_eq (run_from_eq row36652Orientation.signs 8 8 0xa290a25090a450a4a0549054a06360a240a2a49250929062a052429542858265 box36652_0_gram6_run8_eq (box36652_0_gram6_run16_eq))

def box36652_0_gram6 : Tree 11 := .close 24 0xa290a25090a450a4a0549054a06360a240a2a49250929062a0524295428582659054a06360a250929562906250629041
private theorem box36652_0_gram6_checked : box36652_0_gram6.checkToFrom row36652Orientation.signs (fun _ => false) box36652_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box36652_0_gram6_run (by decide +kernel)

def box36652_0_gram4 : Tree 11 := .split 12 0xa06360a24081a063806360a2a073a063603297a632a6a376 5 6 (146220179279117) box36652_0_gram5 box36652_0_gram6
private theorem box36652_0_gram4_checked : box36652_0_gram4.checkToFrom row36652Orientation.signs (fun _ => false) box36652_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box36652_0_gram4_run box36652_0_gram4_left_eq box36652_0_gram4_right_eq box36652_0_gram5_checked box36652_0_gram6_checked

def box36652_0_gram2 : Tree 11 := .split 0 0x0 6 10 (-89536464532248) box36652_0_gram3 box36652_0_gram4
private theorem box36652_0_gram2_checked : box36652_0_gram2.checkToFrom row36652Orientation.signs (fun _ => false) box36652_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box36652_0_gram2_run box36652_0_gram2_left_eq box36652_0_gram2_right_eq box36652_0_gram3_checked box36652_0_gram4_checked

def box36652_0_gram0 : Tree 11 := .split 8 0xa0734081a38791547483706395a24251 5 6 (97792759561887) box36652_0_gram1 box36652_0_gram2
private theorem box36652_0_gram0_checked : box36652_0_gram0.checkToFrom row36652Orientation.signs (fun _ => false) box36652_0_start = true :=
  Tree.checkToFrom_split_eq box36652_0_gram0_run box36652_0_gram0_left_eq box36652_0_gram0_right_eq box36652_0_gram1_checked box36652_0_gram2_checked

def box36652_0 : CoherenceTree 11 := .box box36652_0_gram0

theorem box36652_0_checked : box36652_0.withAngles row36652Pattern row36652Orientation.signs row36652Cuts
    (fun _ _ => false) (194217733930352, 194647598996347) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36652Pattern) (s := row36652Orientation.signs) (cuts := row36652Cuts)
    (finish := (fun _ _ => false)) (b := (194217733930352, 194647598996347)) (t := box36652_0_gram0)
    box36652_0_start_eq box36652_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
