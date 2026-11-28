module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram43_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_15_gram44_run0 : Option (Grid 12) := box12133_15_gram44_run0Rows.map Grid.ofRows
private theorem box12133_15_gram44_run0_eq : (box12133_15_gram43_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_15_gram44_run0 := by decide +kernel

private theorem box12133_15_gram44_run : box12133_15_gram43_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_15_gram44_run0 :=
  box12133_15_gram44_run0_eq

private def box12133_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram44_run0 0 0 1 10 (97309804089540) false).map Grid.toRows)
private def box12133_15_gram44_left : Option (Grid 12) := box12133_15_gram44_leftRows.map Grid.ofRows
private theorem box12133_15_gram44_left_eq : splitChild? row12133Orientation.signs box12133_15_gram44_run0 0 0 1 10 (97309804089540) false = box12133_15_gram44_left := by decide +kernel

private def box12133_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram44_run0 0 0 1 10 (97309804089540) true).map Grid.toRows)
private def box12133_15_gram44_right : Option (Grid 12) := box12133_15_gram44_rightRows.map Grid.ofRows
private theorem box12133_15_gram44_right_eq : splitChild? row12133Orientation.signs box12133_15_gram44_run0 0 0 1 10 (97309804089540) true = box12133_15_gram44_right := by decide +kernel

private theorem box12133_15_gram45_run : box12133_15_gram44_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram44_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram44_left

private def box12133_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram44_left 0 0 1 8 (99733248854096) false).map Grid.toRows)
private def box12133_15_gram45_left : Option (Grid 12) := box12133_15_gram45_leftRows.map Grid.ofRows
private theorem box12133_15_gram45_left_eq : splitChild? row12133Orientation.signs box12133_15_gram44_left 0 0 1 8 (99733248854096) false = box12133_15_gram45_left := by decide +kernel

private def box12133_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram44_left 0 0 1 8 (99733248854096) true).map Grid.toRows)
private def box12133_15_gram45_right : Option (Grid 12) := box12133_15_gram45_rightRows.map Grid.ofRows
private theorem box12133_15_gram45_right_eq : splitChild? row12133Orientation.signs box12133_15_gram44_left 0 0 1 8 (99733248854096) true = box12133_15_gram45_right := by decide +kernel

private def box12133_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram45_left.bind (run row12133Orientation.signs 12 0x3240421021303240421042a0a041b580b084438140818031))).map Grid.toRows)
private def box12133_15_gram46_run0 : Option (Grid 12) := box12133_15_gram46_run0Rows.map Grid.ofRows
private theorem box12133_15_gram46_run0_eq : (box12133_15_gram45_left.bind (run row12133Orientation.signs 12 0x3240421021303240421042a0a041b580b084438140818031)) = box12133_15_gram46_run0 := by decide +kernel

private theorem box12133_15_gram46_run : box12133_15_gram45_left.bind (run row12133Orientation.signs 12 0x3240421021303240421042a0a041b580b084438140818031) = box12133_15_gram46_run0 :=
  box12133_15_gram46_run0_eq

private def box12133_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram46_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram46_left : Option (Grid 12) := box12133_15_gram46_leftRows.map Grid.ofRows
private theorem box12133_15_gram46_left_eq : splitChild? row12133Orientation.signs box12133_15_gram46_run0 0 0 4 8 (48582726188716) false = box12133_15_gram46_left := by decide +kernel

private def box12133_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram46_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram46_right : Option (Grid 12) := box12133_15_gram46_rightRows.map Grid.ofRows
private theorem box12133_15_gram46_right_eq : splitChild? row12133Orientation.signs box12133_15_gram46_run0 0 0 4 8 (48582726188716) true = box12133_15_gram46_right := by decide +kernel

private def box12133_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram46_left.bind (run row12133Orientation.signs 7 0x3240b580b184b084b498b1984381))).map Grid.toRows)
private def box12133_15_gram47_run0 : Option (Grid 12) := box12133_15_gram47_run0Rows.map Grid.ofRows
private theorem box12133_15_gram47_run0_eq : (box12133_15_gram46_left.bind (run row12133Orientation.signs 7 0x3240b580b184b084b498b1984381)) = box12133_15_gram47_run0 := by decide +kernel

private theorem box12133_15_gram47_run : box12133_15_gram46_left.bind (run row12133Orientation.signs 7 0x3240b580b184b084b498b1984381) = box12133_15_gram47_run0 :=
  box12133_15_gram47_run0_eq

private def box12133_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram47_run0 0 0 1 10 (86070898733550) false).map Grid.toRows)
private def box12133_15_gram47_left : Option (Grid 12) := box12133_15_gram47_leftRows.map Grid.ofRows
private theorem box12133_15_gram47_left_eq : splitChild? row12133Orientation.signs box12133_15_gram47_run0 0 0 1 10 (86070898733550) false = box12133_15_gram47_left := by decide +kernel

private def box12133_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram47_run0 0 0 1 10 (86070898733550) true).map Grid.toRows)
private def box12133_15_gram47_right : Option (Grid 12) := box12133_15_gram47_rightRows.map Grid.ofRows
private theorem box12133_15_gram47_right_eq : splitChild? row12133Orientation.signs box12133_15_gram47_run0 0 0 1 10 (86070898733550) true = box12133_15_gram47_right := by decide +kernel

private def box12133_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram47_left.bind (run row12133Orientation.signs 32 0xb321b2403240214021304320b120321021a4b18442b3b243b062b4326032b2a142a1324021402130421042b8a285b2a1824032402130a28542a0824032404210ba8542a1ba81a841a0412130))).map Grid.toRows)
private def box12133_15_gram48_run0 : Option (Grid 12) := box12133_15_gram48_run0Rows.map Grid.ofRows
private theorem box12133_15_gram48_run0_eq : (box12133_15_gram47_left.bind (run row12133Orientation.signs 32 0xb321b2403240214021304320b120321021a4b18442b3b243b062b4326032b2a142a1324021402130421042b8a285b2a1824032402130a28542a0824032404210ba8542a1ba81a841a0412130)) = box12133_15_gram48_run0 := by decide +kernel

private def box12133_15_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram48_run0.bind (run row12133Orientation.signs 6 0xb321b2403240214021304320))).map Grid.toRows)
private def box12133_15_gram48_run32 : Option (Grid 12) := box12133_15_gram48_run32Rows.map Grid.ofRows
private theorem box12133_15_gram48_run32_eq : (box12133_15_gram48_run0.bind (run row12133Orientation.signs 6 0xb321b2403240214021304320)) = box12133_15_gram48_run32 := by decide +kernel

private theorem box12133_15_gram48_run : box12133_15_gram47_left.bind (run row12133Orientation.signs 38 0xb321b2403240214021304320b120321021a4b18442b3b243b062b4326032b2a142a1324021402130421042b8a285b2a1824032402130a28542a0824032404210ba8542a1ba81a841a0412130) = box12133_15_gram48_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb321b2403240214021304320b120321021a4b18442b3b243b062b4326032b2a142a1324021402130421042b8a285b2a1824032402130a28542a0824032404210ba8542a1ba81a841a0412130 box12133_15_gram48_run0_eq (box12133_15_gram48_run32_eq)

def box12133_15_gram48 : Tree 12 := .close 38 0xb321b2403240214021304320b120321021a4b18442b3b243b062b4326032b2a142a1324021402130421042b8a285b2a1824032402130a28542a0824032404210ba8542a1ba81a841a0412130
private theorem box12133_15_gram48_checked : box12133_15_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram47_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram48_run (by decide +kernel)

private def box12133_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram47_right.bind (run row12133Orientation.signs 17 0x42a12130a2858240324042a12130a2858240324042a021a04210ba85a841a0412130))).map Grid.toRows)
private def box12133_15_gram49_run0 : Option (Grid 12) := box12133_15_gram49_run0Rows.map Grid.ofRows
private theorem box12133_15_gram49_run0_eq : (box12133_15_gram47_right.bind (run row12133Orientation.signs 17 0x42a12130a2858240324042a12130a2858240324042a021a04210ba85a841a0412130)) = box12133_15_gram49_run0 := by decide +kernel

private theorem box12133_15_gram49_run : box12133_15_gram47_right.bind (run row12133Orientation.signs 17 0x42a12130a2858240324042a12130a2858240324042a021a04210ba85a841a0412130) = box12133_15_gram49_run0 :=
  box12133_15_gram49_run0_eq

private def box12133_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram49_run0 0 0 1 8 (88736687974562) false).map Grid.toRows)
private def box12133_15_gram49_left : Option (Grid 12) := box12133_15_gram49_leftRows.map Grid.ofRows
private theorem box12133_15_gram49_left_eq : splitChild? row12133Orientation.signs box12133_15_gram49_run0 0 0 1 8 (88736687974562) false = box12133_15_gram49_left := by decide +kernel

private def box12133_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram49_run0 0 0 1 8 (88736687974562) true).map Grid.toRows)
private def box12133_15_gram49_right : Option (Grid 12) := box12133_15_gram49_rightRows.map Grid.ofRows
private theorem box12133_15_gram49_right_eq : splitChild? row12133Orientation.signs box12133_15_gram49_run0 0 0 1 8 (88736687974562) true = box12133_15_gram49_right := by decide +kernel

private def box12133_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram49_left.bind (run row12133Orientation.signs 14 0xb0626032b2403240421042b8b0848243b2a1ba8143814081a8418031))).map Grid.toRows)
private def box12133_15_gram50_run0 : Option (Grid 12) := box12133_15_gram50_run0Rows.map Grid.ofRows
private theorem box12133_15_gram50_run0_eq : (box12133_15_gram49_left.bind (run row12133Orientation.signs 14 0xb0626032b2403240421042b8b0848243b2a1ba8143814081a8418031)) = box12133_15_gram50_run0 := by decide +kernel

private theorem box12133_15_gram50_run : box12133_15_gram49_left.bind (run row12133Orientation.signs 14 0xb0626032b2403240421042b8b0848243b2a1ba8143814081a8418031) = box12133_15_gram50_run0 :=
  box12133_15_gram50_run0_eq

def box12133_15_gram50 : Tree 12 := .close 14 0xb0626032b2403240421042b8b0848243b2a1ba8143814081a8418031
private theorem box12133_15_gram50_checked : box12133_15_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram50_run (by decide +kernel)

private def box12133_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram49_right.bind (run row12133Orientation.signs 23 0xb0626032b2a1ba81324021304210321021ba42b8b198ba85a2859184b0848243b2a1ba8143814081a84180318240))).map Grid.toRows)
private def box12133_15_gram51_run0 : Option (Grid 12) := box12133_15_gram51_run0Rows.map Grid.ofRows
private theorem box12133_15_gram51_run0_eq : (box12133_15_gram49_right.bind (run row12133Orientation.signs 23 0xb0626032b2a1ba81324021304210321021ba42b8b198ba85a2859184b0848243b2a1ba8143814081a84180318240)) = box12133_15_gram51_run0 := by decide +kernel

private theorem box12133_15_gram51_run : box12133_15_gram49_right.bind (run row12133Orientation.signs 23 0xb0626032b2a1ba81324021304210321021ba42b8b198ba85a2859184b0848243b2a1ba8143814081a84180318240) = box12133_15_gram51_run0 :=
  box12133_15_gram51_run0_eq

def box12133_15_gram51 : Tree 12 := .close 23 0xb0626032b2a1ba81324021304210321021ba42b8b198ba85a2859184b0848243b2a1ba8143814081a84180318240
private theorem box12133_15_gram51_checked : box12133_15_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram51_run (by decide +kernel)

def box12133_15_gram49 : Tree 12 := .split 17 0x42a12130a2858240324042a12130a2858240324042a021a04210ba85a841a0412130 1 8 (88736687974562) box12133_15_gram50 box12133_15_gram51
private theorem box12133_15_gram49_checked : box12133_15_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram49_run box12133_15_gram49_left_eq box12133_15_gram49_right_eq box12133_15_gram50_checked box12133_15_gram51_checked

def box12133_15_gram47 : Tree 12 := .split 7 0x3240b580b184b084b498b1984381 1 10 (86070898733550) box12133_15_gram48 box12133_15_gram49
private theorem box12133_15_gram47_checked : box12133_15_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram47_run box12133_15_gram47_left_eq box12133_15_gram47_right_eq box12133_15_gram48_checked box12133_15_gram49_checked

private def box12133_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram46_right.bind (run row12133Orientation.signs 23 0x432042b882a542a5b243a2b1ba81b271b73142a082403240421054b8b498b198ba8591844381a0814081a8412130))).map Grid.toRows)
private def box12133_15_gram52_run0 : Option (Grid 12) := box12133_15_gram52_run0Rows.map Grid.ofRows
private theorem box12133_15_gram52_run0_eq : (box12133_15_gram46_right.bind (run row12133Orientation.signs 23 0x432042b882a542a5b243a2b1ba81b271b73142a082403240421054b8b498b198ba8591844381a0814081a8412130)) = box12133_15_gram52_run0 := by decide +kernel

private theorem box12133_15_gram52_run : box12133_15_gram46_right.bind (run row12133Orientation.signs 23 0x432042b882a542a5b243a2b1ba81b271b73142a082403240421054b8b498b198ba8591844381a0814081a8412130) = box12133_15_gram52_run0 :=
  box12133_15_gram52_run0_eq

def box12133_15_gram52 : Tree 12 := .close 23 0x432042b882a542a5b243a2b1ba81b271b73142a082403240421054b8b498b198ba8591844381a0814081a8412130
private theorem box12133_15_gram52_checked : box12133_15_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram52_run (by decide +kernel)

def box12133_15_gram46 : Tree 12 := .split 12 0x3240421021303240421042a0a041b580b084438140818031 4 8 (48582726188716) box12133_15_gram47 box12133_15_gram52
private theorem box12133_15_gram46_checked : box12133_15_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram46_run box12133_15_gram46_left_eq box12133_15_gram46_right_eq box12133_15_gram47_checked box12133_15_gram52_checked

private def box12133_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram45_right.bind (run row12133Orientation.signs 4 0xb580b08440818031))).map Grid.toRows)
private def box12133_15_gram53_run0 : Option (Grid 12) := box12133_15_gram53_run0Rows.map Grid.ofRows
private theorem box12133_15_gram53_run0_eq : (box12133_15_gram45_right.bind (run row12133Orientation.signs 4 0xb580b08440818031)) = box12133_15_gram53_run0 := by decide +kernel

private theorem box12133_15_gram53_run : box12133_15_gram45_right.bind (run row12133Orientation.signs 4 0xb580b08440818031) = box12133_15_gram53_run0 :=
  box12133_15_gram53_run0_eq

private def box12133_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram53_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram53_left : Option (Grid 12) := box12133_15_gram53_leftRows.map Grid.ofRows
private theorem box12133_15_gram53_left_eq : splitChild? row12133Orientation.signs box12133_15_gram53_run0 0 0 4 8 (48582726188716) false = box12133_15_gram53_left := by decide +kernel

private def box12133_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram53_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram53_right : Option (Grid 12) := box12133_15_gram53_rightRows.map Grid.ofRows
private theorem box12133_15_gram53_right_eq : splitChild? row12133Orientation.signs box12133_15_gram53_run0 0 0 4 8 (48582726188716) true = box12133_15_gram53_right := by decide +kernel

private def box12133_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram53_left.bind (run row12133Orientation.signs 10 0x54b8b580b09890819031b4989384918490844381))).map Grid.toRows)
private def box12133_15_gram54_run0 : Option (Grid 12) := box12133_15_gram54_run0Rows.map Grid.ofRows
private theorem box12133_15_gram54_run0_eq : (box12133_15_gram53_left.bind (run row12133Orientation.signs 10 0x54b8b580b09890819031b4989384918490844381)) = box12133_15_gram54_run0 := by decide +kernel

private theorem box12133_15_gram54_run : box12133_15_gram53_left.bind (run row12133Orientation.signs 10 0x54b8b580b09890819031b4989384918490844381) = box12133_15_gram54_run0 :=
  box12133_15_gram54_run0_eq

private def box12133_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram54_run0 0 0 1 10 (86070898733550) false).map Grid.toRows)
private def box12133_15_gram54_left : Option (Grid 12) := box12133_15_gram54_leftRows.map Grid.ofRows
private theorem box12133_15_gram54_left_eq : splitChild? row12133Orientation.signs box12133_15_gram54_run0 0 0 1 10 (86070898733550) false = box12133_15_gram54_left := by decide +kernel

private def box12133_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram54_run0 0 0 1 10 (86070898733550) true).map Grid.toRows)
private def box12133_15_gram54_right : Option (Grid 12) := box12133_15_gram54_rightRows.map Grid.ofRows
private theorem box12133_15_gram54_right_eq : splitChild? row12133Orientation.signs box12133_15_gram54_run0 0 0 1 10 (86070898733550) true = box12133_15_gram54_right := by decide +kernel

private def box12133_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram54_left.bind (run row12133Orientation.signs 7 0x3240421042a121303240421042a1))).map Grid.toRows)
private def box12133_15_gram55_run0 : Option (Grid 12) := box12133_15_gram55_run0Rows.map Grid.ofRows
private theorem box12133_15_gram55_run0_eq : (box12133_15_gram54_left.bind (run row12133Orientation.signs 7 0x3240421042a121303240421042a1)) = box12133_15_gram55_run0 := by decide +kernel

private theorem box12133_15_gram55_run : box12133_15_gram54_left.bind (run row12133Orientation.signs 7 0x3240421042a121303240421042a1) = box12133_15_gram55_run0 :=
  box12133_15_gram55_run0_eq

private def box12133_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram55_run0 0 0 1 8 (110729809733630) false).map Grid.toRows)
private def box12133_15_gram55_left : Option (Grid 12) := box12133_15_gram55_leftRows.map Grid.ofRows
private theorem box12133_15_gram55_left_eq : splitChild? row12133Orientation.signs box12133_15_gram55_run0 0 0 1 8 (110729809733630) false = box12133_15_gram55_left := by decide +kernel

private def box12133_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram55_run0 0 0 1 8 (110729809733630) true).map Grid.toRows)
private def box12133_15_gram55_right : Option (Grid 12) := box12133_15_gram55_rightRows.map Grid.ofRows
private theorem box12133_15_gram55_right_eq : splitChild? row12133Orientation.signs box12133_15_gram55_run0 0 0 1 8 (110729809733630) true = box12133_15_gram55_right := by decide +kernel

private def box12133_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram55_left.bind (run row12133Orientation.signs 24 0xb0626032b2a132402130321021ba42b8a285b2a1ba8182404210b198b098ba85a2858243438190814081a84180312130))).map Grid.toRows)
private def box12133_15_gram56_run0 : Option (Grid 12) := box12133_15_gram56_run0Rows.map Grid.ofRows
private theorem box12133_15_gram56_run0_eq : (box12133_15_gram55_left.bind (run row12133Orientation.signs 24 0xb0626032b2a132402130321021ba42b8a285b2a1ba8182404210b198b098ba85a2858243438190814081a84180312130)) = box12133_15_gram56_run0 := by decide +kernel

private theorem box12133_15_gram56_run : box12133_15_gram55_left.bind (run row12133Orientation.signs 24 0xb0626032b2a132402130321021ba42b8a285b2a1ba8182404210b198b098ba85a2858243438190814081a84180312130) = box12133_15_gram56_run0 :=
  box12133_15_gram56_run0_eq

def box12133_15_gram56 : Tree 12 := .close 24 0xb0626032b2a132402130321021ba42b8a285b2a1ba8182404210b198b098ba85a2858243438190814081a84180312130
private theorem box12133_15_gram56_checked : box12133_15_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram56_run (by decide +kernel)

private def box12133_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram55_right.bind (run row12133Orientation.signs 27 0xa285a2b182402130321021ba42b8ba85a2858243b2a1ba81b58032404210b198b098ba85a285824342a1438190814081a84180312130))).map Grid.toRows)
private def box12133_15_gram57_run0 : Option (Grid 12) := box12133_15_gram57_run0Rows.map Grid.ofRows
private theorem box12133_15_gram57_run0_eq : (box12133_15_gram55_right.bind (run row12133Orientation.signs 27 0xa285a2b182402130321021ba42b8ba85a2858243b2a1ba81b58032404210b198b098ba85a285824342a1438190814081a84180312130)) = box12133_15_gram57_run0 := by decide +kernel

private theorem box12133_15_gram57_run : box12133_15_gram55_right.bind (run row12133Orientation.signs 27 0xa285a2b182402130321021ba42b8ba85a2858243b2a1ba81b58032404210b198b098ba85a285824342a1438190814081a84180312130) = box12133_15_gram57_run0 :=
  box12133_15_gram57_run0_eq

def box12133_15_gram57 : Tree 12 := .close 27 0xa285a2b182402130321021ba42b8ba85a2858243b2a1ba81b58032404210b198b098ba85a285824342a1438190814081a84180312130
private theorem box12133_15_gram57_checked : box12133_15_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram57_run (by decide +kernel)

def box12133_15_gram55 : Tree 12 := .split 7 0x3240421042a121303240421042a1 1 8 (110729809733630) box12133_15_gram56 box12133_15_gram57
private theorem box12133_15_gram55_checked : box12133_15_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram55_run box12133_15_gram55_left_eq box12133_15_gram55_right_eq box12133_15_gram56_checked box12133_15_gram57_checked

private def box12133_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram54_right.bind (run row12133Orientation.signs 16 0x3240421042a121303240421042a121303240421021303240421051a442a1a041))).map Grid.toRows)
private def box12133_15_gram58_run0 : Option (Grid 12) := box12133_15_gram58_run0Rows.map Grid.ofRows
private theorem box12133_15_gram58_run0_eq : (box12133_15_gram54_right.bind (run row12133Orientation.signs 16 0x3240421042a121303240421042a121303240421021303240421051a442a1a041)) = box12133_15_gram58_run0 := by decide +kernel

private theorem box12133_15_gram58_run : box12133_15_gram54_right.bind (run row12133Orientation.signs 16 0x3240421042a121303240421042a121303240421021303240421051a442a1a041) = box12133_15_gram58_run0 :=
  box12133_15_gram58_run0_eq

private def box12133_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram58_run0 0 0 1 8 (110729809733630) false).map Grid.toRows)
private def box12133_15_gram58_left : Option (Grid 12) := box12133_15_gram58_leftRows.map Grid.ofRows
private theorem box12133_15_gram58_left_eq : splitChild? row12133Orientation.signs box12133_15_gram58_run0 0 0 1 8 (110729809733630) false = box12133_15_gram58_left := by decide +kernel

private def box12133_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram58_run0 0 0 1 8 (110729809733630) true).map Grid.toRows)
private def box12133_15_gram58_right : Option (Grid 12) := box12133_15_gram58_rightRows.map Grid.ofRows
private theorem box12133_15_gram58_right_eq : splitChild? row12133Orientation.signs box12133_15_gram58_run0 0 0 1 8 (110729809733630) true = box12133_15_gram58_right := by decide +kernel

private def box12133_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram58_left.bind (run row12133Orientation.signs 32 0xa852a2b182b1b2a1824021304210321021ba42b8ba85a2858243b1a2b2a142a1a8402130321021baba85a285ba81a041b580a84082404210b198b098908442a14381a08190814081a84180312130))).map Grid.toRows)
private def box12133_15_gram59_run0 : Option (Grid 12) := box12133_15_gram59_run0Rows.map Grid.ofRows
private theorem box12133_15_gram59_run0_eq : (box12133_15_gram58_left.bind (run row12133Orientation.signs 32 0xa852a2b182b1b2a1824021304210321021ba42b8ba85a2858243b1a2b2a142a1a8402130321021baba85a285ba81a041b580a84082404210b198b098908442a14381a08190814081a84180312130)) = box12133_15_gram59_run0 := by decide +kernel

private def box12133_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram59_run0.bind (run row12133Orientation.signs 7 0xa852a2b182b1b2a1824021304210))).map Grid.toRows)
private def box12133_15_gram59_run32 : Option (Grid 12) := box12133_15_gram59_run32Rows.map Grid.ofRows
private theorem box12133_15_gram59_run32_eq : (box12133_15_gram59_run0.bind (run row12133Orientation.signs 7 0xa852a2b182b1b2a1824021304210)) = box12133_15_gram59_run32 := by decide +kernel

private theorem box12133_15_gram59_run : box12133_15_gram58_left.bind (run row12133Orientation.signs 39 0xa852a2b182b1b2a1824021304210321021ba42b8ba85a2858243b1a2b2a142a1a8402130321021baba85a285ba81a041b580a84082404210b198b098908442a14381a08190814081a84180312130) = box12133_15_gram59_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0xa852a2b182b1b2a1824021304210321021ba42b8ba85a2858243b1a2b2a142a1a8402130321021baba85a285ba81a041b580a84082404210b198b098908442a14381a08190814081a84180312130 box12133_15_gram59_run0_eq (box12133_15_gram59_run32_eq)

def box12133_15_gram59 : Tree 12 := .close 39 0xa852a2b182b1b2a1824021304210321021ba42b8ba85a2858243b1a2b2a142a1a8402130321021baba85a285ba81a041b580a84082404210b198b098908442a14381a08190814081a84180312130
private theorem box12133_15_gram59_checked : box12133_15_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram58_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram59_run (by decide +kernel)

private def box12133_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram58_right.bind (run row12133Orientation.signs 32 0xba212130321021baa285824342a12130321021baba85a2858243b5a13240421042a5ba85a840213051a954b8b5a1ba81a941a0413240421051b8b198ba85918443814081a8418031))).map Grid.toRows)
private def box12133_15_gram60_run0 : Option (Grid 12) := box12133_15_gram60_run0Rows.map Grid.ofRows
private theorem box12133_15_gram60_run0_eq : (box12133_15_gram58_right.bind (run row12133Orientation.signs 32 0xba212130321021baa285824342a12130321021baba85a2858243b5a13240421042a5ba85a840213051a954b8b5a1ba81a941a0413240421051b8b198ba85918443814081a8418031)) = box12133_15_gram60_run0 := by decide +kernel

private def box12133_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram60_run0.bind (run row12133Orientation.signs 4 0xba212130321021ba))).map Grid.toRows)
private def box12133_15_gram60_run32 : Option (Grid 12) := box12133_15_gram60_run32Rows.map Grid.ofRows
private theorem box12133_15_gram60_run32_eq : (box12133_15_gram60_run0.bind (run row12133Orientation.signs 4 0xba212130321021ba)) = box12133_15_gram60_run32 := by decide +kernel

private theorem box12133_15_gram60_run : box12133_15_gram58_right.bind (run row12133Orientation.signs 36 0xba212130321021baa285824342a12130321021baba85a2858243b5a13240421042a5ba85a840213051a954b8b5a1ba81a941a0413240421051b8b198ba85918443814081a8418031) = box12133_15_gram60_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xba212130321021baa285824342a12130321021baba85a2858243b5a13240421042a5ba85a840213051a954b8b5a1ba81a941a0413240421051b8b198ba85918443814081a8418031 box12133_15_gram60_run0_eq (box12133_15_gram60_run32_eq)

def box12133_15_gram60 : Tree 12 := .close 36 0xba212130321021baa285824342a12130321021baba85a2858243b5a13240421042a5ba85a840213051a954b8b5a1ba81a941a0413240421051b8b198ba85918443814081a8418031
private theorem box12133_15_gram60_checked : box12133_15_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram60_run (by decide +kernel)

def box12133_15_gram58 : Tree 12 := .split 16 0x3240421042a121303240421042a121303240421021303240421051a442a1a041 1 8 (110729809733630) box12133_15_gram59 box12133_15_gram60
private theorem box12133_15_gram58_checked : box12133_15_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram58_run box12133_15_gram58_left_eq box12133_15_gram58_right_eq box12133_15_gram59_checked box12133_15_gram60_checked

def box12133_15_gram54 : Tree 12 := .split 10 0x54b8b580b09890819031b4989384918490844381 1 10 (86070898733550) box12133_15_gram55 box12133_15_gram58
private theorem box12133_15_gram54_checked : box12133_15_gram54.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram54_run box12133_15_gram54_left_eq box12133_15_gram54_right_eq box12133_15_gram55_checked box12133_15_gram58_checked

private def box12133_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram53_right.bind (run row12133Orientation.signs 21 0x841080b990b840b880b4b06260b3b243324042a5b384b084908490819031421054b8b498918443814081))).map Grid.toRows)
private def box12133_15_gram61_run0 : Option (Grid 12) := box12133_15_gram61_run0Rows.map Grid.ofRows
private theorem box12133_15_gram61_run0_eq : (box12133_15_gram53_right.bind (run row12133Orientation.signs 21 0x841080b990b840b880b4b06260b3b243324042a5b384b084908490819031421054b8b498918443814081)) = box12133_15_gram61_run0 := by decide +kernel

private theorem box12133_15_gram61_run : box12133_15_gram53_right.bind (run row12133Orientation.signs 21 0x841080b990b840b880b4b06260b3b243324042a5b384b084908490819031421054b8b498918443814081) = box12133_15_gram61_run0 :=
  box12133_15_gram61_run0_eq

def box12133_15_gram61 : Tree 12 := .close 21 0x841080b990b840b880b4b06260b3b243324042a5b384b084908490819031421054b8b498918443814081
private theorem box12133_15_gram61_checked : box12133_15_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram61_run (by decide +kernel)

def box12133_15_gram53 : Tree 12 := .split 4 0xb580b08440818031 4 8 (48582726188716) box12133_15_gram54 box12133_15_gram61
private theorem box12133_15_gram53_checked : box12133_15_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram53_run box12133_15_gram53_left_eq box12133_15_gram53_right_eq box12133_15_gram54_checked box12133_15_gram61_checked

def box12133_15_gram45 : Tree 12 := .split 0 0x0 1 8 (99733248854096) box12133_15_gram46 box12133_15_gram53
private theorem box12133_15_gram45_checked : box12133_15_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram44_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram45_run box12133_15_gram45_left_eq box12133_15_gram45_right_eq box12133_15_gram46_checked box12133_15_gram53_checked

private theorem box12133_15_gram62_run : box12133_15_gram44_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram44_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram44_right

private def box12133_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram44_right 0 0 1 8 (99733248854096) false).map Grid.toRows)
private def box12133_15_gram62_left : Option (Grid 12) := box12133_15_gram62_leftRows.map Grid.ofRows
private theorem box12133_15_gram62_left_eq : splitChild? row12133Orientation.signs box12133_15_gram44_right 0 0 1 8 (99733248854096) false = box12133_15_gram62_left := by decide +kernel

private def box12133_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram44_right 0 0 1 8 (99733248854096) true).map Grid.toRows)
private def box12133_15_gram62_right : Option (Grid 12) := box12133_15_gram62_rightRows.map Grid.ofRows
private theorem box12133_15_gram62_right_eq : splitChild? row12133Orientation.signs box12133_15_gram44_right 0 0 1 8 (99733248854096) true = box12133_15_gram62_right := by decide +kernel

private def box12133_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram62_left.bind (run row12133Orientation.signs 5 0x42a0a041b19840818031))).map Grid.toRows)
private def box12133_15_gram63_run0 : Option (Grid 12) := box12133_15_gram63_run0Rows.map Grid.ofRows
private theorem box12133_15_gram63_run0_eq : (box12133_15_gram62_left.bind (run row12133Orientation.signs 5 0x42a0a041b19840818031)) = box12133_15_gram63_run0 := by decide +kernel

private theorem box12133_15_gram63_run : box12133_15_gram62_left.bind (run row12133Orientation.signs 5 0x42a0a041b19840818031) = box12133_15_gram63_run0 :=
  box12133_15_gram63_run0_eq

private def box12133_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram63_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram63_left : Option (Grid 12) := box12133_15_gram63_leftRows.map Grid.ofRows
private theorem box12133_15_gram63_left_eq : splitChild? row12133Orientation.signs box12133_15_gram63_run0 0 0 4 8 (48582726188716) false = box12133_15_gram63_left := by decide +kernel

private def box12133_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram63_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram63_right : Option (Grid 12) := box12133_15_gram63_rightRows.map Grid.ofRows
private theorem box12133_15_gram63_right_eq : splitChild? row12133Orientation.signs box12133_15_gram63_run0 0 0 4 8 (48582726188716) true = box12133_15_gram63_right := by decide +kernel

private def box12133_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram63_left.bind (run row12133Orientation.signs 10 0x32404210213032404210b580b184b084b4984381))).map Grid.toRows)
private def box12133_15_gram64_run0 : Option (Grid 12) := box12133_15_gram64_run0Rows.map Grid.ofRows
private theorem box12133_15_gram64_run0_eq : (box12133_15_gram63_left.bind (run row12133Orientation.signs 10 0x32404210213032404210b580b184b084b4984381)) = box12133_15_gram64_run0 := by decide +kernel

private theorem box12133_15_gram64_run : box12133_15_gram63_left.bind (run row12133Orientation.signs 10 0x32404210213032404210b580b184b084b4984381) = box12133_15_gram64_run0 :=
  box12133_15_gram64_run0_eq

private def box12133_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram64_run0 0 0 1 10 (108548709445530) false).map Grid.toRows)
private def box12133_15_gram64_left : Option (Grid 12) := box12133_15_gram64_leftRows.map Grid.ofRows
private theorem box12133_15_gram64_left_eq : splitChild? row12133Orientation.signs box12133_15_gram64_run0 0 0 1 10 (108548709445530) false = box12133_15_gram64_left := by decide +kernel

private def box12133_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram64_run0 0 0 1 10 (108548709445530) true).map Grid.toRows)
private def box12133_15_gram64_right : Option (Grid 12) := box12133_15_gram64_rightRows.map Grid.ofRows
private theorem box12133_15_gram64_right_eq : splitChild? row12133Orientation.signs box12133_15_gram64_run0 0 0 1 10 (108548709445530) true = box12133_15_gram64_right := by decide +kernel

private def box12133_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram64_left.bind (run row12133Orientation.signs 23 0x42a12130a2858240324042a12130a2858240324042a121304210a28582403240213042a032404210a841a0412130))).map Grid.toRows)
private def box12133_15_gram65_run0 : Option (Grid 12) := box12133_15_gram65_run0Rows.map Grid.ofRows
private theorem box12133_15_gram65_run0_eq : (box12133_15_gram64_left.bind (run row12133Orientation.signs 23 0x42a12130a2858240324042a12130a2858240324042a121304210a28582403240213042a032404210a841a0412130)) = box12133_15_gram65_run0 := by decide +kernel

private theorem box12133_15_gram65_run : box12133_15_gram64_left.bind (run row12133Orientation.signs 23 0x42a12130a2858240324042a12130a2858240324042a121304210a28582403240213042a032404210a841a0412130) = box12133_15_gram65_run0 :=
  box12133_15_gram65_run0_eq

private def box12133_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram65_run0 0 0 1 8 (88736687974562) false).map Grid.toRows)
private def box12133_15_gram65_left : Option (Grid 12) := box12133_15_gram65_leftRows.map Grid.ofRows
private theorem box12133_15_gram65_left_eq : splitChild? row12133Orientation.signs box12133_15_gram65_run0 0 0 1 8 (88736687974562) false = box12133_15_gram65_left := by decide +kernel

private def box12133_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram65_run0 0 0 1 8 (88736687974562) true).map Grid.toRows)
private def box12133_15_gram65_right : Option (Grid 12) := box12133_15_gram65_rightRows.map Grid.ofRows
private theorem box12133_15_gram65_right_eq : splitChild? row12133Orientation.signs box12133_15_gram65_run0 0 0 1 8 (88736687974562) true = box12133_15_gram65_right := by decide +kernel

private def box12133_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram65_left.bind (run row12133Orientation.signs 26 0xb3212130b120321021baba85a285b1a2b0626032b2a1ba81b58082402130321021bab198ba85a2859184b084ba814081a8418031))).map Grid.toRows)
private def box12133_15_gram66_run0 : Option (Grid 12) := box12133_15_gram66_run0Rows.map Grid.ofRows
private theorem box12133_15_gram66_run0_eq : (box12133_15_gram65_left.bind (run row12133Orientation.signs 26 0xb3212130b120321021baba85a285b1a2b0626032b2a1ba81b58082402130321021bab198ba85a2859184b084ba814081a8418031)) = box12133_15_gram66_run0 := by decide +kernel

private theorem box12133_15_gram66_run : box12133_15_gram65_left.bind (run row12133Orientation.signs 26 0xb3212130b120321021baba85a285b1a2b0626032b2a1ba81b58082402130321021bab198ba85a2859184b084ba814081a8418031) = box12133_15_gram66_run0 :=
  box12133_15_gram66_run0_eq

def box12133_15_gram66 : Tree 12 := .close 26 0xb3212130b120321021baba85a285b1a2b0626032b2a1ba81b58082402130321021bab198ba85a2859184b084ba814081a8418031
private theorem box12133_15_gram66_checked : box12133_15_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram66_run (by decide +kernel)

private def box12133_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram65_right.bind (run row12133Orientation.signs 27 0xba212130ba20321021baba85a285b1a2b2a1ba81b580a84082402130321021bab198ba85a2859184b084ba81a0814081a84180318240))).map Grid.toRows)
private def box12133_15_gram67_run0 : Option (Grid 12) := box12133_15_gram67_run0Rows.map Grid.ofRows
private theorem box12133_15_gram67_run0_eq : (box12133_15_gram65_right.bind (run row12133Orientation.signs 27 0xba212130ba20321021baba85a285b1a2b2a1ba81b580a84082402130321021bab198ba85a2859184b084ba81a0814081a84180318240)) = box12133_15_gram67_run0 := by decide +kernel

private theorem box12133_15_gram67_run : box12133_15_gram65_right.bind (run row12133Orientation.signs 27 0xba212130ba20321021baba85a285b1a2b2a1ba81b580a84082402130321021bab198ba85a2859184b084ba81a0814081a84180318240) = box12133_15_gram67_run0 :=
  box12133_15_gram67_run0_eq

def box12133_15_gram67 : Tree 12 := .close 27 0xba212130ba20321021baba85a285b1a2b2a1ba81b580a84082402130321021bab198ba85a2859184b084ba81a0814081a84180318240
private theorem box12133_15_gram67_checked : box12133_15_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram67_run (by decide +kernel)

def box12133_15_gram65 : Tree 12 := .split 23 0x42a12130a2858240324042a12130a2858240324042a121304210a28582403240213042a032404210a841a0412130 1 8 (88736687974562) box12133_15_gram66 box12133_15_gram67
private theorem box12133_15_gram65_checked : box12133_15_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram65_run box12133_15_gram65_left_eq box12133_15_gram65_right_eq box12133_15_gram66_checked box12133_15_gram67_checked

private def box12133_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram64_right.bind (run row12133Orientation.signs 3 0x42a091a4a041))).map Grid.toRows)
private def box12133_15_gram68_run0 : Option (Grid 12) := box12133_15_gram68_run0Rows.map Grid.ofRows
private theorem box12133_15_gram68_run0_eq : (box12133_15_gram64_right.bind (run row12133Orientation.signs 3 0x42a091a4a041)) = box12133_15_gram68_run0 := by decide +kernel

private theorem box12133_15_gram68_run : box12133_15_gram64_right.bind (run row12133Orientation.signs 3 0x42a091a4a041) = box12133_15_gram68_run0 :=
  box12133_15_gram68_run0_eq

private def box12133_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram68_run0 0 0 1 8 (88736687974562) false).map Grid.toRows)
private def box12133_15_gram68_left : Option (Grid 12) := box12133_15_gram68_leftRows.map Grid.ofRows
private theorem box12133_15_gram68_left_eq : splitChild? row12133Orientation.signs box12133_15_gram68_run0 0 0 1 8 (88736687974562) false = box12133_15_gram68_left := by decide +kernel

private def box12133_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram68_run0 0 0 1 8 (88736687974562) true).map Grid.toRows)
private def box12133_15_gram68_right : Option (Grid 12) := box12133_15_gram68_rightRows.map Grid.ofRows
private theorem box12133_15_gram68_right_eq : splitChild? row12133Orientation.signs box12133_15_gram68_run0 0 0 1 8 (88736687974562) true = box12133_15_gram68_right := by decide +kernel

private def box12133_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram68_left.bind (run row12133Orientation.signs 20 0xba212130321021baba85a285ba81b580a84082402130421050a8b1989184b084a0814081a8418031))).map Grid.toRows)
private def box12133_15_gram69_run0 : Option (Grid 12) := box12133_15_gram69_run0Rows.map Grid.ofRows
private theorem box12133_15_gram69_run0_eq : (box12133_15_gram68_left.bind (run row12133Orientation.signs 20 0xba212130321021baba85a285ba81b580a84082402130421050a8b1989184b084a0814081a8418031)) = box12133_15_gram69_run0 := by decide +kernel

private theorem box12133_15_gram69_run : box12133_15_gram68_left.bind (run row12133Orientation.signs 20 0xba212130321021baba85a285ba81b580a84082402130421050a8b1989184b084a0814081a8418031) = box12133_15_gram69_run0 :=
  box12133_15_gram69_run0_eq

def box12133_15_gram69 : Tree 12 := .close 20 0xba212130321021baba85a285ba81b580a84082402130421050a8b1989184b084a0814081a8418031
private theorem box12133_15_gram69_checked : box12133_15_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram69_run (by decide +kernel)

private def box12133_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram68_right.bind (run row12133Orientation.signs 22 0xa852a2b121308210321021baba85a285ba81b580a84082402130421050a8b1989184b084a0814081a8418031))).map Grid.toRows)
private def box12133_15_gram70_run0 : Option (Grid 12) := box12133_15_gram70_run0Rows.map Grid.ofRows
private theorem box12133_15_gram70_run0_eq : (box12133_15_gram68_right.bind (run row12133Orientation.signs 22 0xa852a2b121308210321021baba85a285ba81b580a84082402130421050a8b1989184b084a0814081a8418031)) = box12133_15_gram70_run0 := by decide +kernel

private theorem box12133_15_gram70_run : box12133_15_gram68_right.bind (run row12133Orientation.signs 22 0xa852a2b121308210321021baba85a285ba81b580a84082402130421050a8b1989184b084a0814081a8418031) = box12133_15_gram70_run0 :=
  box12133_15_gram70_run0_eq

def box12133_15_gram70 : Tree 12 := .close 22 0xa852a2b121308210321021baba85a285ba81b580a84082402130421050a8b1989184b084a0814081a8418031
private theorem box12133_15_gram70_checked : box12133_15_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram70_run (by decide +kernel)

def box12133_15_gram68 : Tree 12 := .split 3 0x42a091a4a041 1 8 (88736687974562) box12133_15_gram69 box12133_15_gram70
private theorem box12133_15_gram68_checked : box12133_15_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram64_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram68_run box12133_15_gram68_left_eq box12133_15_gram68_right_eq box12133_15_gram69_checked box12133_15_gram70_checked

def box12133_15_gram64 : Tree 12 := .split 10 0x32404210213032404210b580b184b084b4984381 1 10 (108548709445530) box12133_15_gram65 box12133_15_gram68
private theorem box12133_15_gram64_checked : box12133_15_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram64_run box12133_15_gram64_left_eq box12133_15_gram64_right_eq box12133_15_gram65_checked box12133_15_gram68_checked

private def box12133_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram63_right.bind (run row12133Orientation.signs 21 0x821082a521a551a4a2b1213054b851b8ba85b184b580ba40a84032404210b498b084ba8143814081a841))).map Grid.toRows)
private def box12133_15_gram71_run0 : Option (Grid 12) := box12133_15_gram71_run0Rows.map Grid.ofRows
private theorem box12133_15_gram71_run0_eq : (box12133_15_gram63_right.bind (run row12133Orientation.signs 21 0x821082a521a551a4a2b1213054b851b8ba85b184b580ba40a84032404210b498b084ba8143814081a841)) = box12133_15_gram71_run0 := by decide +kernel

private theorem box12133_15_gram71_run : box12133_15_gram63_right.bind (run row12133Orientation.signs 21 0x821082a521a551a4a2b1213054b851b8ba85b184b580ba40a84032404210b498b084ba8143814081a841) = box12133_15_gram71_run0 :=
  box12133_15_gram71_run0_eq

def box12133_15_gram71 : Tree 12 := .close 21 0x821082a521a551a4a2b1213054b851b8ba85b184b580ba40a84032404210b498b084ba8143814081a841
private theorem box12133_15_gram71_checked : box12133_15_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram71_run (by decide +kernel)

def box12133_15_gram63 : Tree 12 := .split 5 0x42a0a041b19840818031 4 8 (48582726188716) box12133_15_gram64 box12133_15_gram71
private theorem box12133_15_gram63_checked : box12133_15_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram63_run box12133_15_gram63_left_eq box12133_15_gram63_right_eq box12133_15_gram64_checked box12133_15_gram71_checked

private def box12133_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram62_right.bind (run row12133Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box12133_15_gram72_run0 : Option (Grid 12) := box12133_15_gram72_run0Rows.map Grid.ofRows
private theorem box12133_15_gram72_run0_eq : (box12133_15_gram62_right.bind (run row12133Orientation.signs 2 0x40818031)) = box12133_15_gram72_run0 := by decide +kernel

private theorem box12133_15_gram72_run : box12133_15_gram62_right.bind (run row12133Orientation.signs 2 0x40818031) = box12133_15_gram72_run0 :=
  box12133_15_gram72_run0_eq

private def box12133_15_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram72_run0 0 0 4 8 (48582726188716) false).map Grid.toRows)
private def box12133_15_gram72_left : Option (Grid 12) := box12133_15_gram72_leftRows.map Grid.ofRows
private theorem box12133_15_gram72_left_eq : splitChild? row12133Orientation.signs box12133_15_gram72_run0 0 0 4 8 (48582726188716) false = box12133_15_gram72_left := by decide +kernel

private def box12133_15_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram72_run0 0 0 4 8 (48582726188716) true).map Grid.toRows)
private def box12133_15_gram72_right : Option (Grid 12) := box12133_15_gram72_rightRows.map Grid.ofRows
private theorem box12133_15_gram72_right_eq : splitChild? row12133Orientation.signs box12133_15_gram72_run0 0 0 4 8 (48582726188716) true = box12133_15_gram72_right := by decide +kernel

private def box12133_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram72_left.bind (run row12133Orientation.signs 9 0x51a454b8b580b0849031b498938491849084))).map Grid.toRows)
private def box12133_15_gram73_run0 : Option (Grid 12) := box12133_15_gram73_run0Rows.map Grid.ofRows
private theorem box12133_15_gram73_run0_eq : (box12133_15_gram72_left.bind (run row12133Orientation.signs 9 0x51a454b8b580b0849031b498938491849084)) = box12133_15_gram73_run0 := by decide +kernel

private theorem box12133_15_gram73_run : box12133_15_gram72_left.bind (run row12133Orientation.signs 9 0x51a454b8b580b0849031b498938491849084) = box12133_15_gram73_run0 :=
  box12133_15_gram73_run0_eq

private def box12133_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram73_run0 0 0 1 10 (108548709445530) false).map Grid.toRows)
private def box12133_15_gram73_left : Option (Grid 12) := box12133_15_gram73_leftRows.map Grid.ofRows
private theorem box12133_15_gram73_left_eq : splitChild? row12133Orientation.signs box12133_15_gram73_run0 0 0 1 10 (108548709445530) false = box12133_15_gram73_left := by decide +kernel

private def box12133_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram73_run0 0 0 1 10 (108548709445530) true).map Grid.toRows)
private def box12133_15_gram73_right : Option (Grid 12) := box12133_15_gram73_rightRows.map Grid.ofRows
private theorem box12133_15_gram73_right_eq : splitChild? row12133Orientation.signs box12133_15_gram73_run0 0 0 1 10 (108548709445530) true = box12133_15_gram73_right := by decide +kernel

private def box12133_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram73_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_15_gram74_run0 : Option (Grid 12) := box12133_15_gram74_run0Rows.map Grid.ofRows
private theorem box12133_15_gram74_run0_eq : (box12133_15_gram73_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_15_gram74_run0 := by decide +kernel

private theorem box12133_15_gram74_run : box12133_15_gram73_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_15_gram74_run0 :=
  box12133_15_gram74_run0_eq

private def box12133_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram74_run0 0 0 1 8 (110729809733630) false).map Grid.toRows)
private def box12133_15_gram74_left : Option (Grid 12) := box12133_15_gram74_leftRows.map Grid.ofRows
private theorem box12133_15_gram74_left_eq : splitChild? row12133Orientation.signs box12133_15_gram74_run0 0 0 1 8 (110729809733630) false = box12133_15_gram74_left := by decide +kernel

private def box12133_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram74_run0 0 0 1 8 (110729809733630) true).map Grid.toRows)
private def box12133_15_gram74_right : Option (Grid 12) := box12133_15_gram74_rightRows.map Grid.ofRows
private theorem box12133_15_gram74_right_eq : splitChild? row12133Orientation.signs box12133_15_gram74_run0 0 0 1 8 (110729809733630) true = box12133_15_gram74_right := by decide +kernel

private def box12133_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram74_left.bind (run row12133Orientation.signs 32 0x312032b421a442b3b432b2a142a12130321021baba85a285b5a182404210ba8551a4b5a142a0a840213054b8ba85ba81a041b5803240421051b8b398b198b09893844381a08190814081a8418031))).map Grid.toRows)
private def box12133_15_gram75_run0 : Option (Grid 12) := box12133_15_gram75_run0Rows.map Grid.ofRows
private theorem box12133_15_gram75_run0_eq : (box12133_15_gram74_left.bind (run row12133Orientation.signs 32 0x312032b421a442b3b432b2a142a12130321021baba85a285b5a182404210ba8551a4b5a142a0a840213054b8ba85ba81a041b5803240421051b8b398b198b09893844381a08190814081a8418031)) = box12133_15_gram75_run0 := by decide +kernel

private def box12133_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram75_run0.bind (run row12133Orientation.signs 7 0x312032b421a442b3b432b2a142a1))).map Grid.toRows)
private def box12133_15_gram75_run32 : Option (Grid 12) := box12133_15_gram75_run32Rows.map Grid.ofRows
private theorem box12133_15_gram75_run32_eq : (box12133_15_gram75_run0.bind (run row12133Orientation.signs 7 0x312032b421a442b3b432b2a142a1)) = box12133_15_gram75_run32 := by decide +kernel

private theorem box12133_15_gram75_run : box12133_15_gram74_left.bind (run row12133Orientation.signs 39 0x312032b421a442b3b432b2a142a12130321021baba85a285b5a182404210ba8551a4b5a142a0a840213054b8ba85ba81a041b5803240421051b8b398b198b09893844381a08190814081a8418031) = box12133_15_gram75_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0x312032b421a442b3b432b2a142a12130321021baba85a285b5a182404210ba8551a4b5a142a0a840213054b8ba85ba81a041b5803240421051b8b398b198b09893844381a08190814081a8418031 box12133_15_gram75_run0_eq (box12133_15_gram75_run32_eq)

def box12133_15_gram75 : Tree 12 := .close 39 0x312032b421a442b3b432b2a142a12130321021baba85a285b5a182404210ba8551a4b5a142a0a840213054b8ba85ba81a041b5803240421051b8b398b198b09893844381a08190814081a8418031
private theorem box12133_15_gram75_checked : box12133_15_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram75_run (by decide +kernel)

private def box12133_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram74_right.bind (run row12133Orientation.signs 32 0xba21a2b0b1802130ba20b120321021baa285a085824350b2b052b5a1b2a142512130321021baba85a28582433240421042a551a4b5a154a1a840213051a950a954b8ba85b5a1ba81a941a0413240421051b8b1985098ba859184438190814081a8418031))).map Grid.toRows)
private def box12133_15_gram76_run0 : Option (Grid 12) := box12133_15_gram76_run0Rows.map Grid.ofRows
private theorem box12133_15_gram76_run0_eq : (box12133_15_gram74_right.bind (run row12133Orientation.signs 32 0xba21a2b0b1802130ba20b120321021baa285a085824350b2b052b5a1b2a142512130321021baba85a28582433240421042a551a4b5a154a1a840213051a950a954b8ba85b5a1ba81a941a0413240421051b8b1985098ba859184438190814081a8418031)) = box12133_15_gram76_run0 := by decide +kernel

private def box12133_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram76_run0.bind (run row12133Orientation.signs 18 0xba21a2b0b1802130ba20b120321021baa285a085824350b2b052b5a1b2a1425121303210))).map Grid.toRows)
private def box12133_15_gram76_run32 : Option (Grid 12) := box12133_15_gram76_run32Rows.map Grid.ofRows
private theorem box12133_15_gram76_run32_eq : (box12133_15_gram76_run0.bind (run row12133Orientation.signs 18 0xba21a2b0b1802130ba20b120321021baa285a085824350b2b052b5a1b2a1425121303210)) = box12133_15_gram76_run32 := by decide +kernel

private theorem box12133_15_gram76_run : box12133_15_gram74_right.bind (run row12133Orientation.signs 50 0xba21a2b0b1802130ba20b120321021baa285a085824350b2b052b5a1b2a142512130321021baba85a28582433240421042a551a4b5a154a1a840213051a950a954b8ba85b5a1ba81a941a0413240421051b8b1985098ba859184438190814081a8418031) = box12133_15_gram76_run32 :=
  run_from_eq row12133Orientation.signs 32 18 0xba21a2b0b1802130ba20b120321021baa285a085824350b2b052b5a1b2a142512130321021baba85a28582433240421042a551a4b5a154a1a840213051a950a954b8ba85b5a1ba81a941a0413240421051b8b1985098ba859184438190814081a8418031 box12133_15_gram76_run0_eq (box12133_15_gram76_run32_eq)

def box12133_15_gram76 : Tree 12 := .close 50 0xba21a2b0b1802130ba20b120321021baa285a085824350b2b052b5a1b2a142512130321021baba85a28582433240421042a551a4b5a154a1a840213051a950a954b8ba85b5a1ba81a941a0413240421051b8b1985098ba859184438190814081a8418031
private theorem box12133_15_gram76_checked : box12133_15_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram76_run (by decide +kernel)

def box12133_15_gram74 : Tree 12 := .split 1 0x42a1 1 8 (110729809733630) box12133_15_gram75 box12133_15_gram76
private theorem box12133_15_gram74_checked : box12133_15_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram73_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram74_run box12133_15_gram74_left_eq box12133_15_gram74_right_eq box12133_15_gram75_checked box12133_15_gram76_checked

private def box12133_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram73_right.bind (run row12133Orientation.signs 13 0x42a554b8ba85b580b0989081a94151b8b19891a451a4a841a041))).map Grid.toRows)
private def box12133_15_gram77_run0 : Option (Grid 12) := box12133_15_gram77_run0Rows.map Grid.ofRows
private theorem box12133_15_gram77_run0_eq : (box12133_15_gram73_right.bind (run row12133Orientation.signs 13 0x42a554b8ba85b580b0989081a94151b8b19891a451a4a841a041)) = box12133_15_gram77_run0 := by decide +kernel

private theorem box12133_15_gram77_run : box12133_15_gram73_right.bind (run row12133Orientation.signs 13 0x42a554b8ba85b580b0989081a94151b8b19891a451a4a841a041) = box12133_15_gram77_run0 :=
  box12133_15_gram77_run0_eq

private def box12133_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram77_run0 0 0 1 8 (110729809733630) false).map Grid.toRows)
private def box12133_15_gram77_left : Option (Grid 12) := box12133_15_gram77_leftRows.map Grid.ofRows
private theorem box12133_15_gram77_left_eq : splitChild? row12133Orientation.signs box12133_15_gram77_run0 0 0 1 8 (110729809733630) false = box12133_15_gram77_left := by decide +kernel

private def box12133_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram77_run0 0 0 1 8 (110729809733630) true).map Grid.toRows)
private def box12133_15_gram77_right : Option (Grid 12) := box12133_15_gram77_rightRows.map Grid.ofRows
private theorem box12133_15_gram77_right_eq : splitChild? row12133Orientation.signs box12133_15_gram77_run0 0 0 1 8 (110729809733630) true = box12133_15_gram77_right := by decide +kernel

private def box12133_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram77_left.bind (run row12133Orientation.signs 30 0xa152a2b12130321021baba85a28551a4b5a1a8408240213054b842a5ba8551a4b5a1ba813240421054b851b8b198b5a1ba814381a0814081a8418031))).map Grid.toRows)
private def box12133_15_gram78_run0 : Option (Grid 12) := box12133_15_gram78_run0Rows.map Grid.ofRows
private theorem box12133_15_gram78_run0_eq : (box12133_15_gram77_left.bind (run row12133Orientation.signs 30 0xa152a2b12130321021baba85a28551a4b5a1a8408240213054b842a5ba8551a4b5a1ba813240421054b851b8b198b5a1ba814381a0814081a8418031)) = box12133_15_gram78_run0 := by decide +kernel

private theorem box12133_15_gram78_run : box12133_15_gram77_left.bind (run row12133Orientation.signs 30 0xa152a2b12130321021baba85a28551a4b5a1a8408240213054b842a5ba8551a4b5a1ba813240421054b851b8b198b5a1ba814381a0814081a8418031) = box12133_15_gram78_run0 :=
  box12133_15_gram78_run0_eq

def box12133_15_gram78 : Tree 12 := .close 30 0xa152a2b12130321021baba85a28551a4b5a1a8408240213054b842a5ba8551a4b5a1ba813240421054b851b8b198b5a1ba814381a0814081a8418031
private theorem box12133_15_gram78_checked : box12133_15_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram78_run (by decide +kernel)

private def box12133_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram77_right.bind (run row12133Orientation.signs 25 0x8091803181b0b180918090b8b052b5a1b2a1ba8151a950a951b8b1985098ba8591849084b5a1ba81a08190814081a8418031))).map Grid.toRows)
private def box12133_15_gram79_run0 : Option (Grid 12) := box12133_15_gram79_run0Rows.map Grid.ofRows
private theorem box12133_15_gram79_run0_eq : (box12133_15_gram77_right.bind (run row12133Orientation.signs 25 0x8091803181b0b180918090b8b052b5a1b2a1ba8151a950a951b8b1985098ba8591849084b5a1ba81a08190814081a8418031)) = box12133_15_gram79_run0 := by decide +kernel

private theorem box12133_15_gram79_run : box12133_15_gram77_right.bind (run row12133Orientation.signs 25 0x8091803181b0b180918090b8b052b5a1b2a1ba8151a950a951b8b1985098ba8591849084b5a1ba81a08190814081a8418031) = box12133_15_gram79_run0 :=
  box12133_15_gram79_run0_eq

def box12133_15_gram79 : Tree 12 := .close 25 0x8091803181b0b180918090b8b052b5a1b2a1ba8151a950a951b8b1985098ba8591849084b5a1ba81a08190814081a8418031
private theorem box12133_15_gram79_checked : box12133_15_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram79_run (by decide +kernel)

def box12133_15_gram77 : Tree 12 := .split 13 0x42a554b8ba85b580b0989081a94151b8b19891a451a4a841a041 1 8 (110729809733630) box12133_15_gram78 box12133_15_gram79
private theorem box12133_15_gram77_checked : box12133_15_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram77_run box12133_15_gram77_left_eq box12133_15_gram77_right_eq box12133_15_gram78_checked box12133_15_gram79_checked

def box12133_15_gram73 : Tree 12 := .split 9 0x51a454b8b580b0849031b498938491849084 1 10 (108548709445530) box12133_15_gram74 box12133_15_gram77
private theorem box12133_15_gram73_checked : box12133_15_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram72_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram73_run box12133_15_gram73_left_eq box12133_15_gram73_right_eq box12133_15_gram74_checked box12133_15_gram77_checked

private def box12133_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram72_right.bind (run row12133Orientation.signs 6 0x108551a454b8b580b084b498))).map Grid.toRows)
private def box12133_15_gram80_run0 : Option (Grid 12) := box12133_15_gram80_run0Rows.map Grid.ofRows
private theorem box12133_15_gram80_run0_eq : (box12133_15_gram72_right.bind (run row12133Orientation.signs 6 0x108551a454b8b580b084b498)) = box12133_15_gram80_run0 := by decide +kernel

private theorem box12133_15_gram80_run : box12133_15_gram72_right.bind (run row12133Orientation.signs 6 0x108551a454b8b580b084b498) = box12133_15_gram80_run0 :=
  box12133_15_gram80_run0_eq

def box12133_15_gram80 : Tree 12 := .close 6 0x108551a454b8b580b084b498
private theorem box12133_15_gram80_checked : box12133_15_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram72_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram80_run (by decide +kernel)

def box12133_15_gram72 : Tree 12 := .split 2 0x40818031 4 8 (48582726188716) box12133_15_gram73 box12133_15_gram80
private theorem box12133_15_gram72_checked : box12133_15_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram72_run box12133_15_gram72_left_eq box12133_15_gram72_right_eq box12133_15_gram73_checked box12133_15_gram80_checked

def box12133_15_gram62 : Tree 12 := .split 0 0x0 1 8 (99733248854096) box12133_15_gram63 box12133_15_gram72
private theorem box12133_15_gram62_checked : box12133_15_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram62_run box12133_15_gram62_left_eq box12133_15_gram62_right_eq box12133_15_gram63_checked box12133_15_gram72_checked

def box12133_15_gram44 : Tree 12 := .split 1 0xb498 1 10 (97309804089540) box12133_15_gram45 box12133_15_gram62
theorem box12133_15_gram44_checked : box12133_15_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram43_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram44_run box12133_15_gram44_left_eq box12133_15_gram44_right_eq box12133_15_gram45_checked box12133_15_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
