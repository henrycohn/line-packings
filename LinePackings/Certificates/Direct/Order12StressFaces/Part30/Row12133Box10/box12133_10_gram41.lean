module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

/-! # Gram checks for row 12133 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_10_gram41_run : box12133_10_gram29_right.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram29_right :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram29_right

private def box12133_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram29_right 0 0 4 8 (62565308884137) false).map Grid.toRows)
private def box12133_10_gram41_left : Option (Grid 12) := box12133_10_gram41_leftRows.map Grid.ofRows
private theorem box12133_10_gram41_left_eq : splitChild? row12133Orientation.signs box12133_10_gram29_right 0 0 4 8 (62565308884137) false = box12133_10_gram41_left := by decide +kernel

private def box12133_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram29_right 0 0 4 8 (62565308884137) true).map Grid.toRows)
private def box12133_10_gram41_right : Option (Grid 12) := box12133_10_gram41_rightRows.map Grid.ofRows
private theorem box12133_10_gram41_right_eq : splitChild? row12133Orientation.signs box12133_10_gram29_right 0 0 4 8 (62565308884137) true = box12133_10_gram41_right := by decide +kernel

private def box12133_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram41_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_10_gram42_run0 : Option (Grid 12) := box12133_10_gram42_run0Rows.map Grid.ofRows
private theorem box12133_10_gram42_run0_eq : (box12133_10_gram41_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_10_gram42_run0 := by decide +kernel

private theorem box12133_10_gram42_run : box12133_10_gram41_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_10_gram42_run0 :=
  box12133_10_gram42_run0_eq

private def box12133_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram42_run0 0 0 1 10 (93197953583196) false).map Grid.toRows)
private def box12133_10_gram42_left : Option (Grid 12) := box12133_10_gram42_leftRows.map Grid.ofRows
private theorem box12133_10_gram42_left_eq : splitChild? row12133Orientation.signs box12133_10_gram42_run0 0 0 1 10 (93197953583196) false = box12133_10_gram42_left := by decide +kernel

private def box12133_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram42_run0 0 0 1 10 (93197953583196) true).map Grid.toRows)
private def box12133_10_gram42_right : Option (Grid 12) := box12133_10_gram42_rightRows.map Grid.ofRows
private theorem box12133_10_gram42_right_eq : splitChild? row12133Orientation.signs box12133_10_gram42_run0 0 0 1 10 (93197953583196) true = box12133_10_gram42_right := by decide +kernel

private theorem box12133_10_gram43_run : box12133_10_gram42_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram42_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram42_left

private def box12133_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram42_left 0 0 1 8 (95818242043254) false).map Grid.toRows)
private def box12133_10_gram43_left : Option (Grid 12) := box12133_10_gram43_leftRows.map Grid.ofRows
private theorem box12133_10_gram43_left_eq : splitChild? row12133Orientation.signs box12133_10_gram42_left 0 0 1 8 (95818242043254) false = box12133_10_gram43_left := by decide +kernel

private def box12133_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram42_left 0 0 1 8 (95818242043254) true).map Grid.toRows)
private def box12133_10_gram43_right : Option (Grid 12) := box12133_10_gram43_rightRows.map Grid.ofRows
private theorem box12133_10_gram43_right_eq : splitChild? row12133Orientation.signs box12133_10_gram42_left 0 0 1 8 (95818242043254) true = box12133_10_gram43_right := by decide +kernel

private def box12133_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram43_left.bind (run row12133Orientation.signs 9 0x3240421042a0a041b580b084438140818031))).map Grid.toRows)
private def box12133_10_gram44_run0 : Option (Grid 12) := box12133_10_gram44_run0Rows.map Grid.ofRows
private theorem box12133_10_gram44_run0_eq : (box12133_10_gram43_left.bind (run row12133Orientation.signs 9 0x3240421042a0a041b580b084438140818031)) = box12133_10_gram44_run0 := by decide +kernel

private theorem box12133_10_gram44_run : box12133_10_gram43_left.bind (run row12133Orientation.signs 9 0x3240421042a0a041b580b084438140818031) = box12133_10_gram44_run0 :=
  box12133_10_gram44_run0_eq

private def box12133_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram44_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram44_left : Option (Grid 12) := box12133_10_gram44_leftRows.map Grid.ofRows
private theorem box12133_10_gram44_left_eq : splitChild? row12133Orientation.signs box12133_10_gram44_run0 0 0 4 8 (43485513874193) false = box12133_10_gram44_left := by decide +kernel

private def box12133_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram44_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram44_right : Option (Grid 12) := box12133_10_gram44_rightRows.map Grid.ofRows
private theorem box12133_10_gram44_right_eq : splitChild? row12133Orientation.signs box12133_10_gram44_run0 0 0 4 8 (43485513874193) true = box12133_10_gram44_right := by decide +kernel

private def box12133_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram44_left.bind (run row12133Orientation.signs 14 0x824032404210b5802130b184b08432404210b498b198918443812130))).map Grid.toRows)
private def box12133_10_gram45_run0 : Option (Grid 12) := box12133_10_gram45_run0Rows.map Grid.ofRows
private theorem box12133_10_gram45_run0_eq : (box12133_10_gram44_left.bind (run row12133Orientation.signs 14 0x824032404210b5802130b184b08432404210b498b198918443812130)) = box12133_10_gram45_run0 := by decide +kernel

private theorem box12133_10_gram45_run : box12133_10_gram44_left.bind (run row12133Orientation.signs 14 0x824032404210b5802130b184b08432404210b498b198918443812130) = box12133_10_gram45_run0 :=
  box12133_10_gram45_run0_eq

private def box12133_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram45_run0 0 0 1 10 (81732581130038) false).map Grid.toRows)
private def box12133_10_gram45_left : Option (Grid 12) := box12133_10_gram45_leftRows.map Grid.ofRows
private theorem box12133_10_gram45_left_eq : splitChild? row12133Orientation.signs box12133_10_gram45_run0 0 0 1 10 (81732581130038) false = box12133_10_gram45_left := by decide +kernel

private def box12133_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram45_run0 0 0 1 10 (81732581130038) true).map Grid.toRows)
private def box12133_10_gram45_right : Option (Grid 12) := box12133_10_gram45_rightRows.map Grid.ofRows
private theorem box12133_10_gram45_right_eq : splitChild? row12133Orientation.signs box12133_10_gram45_run0 0 0 1 10 (81732581130038) true = box12133_10_gram45_right := by decide +kernel

private def box12133_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram45_left.bind (run row12133Orientation.signs 14 0xb0626032324042b8b2a142a12130a28582403240ba8542a1ba81a841))).map Grid.toRows)
private def box12133_10_gram46_run0 : Option (Grid 12) := box12133_10_gram46_run0Rows.map Grid.ofRows
private theorem box12133_10_gram46_run0_eq : (box12133_10_gram45_left.bind (run row12133Orientation.signs 14 0xb0626032324042b8b2a142a12130a28582403240ba8542a1ba81a841)) = box12133_10_gram46_run0 := by decide +kernel

private theorem box12133_10_gram46_run : box12133_10_gram45_left.bind (run row12133Orientation.signs 14 0xb0626032324042b8b2a142a12130a28582403240ba8542a1ba81a841) = box12133_10_gram46_run0 :=
  box12133_10_gram46_run0_eq

def box12133_10_gram46 : Tree 12 := .close 14 0xb0626032324042b8b2a142a12130a28582403240ba8542a1ba81a841
private theorem box12133_10_gram46_checked : box12133_10_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram46_run (by decide +kernel)

private def box12133_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram45_right.bind (run row12133Orientation.signs 32 0xb0626032b240324042b8b2a142a18240213021baa28542a1824032402130a28542a1824032402130a28542a142a082403240421082a5ba85a28542a1ba81a841a0412130))).map Grid.toRows)
private def box12133_10_gram47_run0 : Option (Grid 12) := box12133_10_gram47_run0Rows.map Grid.ofRows
private theorem box12133_10_gram47_run0_eq : (box12133_10_gram45_right.bind (run row12133Orientation.signs 32 0xb0626032b240324042b8b2a142a18240213021baa28542a1824032402130a28542a1824032402130a28542a142a082403240421082a5ba85a28542a1ba81a841a0412130)) = box12133_10_gram47_run0 := by decide +kernel

private def box12133_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram47_run0.bind (run row12133Orientation.signs 2 0xb0626032))).map Grid.toRows)
private def box12133_10_gram47_run32 : Option (Grid 12) := box12133_10_gram47_run32Rows.map Grid.ofRows
private theorem box12133_10_gram47_run32_eq : (box12133_10_gram47_run0.bind (run row12133Orientation.signs 2 0xb0626032)) = box12133_10_gram47_run32 := by decide +kernel

private theorem box12133_10_gram47_run : box12133_10_gram45_right.bind (run row12133Orientation.signs 34 0xb0626032b240324042b8b2a142a18240213021baa28542a1824032402130a28542a1824032402130a28542a142a082403240421082a5ba85a28542a1ba81a841a0412130) = box12133_10_gram47_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb0626032b240324042b8b2a142a18240213021baa28542a1824032402130a28542a1824032402130a28542a142a082403240421082a5ba85a28542a1ba81a841a0412130 box12133_10_gram47_run0_eq (box12133_10_gram47_run32_eq)

def box12133_10_gram47 : Tree 12 := .close 34 0xb0626032b240324042b8b2a142a18240213021baa28542a1824032402130a28542a1824032402130a28542a142a082403240421082a5ba85a28542a1ba81a841a0412130
private theorem box12133_10_gram47_checked : box12133_10_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram47_run (by decide +kernel)

def box12133_10_gram45 : Tree 12 := .split 14 0x824032404210b5802130b184b08432404210b498b198918443812130 1 10 (81732581130038) box12133_10_gram46 box12133_10_gram47
private theorem box12133_10_gram45_checked : box12133_10_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram44_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram45_run box12133_10_gram45_left_eq box12133_10_gram45_right_eq box12133_10_gram46_checked box12133_10_gram47_checked

private def box12133_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram44_right.bind (run row12133Orientation.signs 19 0x432042b882a542a5a2b1b2a1ba818240421054b8b498b198ba85a28591844081a84182402130))).map Grid.toRows)
private def box12133_10_gram48_run0 : Option (Grid 12) := box12133_10_gram48_run0Rows.map Grid.ofRows
private theorem box12133_10_gram48_run0_eq : (box12133_10_gram44_right.bind (run row12133Orientation.signs 19 0x432042b882a542a5a2b1b2a1ba818240421054b8b498b198ba85a28591844081a84182402130)) = box12133_10_gram48_run0 := by decide +kernel

private theorem box12133_10_gram48_run : box12133_10_gram44_right.bind (run row12133Orientation.signs 19 0x432042b882a542a5a2b1b2a1ba818240421054b8b498b198ba85a28591844081a84182402130) = box12133_10_gram48_run0 :=
  box12133_10_gram48_run0_eq

def box12133_10_gram48 : Tree 12 := .close 19 0x432042b882a542a5a2b1b2a1ba818240421054b8b498b198ba85a28591844081a84182402130
private theorem box12133_10_gram48_checked : box12133_10_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram48_run (by decide +kernel)

def box12133_10_gram44 : Tree 12 := .split 9 0x3240421042a0a041b580b084438140818031 4 8 (43485513874193) box12133_10_gram45 box12133_10_gram48
private theorem box12133_10_gram44_checked : box12133_10_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram44_run box12133_10_gram44_left_eq box12133_10_gram44_right_eq box12133_10_gram45_checked box12133_10_gram48_checked

private def box12133_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram43_right.bind (run row12133Orientation.signs 4 0xb580b08440818031))).map Grid.toRows)
private def box12133_10_gram49_run0 : Option (Grid 12) := box12133_10_gram49_run0Rows.map Grid.ofRows
private theorem box12133_10_gram49_run0_eq : (box12133_10_gram43_right.bind (run row12133Orientation.signs 4 0xb580b08440818031)) = box12133_10_gram49_run0 := by decide +kernel

private theorem box12133_10_gram49_run : box12133_10_gram43_right.bind (run row12133Orientation.signs 4 0xb580b08440818031) = box12133_10_gram49_run0 :=
  box12133_10_gram49_run0_eq

private def box12133_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram49_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram49_left : Option (Grid 12) := box12133_10_gram49_leftRows.map Grid.ofRows
private theorem box12133_10_gram49_left_eq : splitChild? row12133Orientation.signs box12133_10_gram49_run0 0 0 4 8 (43485513874193) false = box12133_10_gram49_left := by decide +kernel

private def box12133_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram49_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram49_right : Option (Grid 12) := box12133_10_gram49_rightRows.map Grid.ofRows
private theorem box12133_10_gram49_right_eq : splitChild? row12133Orientation.signs box12133_10_gram49_run0 0 0 4 8 (43485513874193) true = box12133_10_gram49_right := by decide +kernel

private def box12133_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram49_left.bind (run row12133Orientation.signs 7 0x54b8b580b084b498b19891844381))).map Grid.toRows)
private def box12133_10_gram50_run0 : Option (Grid 12) := box12133_10_gram50_run0Rows.map Grid.ofRows
private theorem box12133_10_gram50_run0_eq : (box12133_10_gram49_left.bind (run row12133Orientation.signs 7 0x54b8b580b084b498b19891844381)) = box12133_10_gram50_run0 := by decide +kernel

private theorem box12133_10_gram50_run : box12133_10_gram49_left.bind (run row12133Orientation.signs 7 0x54b8b580b084b498b19891844381) = box12133_10_gram50_run0 :=
  box12133_10_gram50_run0_eq

private def box12133_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram50_run0 0 0 1 10 (81732581130038) false).map Grid.toRows)
private def box12133_10_gram50_left : Option (Grid 12) := box12133_10_gram50_leftRows.map Grid.ofRows
private theorem box12133_10_gram50_left_eq : splitChild? row12133Orientation.signs box12133_10_gram50_run0 0 0 1 10 (81732581130038) false = box12133_10_gram50_left := by decide +kernel

private def box12133_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram50_run0 0 0 1 10 (81732581130038) true).map Grid.toRows)
private def box12133_10_gram50_right : Option (Grid 12) := box12133_10_gram50_rightRows.map Grid.ofRows
private theorem box12133_10_gram50_right_eq : splitChild? row12133Orientation.signs box12133_10_gram50_run0 0 0 1 10 (81732581130038) true = box12133_10_gram50_right := by decide +kernel

private def box12133_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram50_left.bind (run row12133Orientation.signs 12 0x82403240421042a121303240421042a121303240421042a1))).map Grid.toRows)
private def box12133_10_gram51_run0 : Option (Grid 12) := box12133_10_gram51_run0Rows.map Grid.ofRows
private theorem box12133_10_gram51_run0_eq : (box12133_10_gram50_left.bind (run row12133Orientation.signs 12 0x82403240421042a121303240421042a121303240421042a1)) = box12133_10_gram51_run0 := by decide +kernel

private theorem box12133_10_gram51_run : box12133_10_gram50_left.bind (run row12133Orientation.signs 12 0x82403240421042a121303240421042a121303240421042a1) = box12133_10_gram51_run0 :=
  box12133_10_gram51_run0_eq

private def box12133_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram51_run0 0 0 1 8 (107021585650406) false).map Grid.toRows)
private def box12133_10_gram51_left : Option (Grid 12) := box12133_10_gram51_leftRows.map Grid.ofRows
private theorem box12133_10_gram51_left_eq : splitChild? row12133Orientation.signs box12133_10_gram51_run0 0 0 1 8 (107021585650406) false = box12133_10_gram51_left := by decide +kernel

private def box12133_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram51_run0 0 0 1 8 (107021585650406) true).map Grid.toRows)
private def box12133_10_gram51_right : Option (Grid 12) := box12133_10_gram51_rightRows.map Grid.ofRows
private theorem box12133_10_gram51_right_eq : splitChild? row12133Orientation.signs box12133_10_gram51_run0 0 0 1 8 (107021585650406) true = box12133_10_gram51_right := by decide +kernel

private def box12133_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram51_left.bind (run row12133Orientation.signs 23 0xb3212130321021baba85a285b1a2b2a1ba81b580824021304210321021bab198ba85a285b084ba814081a8418031))).map Grid.toRows)
private def box12133_10_gram52_run0 : Option (Grid 12) := box12133_10_gram52_run0Rows.map Grid.ofRows
private theorem box12133_10_gram52_run0_eq : (box12133_10_gram51_left.bind (run row12133Orientation.signs 23 0xb3212130321021baba85a285b1a2b2a1ba81b580824021304210321021bab198ba85a285b084ba814081a8418031)) = box12133_10_gram52_run0 := by decide +kernel

private theorem box12133_10_gram52_run : box12133_10_gram51_left.bind (run row12133Orientation.signs 23 0xb3212130321021baba85a285b1a2b2a1ba81b580824021304210321021bab198ba85a285b084ba814081a8418031) = box12133_10_gram52_run0 :=
  box12133_10_gram52_run0_eq

def box12133_10_gram52 : Tree 12 := .close 23 0xb3212130321021baba85a285b1a2b2a1ba81b580824021304210321021bab198ba85a285b084ba814081a8418031
private theorem box12133_10_gram52_checked : box12133_10_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram52_run (by decide +kernel)

private def box12133_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram51_right.bind (run row12133Orientation.signs 28 0xba20a285a085824350b250a2b0626032b2a142a1ba81a04121304210321021bab198ba85a2859184b0848243ba8143814081a84180312130))).map Grid.toRows)
private def box12133_10_gram53_run0 : Option (Grid 12) := box12133_10_gram53_run0Rows.map Grid.ofRows
private theorem box12133_10_gram53_run0_eq : (box12133_10_gram51_right.bind (run row12133Orientation.signs 28 0xba20a285a085824350b250a2b0626032b2a142a1ba81a04121304210321021bab198ba85a2859184b0848243ba8143814081a84180312130)) = box12133_10_gram53_run0 := by decide +kernel

private theorem box12133_10_gram53_run : box12133_10_gram51_right.bind (run row12133Orientation.signs 28 0xba20a285a085824350b250a2b0626032b2a142a1ba81a04121304210321021bab198ba85a2859184b0848243ba8143814081a84180312130) = box12133_10_gram53_run0 :=
  box12133_10_gram53_run0_eq

def box12133_10_gram53 : Tree 12 := .close 28 0xba20a285a085824350b250a2b0626032b2a142a1ba81a04121304210321021bab198ba85a2859184b0848243ba8143814081a84180312130
private theorem box12133_10_gram53_checked : box12133_10_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram51_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram53_run (by decide +kernel)

def box12133_10_gram51 : Tree 12 := .split 12 0x82403240421042a121303240421042a121303240421042a1 1 8 (107021585650406) box12133_10_gram52 box12133_10_gram53
private theorem box12133_10_gram51_checked : box12133_10_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram50_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram51_run box12133_10_gram51_left_eq box12133_10_gram51_right_eq box12133_10_gram52_checked box12133_10_gram53_checked

private def box12133_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram50_right.bind (run row12133Orientation.signs 12 0x3240421042a12130324042a121303240421042a151a4a041))).map Grid.toRows)
private def box12133_10_gram54_run0 : Option (Grid 12) := box12133_10_gram54_run0Rows.map Grid.ofRows
private theorem box12133_10_gram54_run0_eq : (box12133_10_gram50_right.bind (run row12133Orientation.signs 12 0x3240421042a12130324042a121303240421042a151a4a041)) = box12133_10_gram54_run0 := by decide +kernel

private theorem box12133_10_gram54_run : box12133_10_gram50_right.bind (run row12133Orientation.signs 12 0x3240421042a12130324042a121303240421042a151a4a041) = box12133_10_gram54_run0 :=
  box12133_10_gram54_run0_eq

private def box12133_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram54_run0 0 0 1 8 (107021585650406) false).map Grid.toRows)
private def box12133_10_gram54_left : Option (Grid 12) := box12133_10_gram54_leftRows.map Grid.ofRows
private theorem box12133_10_gram54_left_eq : splitChild? row12133Orientation.signs box12133_10_gram54_run0 0 0 1 8 (107021585650406) false = box12133_10_gram54_left := by decide +kernel

private def box12133_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram54_run0 0 0 1 8 (107021585650406) true).map Grid.toRows)
private def box12133_10_gram54_right : Option (Grid 12) := box12133_10_gram54_rightRows.map Grid.ofRows
private theorem box12133_10_gram54_right_eq : splitChild? row12133Orientation.signs box12133_10_gram54_run0 0 0 1 8 (107021585650406) true = box12133_10_gram54_right := by decide +kernel

private def box12133_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram54_left.bind (run row12133Orientation.signs 18 0xa2b1ba212130321021baba85a285ba81b580a84082404210b198b084a0814081a8418031))).map Grid.toRows)
private def box12133_10_gram55_run0 : Option (Grid 12) := box12133_10_gram55_run0Rows.map Grid.ofRows
private theorem box12133_10_gram55_run0_eq : (box12133_10_gram54_left.bind (run row12133Orientation.signs 18 0xa2b1ba212130321021baba85a285ba81b580a84082404210b198b084a0814081a8418031)) = box12133_10_gram55_run0 := by decide +kernel

private theorem box12133_10_gram55_run : box12133_10_gram54_left.bind (run row12133Orientation.signs 18 0xa2b1ba212130321021baba85a285ba81b580a84082404210b198b084a0814081a8418031) = box12133_10_gram55_run0 :=
  box12133_10_gram55_run0_eq

def box12133_10_gram55 : Tree 12 := .close 18 0xa2b1ba212130321021baba85a285ba81b580a84082404210b198b084a0814081a8418031
private theorem box12133_10_gram55_checked : box12133_10_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram55_run (by decide +kernel)

private def box12133_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram54_right.bind (run row12133Orientation.signs 26 0xa152a2b12130321021ba51a9ba85a2858243b5a1ba81a941a8403240421051b8b198ba85918442a14381a0814081a84180312130))).map Grid.toRows)
private def box12133_10_gram56_run0 : Option (Grid 12) := box12133_10_gram56_run0Rows.map Grid.ofRows
private theorem box12133_10_gram56_run0_eq : (box12133_10_gram54_right.bind (run row12133Orientation.signs 26 0xa152a2b12130321021ba51a9ba85a2858243b5a1ba81a941a8403240421051b8b198ba85918442a14381a0814081a84180312130)) = box12133_10_gram56_run0 := by decide +kernel

private theorem box12133_10_gram56_run : box12133_10_gram54_right.bind (run row12133Orientation.signs 26 0xa152a2b12130321021ba51a9ba85a2858243b5a1ba81a941a8403240421051b8b198ba85918442a14381a0814081a84180312130) = box12133_10_gram56_run0 :=
  box12133_10_gram56_run0_eq

def box12133_10_gram56 : Tree 12 := .close 26 0xa152a2b12130321021ba51a9ba85a2858243b5a1ba81a941a8403240421051b8b198ba85918442a14381a0814081a84180312130
private theorem box12133_10_gram56_checked : box12133_10_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram56_run (by decide +kernel)

def box12133_10_gram54 : Tree 12 := .split 12 0x3240421042a12130324042a121303240421042a151a4a041 1 8 (107021585650406) box12133_10_gram55 box12133_10_gram56
private theorem box12133_10_gram54_checked : box12133_10_gram54.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram50_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram54_run box12133_10_gram54_left_eq box12133_10_gram54_right_eq box12133_10_gram55_checked box12133_10_gram56_checked

def box12133_10_gram50 : Tree 12 := .split 7 0x54b8b580b084b498b19891844381 1 10 (81732581130038) box12133_10_gram51 box12133_10_gram54
private theorem box12133_10_gram50_checked : box12133_10_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram50_run box12133_10_gram50_left_eq box12133_10_gram50_right_eq box12133_10_gram51_checked box12133_10_gram54_checked

private def box12133_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram49_right.bind (run row12133Orientation.signs 11 0xb06260b3b243324042a5b084421054b8b49843814081))).map Grid.toRows)
private def box12133_10_gram57_run0 : Option (Grid 12) := box12133_10_gram57_run0Rows.map Grid.ofRows
private theorem box12133_10_gram57_run0_eq : (box12133_10_gram49_right.bind (run row12133Orientation.signs 11 0xb06260b3b243324042a5b084421054b8b49843814081)) = box12133_10_gram57_run0 := by decide +kernel

private theorem box12133_10_gram57_run : box12133_10_gram49_right.bind (run row12133Orientation.signs 11 0xb06260b3b243324042a5b084421054b8b49843814081) = box12133_10_gram57_run0 :=
  box12133_10_gram57_run0_eq

def box12133_10_gram57 : Tree 12 := .close 11 0xb06260b3b243324042a5b084421054b8b49843814081
private theorem box12133_10_gram57_checked : box12133_10_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram57_run (by decide +kernel)

def box12133_10_gram49 : Tree 12 := .split 4 0xb580b08440818031 4 8 (43485513874193) box12133_10_gram50 box12133_10_gram57
private theorem box12133_10_gram49_checked : box12133_10_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram43_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram49_run box12133_10_gram49_left_eq box12133_10_gram49_right_eq box12133_10_gram50_checked box12133_10_gram57_checked

def box12133_10_gram43 : Tree 12 := .split 0 0x0 1 8 (95818242043254) box12133_10_gram44 box12133_10_gram49
private theorem box12133_10_gram43_checked : box12133_10_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram42_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram43_run box12133_10_gram43_left_eq box12133_10_gram43_right_eq box12133_10_gram44_checked box12133_10_gram49_checked

private theorem box12133_10_gram58_run : box12133_10_gram42_right.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram42_right :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram42_right

private def box12133_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram42_right 0 0 1 8 (95818242043254) false).map Grid.toRows)
private def box12133_10_gram58_left : Option (Grid 12) := box12133_10_gram58_leftRows.map Grid.ofRows
private theorem box12133_10_gram58_left_eq : splitChild? row12133Orientation.signs box12133_10_gram42_right 0 0 1 8 (95818242043254) false = box12133_10_gram58_left := by decide +kernel

private def box12133_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram42_right 0 0 1 8 (95818242043254) true).map Grid.toRows)
private def box12133_10_gram58_right : Option (Grid 12) := box12133_10_gram58_rightRows.map Grid.ofRows
private theorem box12133_10_gram58_right_eq : splitChild? row12133Orientation.signs box12133_10_gram42_right 0 0 1 8 (95818242043254) true = box12133_10_gram58_right := by decide +kernel

private def box12133_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram58_left.bind (run row12133Orientation.signs 7 0x42a0a041b580b198b08440818031))).map Grid.toRows)
private def box12133_10_gram59_run0 : Option (Grid 12) := box12133_10_gram59_run0Rows.map Grid.ofRows
private theorem box12133_10_gram59_run0_eq : (box12133_10_gram58_left.bind (run row12133Orientation.signs 7 0x42a0a041b580b198b08440818031)) = box12133_10_gram59_run0 := by decide +kernel

private theorem box12133_10_gram59_run : box12133_10_gram58_left.bind (run row12133Orientation.signs 7 0x42a0a041b580b198b08440818031) = box12133_10_gram59_run0 :=
  box12133_10_gram59_run0_eq

private def box12133_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram59_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram59_left : Option (Grid 12) := box12133_10_gram59_leftRows.map Grid.ofRows
private theorem box12133_10_gram59_left_eq : splitChild? row12133Orientation.signs box12133_10_gram59_run0 0 0 4 8 (43485513874193) false = box12133_10_gram59_left := by decide +kernel

private def box12133_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram59_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram59_right : Option (Grid 12) := box12133_10_gram59_rightRows.map Grid.ofRows
private theorem box12133_10_gram59_right_eq : splitChild? row12133Orientation.signs box12133_10_gram59_run0 0 0 4 8 (43485513874193) true = box12133_10_gram59_right := by decide +kernel

private def box12133_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram59_left.bind (run row12133Orientation.signs 27 0xa285824021303240421092a4213042103240213042a53240421054b8b580b184b08490819041b498b198a984918490844381a841a840))).map Grid.toRows)
private def box12133_10_gram60_run0 : Option (Grid 12) := box12133_10_gram60_run0Rows.map Grid.ofRows
private theorem box12133_10_gram60_run0_eq : (box12133_10_gram59_left.bind (run row12133Orientation.signs 27 0xa285824021303240421092a4213042103240213042a53240421054b8b580b184b08490819041b498b198a984918490844381a841a840)) = box12133_10_gram60_run0 := by decide +kernel

private theorem box12133_10_gram60_run : box12133_10_gram59_left.bind (run row12133Orientation.signs 27 0xa285824021303240421092a4213042103240213042a53240421054b8b580b184b08490819041b498b198a984918490844381a841a840) = box12133_10_gram60_run0 :=
  box12133_10_gram60_run0_eq

private def box12133_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram60_run0 0 0 1 10 (104663326036354) false).map Grid.toRows)
private def box12133_10_gram60_left : Option (Grid 12) := box12133_10_gram60_leftRows.map Grid.ofRows
private theorem box12133_10_gram60_left_eq : splitChild? row12133Orientation.signs box12133_10_gram60_run0 0 0 1 10 (104663326036354) false = box12133_10_gram60_left := by decide +kernel

private def box12133_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram60_run0 0 0 1 10 (104663326036354) true).map Grid.toRows)
private def box12133_10_gram60_right : Option (Grid 12) := box12133_10_gram60_rightRows.map Grid.ofRows
private theorem box12133_10_gram60_right_eq : splitChild? row12133Orientation.signs box12133_10_gram60_run0 0 0 1 10 (104663326036354) true = box12133_10_gram60_right := by decide +kernel

private def box12133_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram60_left.bind (run row12133Orientation.signs 32 0xb43242a1324021402130321042b821b88295a285b1a2b2a192a142a1b4812130321091b821b88295b1a2b2a192a12130321021baa285829592a1213021baa2853240829592a142a12130a2853240829592a142a12130a28582403240ba8542a142a0a940a84082a5a285ba81a841a0414210))).map Grid.toRows)
private def box12133_10_gram61_run0 : Option (Grid 12) := box12133_10_gram61_run0Rows.map Grid.ofRows
private theorem box12133_10_gram61_run0_eq : (box12133_10_gram60_left.bind (run row12133Orientation.signs 32 0xb43242a1324021402130321042b821b88295a285b1a2b2a192a142a1b4812130321091b821b88295b1a2b2a192a12130321021baa285829592a1213021baa2853240829592a142a12130a2853240829592a142a12130a28582403240ba8542a142a0a940a84082a5a285ba81a841a0414210)) = box12133_10_gram61_run0 := by decide +kernel

private def box12133_10_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram61_run0.bind (run row12133Orientation.signs 25 0xb43242a1324021402130321042b821b88295a285b1a2b2a192a142a1b4812130321091b821b88295b1a2b2a192a121303210))).map Grid.toRows)
private def box12133_10_gram61_run32 : Option (Grid 12) := box12133_10_gram61_run32Rows.map Grid.ofRows
private theorem box12133_10_gram61_run32_eq : (box12133_10_gram61_run0.bind (run row12133Orientation.signs 25 0xb43242a1324021402130321042b821b88295a285b1a2b2a192a142a1b4812130321091b821b88295b1a2b2a192a121303210)) = box12133_10_gram61_run32 := by decide +kernel

private theorem box12133_10_gram61_run : box12133_10_gram60_left.bind (run row12133Orientation.signs 57 0xb43242a1324021402130321042b821b88295a285b1a2b2a192a142a1b4812130321091b821b88295b1a2b2a192a12130321021baa285829592a1213021baa2853240829592a142a12130a2853240829592a142a12130a28582403240ba8542a142a0a940a84082a5a285ba81a841a0414210) = box12133_10_gram61_run32 :=
  run_from_eq row12133Orientation.signs 32 25 0xb43242a1324021402130321042b821b88295a285b1a2b2a192a142a1b4812130321091b821b88295b1a2b2a192a12130321021baa285829592a1213021baa2853240829592a142a12130a2853240829592a142a12130a28582403240ba8542a142a0a940a84082a5a285ba81a841a0414210 box12133_10_gram61_run0_eq (box12133_10_gram61_run32_eq)

def box12133_10_gram61 : Tree 12 := .close 57 0xb43242a1324021402130321042b821b88295a285b1a2b2a192a142a1b4812130321091b821b88295b1a2b2a192a12130321021baa285829592a1213021baa2853240829592a142a12130a2853240829592a142a12130a28582403240ba8542a142a0a940a84082a5a285ba81a841a0414210
private theorem box12133_10_gram61_checked : box12133_10_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram61_run (by decide +kernel)

private def box12133_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram60_right.bind (run row12133Orientation.signs 32 0xb42042b88295b0626032b2a192a142a12130321021baa2852130321021ba8295ba85a28592a1ba81a941a84082402130b198a28591a442a1a841a041824032404210))).map Grid.toRows)
private def box12133_10_gram62_run0 : Option (Grid 12) := box12133_10_gram62_run0Rows.map Grid.ofRows
private theorem box12133_10_gram62_run0_eq : (box12133_10_gram60_right.bind (run row12133Orientation.signs 32 0xb42042b88295b0626032b2a192a142a12130321021baa2852130321021ba8295ba85a28592a1ba81a941a84082402130b198a28591a442a1a841a041824032404210)) = box12133_10_gram62_run0 := by decide +kernel

private def box12133_10_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram62_run0.bind (run row12133Orientation.signs 1 0xb420))).map Grid.toRows)
private def box12133_10_gram62_run32 : Option (Grid 12) := box12133_10_gram62_run32Rows.map Grid.ofRows
private theorem box12133_10_gram62_run32_eq : (box12133_10_gram62_run0.bind (run row12133Orientation.signs 1 0xb420)) = box12133_10_gram62_run32 := by decide +kernel

private theorem box12133_10_gram62_run : box12133_10_gram60_right.bind (run row12133Orientation.signs 33 0xb42042b88295b0626032b2a192a142a12130321021baa2852130321021ba8295ba85a28592a1ba81a941a84082402130b198a28591a442a1a841a041824032404210) = box12133_10_gram62_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb42042b88295b0626032b2a192a142a12130321021baa2852130321021ba8295ba85a28592a1ba81a941a84082402130b198a28591a442a1a841a041824032404210 box12133_10_gram62_run0_eq (box12133_10_gram62_run32_eq)

def box12133_10_gram62 : Tree 12 := .close 33 0xb42042b88295b0626032b2a192a142a12130321021baa2852130321021ba8295ba85a28592a1ba81a941a84082402130b198a28591a442a1a841a041824032404210
private theorem box12133_10_gram62_checked : box12133_10_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram62_run (by decide +kernel)

def box12133_10_gram60 : Tree 12 := .split 27 0xa285824021303240421092a4213042103240213042a53240421054b8b580b184b08490819041b498b198a984918490844381a841a840 1 10 (104663326036354) box12133_10_gram61 box12133_10_gram62
private theorem box12133_10_gram60_checked : box12133_10_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram59_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram60_run box12133_10_gram60_left_eq box12133_10_gram60_right_eq box12133_10_gram61_checked box12133_10_gram62_checked

private def box12133_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram59_right.bind (run row12133Orientation.signs 23 0xb062b24060a9a6b742a5b0849084b243a941a0419041b731ba403240421054b8b498b1989184ba8143814081a841))).map Grid.toRows)
private def box12133_10_gram63_run0 : Option (Grid 12) := box12133_10_gram63_run0Rows.map Grid.ofRows
private theorem box12133_10_gram63_run0_eq : (box12133_10_gram59_right.bind (run row12133Orientation.signs 23 0xb062b24060a9a6b742a5b0849084b243a941a0419041b731ba403240421054b8b498b1989184ba8143814081a841)) = box12133_10_gram63_run0 := by decide +kernel

private theorem box12133_10_gram63_run : box12133_10_gram59_right.bind (run row12133Orientation.signs 23 0xb062b24060a9a6b742a5b0849084b243a941a0419041b731ba403240421054b8b498b1989184ba8143814081a841) = box12133_10_gram63_run0 :=
  box12133_10_gram63_run0_eq

def box12133_10_gram63 : Tree 12 := .close 23 0xb062b24060a9a6b742a5b0849084b243a941a0419041b731ba403240421054b8b498b1989184ba8143814081a841
private theorem box12133_10_gram63_checked : box12133_10_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram63_run (by decide +kernel)

def box12133_10_gram59 : Tree 12 := .split 7 0x42a0a041b580b198b08440818031 4 8 (43485513874193) box12133_10_gram60 box12133_10_gram63
private theorem box12133_10_gram59_checked : box12133_10_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram59_run box12133_10_gram59_left_eq box12133_10_gram59_right_eq box12133_10_gram60_checked box12133_10_gram63_checked

private def box12133_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram58_right.bind (run row12133Orientation.signs 5 0xb580b043438140818031))).map Grid.toRows)
private def box12133_10_gram64_run0 : Option (Grid 12) := box12133_10_gram64_run0Rows.map Grid.ofRows
private theorem box12133_10_gram64_run0_eq : (box12133_10_gram58_right.bind (run row12133Orientation.signs 5 0xb580b043438140818031)) = box12133_10_gram64_run0 := by decide +kernel

private theorem box12133_10_gram64_run : box12133_10_gram58_right.bind (run row12133Orientation.signs 5 0xb580b043438140818031) = box12133_10_gram64_run0 :=
  box12133_10_gram64_run0_eq

private def box12133_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram64_run0 0 0 4 8 (43485513874193) false).map Grid.toRows)
private def box12133_10_gram64_left : Option (Grid 12) := box12133_10_gram64_leftRows.map Grid.ofRows
private theorem box12133_10_gram64_left_eq : splitChild? row12133Orientation.signs box12133_10_gram64_run0 0 0 4 8 (43485513874193) false = box12133_10_gram64_left := by decide +kernel

private def box12133_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram64_run0 0 0 4 8 (43485513874193) true).map Grid.toRows)
private def box12133_10_gram64_right : Option (Grid 12) := box12133_10_gram64_rightRows.map Grid.ofRows
private theorem box12133_10_gram64_right_eq : splitChild? row12133Orientation.signs box12133_10_gram64_run0 0 0 4 8 (43485513874193) true = box12133_10_gram64_right := by decide +kernel

private def box12133_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram64_left.bind (run row12133Orientation.signs 14 0x42a551a454b8b580b0989081903151b8b498b1989384918490844381))).map Grid.toRows)
private def box12133_10_gram65_run0 : Option (Grid 12) := box12133_10_gram65_run0Rows.map Grid.ofRows
private theorem box12133_10_gram65_run0_eq : (box12133_10_gram64_left.bind (run row12133Orientation.signs 14 0x42a551a454b8b580b0989081903151b8b498b1989384918490844381)) = box12133_10_gram65_run0 := by decide +kernel

private theorem box12133_10_gram65_run : box12133_10_gram64_left.bind (run row12133Orientation.signs 14 0x42a551a454b8b580b0989081903151b8b498b1989384918490844381) = box12133_10_gram65_run0 :=
  box12133_10_gram65_run0_eq

private def box12133_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram65_run0 0 0 1 10 (104663326036354) false).map Grid.toRows)
private def box12133_10_gram65_left : Option (Grid 12) := box12133_10_gram65_leftRows.map Grid.ofRows
private theorem box12133_10_gram65_left_eq : splitChild? row12133Orientation.signs box12133_10_gram65_run0 0 0 1 10 (104663326036354) false = box12133_10_gram65_left := by decide +kernel

private def box12133_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram65_run0 0 0 1 10 (104663326036354) true).map Grid.toRows)
private def box12133_10_gram65_right : Option (Grid 12) := box12133_10_gram65_rightRows.map Grid.ofRows
private theorem box12133_10_gram65_right_eq : splitChild? row12133Orientation.signs box12133_10_gram65_run0 0 0 1 10 (104663326036354) true = box12133_10_gram65_right := by decide +kernel

private def box12133_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram65_left.bind (run row12133Orientation.signs 4 0xba85a941a841a041))).map Grid.toRows)
private def box12133_10_gram66_run0 : Option (Grid 12) := box12133_10_gram66_run0Rows.map Grid.ofRows
private theorem box12133_10_gram66_run0_eq : (box12133_10_gram65_left.bind (run row12133Orientation.signs 4 0xba85a941a841a041)) = box12133_10_gram66_run0 := by decide +kernel

private theorem box12133_10_gram66_run : box12133_10_gram65_left.bind (run row12133Orientation.signs 4 0xba85a941a841a041) = box12133_10_gram66_run0 :=
  box12133_10_gram66_run0_eq

private def box12133_10_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram66_run0 0 0 1 8 (107021585650406) false).map Grid.toRows)
private def box12133_10_gram66_left : Option (Grid 12) := box12133_10_gram66_leftRows.map Grid.ofRows
private theorem box12133_10_gram66_left_eq : splitChild? row12133Orientation.signs box12133_10_gram66_run0 0 0 1 8 (107021585650406) false = box12133_10_gram66_left := by decide +kernel

private def box12133_10_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram66_run0 0 0 1 8 (107021585650406) true).map Grid.toRows)
private def box12133_10_gram66_right : Option (Grid 12) := box12133_10_gram66_rightRows.map Grid.ofRows
private theorem box12133_10_gram66_right_eq : splitChild? row12133Orientation.signs box12133_10_gram66_run0 0 0 1 8 (107021585650406) true = box12133_10_gram66_right := by decide +kernel

private def box12133_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram66_left.bind (run row12133Orientation.signs 32 0x103232b12130b120321021baba85a2858243b052b5a1b2a142a02130321021ba50a9ba85a285ba81a041b580a8408240421050a951b8b398b198b09890844381a08190814081a8418031))).map Grid.toRows)
private def box12133_10_gram67_run0 : Option (Grid 12) := box12133_10_gram67_run0Rows.map Grid.ofRows
private theorem box12133_10_gram67_run0_eq : (box12133_10_gram66_left.bind (run row12133Orientation.signs 32 0x103232b12130b120321021baba85a2858243b052b5a1b2a142a02130321021ba50a9ba85a285ba81a041b580a8408240421050a951b8b398b198b09890844381a08190814081a8418031)) = box12133_10_gram67_run0 := by decide +kernel

private def box12133_10_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram67_run0.bind (run row12133Orientation.signs 5 0x103232b12130b1203210))).map Grid.toRows)
private def box12133_10_gram67_run32 : Option (Grid 12) := box12133_10_gram67_run32Rows.map Grid.ofRows
private theorem box12133_10_gram67_run32_eq : (box12133_10_gram67_run0.bind (run row12133Orientation.signs 5 0x103232b12130b1203210)) = box12133_10_gram67_run32 := by decide +kernel

private theorem box12133_10_gram67_run : box12133_10_gram66_left.bind (run row12133Orientation.signs 37 0x103232b12130b120321021baba85a2858243b052b5a1b2a142a02130321021ba50a9ba85a285ba81a041b580a8408240421050a951b8b398b198b09890844381a08190814081a8418031) = box12133_10_gram67_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0x103232b12130b120321021baba85a2858243b052b5a1b2a142a02130321021ba50a9ba85a285ba81a041b580a8408240421050a951b8b398b198b09890844381a08190814081a8418031 box12133_10_gram67_run0_eq (box12133_10_gram67_run32_eq)

def box12133_10_gram67 : Tree 12 := .close 37 0x103232b12130b120321021baba85a2858243b052b5a1b2a142a02130321021ba50a9ba85a285ba81a041b580a8408240421050a951b8b398b198b09890844381a08190814081a8418031
private theorem box12133_10_gram67_checked : box12133_10_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram66_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram67_run (by decide +kernel)

private def box12133_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram66_right.bind (run row12133Orientation.signs 32 0x90b8b052b5a1b2a1a251a2b0213051a950a9ba85b052b5a1b2a1ba81a941a041a8403240421050a951b8b198b0985098ba8591849084b5a1ba814381a08190814081a8418031))).map Grid.toRows)
private def box12133_10_gram68_run0 : Option (Grid 12) := box12133_10_gram68_run0Rows.map Grid.ofRows
private theorem box12133_10_gram68_run0_eq : (box12133_10_gram66_right.bind (run row12133Orientation.signs 32 0x90b8b052b5a1b2a1a251a2b0213051a950a9ba85b052b5a1b2a1ba81a941a041a8403240421050a951b8b198b0985098ba8591849084b5a1ba814381a08190814081a8418031)) = box12133_10_gram68_run0 := by decide +kernel

private def box12133_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram68_run0.bind (run row12133Orientation.signs 3 0x90b8b052b5a1))).map Grid.toRows)
private def box12133_10_gram68_run32 : Option (Grid 12) := box12133_10_gram68_run32Rows.map Grid.ofRows
private theorem box12133_10_gram68_run32_eq : (box12133_10_gram68_run0.bind (run row12133Orientation.signs 3 0x90b8b052b5a1)) = box12133_10_gram68_run32 := by decide +kernel

private theorem box12133_10_gram68_run : box12133_10_gram66_right.bind (run row12133Orientation.signs 35 0x90b8b052b5a1b2a1a251a2b0213051a950a9ba85b052b5a1b2a1ba81a941a041a8403240421050a951b8b198b0985098ba8591849084b5a1ba814381a08190814081a8418031) = box12133_10_gram68_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x90b8b052b5a1b2a1a251a2b0213051a950a9ba85b052b5a1b2a1ba81a941a041a8403240421050a951b8b198b0985098ba8591849084b5a1ba814381a08190814081a8418031 box12133_10_gram68_run0_eq (box12133_10_gram68_run32_eq)

def box12133_10_gram68 : Tree 12 := .close 35 0x90b8b052b5a1b2a1a251a2b0213051a950a9ba85b052b5a1b2a1ba81a941a041a8403240421050a951b8b198b0985098ba8591849084b5a1ba814381a08190814081a8418031
private theorem box12133_10_gram68_checked : box12133_10_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram66_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram68_run (by decide +kernel)

def box12133_10_gram66 : Tree 12 := .split 4 0xba85a941a841a041 1 8 (107021585650406) box12133_10_gram67 box12133_10_gram68
private theorem box12133_10_gram66_checked : box12133_10_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram65_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram66_run box12133_10_gram66_left_eq box12133_10_gram66_right_eq box12133_10_gram67_checked box12133_10_gram68_checked

private def box12133_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram65_right.bind (run row12133Orientation.signs 28 0x21baa2858240421021303240421021303240421042a551a454b8ba85b58050a9b0985098ba819081a941a84051b8b19891a4a081a841a041))).map Grid.toRows)
private def box12133_10_gram69_run0 : Option (Grid 12) := box12133_10_gram69_run0Rows.map Grid.ofRows
private theorem box12133_10_gram69_run0_eq : (box12133_10_gram65_right.bind (run row12133Orientation.signs 28 0x21baa2858240421021303240421021303240421042a551a454b8ba85b58050a9b0985098ba819081a941a84051b8b19891a4a081a841a041)) = box12133_10_gram69_run0 := by decide +kernel

private theorem box12133_10_gram69_run : box12133_10_gram65_right.bind (run row12133Orientation.signs 28 0x21baa2858240421021303240421021303240421042a551a454b8ba85b58050a9b0985098ba819081a941a84051b8b19891a4a081a841a041) = box12133_10_gram69_run0 :=
  box12133_10_gram69_run0_eq

private def box12133_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram69_run0 0 0 1 8 (107021585650406) false).map Grid.toRows)
private def box12133_10_gram69_left : Option (Grid 12) := box12133_10_gram69_leftRows.map Grid.ofRows
private theorem box12133_10_gram69_left_eq : splitChild? row12133Orientation.signs box12133_10_gram69_run0 0 0 1 8 (107021585650406) false = box12133_10_gram69_left := by decide +kernel

private def box12133_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram69_run0 0 0 1 8 (107021585650406) true).map Grid.toRows)
private def box12133_10_gram69_right : Option (Grid 12) := box12133_10_gram69_rightRows.map Grid.ofRows
private theorem box12133_10_gram69_right_eq : splitChild? row12133Orientation.signs box12133_10_gram69_run0 0 0 1 8 (107021585650406) true = box12133_10_gram69_right := by decide +kernel

private def box12133_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram69_left.bind (run row12133Orientation.signs 19 0xb3212130b120321021bab398b198b098ba85a285b052b5a1b2a150a1ba819381a081a8418031))).map Grid.toRows)
private def box12133_10_gram70_run0 : Option (Grid 12) := box12133_10_gram70_run0Rows.map Grid.ofRows
private theorem box12133_10_gram70_run0_eq : (box12133_10_gram69_left.bind (run row12133Orientation.signs 19 0xb3212130b120321021bab398b198b098ba85a285b052b5a1b2a150a1ba819381a081a8418031)) = box12133_10_gram70_run0 := by decide +kernel

private theorem box12133_10_gram70_run : box12133_10_gram69_left.bind (run row12133Orientation.signs 19 0xb3212130b120321021bab398b198b098ba85a285b052b5a1b2a150a1ba819381a081a8418031) = box12133_10_gram70_run0 :=
  box12133_10_gram70_run0_eq

def box12133_10_gram70 : Tree 12 := .close 19 0xb3212130b120321021bab398b198b098ba85a285b052b5a1b2a150a1ba819381a081a8418031
private theorem box12133_10_gram70_checked : box12133_10_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram69_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram70_run (by decide +kernel)

private def box12133_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram69_right.bind (run row12133Orientation.signs 11 0x90b8b0a2b052b5a1b2a150a1ba81a0819081a8418031))).map Grid.toRows)
private def box12133_10_gram71_run0 : Option (Grid 12) := box12133_10_gram71_run0Rows.map Grid.ofRows
private theorem box12133_10_gram71_run0_eq : (box12133_10_gram69_right.bind (run row12133Orientation.signs 11 0x90b8b0a2b052b5a1b2a150a1ba81a0819081a8418031)) = box12133_10_gram71_run0 := by decide +kernel

private theorem box12133_10_gram71_run : box12133_10_gram69_right.bind (run row12133Orientation.signs 11 0x90b8b0a2b052b5a1b2a150a1ba81a0819081a8418031) = box12133_10_gram71_run0 :=
  box12133_10_gram71_run0_eq

def box12133_10_gram71 : Tree 12 := .close 11 0x90b8b0a2b052b5a1b2a150a1ba81a0819081a8418031
private theorem box12133_10_gram71_checked : box12133_10_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram69_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram71_run (by decide +kernel)

def box12133_10_gram69 : Tree 12 := .split 28 0x21baa2858240421021303240421021303240421042a551a454b8ba85b58050a9b0985098ba819081a941a84051b8b19891a4a081a841a041 1 8 (107021585650406) box12133_10_gram70 box12133_10_gram71
private theorem box12133_10_gram69_checked : box12133_10_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram65_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram69_run box12133_10_gram69_left_eq box12133_10_gram69_right_eq box12133_10_gram70_checked box12133_10_gram71_checked

def box12133_10_gram65 : Tree 12 := .split 14 0x42a551a454b8b580b0989081903151b8b498b1989384918490844381 1 10 (104663326036354) box12133_10_gram66 box12133_10_gram69
private theorem box12133_10_gram65_checked : box12133_10_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram64_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram65_run box12133_10_gram65_left_eq box12133_10_gram65_right_eq box12133_10_gram66_checked box12133_10_gram69_checked

private def box12133_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram64_right.bind (run row12133Orientation.signs 12 0xb06260b3b243324042a5b384b084421054b8b49843814081))).map Grid.toRows)
private def box12133_10_gram72_run0 : Option (Grid 12) := box12133_10_gram72_run0Rows.map Grid.ofRows
private theorem box12133_10_gram72_run0_eq : (box12133_10_gram64_right.bind (run row12133Orientation.signs 12 0xb06260b3b243324042a5b384b084421054b8b49843814081)) = box12133_10_gram72_run0 := by decide +kernel

private theorem box12133_10_gram72_run : box12133_10_gram64_right.bind (run row12133Orientation.signs 12 0xb06260b3b243324042a5b384b084421054b8b49843814081) = box12133_10_gram72_run0 :=
  box12133_10_gram72_run0_eq

def box12133_10_gram72 : Tree 12 := .close 12 0xb06260b3b243324042a5b384b084421054b8b49843814081
private theorem box12133_10_gram72_checked : box12133_10_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram64_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram72_run (by decide +kernel)

def box12133_10_gram64 : Tree 12 := .split 5 0xb580b043438140818031 4 8 (43485513874193) box12133_10_gram65 box12133_10_gram72
private theorem box12133_10_gram64_checked : box12133_10_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram58_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram64_run box12133_10_gram64_left_eq box12133_10_gram64_right_eq box12133_10_gram65_checked box12133_10_gram72_checked

def box12133_10_gram58 : Tree 12 := .split 0 0x0 1 8 (95818242043254) box12133_10_gram59 box12133_10_gram64
private theorem box12133_10_gram58_checked : box12133_10_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram42_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram58_run box12133_10_gram58_left_eq box12133_10_gram58_right_eq box12133_10_gram59_checked box12133_10_gram64_checked

def box12133_10_gram42 : Tree 12 := .split 1 0xb498 1 10 (93197953583196) box12133_10_gram43 box12133_10_gram58
private theorem box12133_10_gram42_checked : box12133_10_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram42_run box12133_10_gram42_left_eq box12133_10_gram42_right_eq box12133_10_gram43_checked box12133_10_gram58_checked

private def box12133_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram41_right.bind (run row12133Orientation.signs 3 0x9041b4989184))).map Grid.toRows)
private def box12133_10_gram73_run0 : Option (Grid 12) := box12133_10_gram73_run0Rows.map Grid.ofRows
private theorem box12133_10_gram73_run0_eq : (box12133_10_gram41_right.bind (run row12133Orientation.signs 3 0x9041b4989184)) = box12133_10_gram73_run0 := by decide +kernel

private theorem box12133_10_gram73_run : box12133_10_gram41_right.bind (run row12133Orientation.signs 3 0x9041b4989184) = box12133_10_gram73_run0 :=
  box12133_10_gram73_run0_eq

private def box12133_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram73_run0 0 0 1 10 (93197953583196) false).map Grid.toRows)
private def box12133_10_gram73_left : Option (Grid 12) := box12133_10_gram73_leftRows.map Grid.ofRows
private theorem box12133_10_gram73_left_eq : splitChild? row12133Orientation.signs box12133_10_gram73_run0 0 0 1 10 (93197953583196) false = box12133_10_gram73_left := by decide +kernel

private def box12133_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram73_run0 0 0 1 10 (93197953583196) true).map Grid.toRows)
private def box12133_10_gram73_right : Option (Grid 12) := box12133_10_gram73_rightRows.map Grid.ofRows
private theorem box12133_10_gram73_right_eq : splitChild? row12133Orientation.signs box12133_10_gram73_run0 0 0 1 10 (93197953583196) true = box12133_10_gram73_right := by decide +kernel

private def box12133_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram73_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_10_gram74_run0 : Option (Grid 12) := box12133_10_gram74_run0Rows.map Grid.ofRows
private theorem box12133_10_gram74_run0_eq : (box12133_10_gram73_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_10_gram74_run0 := by decide +kernel

private theorem box12133_10_gram74_run : box12133_10_gram73_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_10_gram74_run0 :=
  box12133_10_gram74_run0_eq

private def box12133_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram74_run0 0 0 1 8 (95818242043254) false).map Grid.toRows)
private def box12133_10_gram74_left : Option (Grid 12) := box12133_10_gram74_leftRows.map Grid.ofRows
private theorem box12133_10_gram74_left_eq : splitChild? row12133Orientation.signs box12133_10_gram74_run0 0 0 1 8 (95818242043254) false = box12133_10_gram74_left := by decide +kernel

private def box12133_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram74_run0 0 0 1 8 (95818242043254) true).map Grid.toRows)
private def box12133_10_gram74_right : Option (Grid 12) := box12133_10_gram74_rightRows.map Grid.ofRows
private theorem box12133_10_gram74_right_eq : splitChild? row12133Orientation.signs box12133_10_gram74_run0 0 0 1 8 (95818242043254) true = box12133_10_gram74_right := by decide +kernel

private def box12133_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram74_left.bind (run row12133Orientation.signs 15 0x40b8b062b24060b3b24342a0324043104210b0844381a0814081a8418031))).map Grid.toRows)
private def box12133_10_gram75_run0 : Option (Grid 12) := box12133_10_gram75_run0Rows.map Grid.ofRows
private theorem box12133_10_gram75_run0_eq : (box12133_10_gram74_left.bind (run row12133Orientation.signs 15 0x40b8b062b24060b3b24342a0324043104210b0844381a0814081a8418031)) = box12133_10_gram75_run0 := by decide +kernel

private theorem box12133_10_gram75_run : box12133_10_gram74_left.bind (run row12133Orientation.signs 15 0x40b8b062b24060b3b24342a0324043104210b0844381a0814081a8418031) = box12133_10_gram75_run0 :=
  box12133_10_gram75_run0_eq

def box12133_10_gram75 : Tree 12 := .close 15 0x40b8b062b24060b3b24342a0324043104210b0844381a0814081a8418031
private theorem box12133_10_gram75_checked : box12133_10_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram74_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram75_run (by decide +kernel)

private def box12133_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram74_right.bind (run row12133Orientation.signs 22 0x40b8b062b24042a5b062b271213054b8b59860b3b243b731b580958032404210b198b0849084438140818031))).map Grid.toRows)
private def box12133_10_gram76_run0 : Option (Grid 12) := box12133_10_gram76_run0Rows.map Grid.ofRows
private theorem box12133_10_gram76_run0_eq : (box12133_10_gram74_right.bind (run row12133Orientation.signs 22 0x40b8b062b24042a5b062b271213054b8b59860b3b243b731b580958032404210b198b0849084438140818031)) = box12133_10_gram76_run0 := by decide +kernel

private theorem box12133_10_gram76_run : box12133_10_gram74_right.bind (run row12133Orientation.signs 22 0x40b8b062b24042a5b062b271213054b8b59860b3b243b731b580958032404210b198b0849084438140818031) = box12133_10_gram76_run0 :=
  box12133_10_gram76_run0_eq

def box12133_10_gram76 : Tree 12 := .close 22 0x40b8b062b24042a5b062b271213054b8b59860b3b243b731b580958032404210b198b0849084438140818031
private theorem box12133_10_gram76_checked : box12133_10_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram74_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram76_run (by decide +kernel)

def box12133_10_gram74 : Tree 12 := .split 2 0x42a1a041 1 8 (95818242043254) box12133_10_gram75 box12133_10_gram76
private theorem box12133_10_gram74_checked : box12133_10_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram73_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram74_run box12133_10_gram74_left_eq box12133_10_gram74_right_eq box12133_10_gram75_checked box12133_10_gram76_checked

private def box12133_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram73_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_10_gram77_run0 : Option (Grid 12) := box12133_10_gram77_run0Rows.map Grid.ofRows
private theorem box12133_10_gram77_run0_eq : (box12133_10_gram73_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_10_gram77_run0 := by decide +kernel

private theorem box12133_10_gram77_run : box12133_10_gram73_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_10_gram77_run0 :=
  box12133_10_gram77_run0_eq

private def box12133_10_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram77_run0 0 0 1 8 (95818242043254) false).map Grid.toRows)
private def box12133_10_gram77_left : Option (Grid 12) := box12133_10_gram77_leftRows.map Grid.ofRows
private theorem box12133_10_gram77_left_eq : splitChild? row12133Orientation.signs box12133_10_gram77_run0 0 0 1 8 (95818242043254) false = box12133_10_gram77_left := by decide +kernel

private def box12133_10_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram77_run0 0 0 1 8 (95818242043254) true).map Grid.toRows)
private def box12133_10_gram77_right : Option (Grid 12) := box12133_10_gram77_rightRows.map Grid.ofRows
private theorem box12133_10_gram77_right_eq : splitChild? row12133Orientation.signs box12133_10_gram77_run0 0 0 1 8 (95818242043254) true = box12133_10_gram77_right := by decide +kernel

private def box12133_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram77_left.bind (run row12133Orientation.signs 29 0xa152a2b1b2a1a25121b02150ba40ba8551a4b243b052324054b8b598519842a0b58095804210b19850989184b08490844381a0814081a8418031))).map Grid.toRows)
private def box12133_10_gram78_run0 : Option (Grid 12) := box12133_10_gram78_run0Rows.map Grid.ofRows
private theorem box12133_10_gram78_run0_eq : (box12133_10_gram77_left.bind (run row12133Orientation.signs 29 0xa152a2b1b2a1a25121b02150ba40ba8551a4b243b052324054b8b598519842a0b58095804210b19850989184b08490844381a0814081a8418031)) = box12133_10_gram78_run0 := by decide +kernel

private theorem box12133_10_gram78_run : box12133_10_gram77_left.bind (run row12133Orientation.signs 29 0xa152a2b1b2a1a25121b02150ba40ba8551a4b243b052324054b8b598519842a0b58095804210b19850989184b08490844381a0814081a8418031) = box12133_10_gram78_run0 :=
  box12133_10_gram78_run0_eq

def box12133_10_gram78 : Tree 12 := .close 29 0xa152a2b1b2a1a25121b02150ba40ba8551a4b243b052324054b8b598519842a0b58095804210b19850989184b08490844381a0814081a8418031
private theorem box12133_10_gram78_checked : box12133_10_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram77_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram78_run (by decide +kernel)

private def box12133_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram77_right.bind (run row12133Orientation.signs 29 0xa2b1b2a1a251ba2121b021a0ba40a0b4b062b2a1a251ba40ba8551a4b05254b8b598519860b3a041b5809580b1985098b08490844081a8418031))).map Grid.toRows)
private def box12133_10_gram79_run0 : Option (Grid 12) := box12133_10_gram79_run0Rows.map Grid.ofRows
private theorem box12133_10_gram79_run0_eq : (box12133_10_gram77_right.bind (run row12133Orientation.signs 29 0xa2b1b2a1a251ba2121b021a0ba40a0b4b062b2a1a251ba40ba8551a4b05254b8b598519860b3a041b5809580b1985098b08490844081a8418031)) = box12133_10_gram79_run0 := by decide +kernel

private theorem box12133_10_gram79_run : box12133_10_gram77_right.bind (run row12133Orientation.signs 29 0xa2b1b2a1a251ba2121b021a0ba40a0b4b062b2a1a251ba40ba8551a4b05254b8b598519860b3a041b5809580b1985098b08490844081a8418031) = box12133_10_gram79_run0 :=
  box12133_10_gram79_run0_eq

def box12133_10_gram79 : Tree 12 := .close 29 0xa2b1b2a1a251ba2121b021a0ba40a0b4b062b2a1a251ba40ba8551a4b05254b8b598519860b3a041b5809580b1985098b08490844081a8418031
private theorem box12133_10_gram79_checked : box12133_10_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram77_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram79_run (by decide +kernel)

def box12133_10_gram77 : Tree 12 := .split 1 0xa041 1 8 (95818242043254) box12133_10_gram78 box12133_10_gram79
private theorem box12133_10_gram77_checked : box12133_10_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram73_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram77_run box12133_10_gram77_left_eq box12133_10_gram77_right_eq box12133_10_gram78_checked box12133_10_gram79_checked

def box12133_10_gram73 : Tree 12 := .split 3 0x9041b4989184 1 10 (93197953583196) box12133_10_gram74 box12133_10_gram77
private theorem box12133_10_gram73_checked : box12133_10_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram73_run box12133_10_gram73_left_eq box12133_10_gram73_right_eq box12133_10_gram74_checked box12133_10_gram77_checked

def box12133_10_gram41 : Tree 12 := .split 0 0x0 4 8 (62565308884137) box12133_10_gram42 box12133_10_gram73
theorem box12133_10_gram41_checked : box12133_10_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram41_run box12133_10_gram41_left_eq box12133_10_gram41_right_eq box12133_10_gram42_checked box12133_10_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
