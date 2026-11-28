module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

/-! # Gram checks for row 12133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_11_gram41_run : box12133_11_gram29_right.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram29_right :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram29_right

private def box12133_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram29_right 0 0 4 8 (63506969555342) false).map Grid.toRows)
private def box12133_11_gram41_left : Option (Grid 12) := box12133_11_gram41_leftRows.map Grid.ofRows
private theorem box12133_11_gram41_left_eq : splitChild? row12133Orientation.signs box12133_11_gram29_right 0 0 4 8 (63506969555342) false = box12133_11_gram41_left := by decide +kernel

private def box12133_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram29_right 0 0 4 8 (63506969555342) true).map Grid.toRows)
private def box12133_11_gram41_right : Option (Grid 12) := box12133_11_gram41_rightRows.map Grid.ofRows
private theorem box12133_11_gram41_right_eq : splitChild? row12133Orientation.signs box12133_11_gram29_right 0 0 4 8 (63506969555342) true = box12133_11_gram41_right := by decide +kernel

private def box12133_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram41_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_11_gram42_run0 : Option (Grid 12) := box12133_11_gram42_run0Rows.map Grid.ofRows
private theorem box12133_11_gram42_run0_eq : (box12133_11_gram41_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_11_gram42_run0 := by decide +kernel

private theorem box12133_11_gram42_run : box12133_11_gram41_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_11_gram42_run0 :=
  box12133_11_gram42_run0_eq

private def box12133_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram42_run0 0 0 1 10 (94017899261326) false).map Grid.toRows)
private def box12133_11_gram42_left : Option (Grid 12) := box12133_11_gram42_leftRows.map Grid.ofRows
private theorem box12133_11_gram42_left_eq : splitChild? row12133Orientation.signs box12133_11_gram42_run0 0 0 1 10 (94017899261326) false = box12133_11_gram42_left := by decide +kernel

private def box12133_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram42_run0 0 0 1 10 (94017899261326) true).map Grid.toRows)
private def box12133_11_gram42_right : Option (Grid 12) := box12133_11_gram42_rightRows.map Grid.ofRows
private theorem box12133_11_gram42_right_eq : splitChild? row12133Orientation.signs box12133_11_gram42_run0 0 0 1 10 (94017899261326) true = box12133_11_gram42_right := by decide +kernel

private theorem box12133_11_gram43_run : box12133_11_gram42_left.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram42_left :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram42_left

private def box12133_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram42_left 0 0 1 8 (96597973334866) false).map Grid.toRows)
private def box12133_11_gram43_left : Option (Grid 12) := box12133_11_gram43_leftRows.map Grid.ofRows
private theorem box12133_11_gram43_left_eq : splitChild? row12133Orientation.signs box12133_11_gram42_left 0 0 1 8 (96597973334866) false = box12133_11_gram43_left := by decide +kernel

private def box12133_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram42_left 0 0 1 8 (96597973334866) true).map Grid.toRows)
private def box12133_11_gram43_right : Option (Grid 12) := box12133_11_gram43_rightRows.map Grid.ofRows
private theorem box12133_11_gram43_right_eq : splitChild? row12133Orientation.signs box12133_11_gram42_left 0 0 1 8 (96597973334866) true = box12133_11_gram43_right := by decide +kernel

private def box12133_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram43_left.bind (run row12133Orientation.signs 9 0x3240421042a0a041b580b084438140818031))).map Grid.toRows)
private def box12133_11_gram44_run0 : Option (Grid 12) := box12133_11_gram44_run0Rows.map Grid.ofRows
private theorem box12133_11_gram44_run0_eq : (box12133_11_gram43_left.bind (run row12133Orientation.signs 9 0x3240421042a0a041b580b084438140818031)) = box12133_11_gram44_run0 := by decide +kernel

private theorem box12133_11_gram44_run : box12133_11_gram43_left.bind (run row12133Orientation.signs 9 0x3240421042a0a041b580b084438140818031) = box12133_11_gram44_run0 :=
  box12133_11_gram44_run0_eq

private def box12133_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram44_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram44_left : Option (Grid 12) := box12133_11_gram44_leftRows.map Grid.ofRows
private theorem box12133_11_gram44_left_eq : splitChild? row12133Orientation.signs box12133_11_gram44_run0 0 0 4 8 (44501469980220) false = box12133_11_gram44_left := by decide +kernel

private def box12133_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram44_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram44_right : Option (Grid 12) := box12133_11_gram44_rightRows.map Grid.ofRows
private theorem box12133_11_gram44_right_eq : splitChild? row12133Orientation.signs box12133_11_gram44_run0 0 0 4 8 (44501469980220) true = box12133_11_gram44_right := by decide +kernel

private def box12133_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram44_left.bind (run row12133Orientation.signs 14 0x824032404210b5802130b184b08432404210b498b198918443812130))).map Grid.toRows)
private def box12133_11_gram45_run0 : Option (Grid 12) := box12133_11_gram45_run0Rows.map Grid.ofRows
private theorem box12133_11_gram45_run0_eq : (box12133_11_gram44_left.bind (run row12133Orientation.signs 14 0x824032404210b5802130b184b08432404210b498b198918443812130)) = box12133_11_gram45_run0 := by decide +kernel

private theorem box12133_11_gram45_run : box12133_11_gram44_left.bind (run row12133Orientation.signs 14 0x824032404210b5802130b184b08432404210b498b198918443812130) = box12133_11_gram45_run0 :=
  box12133_11_gram45_run0_eq

private def box12133_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram45_run0 0 0 1 10 (82597577785288) false).map Grid.toRows)
private def box12133_11_gram45_left : Option (Grid 12) := box12133_11_gram45_leftRows.map Grid.ofRows
private theorem box12133_11_gram45_left_eq : splitChild? row12133Orientation.signs box12133_11_gram45_run0 0 0 1 10 (82597577785288) false = box12133_11_gram45_left := by decide +kernel

private def box12133_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram45_run0 0 0 1 10 (82597577785288) true).map Grid.toRows)
private def box12133_11_gram45_right : Option (Grid 12) := box12133_11_gram45_rightRows.map Grid.ofRows
private theorem box12133_11_gram45_right_eq : splitChild? row12133Orientation.signs box12133_11_gram45_run0 0 0 1 10 (82597577785288) true = box12133_11_gram45_right := by decide +kernel

private def box12133_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram45_left.bind (run row12133Orientation.signs 32 0x20b8b29882b480b4b08442b340b3b243b062b342b4326032b2a192a142a182403240214092b842b8b2a142a1213021baa28582403240421082a5ba85a98442a1ba81a8412130))).map Grid.toRows)
private def box12133_11_gram46_run0 : Option (Grid 12) := box12133_11_gram46_run0Rows.map Grid.ofRows
private theorem box12133_11_gram46_run0_eq : (box12133_11_gram45_left.bind (run row12133Orientation.signs 32 0x20b8b29882b480b4b08442b340b3b243b062b342b4326032b2a192a142a182403240214092b842b8b2a142a1213021baa28582403240421082a5ba85a98442a1ba81a8412130)) = box12133_11_gram46_run0 := by decide +kernel

private def box12133_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram46_run0.bind (run row12133Orientation.signs 3 0x20b8b29882b4))).map Grid.toRows)
private def box12133_11_gram46_run32 : Option (Grid 12) := box12133_11_gram46_run32Rows.map Grid.ofRows
private theorem box12133_11_gram46_run32_eq : (box12133_11_gram46_run0.bind (run row12133Orientation.signs 3 0x20b8b29882b4)) = box12133_11_gram46_run32 := by decide +kernel

private theorem box12133_11_gram46_run : box12133_11_gram45_left.bind (run row12133Orientation.signs 35 0x20b8b29882b480b4b08442b340b3b243b062b342b4326032b2a192a142a182403240214092b842b8b2a142a1213021baa28582403240421082a5ba85a98442a1ba81a8412130) = box12133_11_gram46_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x20b8b29882b480b4b08442b340b3b243b062b342b4326032b2a192a142a182403240214092b842b8b2a142a1213021baa28582403240421082a5ba85a98442a1ba81a8412130 box12133_11_gram46_run0_eq (box12133_11_gram46_run32_eq)

def box12133_11_gram46 : Tree 12 := .close 35 0x20b8b29882b480b4b08442b340b3b243b062b342b4326032b2a192a142a182403240214092b842b8b2a142a1213021baa28582403240421082a5ba85a98442a1ba81a8412130
private theorem box12133_11_gram46_checked : box12133_11_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram46_run (by decide +kernel)

private def box12133_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram45_right.bind (run row12133Orientation.signs 25 0x21a442b3b342b43242a132402140213042b882403240b2a142a12130a2858240324042a142a082a5ba85a285ba81a841a041))).map Grid.toRows)
private def box12133_11_gram47_run0 : Option (Grid 12) := box12133_11_gram47_run0Rows.map Grid.ofRows
private theorem box12133_11_gram47_run0_eq : (box12133_11_gram45_right.bind (run row12133Orientation.signs 25 0x21a442b3b342b43242a132402140213042b882403240b2a142a12130a2858240324042a142a082a5ba85a285ba81a841a041)) = box12133_11_gram47_run0 := by decide +kernel

private theorem box12133_11_gram47_run : box12133_11_gram45_right.bind (run row12133Orientation.signs 25 0x21a442b3b342b43242a132402140213042b882403240b2a142a12130a2858240324042a142a082a5ba85a285ba81a841a041) = box12133_11_gram47_run0 :=
  box12133_11_gram47_run0_eq

def box12133_11_gram47 : Tree 12 := .close 25 0x21a442b3b342b43242a132402140213042b882403240b2a142a12130a2858240324042a142a082a5ba85a285ba81a841a041
private theorem box12133_11_gram47_checked : box12133_11_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram47_run (by decide +kernel)

def box12133_11_gram45 : Tree 12 := .split 14 0x824032404210b5802130b184b08432404210b498b198918443812130 1 10 (82597577785288) box12133_11_gram46 box12133_11_gram47
private theorem box12133_11_gram45_checked : box12133_11_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram45_run box12133_11_gram45_left_eq box12133_11_gram45_right_eq box12133_11_gram46_checked box12133_11_gram47_checked

private def box12133_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram44_right.bind (run row12133Orientation.signs 20 0x432042b882a542a5b243a2b1b2a1ba818240421054b8b498b198ba85a28591844081a84182402130))).map Grid.toRows)
private def box12133_11_gram48_run0 : Option (Grid 12) := box12133_11_gram48_run0Rows.map Grid.ofRows
private theorem box12133_11_gram48_run0_eq : (box12133_11_gram44_right.bind (run row12133Orientation.signs 20 0x432042b882a542a5b243a2b1b2a1ba818240421054b8b498b198ba85a28591844081a84182402130)) = box12133_11_gram48_run0 := by decide +kernel

private theorem box12133_11_gram48_run : box12133_11_gram44_right.bind (run row12133Orientation.signs 20 0x432042b882a542a5b243a2b1b2a1ba818240421054b8b498b198ba85a28591844081a84182402130) = box12133_11_gram48_run0 :=
  box12133_11_gram48_run0_eq

def box12133_11_gram48 : Tree 12 := .close 20 0x432042b882a542a5b243a2b1b2a1ba818240421054b8b498b198ba85a28591844081a84182402130
private theorem box12133_11_gram48_checked : box12133_11_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram48_run (by decide +kernel)

def box12133_11_gram44 : Tree 12 := .split 9 0x3240421042a0a041b580b084438140818031 4 8 (44501469980220) box12133_11_gram45 box12133_11_gram48
private theorem box12133_11_gram44_checked : box12133_11_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram44_run box12133_11_gram44_left_eq box12133_11_gram44_right_eq box12133_11_gram45_checked box12133_11_gram48_checked

private def box12133_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram43_right.bind (run row12133Orientation.signs 4 0xb580b08440818031))).map Grid.toRows)
private def box12133_11_gram49_run0 : Option (Grid 12) := box12133_11_gram49_run0Rows.map Grid.ofRows
private theorem box12133_11_gram49_run0_eq : (box12133_11_gram43_right.bind (run row12133Orientation.signs 4 0xb580b08440818031)) = box12133_11_gram49_run0 := by decide +kernel

private theorem box12133_11_gram49_run : box12133_11_gram43_right.bind (run row12133Orientation.signs 4 0xb580b08440818031) = box12133_11_gram49_run0 :=
  box12133_11_gram49_run0_eq

private def box12133_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram49_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram49_left : Option (Grid 12) := box12133_11_gram49_leftRows.map Grid.ofRows
private theorem box12133_11_gram49_left_eq : splitChild? row12133Orientation.signs box12133_11_gram49_run0 0 0 4 8 (44501469980220) false = box12133_11_gram49_left := by decide +kernel

private def box12133_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram49_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram49_right : Option (Grid 12) := box12133_11_gram49_rightRows.map Grid.ofRows
private theorem box12133_11_gram49_right_eq : splitChild? row12133Orientation.signs box12133_11_gram49_run0 0 0 4 8 (44501469980220) true = box12133_11_gram49_right := by decide +kernel

private def box12133_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram49_left.bind (run row12133Orientation.signs 9 0x54b8b580b0849031b498b198938491844381))).map Grid.toRows)
private def box12133_11_gram50_run0 : Option (Grid 12) := box12133_11_gram50_run0Rows.map Grid.ofRows
private theorem box12133_11_gram50_run0_eq : (box12133_11_gram49_left.bind (run row12133Orientation.signs 9 0x54b8b580b0849031b498b198938491844381)) = box12133_11_gram50_run0 := by decide +kernel

private theorem box12133_11_gram50_run : box12133_11_gram49_left.bind (run row12133Orientation.signs 9 0x54b8b580b0849031b498b198938491844381) = box12133_11_gram50_run0 :=
  box12133_11_gram50_run0_eq

private def box12133_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram50_run0 0 0 1 10 (82597577785288) false).map Grid.toRows)
private def box12133_11_gram50_left : Option (Grid 12) := box12133_11_gram50_leftRows.map Grid.ofRows
private theorem box12133_11_gram50_left_eq : splitChild? row12133Orientation.signs box12133_11_gram50_run0 0 0 1 10 (82597577785288) false = box12133_11_gram50_left := by decide +kernel

private def box12133_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram50_run0 0 0 1 10 (82597577785288) true).map Grid.toRows)
private def box12133_11_gram50_right : Option (Grid 12) := box12133_11_gram50_rightRows.map Grid.ofRows
private theorem box12133_11_gram50_right_eq : splitChild? row12133Orientation.signs box12133_11_gram50_run0 0 0 1 10 (82597577785288) true = box12133_11_gram50_right := by decide +kernel

private def box12133_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram50_left.bind (run row12133Orientation.signs 9 0x324042a121303240421021303240421042a1))).map Grid.toRows)
private def box12133_11_gram51_run0 : Option (Grid 12) := box12133_11_gram51_run0Rows.map Grid.ofRows
private theorem box12133_11_gram51_run0_eq : (box12133_11_gram50_left.bind (run row12133Orientation.signs 9 0x324042a121303240421021303240421042a1)) = box12133_11_gram51_run0 := by decide +kernel

private theorem box12133_11_gram51_run : box12133_11_gram50_left.bind (run row12133Orientation.signs 9 0x324042a121303240421021303240421042a1) = box12133_11_gram51_run0 :=
  box12133_11_gram51_run0_eq

private def box12133_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram51_run0 0 0 1 8 (107760287403550) false).map Grid.toRows)
private def box12133_11_gram51_left : Option (Grid 12) := box12133_11_gram51_leftRows.map Grid.ofRows
private theorem box12133_11_gram51_left_eq : splitChild? row12133Orientation.signs box12133_11_gram51_run0 0 0 1 8 (107760287403550) false = box12133_11_gram51_left := by decide +kernel

private def box12133_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram51_run0 0 0 1 8 (107760287403550) true).map Grid.toRows)
private def box12133_11_gram51_right : Option (Grid 12) := box12133_11_gram51_rightRows.map Grid.ofRows
private theorem box12133_11_gram51_right_eq : splitChild? row12133Orientation.signs box12133_11_gram51_run0 0 0 1 8 (107760287403550) true = box12133_11_gram51_right := by decide +kernel

private def box12133_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram51_left.bind (run row12133Orientation.signs 15 0xba212130321021baba85a285ba81b5808240b198b09890814081a8418031))).map Grid.toRows)
private def box12133_11_gram52_run0 : Option (Grid 12) := box12133_11_gram52_run0Rows.map Grid.ofRows
private theorem box12133_11_gram52_run0_eq : (box12133_11_gram51_left.bind (run row12133Orientation.signs 15 0xba212130321021baba85a285ba81b5808240b198b09890814081a8418031)) = box12133_11_gram52_run0 := by decide +kernel

private theorem box12133_11_gram52_run : box12133_11_gram51_left.bind (run row12133Orientation.signs 15 0xba212130321021baba85a285ba81b5808240b198b09890814081a8418031) = box12133_11_gram52_run0 :=
  box12133_11_gram52_run0_eq

def box12133_11_gram52 : Tree 12 := .close 15 0xba212130321021baba85a285ba81b5808240b198b09890814081a8418031
private theorem box12133_11_gram52_checked : box12133_11_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram52_run (by decide +kernel)

private def box12133_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram51_right.bind (run row12133Orientation.signs 32 0xb3212130321021bab398ba85a2858243b1a2b2a142a1ba819381b58021304210321021bab198b098ba85a285938490848243ba81438190814081a84180312130))).map Grid.toRows)
private def box12133_11_gram53_run0 : Option (Grid 12) := box12133_11_gram53_run0Rows.map Grid.ofRows
private theorem box12133_11_gram53_run0_eq : (box12133_11_gram51_right.bind (run row12133Orientation.signs 32 0xb3212130321021bab398ba85a2858243b1a2b2a142a1ba819381b58021304210321021bab198b098ba85a285938490848243ba81438190814081a84180312130)) = box12133_11_gram53_run0 := by decide +kernel

private theorem box12133_11_gram53_run : box12133_11_gram51_right.bind (run row12133Orientation.signs 32 0xb3212130321021bab398ba85a2858243b1a2b2a142a1ba819381b58021304210321021bab198b098ba85a285938490848243ba81438190814081a84180312130) = box12133_11_gram53_run0 :=
  box12133_11_gram53_run0_eq

def box12133_11_gram53 : Tree 12 := .close 32 0xb3212130321021bab398ba85a2858243b1a2b2a142a1ba819381b58021304210321021bab198b098ba85a285938490848243ba81438190814081a84180312130
private theorem box12133_11_gram53_checked : box12133_11_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram53_run (by decide +kernel)

def box12133_11_gram51 : Tree 12 := .split 9 0x324042a121303240421021303240421042a1 1 8 (107760287403550) box12133_11_gram52 box12133_11_gram53
private theorem box12133_11_gram51_checked : box12133_11_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram51_run box12133_11_gram51_left_eq box12133_11_gram51_right_eq box12133_11_gram52_checked box12133_11_gram53_checked

private def box12133_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram50_right.bind (run row12133Orientation.signs 9 0x3240421042a121303240421042a151a4a041))).map Grid.toRows)
private def box12133_11_gram54_run0 : Option (Grid 12) := box12133_11_gram54_run0Rows.map Grid.ofRows
private theorem box12133_11_gram54_run0_eq : (box12133_11_gram50_right.bind (run row12133Orientation.signs 9 0x3240421042a121303240421042a151a4a041)) = box12133_11_gram54_run0 := by decide +kernel

private theorem box12133_11_gram54_run : box12133_11_gram50_right.bind (run row12133Orientation.signs 9 0x3240421042a121303240421042a151a4a041) = box12133_11_gram54_run0 :=
  box12133_11_gram54_run0_eq

private def box12133_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram54_run0 0 0 1 8 (107760287403550) false).map Grid.toRows)
private def box12133_11_gram54_left : Option (Grid 12) := box12133_11_gram54_leftRows.map Grid.ofRows
private theorem box12133_11_gram54_left_eq : splitChild? row12133Orientation.signs box12133_11_gram54_run0 0 0 1 8 (107760287403550) false = box12133_11_gram54_left := by decide +kernel

private def box12133_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram54_run0 0 0 1 8 (107760287403550) true).map Grid.toRows)
private def box12133_11_gram54_right : Option (Grid 12) := box12133_11_gram54_rightRows.map Grid.ofRows
private theorem box12133_11_gram54_right_eq : splitChild? row12133Orientation.signs box12133_11_gram54_run0 0 0 1 8 (107760287403550) true = box12133_11_gram54_right := by decide +kernel

private def box12133_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram54_left.bind (run row12133Orientation.signs 21 0xa852a2b121308210321021baba85a285ba81b58082404210b198b09882a5908490814081a84180312130))).map Grid.toRows)
private def box12133_11_gram55_run0 : Option (Grid 12) := box12133_11_gram55_run0Rows.map Grid.ofRows
private theorem box12133_11_gram55_run0_eq : (box12133_11_gram54_left.bind (run row12133Orientation.signs 21 0xa852a2b121308210321021baba85a285ba81b58082404210b198b09882a5908490814081a84180312130)) = box12133_11_gram55_run0 := by decide +kernel

private theorem box12133_11_gram55_run : box12133_11_gram54_left.bind (run row12133Orientation.signs 21 0xa852a2b121308210321021baba85a285ba81b58082404210b198b09882a5908490814081a84180312130) = box12133_11_gram55_run0 :=
  box12133_11_gram55_run0_eq

def box12133_11_gram55 : Tree 12 := .close 21 0xa852a2b121308210321021baba85a285ba81b58082404210b198b09882a5908490814081a84180312130
private theorem box12133_11_gram55_checked : box12133_11_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram55_run (by decide +kernel)

private def box12133_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram54_right.bind (run row12133Orientation.signs 31 0x50a450a2a052a2b12130321021ba50a954b8ba85a2858243b5a1ba81a941a041a8403240421051b8b198ba85918442a14381a08190814081a84180312130))).map Grid.toRows)
private def box12133_11_gram56_run0 : Option (Grid 12) := box12133_11_gram56_run0Rows.map Grid.ofRows
private theorem box12133_11_gram56_run0_eq : (box12133_11_gram54_right.bind (run row12133Orientation.signs 31 0x50a450a2a052a2b12130321021ba50a954b8ba85a2858243b5a1ba81a941a041a8403240421051b8b198ba85918442a14381a08190814081a84180312130)) = box12133_11_gram56_run0 := by decide +kernel

private theorem box12133_11_gram56_run : box12133_11_gram54_right.bind (run row12133Orientation.signs 31 0x50a450a2a052a2b12130321021ba50a954b8ba85a2858243b5a1ba81a941a041a8403240421051b8b198ba85918442a14381a08190814081a84180312130) = box12133_11_gram56_run0 :=
  box12133_11_gram56_run0_eq

def box12133_11_gram56 : Tree 12 := .close 31 0x50a450a2a052a2b12130321021ba50a954b8ba85a2858243b5a1ba81a941a041a8403240421051b8b198ba85918442a14381a08190814081a84180312130
private theorem box12133_11_gram56_checked : box12133_11_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram56_run (by decide +kernel)

def box12133_11_gram54 : Tree 12 := .split 9 0x3240421042a121303240421042a151a4a041 1 8 (107760287403550) box12133_11_gram55 box12133_11_gram56
private theorem box12133_11_gram54_checked : box12133_11_gram54.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram54_run box12133_11_gram54_left_eq box12133_11_gram54_right_eq box12133_11_gram55_checked box12133_11_gram56_checked

def box12133_11_gram50 : Tree 12 := .split 9 0x54b8b580b0849031b498b198938491844381 1 10 (82597577785288) box12133_11_gram51 box12133_11_gram54
private theorem box12133_11_gram50_checked : box12133_11_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram50_run box12133_11_gram50_left_eq box12133_11_gram50_right_eq box12133_11_gram51_checked box12133_11_gram54_checked

private def box12133_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram49_right.bind (run row12133Orientation.signs 11 0xb06260b3b243324042a5b084421054b8b49843814081))).map Grid.toRows)
private def box12133_11_gram57_run0 : Option (Grid 12) := box12133_11_gram57_run0Rows.map Grid.ofRows
private theorem box12133_11_gram57_run0_eq : (box12133_11_gram49_right.bind (run row12133Orientation.signs 11 0xb06260b3b243324042a5b084421054b8b49843814081)) = box12133_11_gram57_run0 := by decide +kernel

private theorem box12133_11_gram57_run : box12133_11_gram49_right.bind (run row12133Orientation.signs 11 0xb06260b3b243324042a5b084421054b8b49843814081) = box12133_11_gram57_run0 :=
  box12133_11_gram57_run0_eq

def box12133_11_gram57 : Tree 12 := .close 11 0xb06260b3b243324042a5b084421054b8b49843814081
private theorem box12133_11_gram57_checked : box12133_11_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram57_run (by decide +kernel)

def box12133_11_gram49 : Tree 12 := .split 4 0xb580b08440818031 4 8 (44501469980220) box12133_11_gram50 box12133_11_gram57
private theorem box12133_11_gram49_checked : box12133_11_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram49_run box12133_11_gram49_left_eq box12133_11_gram49_right_eq box12133_11_gram50_checked box12133_11_gram57_checked

def box12133_11_gram43 : Tree 12 := .split 0 0x0 1 8 (96597973334866) box12133_11_gram44 box12133_11_gram49
private theorem box12133_11_gram43_checked : box12133_11_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram43_run box12133_11_gram43_left_eq box12133_11_gram43_right_eq box12133_11_gram44_checked box12133_11_gram49_checked

private theorem box12133_11_gram58_run : box12133_11_gram42_right.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram42_right :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram42_right

private def box12133_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram42_right 0 0 1 8 (96597973334866) false).map Grid.toRows)
private def box12133_11_gram58_left : Option (Grid 12) := box12133_11_gram58_leftRows.map Grid.ofRows
private theorem box12133_11_gram58_left_eq : splitChild? row12133Orientation.signs box12133_11_gram42_right 0 0 1 8 (96597973334866) false = box12133_11_gram58_left := by decide +kernel

private def box12133_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram42_right 0 0 1 8 (96597973334866) true).map Grid.toRows)
private def box12133_11_gram58_right : Option (Grid 12) := box12133_11_gram58_rightRows.map Grid.ofRows
private theorem box12133_11_gram58_right_eq : splitChild? row12133Orientation.signs box12133_11_gram42_right 0 0 1 8 (96597973334866) true = box12133_11_gram58_right := by decide +kernel

private def box12133_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram58_left.bind (run row12133Orientation.signs 7 0x42a0a041b580b198b08440818031))).map Grid.toRows)
private def box12133_11_gram59_run0 : Option (Grid 12) := box12133_11_gram59_run0Rows.map Grid.ofRows
private theorem box12133_11_gram59_run0_eq : (box12133_11_gram58_left.bind (run row12133Orientation.signs 7 0x42a0a041b580b198b08440818031)) = box12133_11_gram59_run0 := by decide +kernel

private theorem box12133_11_gram59_run : box12133_11_gram58_left.bind (run row12133Orientation.signs 7 0x42a0a041b580b198b08440818031) = box12133_11_gram59_run0 :=
  box12133_11_gram59_run0_eq

private def box12133_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram59_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram59_left : Option (Grid 12) := box12133_11_gram59_leftRows.map Grid.ofRows
private theorem box12133_11_gram59_left_eq : splitChild? row12133Orientation.signs box12133_11_gram59_run0 0 0 4 8 (44501469980220) false = box12133_11_gram59_left := by decide +kernel

private def box12133_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram59_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram59_right : Option (Grid 12) := box12133_11_gram59_rightRows.map Grid.ofRows
private theorem box12133_11_gram59_right_eq : splitChild? row12133Orientation.signs box12133_11_gram59_run0 0 0 4 8 (44501469980220) true = box12133_11_gram59_right := by decide +kernel

private def box12133_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram59_left.bind (run row12133Orientation.signs 14 0x213032404210213042a53240421054b8b580b184b084b49891844381))).map Grid.toRows)
private def box12133_11_gram60_run0 : Option (Grid 12) := box12133_11_gram60_run0Rows.map Grid.ofRows
private theorem box12133_11_gram60_run0_eq : (box12133_11_gram59_left.bind (run row12133Orientation.signs 14 0x213032404210213042a53240421054b8b580b184b084b49891844381)) = box12133_11_gram60_run0 := by decide +kernel

private theorem box12133_11_gram60_run : box12133_11_gram59_left.bind (run row12133Orientation.signs 14 0x213032404210213042a53240421054b8b580b184b084b49891844381) = box12133_11_gram60_run0 :=
  box12133_11_gram60_run0_eq

private def box12133_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram60_run0 0 0 1 10 (105438220737364) false).map Grid.toRows)
private def box12133_11_gram60_left : Option (Grid 12) := box12133_11_gram60_leftRows.map Grid.ofRows
private theorem box12133_11_gram60_left_eq : splitChild? row12133Orientation.signs box12133_11_gram60_run0 0 0 1 10 (105438220737364) false = box12133_11_gram60_left := by decide +kernel

private def box12133_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram60_run0 0 0 1 10 (105438220737364) true).map Grid.toRows)
private def box12133_11_gram60_right : Option (Grid 12) := box12133_11_gram60_rightRows.map Grid.ofRows
private theorem box12133_11_gram60_right_eq : splitChild? row12133Orientation.signs box12133_11_gram60_run0 0 0 1 10 (105438220737364) true = box12133_11_gram60_right := by decide +kernel

private def box12133_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram60_left.bind (run row12133Orientation.signs 19 0x2130a2858240324042a12130a2858240324042a12130a285824032404210ba8542a0a841a041))).map Grid.toRows)
private def box12133_11_gram61_run0 : Option (Grid 12) := box12133_11_gram61_run0Rows.map Grid.ofRows
private theorem box12133_11_gram61_run0_eq : (box12133_11_gram60_left.bind (run row12133Orientation.signs 19 0x2130a2858240324042a12130a2858240324042a12130a285824032404210ba8542a0a841a041)) = box12133_11_gram61_run0 := by decide +kernel

private theorem box12133_11_gram61_run : box12133_11_gram60_left.bind (run row12133Orientation.signs 19 0x2130a2858240324042a12130a2858240324042a12130a285824032404210ba8542a0a841a041) = box12133_11_gram61_run0 :=
  box12133_11_gram61_run0_eq

private def box12133_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram61_run0 0 0 1 8 (85435659266182) false).map Grid.toRows)
private def box12133_11_gram61_left : Option (Grid 12) := box12133_11_gram61_leftRows.map Grid.ofRows
private theorem box12133_11_gram61_left_eq : splitChild? row12133Orientation.signs box12133_11_gram61_run0 0 0 1 8 (85435659266182) false = box12133_11_gram61_left := by decide +kernel

private def box12133_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram61_run0 0 0 1 8 (85435659266182) true).map Grid.toRows)
private def box12133_11_gram61_right : Option (Grid 12) := box12133_11_gram61_rightRows.map Grid.ofRows
private theorem box12133_11_gram61_right_eq : splitChild? row12133Orientation.signs box12133_11_gram61_run0 0 0 1 8 (85435659266182) true = box12133_11_gram61_right := by decide +kernel

private def box12133_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram61_left.bind (run row12133Orientation.signs 14 0xa852a2b121308210321021bab19882a5ba85a2859184ba81a8418031))).map Grid.toRows)
private def box12133_11_gram62_run0 : Option (Grid 12) := box12133_11_gram62_run0Rows.map Grid.ofRows
private theorem box12133_11_gram62_run0_eq : (box12133_11_gram61_left.bind (run row12133Orientation.signs 14 0xa852a2b121308210321021bab19882a5ba85a2859184ba81a8418031)) = box12133_11_gram62_run0 := by decide +kernel

private theorem box12133_11_gram62_run : box12133_11_gram61_left.bind (run row12133Orientation.signs 14 0xa852a2b121308210321021bab19882a5ba85a2859184ba81a8418031) = box12133_11_gram62_run0 :=
  box12133_11_gram62_run0_eq

def box12133_11_gram62 : Tree 12 := .close 14 0xa852a2b121308210321021bab19882a5ba85a2859184ba81a8418031
private theorem box12133_11_gram62_checked : box12133_11_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram62_run (by decide +kernel)

private def box12133_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram61_right.bind (run row12133Orientation.signs 17 0xb13232b1b2a1b3212130321021bab398b198ba85a2859384b1a2b2a1ba814381a841))).map Grid.toRows)
private def box12133_11_gram63_run0 : Option (Grid 12) := box12133_11_gram63_run0Rows.map Grid.ofRows
private theorem box12133_11_gram63_run0_eq : (box12133_11_gram61_right.bind (run row12133Orientation.signs 17 0xb13232b1b2a1b3212130321021bab398b198ba85a2859384b1a2b2a1ba814381a841)) = box12133_11_gram63_run0 := by decide +kernel

private theorem box12133_11_gram63_run : box12133_11_gram61_right.bind (run row12133Orientation.signs 17 0xb13232b1b2a1b3212130321021bab398b198ba85a2859384b1a2b2a1ba814381a841) = box12133_11_gram63_run0 :=
  box12133_11_gram63_run0_eq

def box12133_11_gram63 : Tree 12 := .close 17 0xb13232b1b2a1b3212130321021bab398b198ba85a2859384b1a2b2a1ba814381a841
private theorem box12133_11_gram63_checked : box12133_11_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram63_run (by decide +kernel)

def box12133_11_gram61 : Tree 12 := .split 19 0x2130a2858240324042a12130a2858240324042a12130a285824032404210ba8542a0a841a041 1 8 (85435659266182) box12133_11_gram62 box12133_11_gram63
private theorem box12133_11_gram61_checked : box12133_11_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram61_run box12133_11_gram61_left_eq box12133_11_gram61_right_eq box12133_11_gram62_checked box12133_11_gram63_checked

private def box12133_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram60_right.bind (run row12133Orientation.signs 32 0xb42042b88295b0626032b2a192a142a12130321021baa285829592a12130321021baa285829592a1a2858295ba8592a1ba81a941a8402130b198a28592a491a4a984a841a041824032404210))).map Grid.toRows)
private def box12133_11_gram64_run0 : Option (Grid 12) := box12133_11_gram64_run0Rows.map Grid.ofRows
private theorem box12133_11_gram64_run0_eq : (box12133_11_gram60_right.bind (run row12133Orientation.signs 32 0xb42042b88295b0626032b2a192a142a12130321021baa285829592a12130321021baa285829592a1a2858295ba8592a1ba81a941a8402130b198a28592a491a4a984a841a041824032404210)) = box12133_11_gram64_run0 := by decide +kernel

private def box12133_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram64_run0.bind (run row12133Orientation.signs 6 0xb42042b88295b0626032b2a1))).map Grid.toRows)
private def box12133_11_gram64_run32 : Option (Grid 12) := box12133_11_gram64_run32Rows.map Grid.ofRows
private theorem box12133_11_gram64_run32_eq : (box12133_11_gram64_run0.bind (run row12133Orientation.signs 6 0xb42042b88295b0626032b2a1)) = box12133_11_gram64_run32 := by decide +kernel

private theorem box12133_11_gram64_run : box12133_11_gram60_right.bind (run row12133Orientation.signs 38 0xb42042b88295b0626032b2a192a142a12130321021baa285829592a12130321021baa285829592a1a2858295ba8592a1ba81a941a8402130b198a28592a491a4a984a841a041824032404210) = box12133_11_gram64_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb42042b88295b0626032b2a192a142a12130321021baa285829592a12130321021baa285829592a1a2858295ba8592a1ba81a941a8402130b198a28592a491a4a984a841a041824032404210 box12133_11_gram64_run0_eq (box12133_11_gram64_run32_eq)

def box12133_11_gram64 : Tree 12 := .close 38 0xb42042b88295b0626032b2a192a142a12130321021baa285829592a12130321021baa285829592a1a2858295ba8592a1ba81a941a8402130b198a28592a491a4a984a841a041824032404210
private theorem box12133_11_gram64_checked : box12133_11_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram64_run (by decide +kernel)

def box12133_11_gram60 : Tree 12 := .split 14 0x213032404210213042a53240421054b8b580b184b084b49891844381 1 10 (105438220737364) box12133_11_gram61 box12133_11_gram64
private theorem box12133_11_gram60_checked : box12133_11_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram60_run box12133_11_gram60_left_eq box12133_11_gram60_right_eq box12133_11_gram61_checked box12133_11_gram64_checked

private def box12133_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram59_right.bind (run row12133Orientation.signs 28 0x40b8b062b24060a9a6b742a5b0849084b243a941a0419041b73142a0ba403240421054b8b498b1989184b084ba814381a0814081a841a840))).map Grid.toRows)
private def box12133_11_gram65_run0 : Option (Grid 12) := box12133_11_gram65_run0Rows.map Grid.ofRows
private theorem box12133_11_gram65_run0_eq : (box12133_11_gram59_right.bind (run row12133Orientation.signs 28 0x40b8b062b24060a9a6b742a5b0849084b243a941a0419041b73142a0ba403240421054b8b498b1989184b084ba814381a0814081a841a840)) = box12133_11_gram65_run0 := by decide +kernel

private theorem box12133_11_gram65_run : box12133_11_gram59_right.bind (run row12133Orientation.signs 28 0x40b8b062b24060a9a6b742a5b0849084b243a941a0419041b73142a0ba403240421054b8b498b1989184b084ba814381a0814081a841a840) = box12133_11_gram65_run0 :=
  box12133_11_gram65_run0_eq

def box12133_11_gram65 : Tree 12 := .close 28 0x40b8b062b24060a9a6b742a5b0849084b243a941a0419041b73142a0ba403240421054b8b498b1989184b084ba814381a0814081a841a840
private theorem box12133_11_gram65_checked : box12133_11_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram65_run (by decide +kernel)

def box12133_11_gram59 : Tree 12 := .split 7 0x42a0a041b580b198b08440818031 4 8 (44501469980220) box12133_11_gram60 box12133_11_gram65
private theorem box12133_11_gram59_checked : box12133_11_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram59_run box12133_11_gram59_left_eq box12133_11_gram59_right_eq box12133_11_gram60_checked box12133_11_gram65_checked

private def box12133_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram58_right.bind (run row12133Orientation.signs 4 0xb580b08440818031))).map Grid.toRows)
private def box12133_11_gram66_run0 : Option (Grid 12) := box12133_11_gram66_run0Rows.map Grid.ofRows
private theorem box12133_11_gram66_run0_eq : (box12133_11_gram58_right.bind (run row12133Orientation.signs 4 0xb580b08440818031)) = box12133_11_gram66_run0 := by decide +kernel

private theorem box12133_11_gram66_run : box12133_11_gram58_right.bind (run row12133Orientation.signs 4 0xb580b08440818031) = box12133_11_gram66_run0 :=
  box12133_11_gram66_run0_eq

private def box12133_11_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram66_run0 0 0 4 8 (44501469980220) false).map Grid.toRows)
private def box12133_11_gram66_left : Option (Grid 12) := box12133_11_gram66_leftRows.map Grid.ofRows
private theorem box12133_11_gram66_left_eq : splitChild? row12133Orientation.signs box12133_11_gram66_run0 0 0 4 8 (44501469980220) false = box12133_11_gram66_left := by decide +kernel

private def box12133_11_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram66_run0 0 0 4 8 (44501469980220) true).map Grid.toRows)
private def box12133_11_gram66_right : Option (Grid 12) := box12133_11_gram66_rightRows.map Grid.ofRows
private theorem box12133_11_gram66_right_eq : splitChild? row12133Orientation.signs box12133_11_gram66_run0 0 0 4 8 (44501469980220) true = box12133_11_gram66_right := by decide +kernel

private def box12133_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram66_left.bind (run row12133Orientation.signs 13 0x42a551a454b8b580b0989081903151b8b498b198938491849084))).map Grid.toRows)
private def box12133_11_gram67_run0 : Option (Grid 12) := box12133_11_gram67_run0Rows.map Grid.ofRows
private theorem box12133_11_gram67_run0_eq : (box12133_11_gram66_left.bind (run row12133Orientation.signs 13 0x42a551a454b8b580b0989081903151b8b498b198938491849084)) = box12133_11_gram67_run0 := by decide +kernel

private theorem box12133_11_gram67_run : box12133_11_gram66_left.bind (run row12133Orientation.signs 13 0x42a551a454b8b580b0989081903151b8b498b198938491849084) = box12133_11_gram67_run0 :=
  box12133_11_gram67_run0_eq

private def box12133_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram67_run0 0 0 1 10 (105438220737364) false).map Grid.toRows)
private def box12133_11_gram67_left : Option (Grid 12) := box12133_11_gram67_leftRows.map Grid.ofRows
private theorem box12133_11_gram67_left_eq : splitChild? row12133Orientation.signs box12133_11_gram67_run0 0 0 1 10 (105438220737364) false = box12133_11_gram67_left := by decide +kernel

private def box12133_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram67_run0 0 0 1 10 (105438220737364) true).map Grid.toRows)
private def box12133_11_gram67_right : Option (Grid 12) := box12133_11_gram67_rightRows.map Grid.ofRows
private theorem box12133_11_gram67_right_eq : splitChild? row12133Orientation.signs box12133_11_gram67_run0 0 0 1 10 (105438220737364) true = box12133_11_gram67_right := by decide +kernel

private def box12133_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram67_left.bind (run row12133Orientation.signs 7 0xba85a84051a9a081a941a841a041))).map Grid.toRows)
private def box12133_11_gram68_run0 : Option (Grid 12) := box12133_11_gram68_run0Rows.map Grid.ofRows
private theorem box12133_11_gram68_run0_eq : (box12133_11_gram67_left.bind (run row12133Orientation.signs 7 0xba85a84051a9a081a941a841a041)) = box12133_11_gram68_run0 := by decide +kernel

private theorem box12133_11_gram68_run : box12133_11_gram67_left.bind (run row12133Orientation.signs 7 0xba85a84051a9a081a941a841a041) = box12133_11_gram68_run0 :=
  box12133_11_gram68_run0_eq

private def box12133_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram68_run0 0 0 1 8 (107760287403550) false).map Grid.toRows)
private def box12133_11_gram68_left : Option (Grid 12) := box12133_11_gram68_leftRows.map Grid.ofRows
private theorem box12133_11_gram68_left_eq : splitChild? row12133Orientation.signs box12133_11_gram68_run0 0 0 1 8 (107760287403550) false = box12133_11_gram68_left := by decide +kernel

private def box12133_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram68_run0 0 0 1 8 (107760287403550) true).map Grid.toRows)
private def box12133_11_gram68_right : Option (Grid 12) := box12133_11_gram68_rightRows.map Grid.ofRows
private theorem box12133_11_gram68_right_eq : splitChild? row12133Orientation.signs box12133_11_gram68_run0 0 0 1 8 (107760287403550) true = box12133_11_gram68_right := by decide +kernel

private def box12133_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram68_left.bind (run row12133Orientation.signs 32 0xb321b2a02130ba20321021baba85a285b24382403240421042a5b5a1a840213054b8ba85ba81a041b580a8403240421050a951b8b398b198b0989384b08490844381a08190814081a8418031))).map Grid.toRows)
private def box12133_11_gram69_run0 : Option (Grid 12) := box12133_11_gram69_run0Rows.map Grid.ofRows
private theorem box12133_11_gram69_run0_eq : (box12133_11_gram68_left.bind (run row12133Orientation.signs 32 0xb321b2a02130ba20321021baba85a285b24382403240421042a5b5a1a840213054b8ba85ba81a041b580a8403240421050a951b8b398b198b0989384b08490844381a08190814081a8418031)) = box12133_11_gram69_run0 := by decide +kernel

private def box12133_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram69_run0.bind (run row12133Orientation.signs 6 0xb321b2a02130ba20321021ba))).map Grid.toRows)
private def box12133_11_gram69_run32 : Option (Grid 12) := box12133_11_gram69_run32Rows.map Grid.ofRows
private theorem box12133_11_gram69_run32_eq : (box12133_11_gram69_run0.bind (run row12133Orientation.signs 6 0xb321b2a02130ba20321021ba)) = box12133_11_gram69_run32 := by decide +kernel

private theorem box12133_11_gram69_run : box12133_11_gram68_left.bind (run row12133Orientation.signs 38 0xb321b2a02130ba20321021baba85a285b24382403240421042a5b5a1a840213054b8ba85ba81a041b580a8403240421050a951b8b398b198b0989384b08490844381a08190814081a8418031) = box12133_11_gram69_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb321b2a02130ba20321021baba85a285b24382403240421042a5b5a1a840213054b8ba85ba81a041b580a8403240421050a951b8b398b198b0989384b08490844381a08190814081a8418031 box12133_11_gram69_run0_eq (box12133_11_gram69_run32_eq)

def box12133_11_gram69 : Tree 12 := .close 38 0xb321b2a02130ba20321021baba85a285b24382403240421042a5b5a1a840213054b8ba85ba81a041b580a8403240421050a951b8b398b198b0989384b08490844381a08190814081a8418031
private theorem box12133_11_gram69_checked : box12133_11_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram69_run (by decide +kernel)

private def box12133_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram68_right.bind (run row12133Orientation.signs 32 0x4021428021808240421082a542a5a2b0a840213054b8ba85b052b5a1b2a1ba81a041a8403240421050a951b8b198b0985098ba85a28591849084b5a1ba814381a08190814081a8418031))).map Grid.toRows)
private def box12133_11_gram70_run0 : Option (Grid 12) := box12133_11_gram70_run0Rows.map Grid.ofRows
private theorem box12133_11_gram70_run0_eq : (box12133_11_gram68_right.bind (run row12133Orientation.signs 32 0x4021428021808240421082a542a5a2b0a840213054b8ba85b052b5a1b2a1ba81a041a8403240421050a951b8b198b0985098ba85a28591849084b5a1ba814381a08190814081a8418031)) = box12133_11_gram70_run0 := by decide +kernel

private def box12133_11_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram70_run0.bind (run row12133Orientation.signs 5 0x40214280218082404210))).map Grid.toRows)
private def box12133_11_gram70_run32 : Option (Grid 12) := box12133_11_gram70_run32Rows.map Grid.ofRows
private theorem box12133_11_gram70_run32_eq : (box12133_11_gram70_run0.bind (run row12133Orientation.signs 5 0x40214280218082404210)) = box12133_11_gram70_run32 := by decide +kernel

private theorem box12133_11_gram70_run : box12133_11_gram68_right.bind (run row12133Orientation.signs 37 0x4021428021808240421082a542a5a2b0a840213054b8ba85b052b5a1b2a1ba81a041a8403240421050a951b8b198b0985098ba85a28591849084b5a1ba814381a08190814081a8418031) = box12133_11_gram70_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0x4021428021808240421082a542a5a2b0a840213054b8ba85b052b5a1b2a1ba81a041a8403240421050a951b8b198b0985098ba85a28591849084b5a1ba814381a08190814081a8418031 box12133_11_gram70_run0_eq (box12133_11_gram70_run32_eq)

def box12133_11_gram70 : Tree 12 := .close 37 0x4021428021808240421082a542a5a2b0a840213054b8ba85b052b5a1b2a1ba81a041a8403240421050a951b8b198b0985098ba85a28591849084b5a1ba814381a08190814081a8418031
private theorem box12133_11_gram70_checked : box12133_11_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram70_run (by decide +kernel)

def box12133_11_gram68 : Tree 12 := .split 7 0xba85a84051a9a081a941a841a041 1 8 (107760287403550) box12133_11_gram69 box12133_11_gram70
private theorem box12133_11_gram68_checked : box12133_11_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram68_run box12133_11_gram68_left_eq box12133_11_gram68_right_eq box12133_11_gram69_checked box12133_11_gram70_checked

private def box12133_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram67_right.bind (run row12133Orientation.signs 10 0x42a554b8b58050a99081a94191a4a081a841a041))).map Grid.toRows)
private def box12133_11_gram71_run0 : Option (Grid 12) := box12133_11_gram71_run0Rows.map Grid.ofRows
private theorem box12133_11_gram71_run0_eq : (box12133_11_gram67_right.bind (run row12133Orientation.signs 10 0x42a554b8b58050a99081a94191a4a081a841a041)) = box12133_11_gram71_run0 := by decide +kernel

private theorem box12133_11_gram71_run : box12133_11_gram67_right.bind (run row12133Orientation.signs 10 0x42a554b8b58050a99081a94191a4a081a841a041) = box12133_11_gram71_run0 :=
  box12133_11_gram71_run0_eq

private def box12133_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram71_run0 0 0 1 8 (107760287403550) false).map Grid.toRows)
private def box12133_11_gram71_left : Option (Grid 12) := box12133_11_gram71_leftRows.map Grid.ofRows
private theorem box12133_11_gram71_left_eq : splitChild? row12133Orientation.signs box12133_11_gram71_run0 0 0 1 8 (107760287403550) false = box12133_11_gram71_left := by decide +kernel

private def box12133_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram71_run0 0 0 1 8 (107760287403550) true).map Grid.toRows)
private def box12133_11_gram71_right : Option (Grid 12) := box12133_11_gram71_rightRows.map Grid.ofRows
private theorem box12133_11_gram71_right_eq : splitChild? row12133Orientation.signs box12133_11_gram71_run0 0 0 1 8 (107760287403550) true = box12133_11_gram71_right := by decide +kernel

private def box12133_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram71_left.bind (run row12133Orientation.signs 22 0x312032ba21baba85a285b5a1ba81a341a8408240421051b8b398b198ba85938493814381a0814081a8418031))).map Grid.toRows)
private def box12133_11_gram72_run0 : Option (Grid 12) := box12133_11_gram72_run0Rows.map Grid.ofRows
private theorem box12133_11_gram72_run0_eq : (box12133_11_gram71_left.bind (run row12133Orientation.signs 22 0x312032ba21baba85a285b5a1ba81a341a8408240421051b8b398b198ba85938493814381a0814081a8418031)) = box12133_11_gram72_run0 := by decide +kernel

private theorem box12133_11_gram72_run : box12133_11_gram71_left.bind (run row12133Orientation.signs 22 0x312032ba21baba85a285b5a1ba81a341a8408240421051b8b398b198ba85938493814381a0814081a8418031) = box12133_11_gram72_run0 :=
  box12133_11_gram72_run0_eq

def box12133_11_gram72 : Tree 12 := .close 22 0x312032ba21baba85a285b5a1ba81a341a8408240421051b8b398b198ba85938493814381a0814081a8418031
private theorem box12133_11_gram72_checked : box12133_11_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram71_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram72_run (by decide +kernel)

private def box12133_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram71_right.bind (run row12133Orientation.signs 15 0xb052b5a1b2a1ba8150a951b8b198b0985098ba859184a0819081a8418031))).map Grid.toRows)
private def box12133_11_gram73_run0 : Option (Grid 12) := box12133_11_gram73_run0Rows.map Grid.ofRows
private theorem box12133_11_gram73_run0_eq : (box12133_11_gram71_right.bind (run row12133Orientation.signs 15 0xb052b5a1b2a1ba8150a951b8b198b0985098ba859184a0819081a8418031)) = box12133_11_gram73_run0 := by decide +kernel

private theorem box12133_11_gram73_run : box12133_11_gram71_right.bind (run row12133Orientation.signs 15 0xb052b5a1b2a1ba8150a951b8b198b0985098ba859184a0819081a8418031) = box12133_11_gram73_run0 :=
  box12133_11_gram73_run0_eq

def box12133_11_gram73 : Tree 12 := .close 15 0xb052b5a1b2a1ba8150a951b8b198b0985098ba859184a0819081a8418031
private theorem box12133_11_gram73_checked : box12133_11_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram71_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram73_run (by decide +kernel)

def box12133_11_gram71 : Tree 12 := .split 10 0x42a554b8b58050a99081a94191a4a081a841a041 1 8 (107760287403550) box12133_11_gram72 box12133_11_gram73
private theorem box12133_11_gram71_checked : box12133_11_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram71_run box12133_11_gram71_left_eq box12133_11_gram71_right_eq box12133_11_gram72_checked box12133_11_gram73_checked

def box12133_11_gram67 : Tree 12 := .split 13 0x42a551a454b8b580b0989081903151b8b498b198938491849084 1 10 (105438220737364) box12133_11_gram68 box12133_11_gram71
private theorem box12133_11_gram67_checked : box12133_11_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram66_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram67_run box12133_11_gram67_left_eq box12133_11_gram67_right_eq box12133_11_gram68_checked box12133_11_gram71_checked

private def box12133_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram66_right.bind (run row12133Orientation.signs 11 0xb06260b3b243324042a5b084421054b8b49843814081))).map Grid.toRows)
private def box12133_11_gram74_run0 : Option (Grid 12) := box12133_11_gram74_run0Rows.map Grid.ofRows
private theorem box12133_11_gram74_run0_eq : (box12133_11_gram66_right.bind (run row12133Orientation.signs 11 0xb06260b3b243324042a5b084421054b8b49843814081)) = box12133_11_gram74_run0 := by decide +kernel

private theorem box12133_11_gram74_run : box12133_11_gram66_right.bind (run row12133Orientation.signs 11 0xb06260b3b243324042a5b084421054b8b49843814081) = box12133_11_gram74_run0 :=
  box12133_11_gram74_run0_eq

def box12133_11_gram74 : Tree 12 := .close 11 0xb06260b3b243324042a5b084421054b8b49843814081
private theorem box12133_11_gram74_checked : box12133_11_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram66_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram74_run (by decide +kernel)

def box12133_11_gram66 : Tree 12 := .split 4 0xb580b08440818031 4 8 (44501469980220) box12133_11_gram67 box12133_11_gram74
private theorem box12133_11_gram66_checked : box12133_11_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram66_run box12133_11_gram66_left_eq box12133_11_gram66_right_eq box12133_11_gram67_checked box12133_11_gram74_checked

def box12133_11_gram58 : Tree 12 := .split 0 0x0 1 8 (96597973334866) box12133_11_gram59 box12133_11_gram66
private theorem box12133_11_gram58_checked : box12133_11_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram58_run box12133_11_gram58_left_eq box12133_11_gram58_right_eq box12133_11_gram59_checked box12133_11_gram66_checked

def box12133_11_gram42 : Tree 12 := .split 1 0xb498 1 10 (94017899261326) box12133_11_gram43 box12133_11_gram58
private theorem box12133_11_gram42_checked : box12133_11_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram42_run box12133_11_gram42_left_eq box12133_11_gram42_right_eq box12133_11_gram43_checked box12133_11_gram58_checked

private def box12133_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram41_right.bind (run row12133Orientation.signs 3 0x9041b4989184))).map Grid.toRows)
private def box12133_11_gram75_run0 : Option (Grid 12) := box12133_11_gram75_run0Rows.map Grid.ofRows
private theorem box12133_11_gram75_run0_eq : (box12133_11_gram41_right.bind (run row12133Orientation.signs 3 0x9041b4989184)) = box12133_11_gram75_run0 := by decide +kernel

private theorem box12133_11_gram75_run : box12133_11_gram41_right.bind (run row12133Orientation.signs 3 0x9041b4989184) = box12133_11_gram75_run0 :=
  box12133_11_gram75_run0_eq

private def box12133_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram75_run0 0 0 1 10 (94017899261326) false).map Grid.toRows)
private def box12133_11_gram75_left : Option (Grid 12) := box12133_11_gram75_leftRows.map Grid.ofRows
private theorem box12133_11_gram75_left_eq : splitChild? row12133Orientation.signs box12133_11_gram75_run0 0 0 1 10 (94017899261326) false = box12133_11_gram75_left := by decide +kernel

private def box12133_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram75_run0 0 0 1 10 (94017899261326) true).map Grid.toRows)
private def box12133_11_gram75_right : Option (Grid 12) := box12133_11_gram75_rightRows.map Grid.ofRows
private theorem box12133_11_gram75_right_eq : splitChild? row12133Orientation.signs box12133_11_gram75_run0 0 0 1 10 (94017899261326) true = box12133_11_gram75_right := by decide +kernel

private def box12133_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram75_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_11_gram76_run0 : Option (Grid 12) := box12133_11_gram76_run0Rows.map Grid.ofRows
private theorem box12133_11_gram76_run0_eq : (box12133_11_gram75_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_11_gram76_run0 := by decide +kernel

private theorem box12133_11_gram76_run : box12133_11_gram75_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_11_gram76_run0 :=
  box12133_11_gram76_run0_eq

private def box12133_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram76_run0 0 0 1 8 (96597973334866) false).map Grid.toRows)
private def box12133_11_gram76_left : Option (Grid 12) := box12133_11_gram76_leftRows.map Grid.ofRows
private theorem box12133_11_gram76_left_eq : splitChild? row12133Orientation.signs box12133_11_gram76_run0 0 0 1 8 (96597973334866) false = box12133_11_gram76_left := by decide +kernel

private def box12133_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram76_run0 0 0 1 8 (96597973334866) true).map Grid.toRows)
private def box12133_11_gram76_right : Option (Grid 12) := box12133_11_gram76_rightRows.map Grid.ofRows
private theorem box12133_11_gram76_right_eq : splitChild? row12133Orientation.signs box12133_11_gram76_run0 0 0 1 8 (96597973334866) true = box12133_11_gram76_right := by decide +kernel

private def box12133_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram76_left.bind (run row12133Orientation.signs 15 0x40b8b062b24060b3b24342a0324043104210b0844381a0814081a8418031))).map Grid.toRows)
private def box12133_11_gram77_run0 : Option (Grid 12) := box12133_11_gram77_run0Rows.map Grid.ofRows
private theorem box12133_11_gram77_run0_eq : (box12133_11_gram76_left.bind (run row12133Orientation.signs 15 0x40b8b062b24060b3b24342a0324043104210b0844381a0814081a8418031)) = box12133_11_gram77_run0 := by decide +kernel

private theorem box12133_11_gram77_run : box12133_11_gram76_left.bind (run row12133Orientation.signs 15 0x40b8b062b24060b3b24342a0324043104210b0844381a0814081a8418031) = box12133_11_gram77_run0 :=
  box12133_11_gram77_run0_eq

def box12133_11_gram77 : Tree 12 := .close 15 0x40b8b062b24060b3b24342a0324043104210b0844381a0814081a8418031
private theorem box12133_11_gram77_checked : box12133_11_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram76_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram77_run (by decide +kernel)

private def box12133_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram76_right.bind (run row12133Orientation.signs 22 0x40b8b062b24042a5b062b271213054b8b59860b3b243b731b580958032404210b198b0849084438140818031))).map Grid.toRows)
private def box12133_11_gram78_run0 : Option (Grid 12) := box12133_11_gram78_run0Rows.map Grid.ofRows
private theorem box12133_11_gram78_run0_eq : (box12133_11_gram76_right.bind (run row12133Orientation.signs 22 0x40b8b062b24042a5b062b271213054b8b59860b3b243b731b580958032404210b198b0849084438140818031)) = box12133_11_gram78_run0 := by decide +kernel

private theorem box12133_11_gram78_run : box12133_11_gram76_right.bind (run row12133Orientation.signs 22 0x40b8b062b24042a5b062b271213054b8b59860b3b243b731b580958032404210b198b0849084438140818031) = box12133_11_gram78_run0 :=
  box12133_11_gram78_run0_eq

def box12133_11_gram78 : Tree 12 := .close 22 0x40b8b062b24042a5b062b271213054b8b59860b3b243b731b580958032404210b198b0849084438140818031
private theorem box12133_11_gram78_checked : box12133_11_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram76_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram78_run (by decide +kernel)

def box12133_11_gram76 : Tree 12 := .split 2 0x42a1a041 1 8 (96597973334866) box12133_11_gram77 box12133_11_gram78
private theorem box12133_11_gram76_checked : box12133_11_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram75_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram76_run box12133_11_gram76_left_eq box12133_11_gram76_right_eq box12133_11_gram77_checked box12133_11_gram78_checked

private def box12133_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram75_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_11_gram79_run0 : Option (Grid 12) := box12133_11_gram79_run0Rows.map Grid.ofRows
private theorem box12133_11_gram79_run0_eq : (box12133_11_gram75_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_11_gram79_run0 := by decide +kernel

private theorem box12133_11_gram79_run : box12133_11_gram75_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_11_gram79_run0 :=
  box12133_11_gram79_run0_eq

private def box12133_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram79_run0 0 0 1 8 (96597973334866) false).map Grid.toRows)
private def box12133_11_gram79_left : Option (Grid 12) := box12133_11_gram79_leftRows.map Grid.ofRows
private theorem box12133_11_gram79_left_eq : splitChild? row12133Orientation.signs box12133_11_gram79_run0 0 0 1 8 (96597973334866) false = box12133_11_gram79_left := by decide +kernel

private def box12133_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram79_run0 0 0 1 8 (96597973334866) true).map Grid.toRows)
private def box12133_11_gram79_right : Option (Grid 12) := box12133_11_gram79_rightRows.map Grid.ofRows
private theorem box12133_11_gram79_right_eq : splitChild? row12133Orientation.signs box12133_11_gram79_run0 0 0 1 8 (96597973334866) true = box12133_11_gram79_right := by decide +kernel

private def box12133_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram79_left.bind (run row12133Orientation.signs 30 0xa152a2b1a25121b02150ba40b24051a4b243b052324054b8b5985198ba8542a0b58095804210b1985098ba849184b08490844381a0814081a8418031))).map Grid.toRows)
private def box12133_11_gram80_run0 : Option (Grid 12) := box12133_11_gram80_run0Rows.map Grid.ofRows
private theorem box12133_11_gram80_run0_eq : (box12133_11_gram79_left.bind (run row12133Orientation.signs 30 0xa152a2b1a25121b02150ba40b24051a4b243b052324054b8b5985198ba8542a0b58095804210b1985098ba849184b08490844381a0814081a8418031)) = box12133_11_gram80_run0 := by decide +kernel

private theorem box12133_11_gram80_run : box12133_11_gram79_left.bind (run row12133Orientation.signs 30 0xa152a2b1a25121b02150ba40b24051a4b243b052324054b8b5985198ba8542a0b58095804210b1985098ba849184b08490844381a0814081a8418031) = box12133_11_gram80_run0 :=
  box12133_11_gram80_run0_eq

def box12133_11_gram80 : Tree 12 := .close 30 0xa152a2b1a25121b02150ba40b24051a4b243b052324054b8b5985198ba8542a0b58095804210b1985098ba849184b08490844381a0814081a8418031
private theorem box12133_11_gram80_checked : box12133_11_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram79_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram80_run (by decide +kernel)

private def box12133_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram79_right.bind (run row12133Orientation.signs 32 0xb042b2a142a1a251425121b042a021a0ba40a0b4b1a4b062b2a1a251ba40ba8551a4b052a84054b8b598519860b3a041b5809580b1985098b08490844081a8418031))).map Grid.toRows)
private def box12133_11_gram81_run0 : Option (Grid 12) := box12133_11_gram81_run0Rows.map Grid.ofRows
private theorem box12133_11_gram81_run0_eq : (box12133_11_gram79_right.bind (run row12133Orientation.signs 32 0xb042b2a142a1a251425121b042a021a0ba40a0b4b1a4b062b2a1a251ba40ba8551a4b052a84054b8b598519860b3a041b5809580b1985098b08490844081a8418031)) = box12133_11_gram81_run0 := by decide +kernel

private def box12133_11_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram81_run0.bind (run row12133Orientation.signs 1 0xb042))).map Grid.toRows)
private def box12133_11_gram81_run32 : Option (Grid 12) := box12133_11_gram81_run32Rows.map Grid.ofRows
private theorem box12133_11_gram81_run32_eq : (box12133_11_gram81_run0.bind (run row12133Orientation.signs 1 0xb042)) = box12133_11_gram81_run32 := by decide +kernel

private theorem box12133_11_gram81_run : box12133_11_gram79_right.bind (run row12133Orientation.signs 33 0xb042b2a142a1a251425121b042a021a0ba40a0b4b1a4b062b2a1a251ba40ba8551a4b052a84054b8b598519860b3a041b5809580b1985098b08490844081a8418031) = box12133_11_gram81_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb042b2a142a1a251425121b042a021a0ba40a0b4b1a4b062b2a1a251ba40ba8551a4b052a84054b8b598519860b3a041b5809580b1985098b08490844081a8418031 box12133_11_gram81_run0_eq (box12133_11_gram81_run32_eq)

def box12133_11_gram81 : Tree 12 := .close 33 0xb042b2a142a1a251425121b042a021a0ba40a0b4b1a4b062b2a1a251ba40ba8551a4b052a84054b8b598519860b3a041b5809580b1985098b08490844081a8418031
private theorem box12133_11_gram81_checked : box12133_11_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram79_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram81_run (by decide +kernel)

def box12133_11_gram79 : Tree 12 := .split 1 0xa041 1 8 (96597973334866) box12133_11_gram80 box12133_11_gram81
private theorem box12133_11_gram79_checked : box12133_11_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram75_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram79_run box12133_11_gram79_left_eq box12133_11_gram79_right_eq box12133_11_gram80_checked box12133_11_gram81_checked

def box12133_11_gram75 : Tree 12 := .split 3 0x9041b4989184 1 10 (94017899261326) box12133_11_gram76 box12133_11_gram79
private theorem box12133_11_gram75_checked : box12133_11_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram75_run box12133_11_gram75_left_eq box12133_11_gram75_right_eq box12133_11_gram76_checked box12133_11_gram79_checked

def box12133_11_gram41 : Tree 12 := .split 0 0x0 4 8 (63506969555342) box12133_11_gram42 box12133_11_gram75
theorem box12133_11_gram41_checked : box12133_11_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram29_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram41_run box12133_11_gram41_left_eq box12133_11_gram41_right_eq box12133_11_gram42_checked box12133_11_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
