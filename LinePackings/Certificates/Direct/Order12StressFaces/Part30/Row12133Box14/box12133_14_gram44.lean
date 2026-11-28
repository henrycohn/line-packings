module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram43_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_14_gram44_run0 : Option (Grid 12) := box12133_14_gram44_run0Rows.map Grid.ofRows
private theorem box12133_14_gram44_run0_eq : (box12133_14_gram43_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_14_gram44_run0 := by decide +kernel

private theorem box12133_14_gram44_run : box12133_14_gram43_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_14_gram44_run0 :=
  box12133_14_gram44_run0_eq

private def box12133_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram44_run0 0 0 1 10 (96485009565133) false).map Grid.toRows)
private def box12133_14_gram44_left : Option (Grid 12) := box12133_14_gram44_leftRows.map Grid.ofRows
private theorem box12133_14_gram44_left_eq : splitChild? row12133Orientation.signs box12133_14_gram44_run0 0 0 1 10 (96485009565133) false = box12133_14_gram44_left := by decide +kernel

private def box12133_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram44_run0 0 0 1 10 (96485009565133) true).map Grid.toRows)
private def box12133_14_gram44_right : Option (Grid 12) := box12133_14_gram44_rightRows.map Grid.ofRows
private theorem box12133_14_gram44_right_eq : splitChild? row12133Orientation.signs box12133_14_gram44_run0 0 0 1 10 (96485009565133) true = box12133_14_gram44_right := by decide +kernel

private def box12133_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram44_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_14_gram45_run0 : Option (Grid 12) := box12133_14_gram45_run0Rows.map Grid.ofRows
private theorem box12133_14_gram45_run0_eq : (box12133_14_gram44_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_14_gram45_run0 := by decide +kernel

private theorem box12133_14_gram45_run : box12133_14_gram44_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_14_gram45_run0 :=
  box12133_14_gram45_run0_eq

private def box12133_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram45_run0 0 0 1 8 (98946982422611) false).map Grid.toRows)
private def box12133_14_gram45_left : Option (Grid 12) := box12133_14_gram45_leftRows.map Grid.ofRows
private theorem box12133_14_gram45_left_eq : splitChild? row12133Orientation.signs box12133_14_gram45_run0 0 0 1 8 (98946982422611) false = box12133_14_gram45_left := by decide +kernel

private def box12133_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram45_run0 0 0 1 8 (98946982422611) true).map Grid.toRows)
private def box12133_14_gram45_right : Option (Grid 12) := box12133_14_gram45_rightRows.map Grid.ofRows
private theorem box12133_14_gram45_right_eq : splitChild? row12133Orientation.signs box12133_14_gram45_run0 0 0 1 8 (98946982422611) true = box12133_14_gram45_right := by decide +kernel

private def box12133_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram45_left.bind (run row12133Orientation.signs 12 0x3240421042a02130a041b58032404210b084438140818031))).map Grid.toRows)
private def box12133_14_gram46_run0 : Option (Grid 12) := box12133_14_gram46_run0Rows.map Grid.ofRows
private theorem box12133_14_gram46_run0_eq : (box12133_14_gram45_left.bind (run row12133Orientation.signs 12 0x3240421042a02130a041b58032404210b084438140818031)) = box12133_14_gram46_run0 := by decide +kernel

private theorem box12133_14_gram46_run : box12133_14_gram45_left.bind (run row12133Orientation.signs 12 0x3240421042a02130a041b58032404210b084438140818031) = box12133_14_gram46_run0 :=
  box12133_14_gram46_run0_eq

private def box12133_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram46_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram46_left : Option (Grid 12) := box12133_14_gram46_leftRows.map Grid.ofRows
private theorem box12133_14_gram46_left_eq : splitChild? row12133Orientation.signs box12133_14_gram46_run0 0 0 4 8 (47559797576208) false = box12133_14_gram46_left := by decide +kernel

private def box12133_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram46_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram46_right : Option (Grid 12) := box12133_14_gram46_rightRows.map Grid.ofRows
private theorem box12133_14_gram46_right_eq : splitChild? row12133Orientation.signs box12133_14_gram46_run0 0 0 4 8 (47559797576208) true = box12133_14_gram46_right := by decide +kernel

private def box12133_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram46_left.bind (run row12133Orientation.signs 8 0xb184b5803240b498b1989184b0844381))).map Grid.toRows)
private def box12133_14_gram47_run0 : Option (Grid 12) := box12133_14_gram47_run0Rows.map Grid.ofRows
private theorem box12133_14_gram47_run0_eq : (box12133_14_gram46_left.bind (run row12133Orientation.signs 8 0xb184b5803240b498b1989184b0844381)) = box12133_14_gram47_run0 := by decide +kernel

private theorem box12133_14_gram47_run : box12133_14_gram46_left.bind (run row12133Orientation.signs 8 0xb184b5803240b498b1989184b0844381) = box12133_14_gram47_run0 :=
  box12133_14_gram47_run0_eq

private def box12133_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram47_run0 0 0 1 10 (85200568347396) false).map Grid.toRows)
private def box12133_14_gram47_left : Option (Grid 12) := box12133_14_gram47_leftRows.map Grid.ofRows
private theorem box12133_14_gram47_left_eq : splitChild? row12133Orientation.signs box12133_14_gram47_run0 0 0 1 10 (85200568347396) false = box12133_14_gram47_left := by decide +kernel

private def box12133_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram47_run0 0 0 1 10 (85200568347396) true).map Grid.toRows)
private def box12133_14_gram47_right : Option (Grid 12) := box12133_14_gram47_rightRows.map Grid.ofRows
private theorem box12133_14_gram47_right_eq : splitChild? row12133Orientation.signs box12133_14_gram47_run0 0 0 1 10 (85200568347396) true = box12133_14_gram47_right := by decide +kernel

private def box12133_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram47_left.bind (run row12133Orientation.signs 32 0x21b0b24021402130b120321021a4b184b08442b3b243b062b4326032b2a142a13240214042b8a285b2a142a182402130a28542a0824032404210ba8542a1ba81a841a0412130))).map Grid.toRows)
private def box12133_14_gram48_run0 : Option (Grid 12) := box12133_14_gram48_run0Rows.map Grid.ofRows
private theorem box12133_14_gram48_run0_eq : (box12133_14_gram47_left.bind (run row12133Orientation.signs 32 0x21b0b24021402130b120321021a4b184b08442b3b243b062b4326032b2a142a13240214042b8a285b2a142a182402130a28542a0824032404210ba8542a1ba81a841a0412130)) = box12133_14_gram48_run0 := by decide +kernel

private def box12133_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram48_run0.bind (run row12133Orientation.signs 3 0x21b0b2402140))).map Grid.toRows)
private def box12133_14_gram48_run32 : Option (Grid 12) := box12133_14_gram48_run32Rows.map Grid.ofRows
private theorem box12133_14_gram48_run32_eq : (box12133_14_gram48_run0.bind (run row12133Orientation.signs 3 0x21b0b2402140)) = box12133_14_gram48_run32 := by decide +kernel

private theorem box12133_14_gram48_run : box12133_14_gram47_left.bind (run row12133Orientation.signs 35 0x21b0b24021402130b120321021a4b184b08442b3b243b062b4326032b2a142a13240214042b8a285b2a142a182402130a28542a0824032404210ba8542a1ba81a841a0412130) = box12133_14_gram48_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0x21b0b24021402130b120321021a4b184b08442b3b243b062b4326032b2a142a13240214042b8a285b2a142a182402130a28542a0824032404210ba8542a1ba81a841a0412130 box12133_14_gram48_run0_eq (box12133_14_gram48_run32_eq)

def box12133_14_gram48 : Tree 12 := .close 35 0x21b0b24021402130b120321021a4b184b08442b3b243b062b4326032b2a142a13240214042b8a285b2a142a182402130a28542a0824032404210ba8542a1ba81a841a0412130
private theorem box12133_14_gram48_checked : box12133_14_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram48_run (by decide +kernel)

private def box12133_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram47_right.bind (run row12133Orientation.signs 10 0x42a13240a285824042a04210ba85a841a0412130))).map Grid.toRows)
private def box12133_14_gram49_run0 : Option (Grid 12) := box12133_14_gram49_run0Rows.map Grid.ofRows
private theorem box12133_14_gram49_run0_eq : (box12133_14_gram47_right.bind (run row12133Orientation.signs 10 0x42a13240a285824042a04210ba85a841a0412130)) = box12133_14_gram49_run0 := by decide +kernel

private theorem box12133_14_gram49_run : box12133_14_gram47_right.bind (run row12133Orientation.signs 10 0x42a13240a285824042a04210ba85a841a0412130) = box12133_14_gram49_run0 :=
  box12133_14_gram49_run0_eq

private def box12133_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram49_run0 0 0 1 8 (87908738490621) false).map Grid.toRows)
private def box12133_14_gram49_left : Option (Grid 12) := box12133_14_gram49_leftRows.map Grid.ofRows
private theorem box12133_14_gram49_left_eq : splitChild? row12133Orientation.signs box12133_14_gram49_run0 0 0 1 8 (87908738490621) false = box12133_14_gram49_left := by decide +kernel

private def box12133_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram49_run0 0 0 1 8 (87908738490621) true).map Grid.toRows)
private def box12133_14_gram49_right : Option (Grid 12) := box12133_14_gram49_rightRows.map Grid.ofRows
private theorem box12133_14_gram49_right_eq : splitChild? row12133Orientation.signs box12133_14_gram49_run0 0 0 1 8 (87908738490621) true = box12133_14_gram49_right := by decide +kernel

private def box12133_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram49_left.bind (run row12133Orientation.signs 21 0xb0626032b2a1ba813240214042b8b19882a5ba859184b084b2a142a1ba8143814081a841803182402130))).map Grid.toRows)
private def box12133_14_gram50_run0 : Option (Grid 12) := box12133_14_gram50_run0Rows.map Grid.ofRows
private theorem box12133_14_gram50_run0_eq : (box12133_14_gram49_left.bind (run row12133Orientation.signs 21 0xb0626032b2a1ba813240214042b8b19882a5ba859184b084b2a142a1ba8143814081a841803182402130)) = box12133_14_gram50_run0 := by decide +kernel

private theorem box12133_14_gram50_run : box12133_14_gram49_left.bind (run row12133Orientation.signs 21 0xb0626032b2a1ba813240214042b8b19882a5ba859184b084b2a142a1ba8143814081a841803182402130) = box12133_14_gram50_run0 :=
  box12133_14_gram50_run0_eq

def box12133_14_gram50 : Tree 12 := .close 21 0xb0626032b2a1ba813240214042b8b19882a5ba859184b084b2a142a1ba8143814081a841803182402130
private theorem box12133_14_gram50_checked : box12133_14_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram50_run (by decide +kernel)

private def box12133_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram49_right.bind (run row12133Orientation.signs 20 0xb0626032b2a1ba8132402130321021ba42b8b198ba85a285b0848243b2a1ba8143814081a8418031))).map Grid.toRows)
private def box12133_14_gram51_run0 : Option (Grid 12) := box12133_14_gram51_run0Rows.map Grid.ofRows
private theorem box12133_14_gram51_run0_eq : (box12133_14_gram49_right.bind (run row12133Orientation.signs 20 0xb0626032b2a1ba8132402130321021ba42b8b198ba85a285b0848243b2a1ba8143814081a8418031)) = box12133_14_gram51_run0 := by decide +kernel

private theorem box12133_14_gram51_run : box12133_14_gram49_right.bind (run row12133Orientation.signs 20 0xb0626032b2a1ba8132402130321021ba42b8b198ba85a285b0848243b2a1ba8143814081a8418031) = box12133_14_gram51_run0 :=
  box12133_14_gram51_run0_eq

def box12133_14_gram51 : Tree 12 := .close 20 0xb0626032b2a1ba8132402130321021ba42b8b198ba85a285b0848243b2a1ba8143814081a8418031
private theorem box12133_14_gram51_checked : box12133_14_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram51_run (by decide +kernel)

def box12133_14_gram49 : Tree 12 := .split 10 0x42a13240a285824042a04210ba85a841a0412130 1 8 (87908738490621) box12133_14_gram50 box12133_14_gram51
private theorem box12133_14_gram49_checked : box12133_14_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram49_run box12133_14_gram49_left_eq box12133_14_gram49_right_eq box12133_14_gram50_checked box12133_14_gram51_checked

def box12133_14_gram47 : Tree 12 := .split 8 0xb184b5803240b498b1989184b0844381 1 10 (85200568347396) box12133_14_gram48 box12133_14_gram49
private theorem box12133_14_gram47_checked : box12133_14_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram47_run box12133_14_gram47_left_eq box12133_14_gram47_right_eq box12133_14_gram48_checked box12133_14_gram49_checked

private def box12133_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram46_right.bind (run row12133Orientation.signs 22 0x432042b882a542a5b243a2b1ba8142a082403240421054b8b498b198ba859184b2434381a0814081a8412130))).map Grid.toRows)
private def box12133_14_gram52_run0 : Option (Grid 12) := box12133_14_gram52_run0Rows.map Grid.ofRows
private theorem box12133_14_gram52_run0_eq : (box12133_14_gram46_right.bind (run row12133Orientation.signs 22 0x432042b882a542a5b243a2b1ba8142a082403240421054b8b498b198ba859184b2434381a0814081a8412130)) = box12133_14_gram52_run0 := by decide +kernel

private theorem box12133_14_gram52_run : box12133_14_gram46_right.bind (run row12133Orientation.signs 22 0x432042b882a542a5b243a2b1ba8142a082403240421054b8b498b198ba859184b2434381a0814081a8412130) = box12133_14_gram52_run0 :=
  box12133_14_gram52_run0_eq

def box12133_14_gram52 : Tree 12 := .close 22 0x432042b882a542a5b243a2b1ba8142a082403240421054b8b498b198ba859184b2434381a0814081a8412130
private theorem box12133_14_gram52_checked : box12133_14_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram52_run (by decide +kernel)

def box12133_14_gram46 : Tree 12 := .split 12 0x3240421042a02130a041b58032404210b084438140818031 4 8 (47559797576208) box12133_14_gram47 box12133_14_gram52
private theorem box12133_14_gram46_checked : box12133_14_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram46_run box12133_14_gram46_left_eq box12133_14_gram46_right_eq box12133_14_gram47_checked box12133_14_gram52_checked

private def box12133_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram45_right.bind (run row12133Orientation.signs 4 0xb580b08440818031))).map Grid.toRows)
private def box12133_14_gram53_run0 : Option (Grid 12) := box12133_14_gram53_run0Rows.map Grid.ofRows
private theorem box12133_14_gram53_run0_eq : (box12133_14_gram45_right.bind (run row12133Orientation.signs 4 0xb580b08440818031)) = box12133_14_gram53_run0 := by decide +kernel

private theorem box12133_14_gram53_run : box12133_14_gram45_right.bind (run row12133Orientation.signs 4 0xb580b08440818031) = box12133_14_gram53_run0 :=
  box12133_14_gram53_run0_eq

private def box12133_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram53_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram53_left : Option (Grid 12) := box12133_14_gram53_leftRows.map Grid.ofRows
private theorem box12133_14_gram53_left_eq : splitChild? row12133Orientation.signs box12133_14_gram53_run0 0 0 4 8 (47559797576208) false = box12133_14_gram53_left := by decide +kernel

private def box12133_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram53_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram53_right : Option (Grid 12) := box12133_14_gram53_rightRows.map Grid.ofRows
private theorem box12133_14_gram53_right_eq : splitChild? row12133Orientation.signs box12133_14_gram53_run0 0 0 4 8 (47559797576208) true = box12133_14_gram53_right := by decide +kernel

private def box12133_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram53_left.bind (run row12133Orientation.signs 8 0x54b8b580b0849031b498938491844381))).map Grid.toRows)
private def box12133_14_gram54_run0 : Option (Grid 12) := box12133_14_gram54_run0Rows.map Grid.ofRows
private theorem box12133_14_gram54_run0_eq : (box12133_14_gram53_left.bind (run row12133Orientation.signs 8 0x54b8b580b0849031b498938491844381)) = box12133_14_gram54_run0 := by decide +kernel

private theorem box12133_14_gram54_run : box12133_14_gram53_left.bind (run row12133Orientation.signs 8 0x54b8b580b0849031b498938491844381) = box12133_14_gram54_run0 :=
  box12133_14_gram54_run0_eq

private def box12133_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram54_run0 0 0 1 10 (85200568347396) false).map Grid.toRows)
private def box12133_14_gram54_left : Option (Grid 12) := box12133_14_gram54_leftRows.map Grid.ofRows
private theorem box12133_14_gram54_left_eq : splitChild? row12133Orientation.signs box12133_14_gram54_run0 0 0 1 10 (85200568347396) false = box12133_14_gram54_left := by decide +kernel

private def box12133_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram54_run0 0 0 1 10 (85200568347396) true).map Grid.toRows)
private def box12133_14_gram54_right : Option (Grid 12) := box12133_14_gram54_rightRows.map Grid.ofRows
private theorem box12133_14_gram54_right_eq : splitChild? row12133Orientation.signs box12133_14_gram54_run0 0 0 1 10 (85200568347396) true = box12133_14_gram54_right := by decide +kernel

private def box12133_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram54_left.bind (run row12133Orientation.signs 7 0x3240421042a121303240421042a1))).map Grid.toRows)
private def box12133_14_gram55_run0 : Option (Grid 12) := box12133_14_gram55_run0Rows.map Grid.ofRows
private theorem box12133_14_gram55_run0_eq : (box12133_14_gram54_left.bind (run row12133Orientation.signs 7 0x3240421042a121303240421042a1)) = box12133_14_gram55_run0 := by decide +kernel

private theorem box12133_14_gram55_run : box12133_14_gram54_left.bind (run row12133Orientation.signs 7 0x3240421042a121303240421042a1) = box12133_14_gram55_run0 :=
  box12133_14_gram55_run0_eq

private def box12133_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram55_run0 0 0 1 8 (109985226354600) false).map Grid.toRows)
private def box12133_14_gram55_left : Option (Grid 12) := box12133_14_gram55_leftRows.map Grid.ofRows
private theorem box12133_14_gram55_left_eq : splitChild? row12133Orientation.signs box12133_14_gram55_run0 0 0 1 8 (109985226354600) false = box12133_14_gram55_left := by decide +kernel

private def box12133_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram55_run0 0 0 1 8 (109985226354600) true).map Grid.toRows)
private def box12133_14_gram55_right : Option (Grid 12) := box12133_14_gram55_rightRows.map Grid.ofRows
private theorem box12133_14_gram55_right_eq : splitChild? row12133Orientation.signs box12133_14_gram55_run0 0 0 1 8 (109985226354600) true = box12133_14_gram55_right := by decide +kernel

private def box12133_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram55_left.bind (run row12133Orientation.signs 25 0xa852a2b182402130321021ba42b8ba85a285b2a1ba81b58082404210b198ba85a285b084824342a143814081a84180312130))).map Grid.toRows)
private def box12133_14_gram56_run0 : Option (Grid 12) := box12133_14_gram56_run0Rows.map Grid.ofRows
private theorem box12133_14_gram56_run0_eq : (box12133_14_gram55_left.bind (run row12133Orientation.signs 25 0xa852a2b182402130321021ba42b8ba85a285b2a1ba81b58082404210b198ba85a285b084824342a143814081a84180312130)) = box12133_14_gram56_run0 := by decide +kernel

private theorem box12133_14_gram56_run : box12133_14_gram55_left.bind (run row12133Orientation.signs 25 0xa852a2b182402130321021ba42b8ba85a285b2a1ba81b58082404210b198ba85a285b084824342a143814081a84180312130) = box12133_14_gram56_run0 :=
  box12133_14_gram56_run0_eq

def box12133_14_gram56 : Tree 12 := .close 25 0xa852a2b182402130321021ba42b8ba85a285b2a1ba81b58082404210b198ba85a285b084824342a143814081a84180312130
private theorem box12133_14_gram56_checked : box12133_14_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram56_run (by decide +kernel)

private def box12133_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram55_right.bind (run row12133Orientation.signs 22 0xb0626032b2a12130321021baba85a2858243ba81b58032404210b198b0989084438190814081a84180312130))).map Grid.toRows)
private def box12133_14_gram57_run0 : Option (Grid 12) := box12133_14_gram57_run0Rows.map Grid.ofRows
private theorem box12133_14_gram57_run0_eq : (box12133_14_gram55_right.bind (run row12133Orientation.signs 22 0xb0626032b2a12130321021baba85a2858243ba81b58032404210b198b0989084438190814081a84180312130)) = box12133_14_gram57_run0 := by decide +kernel

private theorem box12133_14_gram57_run : box12133_14_gram55_right.bind (run row12133Orientation.signs 22 0xb0626032b2a12130321021baba85a2858243ba81b58032404210b198b0989084438190814081a84180312130) = box12133_14_gram57_run0 :=
  box12133_14_gram57_run0_eq

def box12133_14_gram57 : Tree 12 := .close 22 0xb0626032b2a12130321021baba85a2858243ba81b58032404210b198b0989084438190814081a84180312130
private theorem box12133_14_gram57_checked : box12133_14_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram57_run (by decide +kernel)

def box12133_14_gram55 : Tree 12 := .split 7 0x3240421042a121303240421042a1 1 8 (109985226354600) box12133_14_gram56 box12133_14_gram57
private theorem box12133_14_gram55_checked : box12133_14_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram55_run box12133_14_gram55_left_eq box12133_14_gram55_right_eq box12133_14_gram56_checked box12133_14_gram57_checked

private def box12133_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram54_right.bind (run row12133Orientation.signs 8 0x3240421042a121303240421042a151a4))).map Grid.toRows)
private def box12133_14_gram58_run0 : Option (Grid 12) := box12133_14_gram58_run0Rows.map Grid.ofRows
private theorem box12133_14_gram58_run0_eq : (box12133_14_gram54_right.bind (run row12133Orientation.signs 8 0x3240421042a121303240421042a151a4)) = box12133_14_gram58_run0 := by decide +kernel

private theorem box12133_14_gram58_run : box12133_14_gram54_right.bind (run row12133Orientation.signs 8 0x3240421042a121303240421042a151a4) = box12133_14_gram58_run0 :=
  box12133_14_gram58_run0_eq

private def box12133_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram58_run0 0 0 1 8 (109985226354600) false).map Grid.toRows)
private def box12133_14_gram58_left : Option (Grid 12) := box12133_14_gram58_leftRows.map Grid.ofRows
private theorem box12133_14_gram58_left_eq : splitChild? row12133Orientation.signs box12133_14_gram58_run0 0 0 1 8 (109985226354600) false = box12133_14_gram58_left := by decide +kernel

private def box12133_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram58_run0 0 0 1 8 (109985226354600) true).map Grid.toRows)
private def box12133_14_gram58_right : Option (Grid 12) := box12133_14_gram58_rightRows.map Grid.ofRows
private theorem box12133_14_gram58_right_eq : splitChild? row12133Orientation.signs box12133_14_gram58_run0 0 0 1 8 (109985226354600) true = box12133_14_gram58_right := by decide +kernel

private def box12133_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram58_left.bind (run row12133Orientation.signs 32 0xb3212130b120321021baba85a2858243b0626032b2a142a1a8402130321021baba85a285ba81a041b58082404210b398b198b0989384908442a14381a08190814081a84180312130))).map Grid.toRows)
private def box12133_14_gram59_run0 : Option (Grid 12) := box12133_14_gram59_run0Rows.map Grid.ofRows
private theorem box12133_14_gram59_run0_eq : (box12133_14_gram58_left.bind (run row12133Orientation.signs 32 0xb3212130b120321021baba85a2858243b0626032b2a142a1a8402130321021baba85a285ba81a041b58082404210b398b198b0989384908442a14381a08190814081a84180312130)) = box12133_14_gram59_run0 := by decide +kernel

private def box12133_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram59_run0.bind (run row12133Orientation.signs 4 0xb3212130b1203210))).map Grid.toRows)
private def box12133_14_gram59_run32 : Option (Grid 12) := box12133_14_gram59_run32Rows.map Grid.ofRows
private theorem box12133_14_gram59_run32_eq : (box12133_14_gram59_run0.bind (run row12133Orientation.signs 4 0xb3212130b1203210)) = box12133_14_gram59_run32 := by decide +kernel

private theorem box12133_14_gram59_run : box12133_14_gram58_left.bind (run row12133Orientation.signs 36 0xb3212130b120321021baba85a2858243b0626032b2a142a1a8402130321021baba85a285ba81a041b58082404210b398b198b0989384908442a14381a08190814081a84180312130) = box12133_14_gram59_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xb3212130b120321021baba85a2858243b0626032b2a142a1a8402130321021baba85a285ba81a041b58082404210b398b198b0989384908442a14381a08190814081a84180312130 box12133_14_gram59_run0_eq (box12133_14_gram59_run32_eq)

def box12133_14_gram59 : Tree 12 := .close 36 0xb3212130b120321021baba85a2858243b0626032b2a142a1a8402130321021baba85a285ba81a041b58082404210b398b198b0989384908442a14381a08190814081a84180312130
private theorem box12133_14_gram59_checked : box12133_14_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram59_run (by decide +kernel)

private def box12133_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram58_right.bind (run row12133Orientation.signs 32 0xb062603232b1b2a12130321021baba85a2858243b5a13240421042a5ba85213054b8b398b5a1ba813240421051b8b198b098ba85918490849381438190814081a84180312130))).map Grid.toRows)
private def box12133_14_gram60_run0 : Option (Grid 12) := box12133_14_gram60_run0Rows.map Grid.ofRows
private theorem box12133_14_gram60_run0_eq : (box12133_14_gram58_right.bind (run row12133Orientation.signs 32 0xb062603232b1b2a12130321021baba85a2858243b5a13240421042a5ba85213054b8b398b5a1ba813240421051b8b198b098ba85918490849381438190814081a84180312130)) = box12133_14_gram60_run0 := by decide +kernel

private def box12133_14_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram60_run0.bind (run row12133Orientation.signs 3 0xb062603232b1))).map Grid.toRows)
private def box12133_14_gram60_run32 : Option (Grid 12) := box12133_14_gram60_run32Rows.map Grid.ofRows
private theorem box12133_14_gram60_run32_eq : (box12133_14_gram60_run0.bind (run row12133Orientation.signs 3 0xb062603232b1)) = box12133_14_gram60_run32 := by decide +kernel

private theorem box12133_14_gram60_run : box12133_14_gram58_right.bind (run row12133Orientation.signs 35 0xb062603232b1b2a12130321021baba85a2858243b5a13240421042a5ba85213054b8b398b5a1ba813240421051b8b198b098ba85918490849381438190814081a84180312130) = box12133_14_gram60_run32 :=
  run_from_eq row12133Orientation.signs 32 3 0xb062603232b1b2a12130321021baba85a2858243b5a13240421042a5ba85213054b8b398b5a1ba813240421051b8b198b098ba85918490849381438190814081a84180312130 box12133_14_gram60_run0_eq (box12133_14_gram60_run32_eq)

def box12133_14_gram60 : Tree 12 := .close 35 0xb062603232b1b2a12130321021baba85a2858243b5a13240421042a5ba85213054b8b398b5a1ba813240421051b8b198b098ba85918490849381438190814081a84180312130
private theorem box12133_14_gram60_checked : box12133_14_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram60_run (by decide +kernel)

def box12133_14_gram58 : Tree 12 := .split 8 0x3240421042a121303240421042a151a4 1 8 (109985226354600) box12133_14_gram59 box12133_14_gram60
private theorem box12133_14_gram58_checked : box12133_14_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram58_run box12133_14_gram58_left_eq box12133_14_gram58_right_eq box12133_14_gram59_checked box12133_14_gram60_checked

def box12133_14_gram54 : Tree 12 := .split 8 0x54b8b580b0849031b498938491844381 1 10 (85200568347396) box12133_14_gram55 box12133_14_gram58
private theorem box12133_14_gram54_checked : box12133_14_gram54.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram54_run box12133_14_gram54_left_eq box12133_14_gram54_right_eq box12133_14_gram55_checked box12133_14_gram58_checked

private def box12133_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram53_right.bind (run row12133Orientation.signs 20 0xb062b240421042a560b3b2433240213054b842a5b384b084b5803240421054b8b498b08443814081))).map Grid.toRows)
private def box12133_14_gram61_run0 : Option (Grid 12) := box12133_14_gram61_run0Rows.map Grid.ofRows
private theorem box12133_14_gram61_run0_eq : (box12133_14_gram53_right.bind (run row12133Orientation.signs 20 0xb062b240421042a560b3b2433240213054b842a5b384b084b5803240421054b8b498b08443814081)) = box12133_14_gram61_run0 := by decide +kernel

private theorem box12133_14_gram61_run : box12133_14_gram53_right.bind (run row12133Orientation.signs 20 0xb062b240421042a560b3b2433240213054b842a5b384b084b5803240421054b8b498b08443814081) = box12133_14_gram61_run0 :=
  box12133_14_gram61_run0_eq

def box12133_14_gram61 : Tree 12 := .close 20 0xb062b240421042a560b3b2433240213054b842a5b384b084b5803240421054b8b498b08443814081
private theorem box12133_14_gram61_checked : box12133_14_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram61_run (by decide +kernel)

def box12133_14_gram53 : Tree 12 := .split 4 0xb580b08440818031 4 8 (47559797576208) box12133_14_gram54 box12133_14_gram61
private theorem box12133_14_gram53_checked : box12133_14_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram53_run box12133_14_gram53_left_eq box12133_14_gram53_right_eq box12133_14_gram54_checked box12133_14_gram61_checked

def box12133_14_gram45 : Tree 12 := .split 1 0x42a1 1 8 (98946982422611) box12133_14_gram46 box12133_14_gram53
private theorem box12133_14_gram45_checked : box12133_14_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram45_run box12133_14_gram45_left_eq box12133_14_gram45_right_eq box12133_14_gram46_checked box12133_14_gram53_checked

private theorem box12133_14_gram62_run : box12133_14_gram44_right.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram44_right :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram44_right

private def box12133_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram44_right 0 0 1 8 (98946982422611) false).map Grid.toRows)
private def box12133_14_gram62_left : Option (Grid 12) := box12133_14_gram62_leftRows.map Grid.ofRows
private theorem box12133_14_gram62_left_eq : splitChild? row12133Orientation.signs box12133_14_gram44_right 0 0 1 8 (98946982422611) false = box12133_14_gram62_left := by decide +kernel

private def box12133_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram44_right 0 0 1 8 (98946982422611) true).map Grid.toRows)
private def box12133_14_gram62_right : Option (Grid 12) := box12133_14_gram62_rightRows.map Grid.ofRows
private theorem box12133_14_gram62_right_eq : splitChild? row12133Orientation.signs box12133_14_gram44_right 0 0 1 8 (98946982422611) true = box12133_14_gram62_right := by decide +kernel

private def box12133_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram62_left.bind (run row12133Orientation.signs 5 0x42a0a041b19840818031))).map Grid.toRows)
private def box12133_14_gram63_run0 : Option (Grid 12) := box12133_14_gram63_run0Rows.map Grid.ofRows
private theorem box12133_14_gram63_run0_eq : (box12133_14_gram62_left.bind (run row12133Orientation.signs 5 0x42a0a041b19840818031)) = box12133_14_gram63_run0 := by decide +kernel

private theorem box12133_14_gram63_run : box12133_14_gram62_left.bind (run row12133Orientation.signs 5 0x42a0a041b19840818031) = box12133_14_gram63_run0 :=
  box12133_14_gram63_run0_eq

private def box12133_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram63_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram63_left : Option (Grid 12) := box12133_14_gram63_leftRows.map Grid.ofRows
private theorem box12133_14_gram63_left_eq : splitChild? row12133Orientation.signs box12133_14_gram63_run0 0 0 4 8 (47559797576208) false = box12133_14_gram63_left := by decide +kernel

private def box12133_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram63_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram63_right : Option (Grid 12) := box12133_14_gram63_rightRows.map Grid.ofRows
private theorem box12133_14_gram63_right_eq : splitChild? row12133Orientation.signs box12133_14_gram63_run0 0 0 4 8 (47559797576208) true = box12133_14_gram63_right := by decide +kernel

private def box12133_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram63_left.bind (run row12133Orientation.signs 5 0xb580b184b084b4984381))).map Grid.toRows)
private def box12133_14_gram64_run0 : Option (Grid 12) := box12133_14_gram64_run0Rows.map Grid.ofRows
private theorem box12133_14_gram64_run0_eq : (box12133_14_gram63_left.bind (run row12133Orientation.signs 5 0xb580b184b084b4984381)) = box12133_14_gram64_run0 := by decide +kernel

private theorem box12133_14_gram64_run : box12133_14_gram63_left.bind (run row12133Orientation.signs 5 0xb580b184b084b4984381) = box12133_14_gram64_run0 :=
  box12133_14_gram64_run0_eq

private def box12133_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram64_run0 0 0 1 10 (107769450782870) false).map Grid.toRows)
private def box12133_14_gram64_left : Option (Grid 12) := box12133_14_gram64_leftRows.map Grid.ofRows
private theorem box12133_14_gram64_left_eq : splitChild? row12133Orientation.signs box12133_14_gram64_run0 0 0 1 10 (107769450782870) false = box12133_14_gram64_left := by decide +kernel

private def box12133_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram64_run0 0 0 1 10 (107769450782870) true).map Grid.toRows)
private def box12133_14_gram64_right : Option (Grid 12) := box12133_14_gram64_rightRows.map Grid.ofRows
private theorem box12133_14_gram64_right_eq : splitChild? row12133Orientation.signs box12133_14_gram64_run0 0 0 1 10 (107769450782870) true = box12133_14_gram64_right := by decide +kernel

private def box12133_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram64_left.bind (run row12133Orientation.signs 32 0x42a132402130a28542a1824032402130a28542a1824032402130a28542a18240324021304210a285824032402130421032402130b24342a0a84032404210a841a041))).map Grid.toRows)
private def box12133_14_gram65_run0 : Option (Grid 12) := box12133_14_gram65_run0Rows.map Grid.ofRows
private theorem box12133_14_gram65_run0_eq : (box12133_14_gram64_left.bind (run row12133Orientation.signs 32 0x42a132402130a28542a1824032402130a28542a1824032402130a28542a18240324021304210a285824032402130421032402130b24342a0a84032404210a841a041)) = box12133_14_gram65_run0 := by decide +kernel

private def box12133_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram65_run0.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_14_gram65_run32 : Option (Grid 12) := box12133_14_gram65_run32Rows.map Grid.ofRows
private theorem box12133_14_gram65_run32_eq : (box12133_14_gram65_run0.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_14_gram65_run32 := by decide +kernel

private theorem box12133_14_gram65_run : box12133_14_gram64_left.bind (run row12133Orientation.signs 33 0x42a132402130a28542a1824032402130a28542a1824032402130a28542a18240324021304210a285824032402130421032402130b24342a0a84032404210a841a041) = box12133_14_gram65_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x42a132402130a28542a1824032402130a28542a1824032402130a28542a18240324021304210a285824032402130421032402130b24342a0a84032404210a841a041 box12133_14_gram65_run0_eq (box12133_14_gram65_run32_eq)

private def box12133_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram65_run32 0 0 1 8 (87908738490621) false).map Grid.toRows)
private def box12133_14_gram65_left : Option (Grid 12) := box12133_14_gram65_leftRows.map Grid.ofRows
private theorem box12133_14_gram65_left_eq : splitChild? row12133Orientation.signs box12133_14_gram65_run32 0 0 1 8 (87908738490621) false = box12133_14_gram65_left := by decide +kernel

private def box12133_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram65_run32 0 0 1 8 (87908738490621) true).map Grid.toRows)
private def box12133_14_gram65_right : Option (Grid 12) := box12133_14_gram65_rightRows.map Grid.ofRows
private theorem box12133_14_gram65_right_eq : splitChild? row12133Orientation.signs box12133_14_gram65_run32 0 0 1 8 (87908738490621) true = box12133_14_gram65_right := by decide +kernel

private def box12133_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram65_left.bind (run row12133Orientation.signs 27 0x82b992b882b442b3b432b2a192a142a1ba8121308210321021ba92b8b398b19882a5ba85a285a98493849184ba814381a84180318240))).map Grid.toRows)
private def box12133_14_gram66_run0 : Option (Grid 12) := box12133_14_gram66_run0Rows.map Grid.ofRows
private theorem box12133_14_gram66_run0_eq : (box12133_14_gram65_left.bind (run row12133Orientation.signs 27 0x82b992b882b442b3b432b2a192a142a1ba8121308210321021ba92b8b398b19882a5ba85a285a98493849184ba814381a84180318240)) = box12133_14_gram66_run0 := by decide +kernel

private theorem box12133_14_gram66_run : box12133_14_gram65_left.bind (run row12133Orientation.signs 27 0x82b992b882b442b3b432b2a192a142a1ba8121308210321021ba92b8b398b19882a5ba85a285a98493849184ba814381a84180318240) = box12133_14_gram66_run0 :=
  box12133_14_gram66_run0_eq

def box12133_14_gram66 : Tree 12 := .close 27 0x82b992b882b442b3b432b2a192a142a1ba8121308210321021ba92b8b398b19882a5ba85a285a98493849184ba814381a84180318240
private theorem box12133_14_gram66_checked : box12133_14_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram65_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram66_run (by decide +kernel)

private def box12133_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram65_right.bind (run row12133Orientation.signs 21 0x321032b421a442b3b432b2a142a12130321021bab398b198ba85a28593849184ba814381a84182402130))).map Grid.toRows)
private def box12133_14_gram67_run0 : Option (Grid 12) := box12133_14_gram67_run0Rows.map Grid.ofRows
private theorem box12133_14_gram67_run0_eq : (box12133_14_gram65_right.bind (run row12133Orientation.signs 21 0x321032b421a442b3b432b2a142a12130321021bab398b198ba85a28593849184ba814381a84182402130)) = box12133_14_gram67_run0 := by decide +kernel

private theorem box12133_14_gram67_run : box12133_14_gram65_right.bind (run row12133Orientation.signs 21 0x321032b421a442b3b432b2a142a12130321021bab398b198ba85a28593849184ba814381a84182402130) = box12133_14_gram67_run0 :=
  box12133_14_gram67_run0_eq

def box12133_14_gram67 : Tree 12 := .close 21 0x321032b421a442b3b432b2a142a12130321021bab398b198ba85a28593849184ba814381a84182402130
private theorem box12133_14_gram67_checked : box12133_14_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram67_run (by decide +kernel)

def box12133_14_gram65 : Tree 12 := .split 33 0x42a132402130a28542a1824032402130a28542a1824032402130a28542a18240324021304210a285824032402130421032402130b24342a0a84032404210a841a041 1 8 (87908738490621) box12133_14_gram66 box12133_14_gram67
private theorem box12133_14_gram65_checked : box12133_14_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram64_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram65_run box12133_14_gram65_left_eq box12133_14_gram65_right_eq box12133_14_gram66_checked box12133_14_gram67_checked

private def box12133_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram64_right.bind (run row12133Orientation.signs 6 0x213042a03240421091a4a041))).map Grid.toRows)
private def box12133_14_gram68_run0 : Option (Grid 12) := box12133_14_gram68_run0Rows.map Grid.ofRows
private theorem box12133_14_gram68_run0_eq : (box12133_14_gram64_right.bind (run row12133Orientation.signs 6 0x213042a03240421091a4a041)) = box12133_14_gram68_run0 := by decide +kernel

private theorem box12133_14_gram68_run : box12133_14_gram64_right.bind (run row12133Orientation.signs 6 0x213042a03240421091a4a041) = box12133_14_gram68_run0 :=
  box12133_14_gram68_run0_eq

private def box12133_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram68_run0 0 0 1 8 (87908738490621) false).map Grid.toRows)
private def box12133_14_gram68_left : Option (Grid 12) := box12133_14_gram68_leftRows.map Grid.ofRows
private theorem box12133_14_gram68_left_eq : splitChild? row12133Orientation.signs box12133_14_gram68_run0 0 0 1 8 (87908738490621) false = box12133_14_gram68_left := by decide +kernel

private def box12133_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram68_run0 0 0 1 8 (87908738490621) true).map Grid.toRows)
private def box12133_14_gram68_right : Option (Grid 12) := box12133_14_gram68_rightRows.map Grid.ofRows
private theorem box12133_14_gram68_right_eq : splitChild? row12133Orientation.signs box12133_14_gram68_run0 0 0 1 8 (87908738490621) true = box12133_14_gram68_right := by decide +kernel

private def box12133_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram68_left.bind (run row12133Orientation.signs 17 0xba212130321021baba85a285ba81b580a84082404210b1989184b0844081a8418031))).map Grid.toRows)
private def box12133_14_gram69_run0 : Option (Grid 12) := box12133_14_gram69_run0Rows.map Grid.ofRows
private theorem box12133_14_gram69_run0_eq : (box12133_14_gram68_left.bind (run row12133Orientation.signs 17 0xba212130321021baba85a285ba81b580a84082404210b1989184b0844081a8418031)) = box12133_14_gram69_run0 := by decide +kernel

private theorem box12133_14_gram69_run : box12133_14_gram68_left.bind (run row12133Orientation.signs 17 0xba212130321021baba85a285ba81b580a84082404210b1989184b0844081a8418031) = box12133_14_gram69_run0 :=
  box12133_14_gram69_run0_eq

def box12133_14_gram69 : Tree 12 := .close 17 0xba212130321021baba85a285ba81b580a84082404210b1989184b0844081a8418031
private theorem box12133_14_gram69_checked : box12133_14_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram69_run (by decide +kernel)

private def box12133_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram68_right.bind (run row12133Orientation.signs 26 0xa2b1ba212130b120321021baba85a285b2a1ba81b580a8408240421050a8b198ba85a2859184b084a0814081a841803182404210))).map Grid.toRows)
private def box12133_14_gram70_run0 : Option (Grid 12) := box12133_14_gram70_run0Rows.map Grid.ofRows
private theorem box12133_14_gram70_run0_eq : (box12133_14_gram68_right.bind (run row12133Orientation.signs 26 0xa2b1ba212130b120321021baba85a285b2a1ba81b580a8408240421050a8b198ba85a2859184b084a0814081a841803182404210)) = box12133_14_gram70_run0 := by decide +kernel

private theorem box12133_14_gram70_run : box12133_14_gram68_right.bind (run row12133Orientation.signs 26 0xa2b1ba212130b120321021baba85a285b2a1ba81b580a8408240421050a8b198ba85a2859184b084a0814081a841803182404210) = box12133_14_gram70_run0 :=
  box12133_14_gram70_run0_eq

def box12133_14_gram70 : Tree 12 := .close 26 0xa2b1ba212130b120321021baba85a285b2a1ba81b580a8408240421050a8b198ba85a2859184b084a0814081a841803182404210
private theorem box12133_14_gram70_checked : box12133_14_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram70_run (by decide +kernel)

def box12133_14_gram68 : Tree 12 := .split 6 0x213042a03240421091a4a041 1 8 (87908738490621) box12133_14_gram69 box12133_14_gram70
private theorem box12133_14_gram68_checked : box12133_14_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram64_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram68_run box12133_14_gram68_left_eq box12133_14_gram68_right_eq box12133_14_gram69_checked box12133_14_gram70_checked

def box12133_14_gram64 : Tree 12 := .split 5 0xb580b184b084b4984381 1 10 (107769450782870) box12133_14_gram65 box12133_14_gram68
private theorem box12133_14_gram64_checked : box12133_14_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram64_run box12133_14_gram64_left_eq box12133_14_gram64_right_eq box12133_14_gram65_checked box12133_14_gram68_checked

private def box12133_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram63_right.bind (run row12133Orientation.signs 20 0x821082a521a551a4a2b1213054b8ba85b184b580ba40a84032404210b498b084ba8143814081a841))).map Grid.toRows)
private def box12133_14_gram71_run0 : Option (Grid 12) := box12133_14_gram71_run0Rows.map Grid.ofRows
private theorem box12133_14_gram71_run0_eq : (box12133_14_gram63_right.bind (run row12133Orientation.signs 20 0x821082a521a551a4a2b1213054b8ba85b184b580ba40a84032404210b498b084ba8143814081a841)) = box12133_14_gram71_run0 := by decide +kernel

private theorem box12133_14_gram71_run : box12133_14_gram63_right.bind (run row12133Orientation.signs 20 0x821082a521a551a4a2b1213054b8ba85b184b580ba40a84032404210b498b084ba8143814081a841) = box12133_14_gram71_run0 :=
  box12133_14_gram71_run0_eq

def box12133_14_gram71 : Tree 12 := .close 20 0x821082a521a551a4a2b1213054b8ba85b184b580ba40a84032404210b498b084ba8143814081a841
private theorem box12133_14_gram71_checked : box12133_14_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram71_run (by decide +kernel)

def box12133_14_gram63 : Tree 12 := .split 5 0x42a0a041b19840818031 4 8 (47559797576208) box12133_14_gram64 box12133_14_gram71
private theorem box12133_14_gram63_checked : box12133_14_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram63_run box12133_14_gram63_left_eq box12133_14_gram63_right_eq box12133_14_gram64_checked box12133_14_gram71_checked

private def box12133_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram62_right.bind (run row12133Orientation.signs 4 0xb580b08440818031))).map Grid.toRows)
private def box12133_14_gram72_run0 : Option (Grid 12) := box12133_14_gram72_run0Rows.map Grid.ofRows
private theorem box12133_14_gram72_run0_eq : (box12133_14_gram62_right.bind (run row12133Orientation.signs 4 0xb580b08440818031)) = box12133_14_gram72_run0 := by decide +kernel

private theorem box12133_14_gram72_run : box12133_14_gram62_right.bind (run row12133Orientation.signs 4 0xb580b08440818031) = box12133_14_gram72_run0 :=
  box12133_14_gram72_run0_eq

private def box12133_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram72_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram72_left : Option (Grid 12) := box12133_14_gram72_leftRows.map Grid.ofRows
private theorem box12133_14_gram72_left_eq : splitChild? row12133Orientation.signs box12133_14_gram72_run0 0 0 4 8 (47559797576208) false = box12133_14_gram72_left := by decide +kernel

private def box12133_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram72_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram72_right : Option (Grid 12) := box12133_14_gram72_rightRows.map Grid.ofRows
private theorem box12133_14_gram72_right_eq : splitChild? row12133Orientation.signs box12133_14_gram72_run0 0 0 4 8 (47559797576208) true = box12133_14_gram72_right := by decide +kernel

private def box12133_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram72_left.bind (run row12133Orientation.signs 9 0x51a454b8b580b0849031b498938491849084))).map Grid.toRows)
private def box12133_14_gram73_run0 : Option (Grid 12) := box12133_14_gram73_run0Rows.map Grid.ofRows
private theorem box12133_14_gram73_run0_eq : (box12133_14_gram72_left.bind (run row12133Orientation.signs 9 0x51a454b8b580b0849031b498938491849084)) = box12133_14_gram73_run0 := by decide +kernel

private theorem box12133_14_gram73_run : box12133_14_gram72_left.bind (run row12133Orientation.signs 9 0x51a454b8b580b0849031b498938491849084) = box12133_14_gram73_run0 :=
  box12133_14_gram73_run0_eq

private def box12133_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram73_run0 0 0 1 10 (107769450782870) false).map Grid.toRows)
private def box12133_14_gram73_left : Option (Grid 12) := box12133_14_gram73_leftRows.map Grid.ofRows
private theorem box12133_14_gram73_left_eq : splitChild? row12133Orientation.signs box12133_14_gram73_run0 0 0 1 10 (107769450782870) false = box12133_14_gram73_left := by decide +kernel

private def box12133_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram73_run0 0 0 1 10 (107769450782870) true).map Grid.toRows)
private def box12133_14_gram73_right : Option (Grid 12) := box12133_14_gram73_rightRows.map Grid.ofRows
private theorem box12133_14_gram73_right_eq : splitChild? row12133Orientation.signs box12133_14_gram73_run0 0 0 1 10 (107769450782870) true = box12133_14_gram73_right := by decide +kernel

private def box12133_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram73_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_14_gram74_run0 : Option (Grid 12) := box12133_14_gram74_run0Rows.map Grid.ofRows
private theorem box12133_14_gram74_run0_eq : (box12133_14_gram73_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_14_gram74_run0 := by decide +kernel

private theorem box12133_14_gram74_run : box12133_14_gram73_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_14_gram74_run0 :=
  box12133_14_gram74_run0_eq

private def box12133_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram74_run0 0 0 1 8 (109985226354600) false).map Grid.toRows)
private def box12133_14_gram74_left : Option (Grid 12) := box12133_14_gram74_leftRows.map Grid.ofRows
private theorem box12133_14_gram74_left_eq : splitChild? row12133Orientation.signs box12133_14_gram74_run0 0 0 1 8 (109985226354600) false = box12133_14_gram74_left := by decide +kernel

private def box12133_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram74_run0 0 0 1 8 (109985226354600) true).map Grid.toRows)
private def box12133_14_gram74_right : Option (Grid 12) := box12133_14_gram74_rightRows.map Grid.ofRows
private theorem box12133_14_gram74_right_eq : splitChild? row12133Orientation.signs box12133_14_gram74_run0 0 0 1 8 (109985226354600) true = box12133_14_gram74_right := by decide +kernel

private def box12133_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram74_left.bind (run row12133Orientation.signs 30 0xa184a852a2b121308210321021baba85a285b5a182404210ba8542a0b580a8402130ba81a0413240421051b8b198b09882a5438190814081a8418031))).map Grid.toRows)
private def box12133_14_gram75_run0 : Option (Grid 12) := box12133_14_gram75_run0Rows.map Grid.ofRows
private theorem box12133_14_gram75_run0_eq : (box12133_14_gram74_left.bind (run row12133Orientation.signs 30 0xa184a852a2b121308210321021baba85a285b5a182404210ba8542a0b580a8402130ba81a0413240421051b8b198b09882a5438190814081a8418031)) = box12133_14_gram75_run0 := by decide +kernel

private theorem box12133_14_gram75_run : box12133_14_gram74_left.bind (run row12133Orientation.signs 30 0xa184a852a2b121308210321021baba85a285b5a182404210ba8542a0b580a8402130ba81a0413240421051b8b198b09882a5438190814081a8418031) = box12133_14_gram75_run0 :=
  box12133_14_gram75_run0_eq

def box12133_14_gram75 : Tree 12 := .close 30 0xa184a852a2b121308210321021baba85a285b5a182404210ba8542a0b580a8402130ba81a0413240421051b8b198b09882a5438190814081a8418031
private theorem box12133_14_gram75_checked : box12133_14_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram75_run (by decide +kernel)

private def box12133_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram74_right.bind (run row12133Orientation.signs 32 0xa052a2b1a0b1ba21a2b02130ba20b120321021baa2858243b052b5a1b2a1a251a2b03240421042a5ba8551a4b052b5a1a840213051a950a954b8ba85b5a1b2a1ba81a941a041a8403240421051b8b198b0985098ba85918490844381a08190814081a8418031))).map Grid.toRows)
private def box12133_14_gram76_run0 : Option (Grid 12) := box12133_14_gram76_run0Rows.map Grid.ofRows
private theorem box12133_14_gram76_run0_eq : (box12133_14_gram74_right.bind (run row12133Orientation.signs 32 0xa052a2b1a0b1ba21a2b02130ba20b120321021baa2858243b052b5a1b2a1a251a2b03240421042a5ba8551a4b052b5a1a840213051a950a954b8ba85b5a1b2a1ba81a941a041a8403240421051b8b198b0985098ba85918490844381a08190814081a8418031)) = box12133_14_gram76_run0 := by decide +kernel

private def box12133_14_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram76_run0.bind (run row12133Orientation.signs 19 0xa052a2b1a0b1ba21a2b02130ba20b120321021baa2858243b052b5a1b2a1a251a2b032404210))).map Grid.toRows)
private def box12133_14_gram76_run32 : Option (Grid 12) := box12133_14_gram76_run32Rows.map Grid.ofRows
private theorem box12133_14_gram76_run32_eq : (box12133_14_gram76_run0.bind (run row12133Orientation.signs 19 0xa052a2b1a0b1ba21a2b02130ba20b120321021baa2858243b052b5a1b2a1a251a2b032404210)) = box12133_14_gram76_run32 := by decide +kernel

private theorem box12133_14_gram76_run : box12133_14_gram74_right.bind (run row12133Orientation.signs 51 0xa052a2b1a0b1ba21a2b02130ba20b120321021baa2858243b052b5a1b2a1a251a2b03240421042a5ba8551a4b052b5a1a840213051a950a954b8ba85b5a1b2a1ba81a941a041a8403240421051b8b198b0985098ba85918490844381a08190814081a8418031) = box12133_14_gram76_run32 :=
  run_from_eq row12133Orientation.signs 32 19 0xa052a2b1a0b1ba21a2b02130ba20b120321021baa2858243b052b5a1b2a1a251a2b03240421042a5ba8551a4b052b5a1a840213051a950a954b8ba85b5a1b2a1ba81a941a041a8403240421051b8b198b0985098ba85918490844381a08190814081a8418031 box12133_14_gram76_run0_eq (box12133_14_gram76_run32_eq)

def box12133_14_gram76 : Tree 12 := .close 51 0xa052a2b1a0b1ba21a2b02130ba20b120321021baa2858243b052b5a1b2a1a251a2b03240421042a5ba8551a4b052b5a1a840213051a950a954b8ba85b5a1b2a1ba81a941a041a8403240421051b8b198b0985098ba85918490844381a08190814081a8418031
private theorem box12133_14_gram76_checked : box12133_14_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram76_run (by decide +kernel)

def box12133_14_gram74 : Tree 12 := .split 1 0x42a1 1 8 (109985226354600) box12133_14_gram75 box12133_14_gram76
private theorem box12133_14_gram74_checked : box12133_14_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram73_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram74_run box12133_14_gram74_left_eq box12133_14_gram74_right_eq box12133_14_gram75_checked box12133_14_gram76_checked

private def box12133_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram73_right.bind (run row12133Orientation.signs 13 0x42a554b8ba85b58051a9b0989081a94151b8b19891a4a841a041))).map Grid.toRows)
private def box12133_14_gram77_run0 : Option (Grid 12) := box12133_14_gram77_run0Rows.map Grid.ofRows
private theorem box12133_14_gram77_run0_eq : (box12133_14_gram73_right.bind (run row12133Orientation.signs 13 0x42a554b8ba85b58051a9b0989081a94151b8b19891a4a841a041)) = box12133_14_gram77_run0 := by decide +kernel

private theorem box12133_14_gram77_run : box12133_14_gram73_right.bind (run row12133Orientation.signs 13 0x42a554b8ba85b58051a9b0989081a94151b8b19891a4a841a041) = box12133_14_gram77_run0 :=
  box12133_14_gram77_run0_eq

private def box12133_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram77_run0 0 0 1 8 (109985226354600) false).map Grid.toRows)
private def box12133_14_gram77_left : Option (Grid 12) := box12133_14_gram77_leftRows.map Grid.ofRows
private theorem box12133_14_gram77_left_eq : splitChild? row12133Orientation.signs box12133_14_gram77_run0 0 0 1 8 (109985226354600) false = box12133_14_gram77_left := by decide +kernel

private def box12133_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram77_run0 0 0 1 8 (109985226354600) true).map Grid.toRows)
private def box12133_14_gram77_right : Option (Grid 12) := box12133_14_gram77_rightRows.map Grid.ofRows
private theorem box12133_14_gram77_right_eq : splitChild? row12133Orientation.signs box12133_14_gram77_run0 0 0 1 8 (109985226354600) true = box12133_14_gram77_right := by decide +kernel

private def box12133_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram77_left.bind (run row12133Orientation.signs 32 0xb3212130b120b210321021baa285b052b5a1b2a1a2518240213050a942a5ba8551a4ba81a041b580a8403240421050a954b851b8b398b198b0985098b5a1ba8193814381a08190814081a8418031))).map Grid.toRows)
private def box12133_14_gram78_run0 : Option (Grid 12) := box12133_14_gram78_run0Rows.map Grid.ofRows
private theorem box12133_14_gram78_run0_eq : (box12133_14_gram77_left.bind (run row12133Orientation.signs 32 0xb3212130b120b210321021baa285b052b5a1b2a1a2518240213050a942a5ba8551a4ba81a041b580a8403240421050a954b851b8b398b198b0985098b5a1ba8193814381a08190814081a8418031)) = box12133_14_gram78_run0 := by decide +kernel

private def box12133_14_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram78_run0.bind (run row12133Orientation.signs 7 0xb3212130b120b210321021baa285))).map Grid.toRows)
private def box12133_14_gram78_run32 : Option (Grid 12) := box12133_14_gram78_run32Rows.map Grid.ofRows
private theorem box12133_14_gram78_run32_eq : (box12133_14_gram78_run0.bind (run row12133Orientation.signs 7 0xb3212130b120b210321021baa285)) = box12133_14_gram78_run32 := by decide +kernel

private theorem box12133_14_gram78_run : box12133_14_gram77_left.bind (run row12133Orientation.signs 39 0xb3212130b120b210321021baa285b052b5a1b2a1a2518240213050a942a5ba8551a4ba81a041b580a8403240421050a954b851b8b398b198b0985098b5a1ba8193814381a08190814081a8418031) = box12133_14_gram78_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0xb3212130b120b210321021baa285b052b5a1b2a1a2518240213050a942a5ba8551a4ba81a041b580a8403240421050a954b851b8b398b198b0985098b5a1ba8193814381a08190814081a8418031 box12133_14_gram78_run0_eq (box12133_14_gram78_run32_eq)

def box12133_14_gram78 : Tree 12 := .close 39 0xb3212130b120b210321021baa285b052b5a1b2a1a2518240213050a942a5ba8551a4ba81a041b580a8403240421050a954b851b8b398b198b0985098b5a1ba8193814381a08190814081a8418031
private theorem box12133_14_gram78_checked : box12133_14_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram78_run (by decide +kernel)

private def box12133_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram77_right.bind (run row12133Orientation.signs 17 0x90b8b052b5a1b2a1ba8150a951b8b1985098ba859184b5a1ba81a0819081a8418031))).map Grid.toRows)
private def box12133_14_gram79_run0 : Option (Grid 12) := box12133_14_gram79_run0Rows.map Grid.ofRows
private theorem box12133_14_gram79_run0_eq : (box12133_14_gram77_right.bind (run row12133Orientation.signs 17 0x90b8b052b5a1b2a1ba8150a951b8b1985098ba859184b5a1ba81a0819081a8418031)) = box12133_14_gram79_run0 := by decide +kernel

private theorem box12133_14_gram79_run : box12133_14_gram77_right.bind (run row12133Orientation.signs 17 0x90b8b052b5a1b2a1ba8150a951b8b1985098ba859184b5a1ba81a0819081a8418031) = box12133_14_gram79_run0 :=
  box12133_14_gram79_run0_eq

def box12133_14_gram79 : Tree 12 := .close 17 0x90b8b052b5a1b2a1ba8150a951b8b1985098ba859184b5a1ba81a0819081a8418031
private theorem box12133_14_gram79_checked : box12133_14_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram79_run (by decide +kernel)

def box12133_14_gram77 : Tree 12 := .split 13 0x42a554b8ba85b58051a9b0989081a94151b8b19891a4a841a041 1 8 (109985226354600) box12133_14_gram78 box12133_14_gram79
private theorem box12133_14_gram77_checked : box12133_14_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram73_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram77_run box12133_14_gram77_left_eq box12133_14_gram77_right_eq box12133_14_gram78_checked box12133_14_gram79_checked

def box12133_14_gram73 : Tree 12 := .split 9 0x51a454b8b580b0849031b498938491849084 1 10 (107769450782870) box12133_14_gram74 box12133_14_gram77
private theorem box12133_14_gram73_checked : box12133_14_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram73_run box12133_14_gram73_left_eq box12133_14_gram73_right_eq box12133_14_gram74_checked box12133_14_gram77_checked

private def box12133_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram72_right.bind (run row12133Orientation.signs 19 0xb08440b3b062b24042a560b3b243324054b842a5b384b084b580421054b8b498b08443814081))).map Grid.toRows)
private def box12133_14_gram80_run0 : Option (Grid 12) := box12133_14_gram80_run0Rows.map Grid.ofRows
private theorem box12133_14_gram80_run0_eq : (box12133_14_gram72_right.bind (run row12133Orientation.signs 19 0xb08440b3b062b24042a560b3b243324054b842a5b384b084b580421054b8b498b08443814081)) = box12133_14_gram80_run0 := by decide +kernel

private theorem box12133_14_gram80_run : box12133_14_gram72_right.bind (run row12133Orientation.signs 19 0xb08440b3b062b24042a560b3b243324054b842a5b384b084b580421054b8b498b08443814081) = box12133_14_gram80_run0 :=
  box12133_14_gram80_run0_eq

def box12133_14_gram80 : Tree 12 := .close 19 0xb08440b3b062b24042a560b3b243324054b842a5b384b084b580421054b8b498b08443814081
private theorem box12133_14_gram80_checked : box12133_14_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram72_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram80_run (by decide +kernel)

def box12133_14_gram72 : Tree 12 := .split 4 0xb580b08440818031 4 8 (47559797576208) box12133_14_gram73 box12133_14_gram80
private theorem box12133_14_gram72_checked : box12133_14_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram62_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram72_run box12133_14_gram72_left_eq box12133_14_gram72_right_eq box12133_14_gram73_checked box12133_14_gram80_checked

def box12133_14_gram62 : Tree 12 := .split 0 0x0 1 8 (98946982422611) box12133_14_gram63 box12133_14_gram72
private theorem box12133_14_gram62_checked : box12133_14_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram62_run box12133_14_gram62_left_eq box12133_14_gram62_right_eq box12133_14_gram63_checked box12133_14_gram72_checked

def box12133_14_gram44 : Tree 12 := .split 1 0xb498 1 10 (96485009565133) box12133_14_gram45 box12133_14_gram62
theorem box12133_14_gram44_checked : box12133_14_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram44_run box12133_14_gram44_left_eq box12133_14_gram44_right_eq box12133_14_gram45_checked box12133_14_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
