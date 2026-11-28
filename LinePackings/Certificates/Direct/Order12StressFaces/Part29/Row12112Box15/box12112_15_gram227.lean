module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram175_right.bind (run row12112Orientation.signs 4 0x9271728372632130))).map Grid.toRows)
private def box12112_15_gram227_run0 : Option (Grid 12) := box12112_15_gram227_run0Rows.map Grid.ofRows
private theorem box12112_15_gram227_run0_eq : (box12112_15_gram175_right.bind (run row12112Orientation.signs 4 0x9271728372632130)) = box12112_15_gram227_run0 := by decide +kernel

private theorem box12112_15_gram227_run : box12112_15_gram175_right.bind (run row12112Orientation.signs 4 0x9271728372632130) = box12112_15_gram227_run0 :=
  box12112_15_gram227_run0_eq

private def box12112_15_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram227_run0 0 0 3 6 (-8386604537509) false).map Grid.toRows)
private def box12112_15_gram227_left : Option (Grid 12) := box12112_15_gram227_leftRows.map Grid.ofRows
private theorem box12112_15_gram227_left_eq : splitChild? row12112Orientation.signs box12112_15_gram227_run0 0 0 3 6 (-8386604537509) false = box12112_15_gram227_left := by decide +kernel

private def box12112_15_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram227_run0 0 0 3 6 (-8386604537509) true).map Grid.toRows)
private def box12112_15_gram227_right : Option (Grid 12) := box12112_15_gram227_rightRows.map Grid.ofRows
private theorem box12112_15_gram227_right_eq : splitChild? row12112Orientation.signs box12112_15_gram227_run0 0 0 3 6 (-8386604537509) true = box12112_15_gram227_right := by decide +kernel

private def box12112_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram227_left.bind (run row12112Orientation.signs 7 0x51325120b2635063936265326032))).map Grid.toRows)
private def box12112_15_gram228_run0 : Option (Grid 12) := box12112_15_gram228_run0Rows.map Grid.ofRows
private theorem box12112_15_gram228_run0_eq : (box12112_15_gram227_left.bind (run row12112Orientation.signs 7 0x51325120b2635063936265326032)) = box12112_15_gram228_run0 := by decide +kernel

private theorem box12112_15_gram228_run : box12112_15_gram227_left.bind (run row12112Orientation.signs 7 0x51325120b2635063936265326032) = box12112_15_gram228_run0 :=
  box12112_15_gram228_run0_eq

private def box12112_15_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram228_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram228_left : Option (Grid 12) := box12112_15_gram228_leftRows.map Grid.ofRows
private theorem box12112_15_gram228_left_eq : splitChild? row12112Orientation.signs box12112_15_gram228_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram228_left := by decide +kernel

private def box12112_15_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram228_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram228_right : Option (Grid 12) := box12112_15_gram228_rightRows.map Grid.ofRows
private theorem box12112_15_gram228_right_eq : splitChild? row12112Orientation.signs box12112_15_gram228_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram228_right := by decide +kernel

private def box12112_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram228_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132))).map Grid.toRows)
private def box12112_15_gram229_run0 : Option (Grid 12) := box12112_15_gram229_run0Rows.map Grid.ofRows
private theorem box12112_15_gram229_run0_eq : (box12112_15_gram228_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132)) = box12112_15_gram229_run0 := by decide +kernel

private theorem box12112_15_gram229_run : box12112_15_gram228_left.bind (run row12112Orientation.signs 7 0x7285752172857521728391838132) = box12112_15_gram229_run0 :=
  box12112_15_gram229_run0_eq

private def box12112_15_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram229_run0 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram229_left : Option (Grid 12) := box12112_15_gram229_leftRows.map Grid.ofRows
private theorem box12112_15_gram229_left_eq : splitChild? row12112Orientation.signs box12112_15_gram229_run0 0 0 2 3 (63717362443012) false = box12112_15_gram229_left := by decide +kernel

private def box12112_15_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram229_run0 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram229_right : Option (Grid 12) := box12112_15_gram229_rightRows.map Grid.ofRows
private theorem box12112_15_gram229_right_eq : splitChild? row12112Orientation.signs box12112_15_gram229_run0 0 0 2 3 (63717362443012) true = box12112_15_gram229_right := by decide +kernel

private def box12112_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram229_left.bind (run row12112Orientation.signs 26 0x80969065869295825082805286329071829670329271728572839183718393629062815286327532653281325132603250322130))).map Grid.toRows)
private def box12112_15_gram230_run0 : Option (Grid 12) := box12112_15_gram230_run0Rows.map Grid.ofRows
private theorem box12112_15_gram230_run0_eq : (box12112_15_gram229_left.bind (run row12112Orientation.signs 26 0x80969065869295825082805286329071829670329271728572839183718393629062815286327532653281325132603250322130)) = box12112_15_gram230_run0 := by decide +kernel

private theorem box12112_15_gram230_run : box12112_15_gram229_left.bind (run row12112Orientation.signs 26 0x80969065869295825082805286329071829670329271728572839183718393629062815286327532653281325132603250322130) = box12112_15_gram230_run0 :=
  box12112_15_gram230_run0_eq

def box12112_15_gram230 : Tree 12 := .close 26 0x80969065869295825082805286329071829670329271728572839183718393629062815286327532653281325132603250322130
private theorem box12112_15_gram230_checked : box12112_15_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram229_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram230_run (by decide +kernel)

private def box12112_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram229_right.bind (run row12112Orientation.signs 11 0x92769285768372839563938295628632653292712130))).map Grid.toRows)
private def box12112_15_gram231_run0 : Option (Grid 12) := box12112_15_gram231_run0Rows.map Grid.ofRows
private theorem box12112_15_gram231_run0_eq : (box12112_15_gram229_right.bind (run row12112Orientation.signs 11 0x92769285768372839563938295628632653292712130)) = box12112_15_gram231_run0 := by decide +kernel

private theorem box12112_15_gram231_run : box12112_15_gram229_right.bind (run row12112Orientation.signs 11 0x92769285768372839563938295628632653292712130) = box12112_15_gram231_run0 :=
  box12112_15_gram231_run0_eq

def box12112_15_gram231 : Tree 12 := .close 11 0x92769285768372839563938295628632653292712130
private theorem box12112_15_gram231_checked : box12112_15_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram229_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram231_run (by decide +kernel)

def box12112_15_gram229 : Tree 12 := .split 7 0x7285752172857521728391838132 2 3 (63717362443012) box12112_15_gram230 box12112_15_gram231
private theorem box12112_15_gram229_checked : box12112_15_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram228_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram229_run box12112_15_gram229_left_eq box12112_15_gram229_right_eq box12112_15_gram230_checked box12112_15_gram231_checked

private theorem box12112_15_gram232_run : box12112_15_gram228_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram228_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram228_right

private def box12112_15_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram228_right 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram232_left : Option (Grid 12) := box12112_15_gram232_leftRows.map Grid.ofRows
private theorem box12112_15_gram232_left_eq : splitChild? row12112Orientation.signs box12112_15_gram228_right 0 0 2 3 (63717362443012) false = box12112_15_gram232_left := by decide +kernel

private def box12112_15_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram228_right 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram232_right : Option (Grid 12) := box12112_15_gram232_rightRows.map Grid.ofRows
private theorem box12112_15_gram232_right_eq : splitChild? row12112Orientation.signs box12112_15_gram228_right 0 0 2 3 (63717362443012) true = box12112_15_gram232_right := by decide +kernel

private def box12112_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram232_left.bind (run row12112Orientation.signs 7 0x7521865281526532513250322130))).map Grid.toRows)
private def box12112_15_gram233_run0 : Option (Grid 12) := box12112_15_gram233_run0Rows.map Grid.ofRows
private theorem box12112_15_gram233_run0_eq : (box12112_15_gram232_left.bind (run row12112Orientation.signs 7 0x7521865281526532513250322130)) = box12112_15_gram233_run0 := by decide +kernel

private theorem box12112_15_gram233_run : box12112_15_gram232_left.bind (run row12112Orientation.signs 7 0x7521865281526532513250322130) = box12112_15_gram233_run0 :=
  box12112_15_gram233_run0_eq

private def box12112_15_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram233_run0 0 0 3 6 (-20338269811481) false).map Grid.toRows)
private def box12112_15_gram233_left : Option (Grid 12) := box12112_15_gram233_leftRows.map Grid.ofRows
private theorem box12112_15_gram233_left_eq : splitChild? row12112Orientation.signs box12112_15_gram233_run0 0 0 3 6 (-20338269811481) false = box12112_15_gram233_left := by decide +kernel

private def box12112_15_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram233_run0 0 0 3 6 (-20338269811481) true).map Grid.toRows)
private def box12112_15_gram233_right : Option (Grid 12) := box12112_15_gram233_rightRows.map Grid.ofRows
private theorem box12112_15_gram233_right_eq : splitChild? row12112Orientation.signs box12112_15_gram233_run0 0 0 3 6 (-20338269811481) true = box12112_15_gram233_right := by decide +kernel

private def box12112_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram233_left.bind (run row12112Orientation.signs 6 0x726393629062653261326032))).map Grid.toRows)
private def box12112_15_gram234_run0 : Option (Grid 12) := box12112_15_gram234_run0Rows.map Grid.ofRows
private theorem box12112_15_gram234_run0_eq : (box12112_15_gram233_left.bind (run row12112Orientation.signs 6 0x726393629062653261326032)) = box12112_15_gram234_run0 := by decide +kernel

private theorem box12112_15_gram234_run : box12112_15_gram233_left.bind (run row12112Orientation.signs 6 0x726393629062653261326032) = box12112_15_gram234_run0 :=
  box12112_15_gram234_run0_eq

private def box12112_15_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram234_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram234_left : Option (Grid 12) := box12112_15_gram234_leftRows.map Grid.ofRows
private theorem box12112_15_gram234_left_eq : splitChild? row12112Orientation.signs box12112_15_gram234_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram234_left := by decide +kernel

private def box12112_15_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram234_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram234_right : Option (Grid 12) := box12112_15_gram234_rightRows.map Grid.ofRows
private theorem box12112_15_gram234_right_eq : splitChild? row12112Orientation.signs box12112_15_gram234_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram234_right := by decide +kernel

private def box12112_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram234_left.bind (run row12112Orientation.signs 32 0x81969186863286906198829692869086906581638063958265829271869092869065867376327132907172839582713292717285706375217683728391835082805286328132))).map Grid.toRows)
private def box12112_15_gram235_run0 : Option (Grid 12) := box12112_15_gram235_run0Rows.map Grid.ofRows
private theorem box12112_15_gram235_run0_eq : (box12112_15_gram234_left.bind (run row12112Orientation.signs 32 0x81969186863286906198829692869086906581638063958265829271869092869065867376327132907172839582713292717285706375217683728391835082805286328132)) = box12112_15_gram235_run0 := by decide +kernel

private def box12112_15_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram235_run0.bind (run row12112Orientation.signs 3 0x819691868632))).map Grid.toRows)
private def box12112_15_gram235_run32 : Option (Grid 12) := box12112_15_gram235_run32Rows.map Grid.ofRows
private theorem box12112_15_gram235_run32_eq : (box12112_15_gram235_run0.bind (run row12112Orientation.signs 3 0x819691868632)) = box12112_15_gram235_run32 := by decide +kernel

private theorem box12112_15_gram235_run : box12112_15_gram234_left.bind (run row12112Orientation.signs 35 0x81969186863286906198829692869086906581638063958265829271869092869065867376327132907172839582713292717285706375217683728391835082805286328132) = box12112_15_gram235_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x81969186863286906198829692869086906581638063958265829271869092869065867376327132907172839582713292717285706375217683728391835082805286328132 box12112_15_gram235_run0_eq (box12112_15_gram235_run32_eq)

def box12112_15_gram235 : Tree 12 := .close 35 0x81969186863286906198829692869086906581638063958265829271869092869065867376327132907172839582713292717285706375217683728391835082805286328132
private theorem box12112_15_gram235_checked : box12112_15_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram234_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram235_run (by decide +kernel)

private def box12112_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram234_right.bind (run row12112Orientation.signs 31 0xb194b983b873b863b372b172b9629362713272b1b2719271b321b1a5a194b563b2639182b372b17271329286b276b1657683728365825382518286328132))).map Grid.toRows)
private def box12112_15_gram236_run0 : Option (Grid 12) := box12112_15_gram236_run0Rows.map Grid.ofRows
private theorem box12112_15_gram236_run0_eq : (box12112_15_gram234_right.bind (run row12112Orientation.signs 31 0xb194b983b873b863b372b172b9629362713272b1b2719271b321b1a5a194b563b2639182b372b17271329286b276b1657683728365825382518286328132)) = box12112_15_gram236_run0 := by decide +kernel

private theorem box12112_15_gram236_run : box12112_15_gram234_right.bind (run row12112Orientation.signs 31 0xb194b983b873b863b372b172b9629362713272b1b2719271b321b1a5a194b563b2639182b372b17271329286b276b1657683728365825382518286328132) = box12112_15_gram236_run0 :=
  box12112_15_gram236_run0_eq

def box12112_15_gram236 : Tree 12 := .close 31 0xb194b983b873b863b372b172b9629362713272b1b2719271b321b1a5a194b563b2639182b372b17271329286b276b1657683728365825382518286328132
private theorem box12112_15_gram236_checked : box12112_15_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram234_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram236_run (by decide +kernel)

def box12112_15_gram234 : Tree 12 := .split 6 0x726393629062653261326032 2 8 (-125781897624852) box12112_15_gram235 box12112_15_gram236
private theorem box12112_15_gram234_checked : box12112_15_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram233_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram234_run box12112_15_gram234_left_eq box12112_15_gram234_right_eq box12112_15_gram235_checked box12112_15_gram236_checked

private def box12112_15_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram233_right.bind (run row12112Orientation.signs 7 0x7285936290628652653261326032))).map Grid.toRows)
private def box12112_15_gram237_run0 : Option (Grid 12) := box12112_15_gram237_run0Rows.map Grid.ofRows
private theorem box12112_15_gram237_run0_eq : (box12112_15_gram233_right.bind (run row12112Orientation.signs 7 0x7285936290628652653261326032)) = box12112_15_gram237_run0 := by decide +kernel

private theorem box12112_15_gram237_run : box12112_15_gram233_right.bind (run row12112Orientation.signs 7 0x7285936290628652653261326032) = box12112_15_gram237_run0 :=
  box12112_15_gram237_run0_eq

private def box12112_15_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram237_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram237_left : Option (Grid 12) := box12112_15_gram237_leftRows.map Grid.ofRows
private theorem box12112_15_gram237_left_eq : splitChild? row12112Orientation.signs box12112_15_gram237_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram237_left := by decide +kernel

private def box12112_15_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram237_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram237_right : Option (Grid 12) := box12112_15_gram237_rightRows.map Grid.ofRows
private theorem box12112_15_gram237_right_eq : splitChild? row12112Orientation.signs box12112_15_gram237_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram237_right := by decide +kernel

private def box12112_15_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram237_left.bind (run row12112Orientation.signs 32 0x864186908490619881969086918381638063936284918690928681939183806393629062927190718690928680637132703286907283907172857063752176837283918371838152805286328132))).map Grid.toRows)
private def box12112_15_gram238_run0 : Option (Grid 12) := box12112_15_gram238_run0Rows.map Grid.ofRows
private theorem box12112_15_gram238_run0_eq : (box12112_15_gram237_left.bind (run row12112Orientation.signs 32 0x864186908490619881969086918381638063936284918690928681939183806393629062927190718690928680637132703286907283907172857063752176837283918371838152805286328132)) = box12112_15_gram238_run0 := by decide +kernel

private def box12112_15_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram238_run0.bind (run row12112Orientation.signs 7 0x8641869084906198819690869183))).map Grid.toRows)
private def box12112_15_gram238_run32 : Option (Grid 12) := box12112_15_gram238_run32Rows.map Grid.ofRows
private theorem box12112_15_gram238_run32_eq : (box12112_15_gram238_run0.bind (run row12112Orientation.signs 7 0x8641869084906198819690869183)) = box12112_15_gram238_run32 := by decide +kernel

private theorem box12112_15_gram238_run : box12112_15_gram237_left.bind (run row12112Orientation.signs 39 0x864186908490619881969086918381638063936284918690928681939183806393629062927190718690928680637132703286907283907172857063752176837283918371838152805286328132) = box12112_15_gram238_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x864186908490619881969086918381638063936284918690928681939183806393629062927190718690928680637132703286907283907172857063752176837283918371838152805286328132 box12112_15_gram238_run0_eq (box12112_15_gram238_run32_eq)

def box12112_15_gram238 : Tree 12 := .close 39 0x864186908490619881969086918381638063936284918690928681939183806393629062927190718690928680637132703286907283907172857063752176837283918371838152805286328132
private theorem box12112_15_gram238_checked : box12112_15_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram237_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram238_run (by decide +kernel)

private def box12112_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram237_right.bind (run row12112Orientation.signs 23 0x72b12130321021b7b1a5a1949183b563b263b37293626532713292719286b276b165768372835382518286328132))).map Grid.toRows)
private def box12112_15_gram239_run0 : Option (Grid 12) := box12112_15_gram239_run0Rows.map Grid.ofRows
private theorem box12112_15_gram239_run0_eq : (box12112_15_gram237_right.bind (run row12112Orientation.signs 23 0x72b12130321021b7b1a5a1949183b563b263b37293626532713292719286b276b165768372835382518286328132)) = box12112_15_gram239_run0 := by decide +kernel

private theorem box12112_15_gram239_run : box12112_15_gram237_right.bind (run row12112Orientation.signs 23 0x72b12130321021b7b1a5a1949183b563b263b37293626532713292719286b276b165768372835382518286328132) = box12112_15_gram239_run0 :=
  box12112_15_gram239_run0_eq

def box12112_15_gram239 : Tree 12 := .close 23 0x72b12130321021b7b1a5a1949183b563b263b37293626532713292719286b276b165768372835382518286328132
private theorem box12112_15_gram239_checked : box12112_15_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram237_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram239_run (by decide +kernel)

def box12112_15_gram237 : Tree 12 := .split 7 0x7285936290628652653261326032 2 8 (-125781897624852) box12112_15_gram238 box12112_15_gram239
private theorem box12112_15_gram237_checked : box12112_15_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram233_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram237_run box12112_15_gram237_left_eq box12112_15_gram237_right_eq box12112_15_gram238_checked box12112_15_gram239_checked

def box12112_15_gram233 : Tree 12 := .split 7 0x7521865281526532513250322130 3 6 (-20338269811481) box12112_15_gram234 box12112_15_gram237
private theorem box12112_15_gram233_checked : box12112_15_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram232_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram233_run box12112_15_gram233_left_eq box12112_15_gram233_right_eq box12112_15_gram234_checked box12112_15_gram237_checked

private def box12112_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram232_right.bind (run row12112Orientation.signs 10 0x9271768372839183718372638152863281322130))).map Grid.toRows)
private def box12112_15_gram240_run0 : Option (Grid 12) := box12112_15_gram240_run0Rows.map Grid.ofRows
private theorem box12112_15_gram240_run0_eq : (box12112_15_gram232_right.bind (run row12112Orientation.signs 10 0x9271768372839183718372638152863281322130)) = box12112_15_gram240_run0 := by decide +kernel

private theorem box12112_15_gram240_run : box12112_15_gram232_right.bind (run row12112Orientation.signs 10 0x9271768372839183718372638152863281322130) = box12112_15_gram240_run0 :=
  box12112_15_gram240_run0_eq

private def box12112_15_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram240_run0 0 0 3 6 (-20338269811481) false).map Grid.toRows)
private def box12112_15_gram240_left : Option (Grid 12) := box12112_15_gram240_leftRows.map Grid.ofRows
private theorem box12112_15_gram240_left_eq : splitChild? row12112Orientation.signs box12112_15_gram240_run0 0 0 3 6 (-20338269811481) false = box12112_15_gram240_left := by decide +kernel

private def box12112_15_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram240_run0 0 0 3 6 (-20338269811481) true).map Grid.toRows)
private def box12112_15_gram240_right : Option (Grid 12) := box12112_15_gram240_rightRows.map Grid.ofRows
private theorem box12112_15_gram240_right_eq : splitChild? row12112Orientation.signs box12112_15_gram240_run0 0 0 3 6 (-20338269811481) true = box12112_15_gram240_right := by decide +kernel

private def box12112_15_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram240_left.bind (run row12112Orientation.signs 9 0x928692859562865265988296956286326532))).map Grid.toRows)
private def box12112_15_gram241_run0 : Option (Grid 12) := box12112_15_gram241_run0Rows.map Grid.ofRows
private theorem box12112_15_gram241_run0_eq : (box12112_15_gram240_left.bind (run row12112Orientation.signs 9 0x928692859562865265988296956286326532)) = box12112_15_gram241_run0 := by decide +kernel

private theorem box12112_15_gram241_run : box12112_15_gram240_left.bind (run row12112Orientation.signs 9 0x928692859562865265988296956286326532) = box12112_15_gram241_run0 :=
  box12112_15_gram241_run0_eq

def box12112_15_gram241 : Tree 12 := .close 9 0x928692859562865265988296956286326532
private theorem box12112_15_gram241_checked : box12112_15_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram240_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram241_run (by decide +kernel)

private def box12112_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram240_right.bind (run row12112Orientation.signs 23 0x61988196816386929172927161989286718381638690867390717690706390719031768391837063936261326032))).map Grid.toRows)
private def box12112_15_gram242_run0 : Option (Grid 12) := box12112_15_gram242_run0Rows.map Grid.ofRows
private theorem box12112_15_gram242_run0_eq : (box12112_15_gram240_right.bind (run row12112Orientation.signs 23 0x61988196816386929172927161989286718381638690867390717690706390719031768391837063936261326032)) = box12112_15_gram242_run0 := by decide +kernel

private theorem box12112_15_gram242_run : box12112_15_gram240_right.bind (run row12112Orientation.signs 23 0x61988196816386929172927161989286718381638690867390717690706390719031768391837063936261326032) = box12112_15_gram242_run0 :=
  box12112_15_gram242_run0_eq

def box12112_15_gram242 : Tree 12 := .close 23 0x61988196816386929172927161989286718381638690867390717690706390719031768391837063936261326032
private theorem box12112_15_gram242_checked : box12112_15_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram240_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram242_run (by decide +kernel)

def box12112_15_gram240 : Tree 12 := .split 10 0x9271768372839183718372638152863281322130 3 6 (-20338269811481) box12112_15_gram241 box12112_15_gram242
private theorem box12112_15_gram240_checked : box12112_15_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram232_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram240_run box12112_15_gram240_left_eq box12112_15_gram240_right_eq box12112_15_gram241_checked box12112_15_gram242_checked

def box12112_15_gram232 : Tree 12 := .split 0 0x0 2 3 (63717362443012) box12112_15_gram233 box12112_15_gram240
private theorem box12112_15_gram232_checked : box12112_15_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram228_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram232_run box12112_15_gram232_left_eq box12112_15_gram232_right_eq box12112_15_gram233_checked box12112_15_gram240_checked

def box12112_15_gram228 : Tree 12 := .split 7 0x51325120b2635063936265326032 2 8 (-137347822306155) box12112_15_gram229 box12112_15_gram232
private theorem box12112_15_gram228_checked : box12112_15_gram228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram227_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram228_run box12112_15_gram228_left_eq box12112_15_gram228_right_eq box12112_15_gram229_checked box12112_15_gram232_checked

private def box12112_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram227_right.bind (run row12112Orientation.signs 6 0x867350635162653261326032))).map Grid.toRows)
private def box12112_15_gram243_run0 : Option (Grid 12) := box12112_15_gram243_run0Rows.map Grid.ofRows
private theorem box12112_15_gram243_run0_eq : (box12112_15_gram227_right.bind (run row12112Orientation.signs 6 0x867350635162653261326032)) = box12112_15_gram243_run0 := by decide +kernel

private theorem box12112_15_gram243_run : box12112_15_gram227_right.bind (run row12112Orientation.signs 6 0x867350635162653261326032) = box12112_15_gram243_run0 :=
  box12112_15_gram243_run0_eq

private def box12112_15_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram243_run0 0 0 2 8 (-137347822306155) false).map Grid.toRows)
private def box12112_15_gram243_left : Option (Grid 12) := box12112_15_gram243_leftRows.map Grid.ofRows
private theorem box12112_15_gram243_left_eq : splitChild? row12112Orientation.signs box12112_15_gram243_run0 0 0 2 8 (-137347822306155) false = box12112_15_gram243_left := by decide +kernel

private def box12112_15_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram243_run0 0 0 2 8 (-137347822306155) true).map Grid.toRows)
private def box12112_15_gram243_right : Option (Grid 12) := box12112_15_gram243_rightRows.map Grid.ofRows
private theorem box12112_15_gram243_right_eq : splitChild? row12112Orientation.signs box12112_15_gram243_run0 0 0 2 8 (-137347822306155) true = box12112_15_gram243_right := by decide +kernel

private theorem box12112_15_gram244_run : box12112_15_gram243_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram243_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram243_left

private def box12112_15_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram243_left 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram244_left : Option (Grid 12) := box12112_15_gram244_leftRows.map Grid.ofRows
private theorem box12112_15_gram244_left_eq : splitChild? row12112Orientation.signs box12112_15_gram243_left 0 0 2 3 (63717362443012) false = box12112_15_gram244_left := by decide +kernel

private def box12112_15_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram243_left 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram244_right : Option (Grid 12) := box12112_15_gram244_rightRows.map Grid.ofRows
private theorem box12112_15_gram244_right_eq : splitChild? row12112Orientation.signs box12112_15_gram243_left 0 0 2 3 (63717362443012) true = box12112_15_gram244_right := by decide +kernel

private def box12112_15_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram244_left.bind (run row12112Orientation.signs 20 0x71329271907172857032752172857521728391837183936290628152805286328132513250322130))).map Grid.toRows)
private def box12112_15_gram245_run0 : Option (Grid 12) := box12112_15_gram245_run0Rows.map Grid.ofRows
private theorem box12112_15_gram245_run0_eq : (box12112_15_gram244_left.bind (run row12112Orientation.signs 20 0x71329271907172857032752172857521728391837183936290628152805286328132513250322130)) = box12112_15_gram245_run0 := by decide +kernel

private theorem box12112_15_gram245_run : box12112_15_gram244_left.bind (run row12112Orientation.signs 20 0x71329271907172857032752172857521728391837183936290628152805286328132513250322130) = box12112_15_gram245_run0 :=
  box12112_15_gram245_run0_eq

private def box12112_15_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram245_run0 0 0 3 6 (3565060736462) false).map Grid.toRows)
private def box12112_15_gram245_left : Option (Grid 12) := box12112_15_gram245_leftRows.map Grid.ofRows
private theorem box12112_15_gram245_left_eq : splitChild? row12112Orientation.signs box12112_15_gram245_run0 0 0 3 6 (3565060736462) false = box12112_15_gram245_left := by decide +kernel

private def box12112_15_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram245_run0 0 0 3 6 (3565060736462) true).map Grid.toRows)
private def box12112_15_gram245_right : Option (Grid 12) := box12112_15_gram245_rightRows.map Grid.ofRows
private theorem box12112_15_gram245_right_eq : splitChild? row12112Orientation.signs box12112_15_gram245_run0 0 0 3 6 (3565060736462) true = box12112_15_gram245_right := by decide +kernel

private def box12112_15_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram245_left.bind (run row12112Orientation.signs 9 0x619881969186816386909062863261326032))).map Grid.toRows)
private def box12112_15_gram246_run0 : Option (Grid 12) := box12112_15_gram246_run0Rows.map Grid.ofRows
private theorem box12112_15_gram246_run0_eq : (box12112_15_gram245_left.bind (run row12112Orientation.signs 9 0x619881969186816386909062863261326032)) = box12112_15_gram246_run0 := by decide +kernel

private theorem box12112_15_gram246_run : box12112_15_gram245_left.bind (run row12112Orientation.signs 9 0x619881969186816386909062863261326032) = box12112_15_gram246_run0 :=
  box12112_15_gram246_run0_eq

def box12112_15_gram246 : Tree 12 := .close 9 0x619881969186816386909062863261326032
private theorem box12112_15_gram246_checked : box12112_15_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram245_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram246_run (by decide +kernel)

private def box12112_15_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram245_right.bind (run row12112Orientation.signs 30 0x864186908490619881969086819391838063936284919071403186909286718381637063439190718690768391838673706393629062763261326032))).map Grid.toRows)
private def box12112_15_gram247_run0 : Option (Grid 12) := box12112_15_gram247_run0Rows.map Grid.ofRows
private theorem box12112_15_gram247_run0_eq : (box12112_15_gram245_right.bind (run row12112Orientation.signs 30 0x864186908490619881969086819391838063936284919071403186909286718381637063439190718690768391838673706393629062763261326032)) = box12112_15_gram247_run0 := by decide +kernel

private theorem box12112_15_gram247_run : box12112_15_gram245_right.bind (run row12112Orientation.signs 30 0x864186908490619881969086819391838063936284919071403186909286718381637063439190718690768391838673706393629062763261326032) = box12112_15_gram247_run0 :=
  box12112_15_gram247_run0_eq

def box12112_15_gram247 : Tree 12 := .close 30 0x864186908490619881969086819391838063936284919071403186909286718381637063439190718690768391838673706393629062763261326032
private theorem box12112_15_gram247_checked : box12112_15_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram245_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram247_run (by decide +kernel)

def box12112_15_gram245 : Tree 12 := .split 20 0x71329271907172857032752172857521728391837183936290628152805286328132513250322130 3 6 (3565060736462) box12112_15_gram246 box12112_15_gram247
private theorem box12112_15_gram245_checked : box12112_15_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram244_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram245_run box12112_15_gram245_left_eq box12112_15_gram245_right_eq box12112_15_gram246_checked box12112_15_gram247_checked

private def box12112_15_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram244_right.bind (run row12112Orientation.signs 9 0x819691839362815286328132613251322130))).map Grid.toRows)
private def box12112_15_gram248_run0 : Option (Grid 12) := box12112_15_gram248_run0Rows.map Grid.ofRows
private theorem box12112_15_gram248_run0_eq : (box12112_15_gram244_right.bind (run row12112Orientation.signs 9 0x819691839362815286328132613251322130)) = box12112_15_gram248_run0 := by decide +kernel

private theorem box12112_15_gram248_run : box12112_15_gram244_right.bind (run row12112Orientation.signs 9 0x819691839362815286328132613251322130) = box12112_15_gram248_run0 :=
  box12112_15_gram248_run0_eq

def box12112_15_gram248 : Tree 12 := .close 9 0x819691839362815286328132613251322130
private theorem box12112_15_gram248_checked : box12112_15_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram244_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram248_run (by decide +kernel)

def box12112_15_gram244 : Tree 12 := .split 0 0x0 2 3 (63717362443012) box12112_15_gram245 box12112_15_gram248
private theorem box12112_15_gram244_checked : box12112_15_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram243_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram244_run box12112_15_gram244_left_eq box12112_15_gram244_right_eq box12112_15_gram245_checked box12112_15_gram248_checked

private theorem box12112_15_gram249_run : box12112_15_gram243_right.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram243_right :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram243_right

private def box12112_15_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram243_right 0 0 2 3 (63717362443012) false).map Grid.toRows)
private def box12112_15_gram249_left : Option (Grid 12) := box12112_15_gram249_leftRows.map Grid.ofRows
private theorem box12112_15_gram249_left_eq : splitChild? row12112Orientation.signs box12112_15_gram243_right 0 0 2 3 (63717362443012) false = box12112_15_gram249_left := by decide +kernel

private def box12112_15_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram243_right 0 0 2 3 (63717362443012) true).map Grid.toRows)
private def box12112_15_gram249_right : Option (Grid 12) := box12112_15_gram249_rightRows.map Grid.ofRows
private theorem box12112_15_gram249_right_eq : splitChild? row12112Orientation.signs box12112_15_gram243_right 0 0 2 3 (63717362443012) true = box12112_15_gram249_right := by decide +kernel

private def box12112_15_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram249_left.bind (run row12112Orientation.signs 8 0x75218652815265325132503292712130))).map Grid.toRows)
private def box12112_15_gram250_run0 : Option (Grid 12) := box12112_15_gram250_run0Rows.map Grid.ofRows
private theorem box12112_15_gram250_run0_eq : (box12112_15_gram249_left.bind (run row12112Orientation.signs 8 0x75218652815265325132503292712130)) = box12112_15_gram250_run0 := by decide +kernel

private theorem box12112_15_gram250_run : box12112_15_gram249_left.bind (run row12112Orientation.signs 8 0x75218652815265325132503292712130) = box12112_15_gram250_run0 :=
  box12112_15_gram250_run0_eq

private def box12112_15_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram250_run0 0 0 3 6 (3565060736462) false).map Grid.toRows)
private def box12112_15_gram250_left : Option (Grid 12) := box12112_15_gram250_leftRows.map Grid.ofRows
private theorem box12112_15_gram250_left_eq : splitChild? row12112Orientation.signs box12112_15_gram250_run0 0 0 3 6 (3565060736462) false = box12112_15_gram250_left := by decide +kernel

private def box12112_15_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram250_run0 0 0 3 6 (3565060736462) true).map Grid.toRows)
private def box12112_15_gram250_right : Option (Grid 12) := box12112_15_gram250_rightRows.map Grid.ofRows
private theorem box12112_15_gram250_right_eq : splitChild? row12112Orientation.signs box12112_15_gram250_run0 0 0 3 6 (3565060736462) true = box12112_15_gram250_right := by decide +kernel

private def box12112_15_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram250_left.bind (run row12112Orientation.signs 7 0x7285b0639362b162906265326032))).map Grid.toRows)
private def box12112_15_gram251_run0 : Option (Grid 12) := box12112_15_gram251_run0Rows.map Grid.ofRows
private theorem box12112_15_gram251_run0_eq : (box12112_15_gram250_left.bind (run row12112Orientation.signs 7 0x7285b0639362b162906265326032)) = box12112_15_gram251_run0 := by decide +kernel

private theorem box12112_15_gram251_run : box12112_15_gram250_left.bind (run row12112Orientation.signs 7 0x7285b0639362b162906265326032) = box12112_15_gram251_run0 :=
  box12112_15_gram251_run0_eq

private def box12112_15_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram251_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram251_left : Option (Grid 12) := box12112_15_gram251_leftRows.map Grid.ofRows
private theorem box12112_15_gram251_left_eq : splitChild? row12112Orientation.signs box12112_15_gram251_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram251_left := by decide +kernel

private def box12112_15_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram251_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram251_right : Option (Grid 12) := box12112_15_gram251_rightRows.map Grid.ofRows
private theorem box12112_15_gram251_right_eq : splitChild? row12112Orientation.signs box12112_15_gram251_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram251_right := by decide +kernel

private def box12112_15_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram251_left.bind (run row12112Orientation.signs 32 0x325151bab1a5a1949183b563b372b1729362a152a2b1b3219286b1a5b563b263b372b1728690b2638063b372863290718690b263b3727132703290717283b2637132b387728570637521b860a194768372839183805286328132))).map Grid.toRows)
private def box12112_15_gram252_run0 : Option (Grid 12) := box12112_15_gram252_run0Rows.map Grid.ofRows
private theorem box12112_15_gram252_run0_eq : (box12112_15_gram251_left.bind (run row12112Orientation.signs 32 0x325151bab1a5a1949183b563b372b1729362a152a2b1b3219286b1a5b563b263b372b1728690b2638063b372863290718690b263b3727132703290717283b2637132b387728570637521b860a194768372839183805286328132)) = box12112_15_gram252_run0 := by decide +kernel

private def box12112_15_gram252_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram252_run0.bind (run row12112Orientation.signs 13 0x325151bab1a5a1949183b563b372b1729362a152a2b1b3219286))).map Grid.toRows)
private def box12112_15_gram252_run32 : Option (Grid 12) := box12112_15_gram252_run32Rows.map Grid.ofRows
private theorem box12112_15_gram252_run32_eq : (box12112_15_gram252_run0.bind (run row12112Orientation.signs 13 0x325151bab1a5a1949183b563b372b1729362a152a2b1b3219286)) = box12112_15_gram252_run32 := by decide +kernel

private theorem box12112_15_gram252_run : box12112_15_gram251_left.bind (run row12112Orientation.signs 45 0x325151bab1a5a1949183b563b372b1729362a152a2b1b3219286b1a5b563b263b372b1728690b2638063b372863290718690b263b3727132703290717283b2637132b387728570637521b860a194768372839183805286328132) = box12112_15_gram252_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x325151bab1a5a1949183b563b372b1729362a152a2b1b3219286b1a5b563b263b372b1728690b2638063b372863290718690b263b3727132703290717283b2637132b387728570637521b860a194768372839183805286328132 box12112_15_gram252_run0_eq (box12112_15_gram252_run32_eq)

def box12112_15_gram252 : Tree 12 := .close 45 0x325151bab1a5a1949183b563b372b1729362a152a2b1b3219286b1a5b563b263b372b1728690b2638063b372863290718690b263b3727132703290717283b2637132b387728570637521b860a194768372839183805286328132
private theorem box12112_15_gram252_checked : box12112_15_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram251_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram252_run (by decide +kernel)

private def box12112_15_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram251_right.bind (run row12112Orientation.signs 17 0x321021b7b1a5b563b263b37265327132b276a1947683728353829182518286328132))).map Grid.toRows)
private def box12112_15_gram253_run0 : Option (Grid 12) := box12112_15_gram253_run0Rows.map Grid.ofRows
private theorem box12112_15_gram253_run0_eq : (box12112_15_gram251_right.bind (run row12112Orientation.signs 17 0x321021b7b1a5b563b263b37265327132b276a1947683728353829182518286328132)) = box12112_15_gram253_run0 := by decide +kernel

private theorem box12112_15_gram253_run : box12112_15_gram251_right.bind (run row12112Orientation.signs 17 0x321021b7b1a5b563b263b37265327132b276a1947683728353829182518286328132) = box12112_15_gram253_run0 :=
  box12112_15_gram253_run0_eq

def box12112_15_gram253 : Tree 12 := .close 17 0x321021b7b1a5b563b263b37265327132b276a1947683728353829182518286328132
private theorem box12112_15_gram253_checked : box12112_15_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram251_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram253_run (by decide +kernel)

def box12112_15_gram251 : Tree 12 := .split 7 0x7285b0639362b162906265326032 2 8 (-125781897624852) box12112_15_gram252 box12112_15_gram253
private theorem box12112_15_gram251_checked : box12112_15_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram250_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram251_run box12112_15_gram251_left_eq box12112_15_gram251_right_eq box12112_15_gram252_checked box12112_15_gram253_checked

private def box12112_15_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram250_right.bind (run row12112Orientation.signs 4 0x7285b16286526532))).map Grid.toRows)
private def box12112_15_gram254_run0 : Option (Grid 12) := box12112_15_gram254_run0Rows.map Grid.ofRows
private theorem box12112_15_gram254_run0_eq : (box12112_15_gram250_right.bind (run row12112Orientation.signs 4 0x7285b16286526532)) = box12112_15_gram254_run0 := by decide +kernel

private theorem box12112_15_gram254_run : box12112_15_gram250_right.bind (run row12112Orientation.signs 4 0x7285b16286526532) = box12112_15_gram254_run0 :=
  box12112_15_gram254_run0_eq

private def box12112_15_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram254_run0 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram254_left : Option (Grid 12) := box12112_15_gram254_leftRows.map Grid.ofRows
private theorem box12112_15_gram254_left_eq : splitChild? row12112Orientation.signs box12112_15_gram254_run0 0 0 2 8 (-125781897624852) false = box12112_15_gram254_left := by decide +kernel

private def box12112_15_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram254_run0 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram254_right : Option (Grid 12) := box12112_15_gram254_rightRows.map Grid.ofRows
private theorem box12112_15_gram254_right_eq : splitChild? row12112Orientation.signs box12112_15_gram254_run0 0 0 2 8 (-125781897624852) true = box12112_15_gram254_right := by decide +kernel

private def box12112_15_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram254_left.bind (run row12112Orientation.signs 29 0xb1a5a194b563b372b1729172713272b1b321b1a5a1949183b563b263b372b172936292719183b263b372936271327283b2637285752172838132))).map Grid.toRows)
private def box12112_15_gram255_run0 : Option (Grid 12) := box12112_15_gram255_run0Rows.map Grid.ofRows
private theorem box12112_15_gram255_run0_eq : (box12112_15_gram254_left.bind (run row12112Orientation.signs 29 0xb1a5a194b563b372b1729172713272b1b321b1a5a1949183b563b263b372b172936292719183b263b372936271327283b2637285752172838132)) = box12112_15_gram255_run0 := by decide +kernel

private theorem box12112_15_gram255_run : box12112_15_gram254_left.bind (run row12112Orientation.signs 29 0xb1a5a194b563b372b1729172713272b1b321b1a5a1949183b563b263b372b172936292719183b263b372936271327283b2637285752172838132) = box12112_15_gram255_run0 :=
  box12112_15_gram255_run0_eq

def box12112_15_gram255 : Tree 12 := .close 29 0xb1a5a194b563b372b1729172713272b1b321b1a5a1949183b563b263b372b172936292719183b263b372936271327283b2637285752172838132
private theorem box12112_15_gram255_checked : box12112_15_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram254_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram255_run (by decide +kernel)

private def box12112_15_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram254_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3727132b276a1947683728353829182518286328132))).map Grid.toRows)
private def box12112_15_gram256_run0 : Option (Grid 12) := box12112_15_gram256_run0Rows.map Grid.ofRows
private theorem box12112_15_gram256_run0_eq : (box12112_15_gram254_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3727132b276a1947683728353829182518286328132)) = box12112_15_gram256_run0 := by decide +kernel

private theorem box12112_15_gram256_run : box12112_15_gram254_right.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b3727132b276a1947683728353829182518286328132) = box12112_15_gram256_run0 :=
  box12112_15_gram256_run0_eq

def box12112_15_gram256 : Tree 12 := .close 15 0x21b7b1a5b563b263b3727132b276a1947683728353829182518286328132
private theorem box12112_15_gram256_checked : box12112_15_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram254_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram256_run (by decide +kernel)

def box12112_15_gram254 : Tree 12 := .split 4 0x7285b16286526532 2 8 (-125781897624852) box12112_15_gram255 box12112_15_gram256
private theorem box12112_15_gram254_checked : box12112_15_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram250_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram254_run box12112_15_gram254_left_eq box12112_15_gram254_right_eq box12112_15_gram255_checked box12112_15_gram256_checked

def box12112_15_gram250 : Tree 12 := .split 8 0x75218652815265325132503292712130 3 6 (3565060736462) box12112_15_gram251 box12112_15_gram254
private theorem box12112_15_gram250_checked : box12112_15_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram249_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram250_run box12112_15_gram250_left_eq box12112_15_gram250_right_eq box12112_15_gram251_checked box12112_15_gram254_checked

private def box12112_15_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram249_right.bind (run row12112Orientation.signs 7 0x7283863281325132503292712130))).map Grid.toRows)
private def box12112_15_gram257_run0 : Option (Grid 12) := box12112_15_gram257_run0Rows.map Grid.ofRows
private theorem box12112_15_gram257_run0_eq : (box12112_15_gram249_right.bind (run row12112Orientation.signs 7 0x7283863281325132503292712130)) = box12112_15_gram257_run0 := by decide +kernel

private theorem box12112_15_gram257_run : box12112_15_gram249_right.bind (run row12112Orientation.signs 7 0x7283863281325132503292712130) = box12112_15_gram257_run0 :=
  box12112_15_gram257_run0_eq

private def box12112_15_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram257_run0 0 0 3 6 (3565060736462) false).map Grid.toRows)
private def box12112_15_gram257_left : Option (Grid 12) := box12112_15_gram257_leftRows.map Grid.ofRows
private theorem box12112_15_gram257_left_eq : splitChild? row12112Orientation.signs box12112_15_gram257_run0 0 0 3 6 (3565060736462) false = box12112_15_gram257_left := by decide +kernel

private def box12112_15_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram257_run0 0 0 3 6 (3565060736462) true).map Grid.toRows)
private def box12112_15_gram257_right : Option (Grid 12) := box12112_15_gram257_rightRows.map Grid.ofRows
private theorem box12112_15_gram257_right_eq : splitChild? row12112Orientation.signs box12112_15_gram257_run0 0 0 3 6 (3565060736462) true = box12112_15_gram257_right := by decide +kernel

private def box12112_15_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram257_left.bind (run row12112Orientation.signs 32 0x61946481869064809086816380639052849192718690928691838163806395829562936290629271907186909286718381638063869086739071706376839183936290628632653261326032))).map Grid.toRows)
private def box12112_15_gram258_run0 : Option (Grid 12) := box12112_15_gram258_run0Rows.map Grid.ofRows
private theorem box12112_15_gram258_run0_eq : (box12112_15_gram257_left.bind (run row12112Orientation.signs 32 0x61946481869064809086816380639052849192718690928691838163806395829562936290629271907186909286718381638063869086739071706376839183936290628632653261326032)) = box12112_15_gram258_run0 := by decide +kernel

private def box12112_15_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram258_run0.bind (run row12112Orientation.signs 6 0x619464818690648090868163))).map Grid.toRows)
private def box12112_15_gram258_run32 : Option (Grid 12) := box12112_15_gram258_run32Rows.map Grid.ofRows
private theorem box12112_15_gram258_run32_eq : (box12112_15_gram258_run0.bind (run row12112Orientation.signs 6 0x619464818690648090868163)) = box12112_15_gram258_run32 := by decide +kernel

private theorem box12112_15_gram258_run : box12112_15_gram257_left.bind (run row12112Orientation.signs 38 0x61946481869064809086816380639052849192718690928691838163806395829562936290629271907186909286718381638063869086739071706376839183936290628632653261326032) = box12112_15_gram258_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x61946481869064809086816380639052849192718690928691838163806395829562936290629271907186909286718381638063869086739071706376839183936290628632653261326032 box12112_15_gram258_run0_eq (box12112_15_gram258_run32_eq)

def box12112_15_gram258 : Tree 12 := .close 38 0x61946481869064809086816380639052849192718690928691838163806395829562936290629271907186909286718381638063869086739071706376839183936290628632653261326032
private theorem box12112_15_gram258_checked : box12112_15_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram257_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram258_run (by decide +kernel)

private def box12112_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram257_right.bind (run row12112Orientation.signs 32 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076837183b2637263816380638690b376a19476839183806393629271907186909183718372638163806393629271907186907683718381638063907186907063907176839183867370639362b16290627632653261326032))).map Grid.toRows)
private def box12112_15_gram259_run0 : Option (Grid 12) := box12112_15_gram259_run0Rows.map Grid.ofRows
private theorem box12112_15_gram259_run0_eq : (box12112_15_gram257_right.bind (run row12112Orientation.signs 32 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076837183b2637263816380638690b376a19476839183806393629271907186909183718372638163806393629271907186907683718381638063907186907063907176839183867370639362b16290627632653261326032)) = box12112_15_gram259_run0 := by decide +kernel

private def box12112_15_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram259_run0.bind (run row12112Orientation.signs 32 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076837183b2637263816380638690b376a194768391838063))).map Grid.toRows)
private def box12112_15_gram259_run32 : Option (Grid 12) := box12112_15_gram259_run32Rows.map Grid.ofRows
private theorem box12112_15_gram259_run32_eq : (box12112_15_gram259_run0.bind (run row12112Orientation.signs 32 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076837183b2637263816380638690b376a194768391838063)) = box12112_15_gram259_run32 := by decide +kernel

private def box12112_15_gram259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram259_run32.bind (run row12112Orientation.signs 32 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076839183b26372638063b3729362713292719071))).map Grid.toRows)
private def box12112_15_gram259_run64 : Option (Grid 12) := box12112_15_gram259_run64Rows.map Grid.ofRows
private theorem box12112_15_gram259_run64_eq : (box12112_15_gram259_run32.bind (run row12112Orientation.signs 32 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076839183b26372638063b3729362713292719071)) = box12112_15_gram259_run64 := by decide +kernel

private def box12112_15_gram259_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram259_run64.bind (run row12112Orientation.signs 4 0xb26372638063b372))).map Grid.toRows)
private def box12112_15_gram259_run96 : Option (Grid 12) := box12112_15_gram259_run96Rows.map Grid.ofRows
private theorem box12112_15_gram259_run96_eq : (box12112_15_gram259_run64.bind (run row12112Orientation.signs 4 0xb26372638063b372)) = box12112_15_gram259_run96 := by decide +kernel

private theorem box12112_15_gram259_run : box12112_15_gram257_right.bind (run row12112Orientation.signs 100 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076837183b2637263816380638690b376a19476839183806393629271907186909183718372638163806393629271907186907683718381638063907186907063907176839183867370639362b16290627632653261326032) = box12112_15_gram259_run96 :=
  run_from_eq row12112Orientation.signs 32 68 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076837183b2637263816380638690b376a19476839183806393629271907186909183718372638163806393629271907186907683718381638063907186907063907176839183867370639362b16290627632653261326032 box12112_15_gram259_run0_eq (run_from_eq row12112Orientation.signs 32 36 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076837183b2637263816380638690b376a194768391838063 box12112_15_gram259_run32_eq (run_from_eq row12112Orientation.signs 32 4 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076839183b26372638063b3729362713292719071 box12112_15_gram259_run64_eq (box12112_15_gram259_run96_eq)))

private def box12112_15_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram259_run96 0 0 2 8 (-125781897624852) false).map Grid.toRows)
private def box12112_15_gram259_left : Option (Grid 12) := box12112_15_gram259_leftRows.map Grid.ofRows
private theorem box12112_15_gram259_left_eq : splitChild? row12112Orientation.signs box12112_15_gram259_run96 0 0 2 8 (-125781897624852) false = box12112_15_gram259_left := by decide +kernel

private def box12112_15_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram259_run96 0 0 2 8 (-125781897624852) true).map Grid.toRows)
private def box12112_15_gram259_right : Option (Grid 12) := box12112_15_gram259_rightRows.map Grid.ofRows
private theorem box12112_15_gram259_right_eq : splitChild? row12112Orientation.signs box12112_15_gram259_run96 0 0 2 8 (-125781897624852) true = box12112_15_gram259_right := by decide +kernel

private def box12112_15_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram259_left.bind (run row12112Orientation.signs 19 0xb1a5b563516365929582b372b172956271327291927161989286728391837183938286328132))).map Grid.toRows)
private def box12112_15_gram260_run0 : Option (Grid 12) := box12112_15_gram260_run0Rows.map Grid.ofRows
private theorem box12112_15_gram260_run0_eq : (box12112_15_gram259_left.bind (run row12112Orientation.signs 19 0xb1a5b563516365929582b372b172956271327291927161989286728391837183938286328132)) = box12112_15_gram260_run0 := by decide +kernel

private theorem box12112_15_gram260_run : box12112_15_gram259_left.bind (run row12112Orientation.signs 19 0xb1a5b563516365929582b372b172956271327291927161989286728391837183938286328132) = box12112_15_gram260_run0 :=
  box12112_15_gram260_run0_eq

def box12112_15_gram260 : Tree 12 := .close 19 0xb1a5b563516365929582b372b172956271327291927161989286728391837183938286328132
private theorem box12112_15_gram260_checked : box12112_15_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram259_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram260_run (by decide +kernel)

private def box12112_15_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram259_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5a194b563b2636582b372b172a152a2b1a941b3218690b1a59183b563b26380636582b372b17293629062a152a2b186909286b1a5b563b26380636582b372b1729062a152a2b19271907186909286b1a59183b563b26380636582b372b17293629062713290718690928672839183b2638063b372936281327132927190718690))).map Grid.toRows)
private def box12112_15_gram261_run0 : Option (Grid 12) := box12112_15_gram261_run0Rows.map Grid.ofRows
private theorem box12112_15_gram261_run0_eq : (box12112_15_gram259_right.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5a194b563b2636582b372b172a152a2b1a941b3218690b1a59183b563b26380636582b372b17293629062a152a2b186909286b1a5b563b26380636582b372b1729062a152a2b19271907186909286b1a59183b563b26380636582b372b17293629062713290718690928672839183b2638063b372936281327132927190718690)) = box12112_15_gram261_run0 := by decide +kernel

private def box12112_15_gram261_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram261_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5a194b563b2636582b372b172a152a2b1a941b3218690b1a59183b563b26380636582b372b17293629062a152a2b186909286b1a5b563b26380636582b372b172))).map Grid.toRows)
private def box12112_15_gram261_run32 : Option (Grid 12) := box12112_15_gram261_run32Rows.map Grid.ofRows
private theorem box12112_15_gram261_run32_eq : (box12112_15_gram261_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5a194b563b2636582b372b172a152a2b1a941b3218690b1a59183b563b26380636582b372b17293629062a152a2b186909286b1a5b563b26380636582b372b172)) = box12112_15_gram261_run32 := by decide +kernel

private def box12112_15_gram261_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram261_run32.bind (run row12112Orientation.signs 7 0xa1b2b1a2a152a2b1a25151bab1a5))).map Grid.toRows)
private def box12112_15_gram261_run64 : Option (Grid 12) := box12112_15_gram261_run64Rows.map Grid.ofRows
private theorem box12112_15_gram261_run64_eq : (box12112_15_gram261_run32.bind (run row12112Orientation.signs 7 0xa1b2b1a2a152a2b1a25151bab1a5)) = box12112_15_gram261_run64 := by decide +kernel

private theorem box12112_15_gram261_run : box12112_15_gram259_right.bind (run row12112Orientation.signs 71 0xa1b2b1a2a152a2b1a25151bab1a5a194b563b2636582b372b172a152a2b1a941b3218690b1a59183b563b26380636582b372b17293629062a152a2b186909286b1a5b563b26380636582b372b1729062a152a2b19271907186909286b1a59183b563b26380636582b372b17293629062713290718690928672839183b2638063b372936281327132927190718690) = box12112_15_gram261_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0xa1b2b1a2a152a2b1a25151bab1a5a194b563b2636582b372b172a152a2b1a941b3218690b1a59183b563b26380636582b372b17293629062a152a2b186909286b1a5b563b26380636582b372b1729062a152a2b19271907186909286b1a59183b563b26380636582b372b17293629062713290718690928672839183b2638063b372936281327132927190718690 box12112_15_gram261_run0_eq (run_from_eq row12112Orientation.signs 32 7 0xa1b2b1a2a152a2b1a25151bab1a5a194b563b2636582b372b172a152a2b1a941b3218690b1a59183b563b26380636582b372b17293629062a152a2b186909286b1a5b563b26380636582b372b172 box12112_15_gram261_run32_eq (box12112_15_gram261_run64_eq))

def box12112_15_gram261 : Tree 12 := .close 71 0xa1b2b1a2a152a2b1a25151bab1a5a194b563b2636582b372b172a152a2b1a941b3218690b1a59183b563b26380636582b372b17293629062a152a2b186909286b1a5b563b26380636582b372b1729062a152a2b19271907186909286b1a59183b563b26380636582b372b17293629062713290718690928672839183b2638063b372936281327132927190718690
private theorem box12112_15_gram261_checked : box12112_15_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram259_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram261_run (by decide +kernel)

def box12112_15_gram259 : Tree 12 := .split 100 0xb26372638063b37271329071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076839183b26372638063b3729362713292719071869076839183b26372638063b372936271329271907186907683b26372638063b37271329071869076837183b2637263816380638690b376a19476839183806393629271907186909183718372638163806393629271907186907683718381638063907186907063907176839183867370639362b16290627632653261326032 2 8 (-125781897624852) box12112_15_gram260 box12112_15_gram261
private theorem box12112_15_gram259_checked : box12112_15_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram257_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram259_run box12112_15_gram259_left_eq box12112_15_gram259_right_eq box12112_15_gram260_checked box12112_15_gram261_checked

def box12112_15_gram257 : Tree 12 := .split 7 0x7283863281325132503292712130 3 6 (3565060736462) box12112_15_gram258 box12112_15_gram259
private theorem box12112_15_gram257_checked : box12112_15_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram249_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram257_run box12112_15_gram257_left_eq box12112_15_gram257_right_eq box12112_15_gram258_checked box12112_15_gram259_checked

def box12112_15_gram249 : Tree 12 := .split 0 0x0 2 3 (63717362443012) box12112_15_gram250 box12112_15_gram257
private theorem box12112_15_gram249_checked : box12112_15_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram243_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram249_run box12112_15_gram249_left_eq box12112_15_gram249_right_eq box12112_15_gram250_checked box12112_15_gram257_checked

def box12112_15_gram243 : Tree 12 := .split 6 0x867350635162653261326032 2 8 (-137347822306155) box12112_15_gram244 box12112_15_gram249
private theorem box12112_15_gram243_checked : box12112_15_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram227_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram243_run box12112_15_gram243_left_eq box12112_15_gram243_right_eq box12112_15_gram244_checked box12112_15_gram249_checked

def box12112_15_gram227 : Tree 12 := .split 4 0x9271728372632130 3 6 (-8386604537509) box12112_15_gram228 box12112_15_gram243
theorem box12112_15_gram227_checked : box12112_15_gram227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram175_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram227_run box12112_15_gram227_left_eq box12112_15_gram227_right_eq box12112_15_gram228_checked box12112_15_gram243_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
