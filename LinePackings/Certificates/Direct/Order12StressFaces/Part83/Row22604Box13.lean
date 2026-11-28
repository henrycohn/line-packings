module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box22604_13_start : Option (Grid 12) := box22604_13_startRows.map Grid.ofRows
private theorem box22604_13_start_eq : (some (angleStart row22604Pattern row22604Cuts (208590549928640, 208959985835573))) = box22604_13_start := by decide +kernel

private def box22604_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_start.bind (run row22604Orientation.signs 9 0x215332102153a8b273827351853132802130))).map Grid.toRows)
private def box22604_13_gram0_run0 : Option (Grid 12) := box22604_13_gram0_run0Rows.map Grid.ofRows
private theorem box22604_13_gram0_run0_eq : (box22604_13_start.bind (run row22604Orientation.signs 9 0x215332102153a8b273827351853132802130)) = box22604_13_gram0_run0 := by decide +kernel

private theorem box22604_13_gram0_run : box22604_13_start.bind (run row22604Orientation.signs 9 0x215332102153a8b273827351853132802130) = box22604_13_gram0_run0 :=
  box22604_13_gram0_run0_eq

private def box22604_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram0_run0 0 0 2 3 (53322489217793) false).map Grid.toRows)
private def box22604_13_gram0_left : Option (Grid 12) := box22604_13_gram0_leftRows.map Grid.ofRows
private theorem box22604_13_gram0_left_eq : splitChild? row22604Orientation.signs box22604_13_gram0_run0 0 0 2 3 (53322489217793) false = box22604_13_gram0_left := by decide +kernel

private def box22604_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram0_run0 0 0 2 3 (53322489217793) true).map Grid.toRows)
private def box22604_13_gram0_right : Option (Grid 12) := box22604_13_gram0_rightRows.map Grid.ofRows
private theorem box22604_13_gram0_right_eq : splitChild? row22604Orientation.signs box22604_13_gram0_run0 0 0 2 3 (53322489217793) true = box22604_13_gram0_right := by decide +kernel

private theorem box22604_13_gram1_run : box22604_13_gram0_left.bind (run row22604Orientation.signs 0 0x0) = box22604_13_gram0_left :=
  run_from_zero row22604Orientation.signs 0 box22604_13_gram0_left

private def box22604_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram0_left 0 0 0 9 (51167127941545) false).map Grid.toRows)
private def box22604_13_gram1_left : Option (Grid 12) := box22604_13_gram1_leftRows.map Grid.ofRows
private theorem box22604_13_gram1_left_eq : splitChild? row22604Orientation.signs box22604_13_gram0_left 0 0 0 9 (51167127941545) false = box22604_13_gram1_left := by decide +kernel

private def box22604_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram0_left 0 0 0 9 (51167127941545) true).map Grid.toRows)
private def box22604_13_gram1_right : Option (Grid 12) := box22604_13_gram1_rightRows.map Grid.ofRows
private theorem box22604_13_gram1_right_eq : splitChild? row22604Orientation.signs box22604_13_gram0_left 0 0 0 9 (51167127941545) true = box22604_13_gram1_right := by decide +kernel

private theorem box22604_13_gram2_run : box22604_13_gram1_left.bind (run row22604Orientation.signs 0 0x0) = box22604_13_gram1_left :=
  run_from_zero row22604Orientation.signs 0 box22604_13_gram1_left

private def box22604_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram1_left 0 0 2 3 (40502390660060) false).map Grid.toRows)
private def box22604_13_gram2_left : Option (Grid 12) := box22604_13_gram2_leftRows.map Grid.ofRows
private theorem box22604_13_gram2_left_eq : splitChild? row22604Orientation.signs box22604_13_gram1_left 0 0 2 3 (40502390660060) false = box22604_13_gram2_left := by decide +kernel

private def box22604_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram1_left 0 0 2 3 (40502390660060) true).map Grid.toRows)
private def box22604_13_gram2_right : Option (Grid 12) := box22604_13_gram2_rightRows.map Grid.ofRows
private theorem box22604_13_gram2_right_eq : splitChild? row22604Orientation.signs box22604_13_gram1_left 0 0 2 3 (40502390660060) true = box22604_13_gram2_right := by decide +kernel

private def box22604_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram2_left.bind (run row22604Orientation.signs 1 0x8032))).map Grid.toRows)
private def box22604_13_gram3_run0 : Option (Grid 12) := box22604_13_gram3_run0Rows.map Grid.ofRows
private theorem box22604_13_gram3_run0_eq : (box22604_13_gram2_left.bind (run row22604Orientation.signs 1 0x8032)) = box22604_13_gram3_run0 := by decide +kernel

private theorem box22604_13_gram3_run : box22604_13_gram2_left.bind (run row22604Orientation.signs 1 0x8032) = box22604_13_gram3_run0 :=
  box22604_13_gram3_run0_eq

private def box22604_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram3_run0 0 0 0 9 (39424710021936) false).map Grid.toRows)
private def box22604_13_gram3_left : Option (Grid 12) := box22604_13_gram3_leftRows.map Grid.ofRows
private theorem box22604_13_gram3_left_eq : splitChild? row22604Orientation.signs box22604_13_gram3_run0 0 0 0 9 (39424710021936) false = box22604_13_gram3_left := by decide +kernel

private def box22604_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram3_run0 0 0 0 9 (39424710021936) true).map Grid.toRows)
private def box22604_13_gram3_right : Option (Grid 12) := box22604_13_gram3_rightRows.map Grid.ofRows
private theorem box22604_13_gram3_right_eq : splitChild? row22604Orientation.signs box22604_13_gram3_run0 0 0 0 9 (39424710021936) true = box22604_13_gram3_right := by decide +kernel

private def box22604_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram3_left.bind (run row22604Orientation.signs 7 0x6582853282966390983092309130))).map Grid.toRows)
private def box22604_13_gram4_run0 : Option (Grid 12) := box22604_13_gram4_run0Rows.map Grid.ofRows
private theorem box22604_13_gram4_run0_eq : (box22604_13_gram3_left.bind (run row22604Orientation.signs 7 0x6582853282966390983092309130)) = box22604_13_gram4_run0 := by decide +kernel

private theorem box22604_13_gram4_run : box22604_13_gram3_left.bind (run row22604Orientation.signs 7 0x6582853282966390983092309130) = box22604_13_gram4_run0 :=
  box22604_13_gram4_run0_eq

private def box22604_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram4_run0 0 0 2 3 (34092341381194) false).map Grid.toRows)
private def box22604_13_gram4_left : Option (Grid 12) := box22604_13_gram4_leftRows.map Grid.ofRows
private theorem box22604_13_gram4_left_eq : splitChild? row22604Orientation.signs box22604_13_gram4_run0 0 0 2 3 (34092341381194) false = box22604_13_gram4_left := by decide +kernel

private def box22604_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram4_run0 0 0 2 3 (34092341381194) true).map Grid.toRows)
private def box22604_13_gram4_right : Option (Grid 12) := box22604_13_gram4_rightRows.map Grid.ofRows
private theorem box22604_13_gram4_right_eq : splitChild? row22604Orientation.signs box22604_13_gram4_run0 0 0 2 3 (34092341381194) true = box22604_13_gram4_right := by decide +kernel

private def box22604_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram4_left.bind (run row22604Orientation.signs 12 0x619061936582918082969863635261528032502192302130))).map Grid.toRows)
private def box22604_13_gram5_run0 : Option (Grid 12) := box22604_13_gram5_run0Rows.map Grid.ofRows
private theorem box22604_13_gram5_run0_eq : (box22604_13_gram4_left.bind (run row22604Orientation.signs 12 0x619061936582918082969863635261528032502192302130)) = box22604_13_gram5_run0 := by decide +kernel

private theorem box22604_13_gram5_run : box22604_13_gram4_left.bind (run row22604Orientation.signs 12 0x619061936582918082969863635261528032502192302130) = box22604_13_gram5_run0 :=
  box22604_13_gram5_run0_eq

private def box22604_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram5_run0 0 0 0 9 (33553501062132) false).map Grid.toRows)
private def box22604_13_gram5_left : Option (Grid 12) := box22604_13_gram5_leftRows.map Grid.ofRows
private theorem box22604_13_gram5_left_eq : splitChild? row22604Orientation.signs box22604_13_gram5_run0 0 0 0 9 (33553501062132) false = box22604_13_gram5_left := by decide +kernel

private def box22604_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram5_run0 0 0 0 9 (33553501062132) true).map Grid.toRows)
private def box22604_13_gram5_right : Option (Grid 12) := box22604_13_gram5_rightRows.map Grid.ofRows
private theorem box22604_13_gram5_right_eq : splitChild? row22604Orientation.signs box22604_13_gram5_run0 0 0 0 9 (33553501062132) true = box22604_13_gram5_right := by decide +kernel

private def box22604_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram5_left.bind (run row22604Orientation.signs 15 0x825385a6a895a862951085a682969586a265986395626532639098309130))).map Grid.toRows)
private def box22604_13_gram6_run0 : Option (Grid 12) := box22604_13_gram6_run0Rows.map Grid.ofRows
private theorem box22604_13_gram6_run0_eq : (box22604_13_gram5_left.bind (run row22604Orientation.signs 15 0x825385a6a895a862951085a682969586a265986395626532639098309130)) = box22604_13_gram6_run0 := by decide +kernel

private theorem box22604_13_gram6_run : box22604_13_gram5_left.bind (run row22604Orientation.signs 15 0x825385a6a895a862951085a682969586a265986395626532639098309130) = box22604_13_gram6_run0 :=
  box22604_13_gram6_run0_eq

def box22604_13_gram6 : Tree 12 := .close 15 0x825385a6a895a862951085a682969586a265986395626532639098309130
private theorem box22604_13_gram6_checked : box22604_13_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box22604_13_gram6_run (by decide +kernel)

private def box22604_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram5_right.bind (run row22604Orientation.signs 17 0x8296a175753240314390983061936582853280324391913095109562639091609230))).map Grid.toRows)
private def box22604_13_gram7_run0 : Option (Grid 12) := box22604_13_gram7_run0Rows.map Grid.ofRows
private theorem box22604_13_gram7_run0_eq : (box22604_13_gram5_right.bind (run row22604Orientation.signs 17 0x8296a175753240314390983061936582853280324391913095109562639091609230)) = box22604_13_gram7_run0 := by decide +kernel

private theorem box22604_13_gram7_run : box22604_13_gram5_right.bind (run row22604Orientation.signs 17 0x8296a175753240314390983061936582853280324391913095109562639091609230) = box22604_13_gram7_run0 :=
  box22604_13_gram7_run0_eq

private def box22604_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram7_run0 0 0 2 3 (30887316741761) false).map Grid.toRows)
private def box22604_13_gram7_left : Option (Grid 12) := box22604_13_gram7_leftRows.map Grid.ofRows
private theorem box22604_13_gram7_left_eq : splitChild? row22604Orientation.signs box22604_13_gram7_run0 0 0 2 3 (30887316741761) false = box22604_13_gram7_left := by decide +kernel

private def box22604_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram7_run0 0 0 2 3 (30887316741761) true).map Grid.toRows)
private def box22604_13_gram7_right : Option (Grid 12) := box22604_13_gram7_rightRows.map Grid.ofRows
private theorem box22604_13_gram7_right_eq : splitChild? row22604Orientation.signs box22604_13_gram7_run0 0 0 2 3 (30887316741761) true = box22604_13_gram7_right := by decide +kernel

private def box22604_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram7_left.bind (run row22604Orientation.signs 16 0x8352825185a6658285328132a8908296a095986395626352a051502192302130))).map Grid.toRows)
private def box22604_13_gram8_run0 : Option (Grid 12) := box22604_13_gram8_run0Rows.map Grid.ofRows
private theorem box22604_13_gram8_run0_eq : (box22604_13_gram7_left.bind (run row22604Orientation.signs 16 0x8352825185a6658285328132a8908296a095986395626352a051502192302130)) = box22604_13_gram8_run0 := by decide +kernel

private theorem box22604_13_gram8_run : box22604_13_gram7_left.bind (run row22604Orientation.signs 16 0x8352825185a6658285328132a8908296a095986395626352a051502192302130) = box22604_13_gram8_run0 :=
  box22604_13_gram8_run0_eq

def box22604_13_gram8 : Tree 12 := .close 16 0x8352825185a6658285328132a8908296a095986395626352a051502192302130
private theorem box22604_13_gram8_checked : box22604_13_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box22604_13_gram8_run (by decide +kernel)

private def box22604_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram7_right.bind (run row22604Orientation.signs 18 0x835285a68296a89598639562635263428532953192314231652153216490439092302130))).map Grid.toRows)
private def box22604_13_gram9_run0 : Option (Grid 12) := box22604_13_gram9_run0Rows.map Grid.ofRows
private theorem box22604_13_gram9_run0_eq : (box22604_13_gram7_right.bind (run row22604Orientation.signs 18 0x835285a68296a89598639562635263428532953192314231652153216490439092302130)) = box22604_13_gram9_run0 := by decide +kernel

private theorem box22604_13_gram9_run : box22604_13_gram7_right.bind (run row22604Orientation.signs 18 0x835285a68296a89598639562635263428532953192314231652153216490439092302130) = box22604_13_gram9_run0 :=
  box22604_13_gram9_run0_eq

def box22604_13_gram9 : Tree 12 := .close 18 0x835285a68296a89598639562635263428532953192314231652153216490439092302130
private theorem box22604_13_gram9_checked : box22604_13_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box22604_13_gram9_run (by decide +kernel)

def box22604_13_gram7 : Tree 12 := .split 17 0x8296a175753240314390983061936582853280324391913095109562639091609230 2 3 (30887316741761) box22604_13_gram8 box22604_13_gram9
private theorem box22604_13_gram7_checked : box22604_13_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box22604_13_gram7_run box22604_13_gram7_left_eq box22604_13_gram7_right_eq box22604_13_gram8_checked box22604_13_gram9_checked

def box22604_13_gram5 : Tree 12 := .split 12 0x619061936582918082969863635261528032502192302130 0 9 (33553501062132) box22604_13_gram6 box22604_13_gram7
private theorem box22604_13_gram5_checked : box22604_13_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box22604_13_gram5_run box22604_13_gram5_left_eq box22604_13_gram5_right_eq box22604_13_gram6_checked box22604_13_gram7_checked

private def box22604_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram4_right.bind (run row22604Orientation.signs 6 0x502121302153325153212130))).map Grid.toRows)
private def box22604_13_gram10_run0 : Option (Grid 12) := box22604_13_gram10_run0Rows.map Grid.ofRows
private theorem box22604_13_gram10_run0_eq : (box22604_13_gram4_right.bind (run row22604Orientation.signs 6 0x502121302153325153212130)) = box22604_13_gram10_run0 := by decide +kernel

private theorem box22604_13_gram10_run : box22604_13_gram4_right.bind (run row22604Orientation.signs 6 0x502121302153325153212130) = box22604_13_gram10_run0 :=
  box22604_13_gram10_run0_eq

def box22604_13_gram10 : Tree 12 := .close 6 0x502121302153325153212130
private theorem box22604_13_gram10_checked : box22604_13_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box22604_13_gram10_run (by decide +kernel)

def box22604_13_gram4 : Tree 12 := .split 7 0x6582853282966390983092309130 2 3 (34092341381194) box22604_13_gram5 box22604_13_gram10
private theorem box22604_13_gram4_checked : box22604_13_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box22604_13_gram4_run box22604_13_gram4_left_eq box22604_13_gram4_right_eq box22604_13_gram5_checked box22604_13_gram10_checked

private def box22604_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram3_right.bind (run row22604Orientation.signs 2 0x64904390))).map Grid.toRows)
private def box22604_13_gram11_run0 : Option (Grid 12) := box22604_13_gram11_run0Rows.map Grid.ofRows
private theorem box22604_13_gram11_run0_eq : (box22604_13_gram3_right.bind (run row22604Orientation.signs 2 0x64904390)) = box22604_13_gram11_run0 := by decide +kernel

private theorem box22604_13_gram11_run : box22604_13_gram3_right.bind (run row22604Orientation.signs 2 0x64904390) = box22604_13_gram11_run0 :=
  box22604_13_gram11_run0_eq

private def box22604_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram11_run0 0 0 2 3 (34092341381194) false).map Grid.toRows)
private def box22604_13_gram11_left : Option (Grid 12) := box22604_13_gram11_leftRows.map Grid.ofRows
private theorem box22604_13_gram11_left_eq : splitChild? row22604Orientation.signs box22604_13_gram11_run0 0 0 2 3 (34092341381194) false = box22604_13_gram11_left := by decide +kernel

private def box22604_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram11_run0 0 0 2 3 (34092341381194) true).map Grid.toRows)
private def box22604_13_gram11_right : Option (Grid 12) := box22604_13_gram11_rightRows.map Grid.ofRows
private theorem box22604_13_gram11_right_eq : splitChild? row22604Orientation.signs box22604_13_gram11_run0 0 0 2 3 (34092341381194) true = box22604_13_gram11_right := by decide +kernel

private def box22604_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram11_left.bind (run row22604Orientation.signs 19 0xa275a36275327321a27571949764635275326540547140317194439191309180803250212130))).map Grid.toRows)
private def box22604_13_gram12_run0 : Option (Grid 12) := box22604_13_gram12_run0Rows.map Grid.ofRows
private theorem box22604_13_gram12_run0_eq : (box22604_13_gram11_left.bind (run row22604Orientation.signs 19 0xa275a36275327321a27571949764635275326540547140317194439191309180803250212130)) = box22604_13_gram12_run0 := by decide +kernel

private theorem box22604_13_gram12_run : box22604_13_gram11_left.bind (run row22604Orientation.signs 19 0xa275a36275327321a27571949764635275326540547140317194439191309180803250212130) = box22604_13_gram12_run0 :=
  box22604_13_gram12_run0_eq

private def box22604_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram12_run0 0 0 0 9 (45295918981740) false).map Grid.toRows)
private def box22604_13_gram12_left : Option (Grid 12) := box22604_13_gram12_leftRows.map Grid.ofRows
private theorem box22604_13_gram12_left_eq : splitChild? row22604Orientation.signs box22604_13_gram12_run0 0 0 0 9 (45295918981740) false = box22604_13_gram12_left := by decide +kernel

private def box22604_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram12_run0 0 0 0 9 (45295918981740) true).map Grid.toRows)
private def box22604_13_gram12_right : Option (Grid 12) := box22604_13_gram12_rightRows.map Grid.ofRows
private theorem box22604_13_gram12_right_eq : splitChild? row22604Orientation.signs box22604_13_gram12_run0 0 0 0 9 (45295918981740) true = box22604_13_gram12_right := by decide +kernel

private def box22604_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram12_left.bind (run row22604Orientation.signs 19 0x85a64031a8b2a0525471954164904390a296a386719497646193403164906390439092309130))).map Grid.toRows)
private def box22604_13_gram13_run0 : Option (Grid 12) := box22604_13_gram13_run0Rows.map Grid.ofRows
private theorem box22604_13_gram13_run0_eq : (box22604_13_gram12_left.bind (run row22604Orientation.signs 19 0x85a64031a8b2a0525471954164904390a296a386719497646193403164906390439092309130)) = box22604_13_gram13_run0 := by decide +kernel

private theorem box22604_13_gram13_run : box22604_13_gram12_left.bind (run row22604Orientation.signs 19 0x85a64031a8b2a0525471954164904390a296a386719497646193403164906390439092309130) = box22604_13_gram13_run0 :=
  box22604_13_gram13_run0_eq

private def box22604_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram13_run0 0 0 2 3 (30887316741761) false).map Grid.toRows)
private def box22604_13_gram13_left : Option (Grid 12) := box22604_13_gram13_leftRows.map Grid.ofRows
private theorem box22604_13_gram13_left_eq : splitChild? row22604Orientation.signs box22604_13_gram13_run0 0 0 2 3 (30887316741761) false = box22604_13_gram13_left := by decide +kernel

private def box22604_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram13_run0 0 0 2 3 (30887316741761) true).map Grid.toRows)
private def box22604_13_gram13_right : Option (Grid 12) := box22604_13_gram13_rightRows.map Grid.ofRows
private theorem box22604_13_gram13_right_eq : splitChild? row22604Orientation.signs box22604_13_gram13_run0 0 0 2 3 (30887316741761) true = box22604_13_gram13_right := by decide +kernel

private def box22604_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram13_left.bind (run row22604Orientation.signs 32 0x928698a582a5a98595a392a3a2639853a253a3825382a352a832853285a6a2968296a986a38698a5a395a285a253a35285329541534154316521a8904390983085a6a2968296a386a095a275619398639562635275328032954154314031732143906540983092302130))).map Grid.toRows)
private def box22604_13_gram14_run0 : Option (Grid 12) := box22604_13_gram14_run0Rows.map Grid.ofRows
private theorem box22604_13_gram14_run0_eq : (box22604_13_gram13_left.bind (run row22604Orientation.signs 32 0x928698a582a5a98595a392a3a2639853a253a3825382a352a832853285a6a2968296a986a38698a5a395a285a253a35285329541534154316521a8904390983085a6a2968296a386a095a275619398639562635275328032954154314031732143906540983092302130)) = box22604_13_gram14_run0 := by decide +kernel

private def box22604_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram14_run0.bind (run row22604Orientation.signs 21 0x928698a582a5a98595a392a3a2639853a253a3825382a352a832853285a6a2968296a986a38698a5a395))).map Grid.toRows)
private def box22604_13_gram14_run32 : Option (Grid 12) := box22604_13_gram14_run32Rows.map Grid.ofRows
private theorem box22604_13_gram14_run32_eq : (box22604_13_gram14_run0.bind (run row22604Orientation.signs 21 0x928698a582a5a98595a392a3a2639853a253a3825382a352a832853285a6a2968296a986a38698a5a395)) = box22604_13_gram14_run32 := by decide +kernel

private theorem box22604_13_gram14_run : box22604_13_gram13_left.bind (run row22604Orientation.signs 53 0x928698a582a5a98595a392a3a2639853a253a3825382a352a832853285a6a2968296a986a38698a5a395a285a253a35285329541534154316521a8904390983085a6a2968296a386a095a275619398639562635275328032954154314031732143906540983092302130) = box22604_13_gram14_run32 :=
  run_from_eq row22604Orientation.signs 32 21 0x928698a582a5a98595a392a3a2639853a253a3825382a352a832853285a6a2968296a986a38698a5a395a285a253a35285329541534154316521a8904390983085a6a2968296a386a095a275619398639562635275328032954154314031732143906540983092302130 box22604_13_gram14_run0_eq (box22604_13_gram14_run32_eq)

def box22604_13_gram14 : Tree 12 := .close 53 0x928698a582a5a98595a392a3a2639853a253a3825382a352a832853285a6a2968296a986a38698a5a395a285a253a35285329541534154316521a8904390983085a6a2968296a386a095a275619398639562635275328032954154314031732143906540983092302130
private theorem box22604_13_gram14_checked : box22604_13_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box22604_13_gram14_run (by decide +kernel)

private def box22604_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram13_right.bind (run row22604Orientation.signs 27 0xa685a853658253828532a89085a68296a386a895a395a095a89398639562a35263529832853280329531923165215321654092302130))).map Grid.toRows)
private def box22604_13_gram15_run0 : Option (Grid 12) := box22604_13_gram15_run0Rows.map Grid.ofRows
private theorem box22604_13_gram15_run0_eq : (box22604_13_gram13_right.bind (run row22604Orientation.signs 27 0xa685a853658253828532a89085a68296a386a895a395a095a89398639562a35263529832853280329531923165215321654092302130)) = box22604_13_gram15_run0 := by decide +kernel

private theorem box22604_13_gram15_run : box22604_13_gram13_right.bind (run row22604Orientation.signs 27 0xa685a853658253828532a89085a68296a386a895a395a095a89398639562a35263529832853280329531923165215321654092302130) = box22604_13_gram15_run0 :=
  box22604_13_gram15_run0_eq

def box22604_13_gram15 : Tree 12 := .close 27 0xa685a853658253828532a89085a68296a386a895a395a095a89398639562a35263529832853280329531923165215321654092302130
private theorem box22604_13_gram15_checked : box22604_13_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box22604_13_gram15_run (by decide +kernel)

def box22604_13_gram13 : Tree 12 := .split 19 0x85a64031a8b2a0525471954164904390a296a386719497646193403164906390439092309130 2 3 (30887316741761) box22604_13_gram14 box22604_13_gram15
private theorem box22604_13_gram13_checked : box22604_13_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box22604_13_gram13_run box22604_13_gram13_left_eq box22604_13_gram13_right_eq box22604_13_gram14_checked box22604_13_gram15_checked

private def box22604_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram12_right.bind (run row22604Orientation.signs 32 0xa382a852a352a296a98698a595a39853a2538253a3825382a832853295415431439085a6a893a253403143906540a386a395a893a352547195415341543140314390a296a3867194976498634031649063904390983092309130))).map Grid.toRows)
private def box22604_13_gram16_run0 : Option (Grid 12) := box22604_13_gram16_run0Rows.map Grid.ofRows
private theorem box22604_13_gram16_run0_eq : (box22604_13_gram12_right.bind (run row22604Orientation.signs 32 0xa382a852a352a296a98698a595a39853a2538253a3825382a832853295415431439085a6a893a253403143906540a386a395a893a352547195415341543140314390a296a3867194976498634031649063904390983092309130)) = box22604_13_gram16_run0 := by decide +kernel

private def box22604_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram16_run0.bind (run row22604Orientation.signs 13 0xa382a852a352a296a98698a595a39853a2538253a3825382a832))).map Grid.toRows)
private def box22604_13_gram16_run32 : Option (Grid 12) := box22604_13_gram16_run32Rows.map Grid.ofRows
private theorem box22604_13_gram16_run32_eq : (box22604_13_gram16_run0.bind (run row22604Orientation.signs 13 0xa382a852a352a296a98698a595a39853a2538253a3825382a832)) = box22604_13_gram16_run32 := by decide +kernel

private theorem box22604_13_gram16_run : box22604_13_gram12_right.bind (run row22604Orientation.signs 45 0xa382a852a352a296a98698a595a39853a2538253a3825382a832853295415431439085a6a893a253403143906540a386a395a893a352547195415341543140314390a296a3867194976498634031649063904390983092309130) = box22604_13_gram16_run32 :=
  run_from_eq row22604Orientation.signs 32 13 0xa382a852a352a296a98698a595a39853a2538253a3825382a832853295415431439085a6a893a253403143906540a386a395a893a352547195415341543140314390a296a3867194976498634031649063904390983092309130 box22604_13_gram16_run0_eq (box22604_13_gram16_run32_eq)

def box22604_13_gram16 : Tree 12 := .close 45 0xa382a852a352a296a98698a595a39853a2538253a3825382a832853295415431439085a6a893a253403143906540a386a395a893a352547195415341543140314390a296a3867194976498634031649063904390983092309130
private theorem box22604_13_gram16_checked : box22604_13_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box22604_13_gram16_run (by decide +kernel)

def box22604_13_gram12 : Tree 12 := .split 19 0xa275a36275327321a27571949764635275326540547140317194439191309180803250212130 0 9 (45295918981740) box22604_13_gram13 box22604_13_gram16
private theorem box22604_13_gram12_checked : box22604_13_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box22604_13_gram12_run box22604_13_gram12_left_eq box22604_13_gram12_right_eq box22604_13_gram13_checked box22604_13_gram16_checked

private def box22604_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram11_right.bind (run row22604Orientation.signs 6 0x502121302153325153212130))).map Grid.toRows)
private def box22604_13_gram17_run0 : Option (Grid 12) := box22604_13_gram17_run0Rows.map Grid.ofRows
private theorem box22604_13_gram17_run0_eq : (box22604_13_gram11_right.bind (run row22604Orientation.signs 6 0x502121302153325153212130)) = box22604_13_gram17_run0 := by decide +kernel

private theorem box22604_13_gram17_run : box22604_13_gram11_right.bind (run row22604Orientation.signs 6 0x502121302153325153212130) = box22604_13_gram17_run0 :=
  box22604_13_gram17_run0_eq

def box22604_13_gram17 : Tree 12 := .close 6 0x502121302153325153212130
private theorem box22604_13_gram17_checked : box22604_13_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box22604_13_gram17_run (by decide +kernel)

def box22604_13_gram11 : Tree 12 := .split 2 0x64904390 2 3 (34092341381194) box22604_13_gram12 box22604_13_gram17
private theorem box22604_13_gram11_checked : box22604_13_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_13_gram11_run box22604_13_gram11_left_eq box22604_13_gram11_right_eq box22604_13_gram12_checked box22604_13_gram17_checked

def box22604_13_gram3 : Tree 12 := .split 1 0x8032 0 9 (39424710021936) box22604_13_gram4 box22604_13_gram11
private theorem box22604_13_gram3_checked : box22604_13_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_13_gram3_run box22604_13_gram3_left_eq box22604_13_gram3_right_eq box22604_13_gram4_checked box22604_13_gram11_checked

private def box22604_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_13_gram18_run0 : Option (Grid 12) := box22604_13_gram18_run0Rows.map Grid.ofRows
private theorem box22604_13_gram18_run0_eq : (box22604_13_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_13_gram18_run0 := by decide +kernel

private theorem box22604_13_gram18_run : box22604_13_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_13_gram18_run0 :=
  box22604_13_gram18_run0_eq

def box22604_13_gram18 : Tree 12 := .close 2 0x50212130
private theorem box22604_13_gram18_checked : box22604_13_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_13_gram18_run (by decide +kernel)

def box22604_13_gram2 : Tree 12 := .split 0 0x0 2 3 (40502390660060) box22604_13_gram3 box22604_13_gram18
private theorem box22604_13_gram2_checked : box22604_13_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_13_gram2_run box22604_13_gram2_left_eq box22604_13_gram2_right_eq box22604_13_gram3_checked box22604_13_gram18_checked

private def box22604_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram1_right.bind (run row22604Orientation.signs 12 0x43515471715454719541543143919130a496a09664909140))).map Grid.toRows)
private def box22604_13_gram19_run0 : Option (Grid 12) := box22604_13_gram19_run0Rows.map Grid.ofRows
private theorem box22604_13_gram19_run0_eq : (box22604_13_gram1_right.bind (run row22604Orientation.signs 12 0x43515471715454719541543143919130a496a09664909140)) = box22604_13_gram19_run0 := by decide +kernel

private theorem box22604_13_gram19_run : box22604_13_gram1_right.bind (run row22604Orientation.signs 12 0x43515471715454719541543143919130a496a09664909140) = box22604_13_gram19_run0 :=
  box22604_13_gram19_run0_eq

private def box22604_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram19_run0 0 0 2 3 (40502390660060) false).map Grid.toRows)
private def box22604_13_gram19_left : Option (Grid 12) := box22604_13_gram19_leftRows.map Grid.ofRows
private theorem box22604_13_gram19_left_eq : splitChild? row22604Orientation.signs box22604_13_gram19_run0 0 0 2 3 (40502390660060) false = box22604_13_gram19_left := by decide +kernel

private def box22604_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram19_run0 0 0 2 3 (40502390660060) true).map Grid.toRows)
private def box22604_13_gram19_right : Option (Grid 12) := box22604_13_gram19_rightRows.map Grid.ofRows
private theorem box22604_13_gram19_right_eq : splitChild? row22604Orientation.signs box22604_13_gram19_run0 0 0 2 3 (40502390660060) true = box22604_13_gram19_right := by decide +kernel

private def box22604_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram19_left.bind (run row22604Orientation.signs 32 0x719497536352547143515341953140314390954065407194975354714351534195314031502143909540719497532153547143515341953140315021439095407194975321535471435153419531403143909540719497535471435153419531403150214390954071949753215354714351534195314031502143909540719497532153547143515341953140314390954071949753547143515341953140315021719497532153547143515341953143909540719497535471534140315021439095407194975321539531403143909540a27585327532803253414031502143902130))).map Grid.toRows)
private def box22604_13_gram20_run0 : Option (Grid 12) := box22604_13_gram20_run0Rows.map Grid.ofRows
private theorem box22604_13_gram20_run0_eq : (box22604_13_gram19_left.bind (run row22604Orientation.signs 32 0x719497536352547143515341953140314390954065407194975354714351534195314031502143909540719497532153547143515341953140315021439095407194975321535471435153419531403143909540719497535471435153419531403150214390954071949753215354714351534195314031502143909540719497532153547143515341953140314390954071949753547143515341953140315021719497532153547143515341953143909540719497535471534140315021439095407194975321539531403143909540a27585327532803253414031502143902130)) = box22604_13_gram20_run0 := by decide +kernel

private def box22604_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram20_run0.bind (run row22604Orientation.signs 32 0x7194975363525471435153419531403143909540654071949753547143515341953140315021439095407194975321535471435153419531403150214390954071949753215354714351534195314031439095407194975354714351534195314031502143909540719497532153547143515341953140315021439095407194975321535471435153419531403143909540719497535471435153419531403150217194))).map Grid.toRows)
private def box22604_13_gram20_run32 : Option (Grid 12) := box22604_13_gram20_run32Rows.map Grid.ofRows
private theorem box22604_13_gram20_run32_eq : (box22604_13_gram20_run0.bind (run row22604Orientation.signs 32 0x7194975363525471435153419531403143909540654071949753547143515341953140315021439095407194975321535471435153419531403150214390954071949753215354714351534195314031439095407194975354714351534195314031502143909540719497532153547143515341953140315021439095407194975321535471435153419531403143909540719497535471435153419531403150217194)) = box22604_13_gram20_run32 := by decide +kernel

private def box22604_13_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram20_run32.bind (run row22604Orientation.signs 32 0x71949753635254714351534195314031439095406540719497535471435153419531403150214390954071949753215354714351534195314031502143909540719497532153547143515341953140314390954071949753547143515341953140315021))).map Grid.toRows)
private def box22604_13_gram20_run64 : Option (Grid 12) := box22604_13_gram20_run64Rows.map Grid.ofRows
private theorem box22604_13_gram20_run64_eq : (box22604_13_gram20_run32.bind (run row22604Orientation.signs 32 0x71949753635254714351534195314031439095406540719497535471435153419531403150214390954071949753215354714351534195314031502143909540719497532153547143515341953140314390954071949753547143515341953140315021)) = box22604_13_gram20_run64 := by decide +kernel

private def box22604_13_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram20_run64.bind (run row22604Orientation.signs 18 0x719497536352547143515341953140314390954065407194975354714351534195314031))).map Grid.toRows)
private def box22604_13_gram20_run96 : Option (Grid 12) := box22604_13_gram20_run96Rows.map Grid.ofRows
private theorem box22604_13_gram20_run96_eq : (box22604_13_gram20_run64.bind (run row22604Orientation.signs 18 0x719497536352547143515341953140314390954065407194975354714351534195314031)) = box22604_13_gram20_run96 := by decide +kernel

private theorem box22604_13_gram20_run : box22604_13_gram19_left.bind (run row22604Orientation.signs 114 0x719497536352547143515341953140314390954065407194975354714351534195314031502143909540719497532153547143515341953140315021439095407194975321535471435153419531403143909540719497535471435153419531403150214390954071949753215354714351534195314031502143909540719497532153547143515341953140314390954071949753547143515341953140315021719497532153547143515341953143909540719497535471534140315021439095407194975321539531403143909540a27585327532803253414031502143902130) = box22604_13_gram20_run96 :=
  run_from_eq row22604Orientation.signs 32 82 0x719497536352547143515341953140314390954065407194975354714351534195314031502143909540719497532153547143515341953140315021439095407194975321535471435153419531403143909540719497535471435153419531403150214390954071949753215354714351534195314031502143909540719497532153547143515341953140314390954071949753547143515341953140315021719497532153547143515341953143909540719497535471534140315021439095407194975321539531403143909540a27585327532803253414031502143902130 box22604_13_gram20_run0_eq (run_from_eq row22604Orientation.signs 32 50 0x7194975363525471435153419531403143909540654071949753547143515341953140315021439095407194975321535471435153419531403150214390954071949753215354714351534195314031439095407194975354714351534195314031502143909540719497532153547143515341953140315021439095407194975321535471435153419531403143909540719497535471435153419531403150217194 box22604_13_gram20_run32_eq (run_from_eq row22604Orientation.signs 32 18 0x71949753635254714351534195314031439095406540719497535471435153419531403150214390954071949753215354714351534195314031502143909540719497532153547143515341953140314390954071949753547143515341953140315021 box22604_13_gram20_run64_eq (box22604_13_gram20_run96_eq)))

private def box22604_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram20_run96 0 0 0 9 (62909545861153) false).map Grid.toRows)
private def box22604_13_gram20_left : Option (Grid 12) := box22604_13_gram20_leftRows.map Grid.ofRows
private theorem box22604_13_gram20_left_eq : splitChild? row22604Orientation.signs box22604_13_gram20_run96 0 0 0 9 (62909545861153) false = box22604_13_gram20_left := by decide +kernel

private def box22604_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram20_run96 0 0 0 9 (62909545861153) true).map Grid.toRows)
private def box22604_13_gram20_right : Option (Grid 12) := box22604_13_gram20_rightRows.map Grid.ofRows
private theorem box22604_13_gram20_right_eq : splitChild? row22604Orientation.signs box22604_13_gram20_run96 0 0 0 9 (62909545861153) true = box22604_13_gram20_right := by decide +kernel

private def box22604_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram20_left.bind (run row22604Orientation.signs 32 0x403143907194975321535471974153419531403143909540719497537532547197417341534195314031649043907194975397415341953140316390439095409130))).map Grid.toRows)
private def box22604_13_gram21_run0 : Option (Grid 12) := box22604_13_gram21_run0Rows.map Grid.ofRows
private theorem box22604_13_gram21_run0_eq : (box22604_13_gram20_left.bind (run row22604Orientation.signs 32 0x403143907194975321535471974153419531403143909540719497537532547197417341534195314031649043907194975397415341953140316390439095409130)) = box22604_13_gram21_run0 := by decide +kernel

private def box22604_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram21_run0.bind (run row22604Orientation.signs 1 0x4031))).map Grid.toRows)
private def box22604_13_gram21_run32 : Option (Grid 12) := box22604_13_gram21_run32Rows.map Grid.ofRows
private theorem box22604_13_gram21_run32_eq : (box22604_13_gram21_run0.bind (run row22604Orientation.signs 1 0x4031)) = box22604_13_gram21_run32 := by decide +kernel

private theorem box22604_13_gram21_run : box22604_13_gram20_left.bind (run row22604Orientation.signs 33 0x403143907194975321535471974153419531403143909540719497537532547197417341534195314031649043907194975397415341953140316390439095409130) = box22604_13_gram21_run32 :=
  run_from_eq row22604Orientation.signs 32 1 0x403143907194975321535471974153419531403143909540719497537532547197417341534195314031649043907194975397415341953140316390439095409130 box22604_13_gram21_run0_eq (box22604_13_gram21_run32_eq)

private def box22604_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram21_run32 0 0 2 3 (34092341381194) false).map Grid.toRows)
private def box22604_13_gram21_left : Option (Grid 12) := box22604_13_gram21_leftRows.map Grid.ofRows
private theorem box22604_13_gram21_left_eq : splitChild? row22604Orientation.signs box22604_13_gram21_run32 0 0 2 3 (34092341381194) false = box22604_13_gram21_left := by decide +kernel

private def box22604_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_13_gram21_run32 0 0 2 3 (34092341381194) true).map Grid.toRows)
private def box22604_13_gram21_right : Option (Grid 12) := box22604_13_gram21_rightRows.map Grid.ofRows
private theorem box22604_13_gram21_right_eq : splitChild? row22604Orientation.signs box22604_13_gram21_run32 0 0 2 3 (34092341381194) true = box22604_13_gram21_right := by decide +kernel

private def box22604_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram21_left.bind (run row22604Orientation.signs 32 0xa263a25363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8324031a4904390a46085a6a386a395a095a285a253a8329531403143909540654085a6a386a395a893a352a05254715341403143906540a296a386a27571949753a36263529832853275325471974173415341953192314031502143909540654092302130))).map Grid.toRows)
private def box22604_13_gram22_run0 : Option (Grid 12) := box22604_13_gram22_run0Rows.map Grid.ofRows
private theorem box22604_13_gram22_run0_eq : (box22604_13_gram21_left.bind (run row22604Orientation.signs 32 0xa263a25363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8324031a4904390a46085a6a386a395a095a285a253a8329531403143909540654085a6a386a395a893a352a05254715341403143906540a296a386a27571949753a36263529832853275325471974173415341953192314031502143909540654092302130)) = box22604_13_gram22_run0 := by decide +kernel

private def box22604_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram22_run0.bind (run row22604Orientation.signs 32 0xa263a25363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8324031a4904390a46085a6a386a395a095a285a253a8329531403143909540654085a6a386))).map Grid.toRows)
private def box22604_13_gram22_run32 : Option (Grid 12) := box22604_13_gram22_run32Rows.map Grid.ofRows
private theorem box22604_13_gram22_run32_eq : (box22604_13_gram22_run0.bind (run row22604Orientation.signs 32 0xa263a25363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8324031a4904390a46085a6a386a395a095a285a253a8329531403143909540654085a6a386)) = box22604_13_gram22_run32 := by decide +kernel

private def box22604_13_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram22_run32.bind (run row22604Orientation.signs 4 0xa263a25363a2a382))).map Grid.toRows)
private def box22604_13_gram22_run64 : Option (Grid 12) := box22604_13_gram22_run64Rows.map Grid.ofRows
private theorem box22604_13_gram22_run64_eq : (box22604_13_gram22_run32.bind (run row22604Orientation.signs 4 0xa263a25363a2a382)) = box22604_13_gram22_run64 := by decide +kernel

private theorem box22604_13_gram22_run : box22604_13_gram21_left.bind (run row22604Orientation.signs 68 0xa263a25363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8324031a4904390a46085a6a386a395a095a285a253a8329531403143909540654085a6a386a395a893a352a05254715341403143906540a296a386a27571949753a36263529832853275325471974173415341953192314031502143909540654092302130) = box22604_13_gram22_run64 :=
  run_from_eq row22604Orientation.signs 32 36 0xa263a25363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8324031a4904390a46085a6a386a395a095a285a253a8329531403143909540654085a6a386a395a893a352a05254715341403143906540a296a386a27571949753a36263529832853275325471974173415341953192314031502143909540654092302130 box22604_13_gram22_run0_eq (run_from_eq row22604Orientation.signs 32 4 0xa263a25363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8324031a4904390a46085a6a386a395a095a285a253a8329531403143909540654085a6a386 box22604_13_gram22_run32_eq (box22604_13_gram22_run64_eq))

def box22604_13_gram22 : Tree 12 := .close 68 0xa263a25363a2a3825382a832a39085a6a09595a3a093a2538253a04365a2a3825382a8324031a4904390a46085a6a386a395a095a285a253a8329531403143909540654085a6a386a395a893a352a05254715341403143906540a296a386a27571949753a36263529832853275325471974173415341953192314031502143909540654092302130
private theorem box22604_13_gram22_checked : box22604_13_gram22.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box22604_13_gram22_run (by decide +kernel)

private def box22604_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram21_right.bind (run row22604Orientation.signs 6 0x312021533251532121305320))).map Grid.toRows)
private def box22604_13_gram23_run0 : Option (Grid 12) := box22604_13_gram23_run0Rows.map Grid.ofRows
private theorem box22604_13_gram23_run0_eq : (box22604_13_gram21_right.bind (run row22604Orientation.signs 6 0x312021533251532121305320)) = box22604_13_gram23_run0 := by decide +kernel

private theorem box22604_13_gram23_run : box22604_13_gram21_right.bind (run row22604Orientation.signs 6 0x312021533251532121305320) = box22604_13_gram23_run0 :=
  box22604_13_gram23_run0_eq

def box22604_13_gram23 : Tree 12 := .close 6 0x312021533251532121305320
private theorem box22604_13_gram23_checked : box22604_13_gram23.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box22604_13_gram23_run (by decide +kernel)

def box22604_13_gram21 : Tree 12 := .split 33 0x403143907194975321535471974153419531403143909540719497537532547197417341534195314031649043907194975397415341953140316390439095409130 2 3 (34092341381194) box22604_13_gram22 box22604_13_gram23
private theorem box22604_13_gram21_checked : box22604_13_gram21.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box22604_13_gram21_run box22604_13_gram21_left_eq box22604_13_gram21_right_eq box22604_13_gram22_checked box22604_13_gram23_checked

private def box22604_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram20_right.bind (run row22604Orientation.signs 32 0x32a5a2838253a8325341439085a6a386a3956352a8325471954154314031a890439095406540a386a395a095a27571949753a8b2a352a05275325471435197419541734153415431503140314390a29671949753a36275325471435197419541734153415431403164906390439092309130))).map Grid.toRows)
private def box22604_13_gram24_run0 : Option (Grid 12) := box22604_13_gram24_run0Rows.map Grid.ofRows
private theorem box22604_13_gram24_run0_eq : (box22604_13_gram20_right.bind (run row22604Orientation.signs 32 0x32a5a2838253a8325341439085a6a386a3956352a8325471954154314031a890439095406540a386a395a095a27571949753a8b2a352a05275325471435197419541734153415431503140314390a29671949753a36275325471435197419541734153415431403164906390439092309130)) = box22604_13_gram24_run0 := by decide +kernel

private def box22604_13_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram24_run0.bind (run row22604Orientation.signs 25 0x32a5a2838253a8325341439085a6a386a3956352a8325471954154314031a890439095406540a386a395a095a27571949753))).map Grid.toRows)
private def box22604_13_gram24_run32 : Option (Grid 12) := box22604_13_gram24_run32Rows.map Grid.ofRows
private theorem box22604_13_gram24_run32_eq : (box22604_13_gram24_run0.bind (run row22604Orientation.signs 25 0x32a5a2838253a8325341439085a6a386a3956352a8325471954154314031a890439095406540a386a395a095a27571949753)) = box22604_13_gram24_run32 := by decide +kernel

private theorem box22604_13_gram24_run : box22604_13_gram20_right.bind (run row22604Orientation.signs 57 0x32a5a2838253a8325341439085a6a386a3956352a8325471954154314031a890439095406540a386a395a095a27571949753a8b2a352a05275325471435197419541734153415431503140314390a29671949753a36275325471435197419541734153415431403164906390439092309130) = box22604_13_gram24_run32 :=
  run_from_eq row22604Orientation.signs 32 25 0x32a5a2838253a8325341439085a6a386a3956352a8325471954154314031a890439095406540a386a395a095a27571949753a8b2a352a05275325471435197419541734153415431503140314390a29671949753a36275325471435197419541734153415431403164906390439092309130 box22604_13_gram24_run0_eq (box22604_13_gram24_run32_eq)

def box22604_13_gram24 : Tree 12 := .close 57 0x32a5a2838253a8325341439085a6a386a3956352a8325471954154314031a890439095406540a386a395a095a27571949753a8b2a352a05275325471435197419541734153415431503140314390a29671949753a36275325471435197419541734153415431403164906390439092309130
private theorem box22604_13_gram24_checked : box22604_13_gram24.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box22604_13_gram24_run (by decide +kernel)

def box22604_13_gram20 : Tree 12 := .split 114 0x719497536352547143515341953140314390954065407194975354714351534195314031502143909540719497532153547143515341953140315021439095407194975321535471435153419531403143909540719497535471435153419531403150214390954071949753215354714351534195314031502143909540719497532153547143515341953140314390954071949753547143515341953140315021719497532153547143515341953143909540719497535471534140315021439095407194975321539531403143909540a27585327532803253414031502143902130 0 9 (62909545861153) box22604_13_gram21 box22604_13_gram24
private theorem box22604_13_gram20_checked : box22604_13_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box22604_13_gram20_run box22604_13_gram20_left_eq box22604_13_gram20_right_eq box22604_13_gram21_checked box22604_13_gram24_checked

private def box22604_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram19_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_13_gram25_run0 : Option (Grid 12) := box22604_13_gram25_run0Rows.map Grid.ofRows
private theorem box22604_13_gram25_run0_eq : (box22604_13_gram19_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_13_gram25_run0 := by decide +kernel

private theorem box22604_13_gram25_run : box22604_13_gram19_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_13_gram25_run0 :=
  box22604_13_gram25_run0_eq

def box22604_13_gram25 : Tree 12 := .close 2 0x50212130
private theorem box22604_13_gram25_checked : box22604_13_gram25.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box22604_13_gram25_run (by decide +kernel)

def box22604_13_gram19 : Tree 12 := .split 12 0x43515471715454719541543143919130a496a09664909140 2 3 (40502390660060) box22604_13_gram20 box22604_13_gram25
private theorem box22604_13_gram19_checked : box22604_13_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_13_gram19_run box22604_13_gram19_left_eq box22604_13_gram19_right_eq box22604_13_gram20_checked box22604_13_gram25_checked

def box22604_13_gram1 : Tree 12 := .split 0 0x0 0 9 (51167127941545) box22604_13_gram2 box22604_13_gram19
private theorem box22604_13_gram1_checked : box22604_13_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_13_gram1_run box22604_13_gram1_left_eq box22604_13_gram1_right_eq box22604_13_gram2_checked box22604_13_gram19_checked

private def box22604_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_13_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_13_gram26_run0 : Option (Grid 12) := box22604_13_gram26_run0Rows.map Grid.ofRows
private theorem box22604_13_gram26_run0_eq : (box22604_13_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_13_gram26_run0 := by decide +kernel

private theorem box22604_13_gram26_run : box22604_13_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_13_gram26_run0 :=
  box22604_13_gram26_run0_eq

def box22604_13_gram26 : Tree 12 := .close 1 0x3120
private theorem box22604_13_gram26_checked : box22604_13_gram26.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_13_gram26_run (by decide +kernel)

def box22604_13_gram0 : Tree 12 := .split 9 0x215332102153a8b273827351853132802130 2 3 (53322489217793) box22604_13_gram1 box22604_13_gram26
private theorem box22604_13_gram0_checked : box22604_13_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_13_start = true :=
  Tree.checkToFrom_split_eq box22604_13_gram0_run box22604_13_gram0_left_eq box22604_13_gram0_right_eq box22604_13_gram1_checked box22604_13_gram26_checked

def box22604_13 : CoherenceTree 12 := .box box22604_13_gram0

theorem box22604_13_checked : box22604_13.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box22604_13_gram0)
    box22604_13_start_eq box22604_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
