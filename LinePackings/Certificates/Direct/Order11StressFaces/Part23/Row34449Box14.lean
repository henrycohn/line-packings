module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part23.Row34449Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 34449 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box34449_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row34449Pattern row34449Cuts (200235844854287, 200665709920282)))).map Grid.toRows)
private def box34449_14_start : Option (Grid 11) := box34449_14_startRows.map Grid.ofRows
private theorem box34449_14_start_eq : (some (angleStart row34449Pattern row34449Cuts (200235844854287, 200665709920282))) = box34449_14_start := by decide +kernel

private def box34449_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_start.bind (run row34449Orientation.signs 2 0x70323270))).map Grid.toRows)
private def box34449_14_gram0_run0 : Option (Grid 11) := box34449_14_gram0_run0Rows.map Grid.ofRows
private theorem box34449_14_gram0_run0_eq : (box34449_14_start.bind (run row34449Orientation.signs 2 0x70323270)) = box34449_14_gram0_run0 := by decide +kernel

private theorem box34449_14_gram0_run : box34449_14_start.bind (run row34449Orientation.signs 2 0x70323270) = box34449_14_gram0_run0 :=
  box34449_14_gram0_run0_eq

private def box34449_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram0_run0 0 0 1 9 (102039267064658) false).map Grid.toRows)
private def box34449_14_gram0_left : Option (Grid 11) := box34449_14_gram0_leftRows.map Grid.ofRows
private theorem box34449_14_gram0_left_eq : splitChild? row34449Orientation.signs box34449_14_gram0_run0 0 0 1 9 (102039267064658) false = box34449_14_gram0_left := by decide +kernel

private def box34449_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram0_run0 0 0 1 9 (102039267064658) true).map Grid.toRows)
private def box34449_14_gram0_right : Option (Grid 11) := box34449_14_gram0_rightRows.map Grid.ofRows
private theorem box34449_14_gram0_right_eq : splitChild? row34449Orientation.signs box34449_14_gram0_run0 0 0 1 9 (102039267064658) true = box34449_14_gram0_right := by decide +kernel

private theorem box34449_14_gram1_run : box34449_14_gram0_left.bind (run row34449Orientation.signs 0 0x0) = box34449_14_gram0_left :=
  run_from_zero row34449Orientation.signs 0 box34449_14_gram0_left

private def box34449_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram0_left 0 0 3 9 (-102039267064658) false).map Grid.toRows)
private def box34449_14_gram1_left : Option (Grid 11) := box34449_14_gram1_leftRows.map Grid.ofRows
private theorem box34449_14_gram1_left_eq : splitChild? row34449Orientation.signs box34449_14_gram0_left 0 0 3 9 (-102039267064658) false = box34449_14_gram1_left := by decide +kernel

private def box34449_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram0_left 0 0 3 9 (-102039267064658) true).map Grid.toRows)
private def box34449_14_gram1_right : Option (Grid 11) := box34449_14_gram1_rightRows.map Grid.ofRows
private theorem box34449_14_gram1_right_eq : splitChild? row34449Orientation.signs box34449_14_gram0_left 0 0 3 9 (-102039267064658) true = box34449_14_gram1_right := by decide +kernel

private def box34449_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram1_left.bind (run row34449Orientation.signs 2 0xa9539043))).map Grid.toRows)
private def box34449_14_gram2_run0 : Option (Grid 11) := box34449_14_gram2_run0Rows.map Grid.ofRows
private theorem box34449_14_gram2_run0_eq : (box34449_14_gram1_left.bind (run row34449Orientation.signs 2 0xa9539043)) = box34449_14_gram2_run0 := by decide +kernel

private theorem box34449_14_gram2_run : box34449_14_gram1_left.bind (run row34449Orientation.signs 2 0xa9539043) = box34449_14_gram2_run0 :=
  box34449_14_gram2_run0_eq

private def box34449_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram2_run0 0 0 1 9 (52726045636846) false).map Grid.toRows)
private def box34449_14_gram2_left : Option (Grid 11) := box34449_14_gram2_leftRows.map Grid.ofRows
private theorem box34449_14_gram2_left_eq : splitChild? row34449Orientation.signs box34449_14_gram2_run0 0 0 1 9 (52726045636846) false = box34449_14_gram2_left := by decide +kernel

private def box34449_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram2_run0 0 0 1 9 (52726045636846) true).map Grid.toRows)
private def box34449_14_gram2_right : Option (Grid 11) := box34449_14_gram2_rightRows.map Grid.ofRows
private theorem box34449_14_gram2_right_eq : splitChild? row34449Orientation.signs box34449_14_gram2_run0 0 0 1 9 (52726045636846) true = box34449_14_gram2_right := by decide +kernel

private theorem box34449_14_gram3_run : box34449_14_gram2_left.bind (run row34449Orientation.signs 0 0x0) = box34449_14_gram2_left :=
  run_from_zero row34449Orientation.signs 0 box34449_14_gram2_left

private def box34449_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram2_left 0 0 3 9 (-147544274909027) false).map Grid.toRows)
private def box34449_14_gram3_left : Option (Grid 11) := box34449_14_gram3_leftRows.map Grid.ofRows
private theorem box34449_14_gram3_left_eq : splitChild? row34449Orientation.signs box34449_14_gram2_left 0 0 3 9 (-147544274909027) false = box34449_14_gram3_left := by decide +kernel

private def box34449_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram2_left 0 0 3 9 (-147544274909027) true).map Grid.toRows)
private def box34449_14_gram3_right : Option (Grid 11) := box34449_14_gram3_rightRows.map Grid.ofRows
private theorem box34449_14_gram3_right_eq : splitChild? row34449Orientation.signs box34449_14_gram2_left 0 0 3 9 (-147544274909027) true = box34449_14_gram3_right := by decide +kernel

private def box34449_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram3_left.bind (run row34449Orientation.signs 1 0x7398))).map Grid.toRows)
private def box34449_14_gram4_run0 : Option (Grid 11) := box34449_14_gram4_run0Rows.map Grid.ofRows
private theorem box34449_14_gram4_run0_eq : (box34449_14_gram3_left.bind (run row34449Orientation.signs 1 0x7398)) = box34449_14_gram4_run0 := by decide +kernel

private theorem box34449_14_gram4_run : box34449_14_gram3_left.bind (run row34449Orientation.signs 1 0x7398) = box34449_14_gram4_run0 :=
  box34449_14_gram4_run0_eq

def box34449_14_gram4 : Tree 11 := .close 1 0x7398
private theorem box34449_14_gram4_checked : box34449_14_gram4.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram4_run (by decide +kernel)

private def box34449_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram3_right.bind (run row34449Orientation.signs 1 0x8793))).map Grid.toRows)
private def box34449_14_gram5_run0 : Option (Grid 11) := box34449_14_gram5_run0Rows.map Grid.ofRows
private theorem box34449_14_gram5_run0_eq : (box34449_14_gram3_right.bind (run row34449Orientation.signs 1 0x8793)) = box34449_14_gram5_run0 := by decide +kernel

private theorem box34449_14_gram5_run : box34449_14_gram3_right.bind (run row34449Orientation.signs 1 0x8793) = box34449_14_gram5_run0 :=
  box34449_14_gram5_run0_eq

private def box34449_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram5_run0 0 0 1 9 (28069434922940) false).map Grid.toRows)
private def box34449_14_gram5_left : Option (Grid 11) := box34449_14_gram5_leftRows.map Grid.ofRows
private theorem box34449_14_gram5_left_eq : splitChild? row34449Orientation.signs box34449_14_gram5_run0 0 0 1 9 (28069434922940) false = box34449_14_gram5_left := by decide +kernel

private def box34449_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram5_run0 0 0 1 9 (28069434922940) true).map Grid.toRows)
private def box34449_14_gram5_right : Option (Grid 11) := box34449_14_gram5_rightRows.map Grid.ofRows
private theorem box34449_14_gram5_right_eq : splitChild? row34449Orientation.signs box34449_14_gram5_run0 0 0 1 9 (28069434922940) true = box34449_14_gram5_right := by decide +kernel

private def box34449_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram5_left.bind (run row34449Orientation.signs 8 0x7681a951a795a165719486917591965196419431))).map Grid.toRows)
private def box34449_14_gram6_run0 : Option (Grid 11) := box34449_14_gram6_run0Rows.map Grid.ofRows
private theorem box34449_14_gram6_run0_eq : (box34449_14_gram5_left.bind (run row34449Orientation.signs 8 0x7681a951a795a165719486917591965196419431)) = box34449_14_gram6_run0 := by decide +kernel

private def box34449_14_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram6_run0.bind (run row34449Orientation.signs 2 0x7681a951))).map Grid.toRows)
private def box34449_14_gram6_run8 : Option (Grid 11) := box34449_14_gram6_run8Rows.map Grid.ofRows
private theorem box34449_14_gram6_run8_eq : (box34449_14_gram6_run0.bind (run row34449Orientation.signs 2 0x7681a951)) = box34449_14_gram6_run8 := by decide +kernel

private theorem box34449_14_gram6_run : box34449_14_gram5_left.bind (run row34449Orientation.signs 10 0x7681a951a795a165719486917591965196419431) = box34449_14_gram6_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x7681a951a795a165719486917591965196419431 box34449_14_gram6_run0_eq (box34449_14_gram6_run8_eq)

private def box34449_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram6_run8 0 0 3 9 (-124791770986843) false).map Grid.toRows)
private def box34449_14_gram6_left : Option (Grid 11) := box34449_14_gram6_leftRows.map Grid.ofRows
private theorem box34449_14_gram6_left_eq : splitChild? row34449Orientation.signs box34449_14_gram6_run8 0 0 3 9 (-124791770986843) false = box34449_14_gram6_left := by decide +kernel

private def box34449_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram6_run8 0 0 3 9 (-124791770986843) true).map Grid.toRows)
private def box34449_14_gram6_right : Option (Grid 11) := box34449_14_gram6_rightRows.map Grid.ofRows
private theorem box34449_14_gram6_right_eq : splitChild? row34449Orientation.signs box34449_14_gram6_run8 0 0 3 9 (-124791770986843) true = box34449_14_gram6_right := by decide +kernel

private def box34449_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram6_left.bind (run row34449Orientation.signs 8 0x8073708280728291826121303210328782a62196706487938193a273927380736072703286917691327021309387719496748793709394739073a75376919681a3987398759381939031))).map Grid.toRows)
private def box34449_14_gram7_run0 : Option (Grid 11) := box34449_14_gram7_run0Rows.map Grid.ofRows
private theorem box34449_14_gram7_run0_eq : (box34449_14_gram6_left.bind (run row34449Orientation.signs 8 0x8073708280728291826121303210328782a62196706487938193a273927380736072703286917691327021309387719496748793709394739073a75376919681a3987398759381939031)) = box34449_14_gram7_run0 := by decide +kernel

private def box34449_14_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram7_run0.bind (run row34449Orientation.signs 8 0x8073708280728291826121303210328782a62196706487938193a273927380736072703286917691327021309387719496748793709394739073))).map Grid.toRows)
private def box34449_14_gram7_run8 : Option (Grid 11) := box34449_14_gram7_run8Rows.map Grid.ofRows
private theorem box34449_14_gram7_run8_eq : (box34449_14_gram7_run0.bind (run row34449Orientation.signs 8 0x8073708280728291826121303210328782a62196706487938193a273927380736072703286917691327021309387719496748793709394739073)) = box34449_14_gram7_run8 := by decide +kernel

private def box34449_14_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram7_run8.bind (run row34449Orientation.signs 8 0x8073708280728291826121303210328782a62196706487938193a2739273807360727032869176913270))).map Grid.toRows)
private def box34449_14_gram7_run16 : Option (Grid 11) := box34449_14_gram7_run16Rows.map Grid.ofRows
private theorem box34449_14_gram7_run16_eq : (box34449_14_gram7_run8.bind (run row34449Orientation.signs 8 0x8073708280728291826121303210328782a62196706487938193a2739273807360727032869176913270)) = box34449_14_gram7_run16 := by decide +kernel

private def box34449_14_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram7_run16.bind (run row34449Orientation.signs 8 0x8073708280728291826121303210328782a62196706487938193))).map Grid.toRows)
private def box34449_14_gram7_run24 : Option (Grid 11) := box34449_14_gram7_run24Rows.map Grid.ofRows
private theorem box34449_14_gram7_run24_eq : (box34449_14_gram7_run16.bind (run row34449Orientation.signs 8 0x8073708280728291826121303210328782a62196706487938193)) = box34449_14_gram7_run24 := by decide +kernel

private def box34449_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram7_run24.bind (run row34449Orientation.signs 5 0x80737082807282918261))).map Grid.toRows)
private def box34449_14_gram7_run32 : Option (Grid 11) := box34449_14_gram7_run32Rows.map Grid.ofRows
private theorem box34449_14_gram7_run32_eq : (box34449_14_gram7_run24.bind (run row34449Orientation.signs 5 0x80737082807282918261)) = box34449_14_gram7_run32 := by decide +kernel

private theorem box34449_14_gram7_run : box34449_14_gram6_left.bind (run row34449Orientation.signs 37 0x8073708280728291826121303210328782a62196706487938193a273927380736072703286917691327021309387719496748793709394739073a75376919681a3987398759381939031) = box34449_14_gram7_run32 :=
  run_from_eq row34449Orientation.signs 8 29 0x8073708280728291826121303210328782a62196706487938193a273927380736072703286917691327021309387719496748793709394739073a75376919681a3987398759381939031 box34449_14_gram7_run0_eq (run_from_eq row34449Orientation.signs 8 21 0x8073708280728291826121303210328782a62196706487938193a273927380736072703286917691327021309387719496748793709394739073 box34449_14_gram7_run8_eq (run_from_eq row34449Orientation.signs 8 13 0x8073708280728291826121303210328782a62196706487938193a2739273807360727032869176913270 box34449_14_gram7_run16_eq (run_from_eq row34449Orientation.signs 8 5 0x8073708280728291826121303210328782a62196706487938193 box34449_14_gram7_run24_eq (box34449_14_gram7_run32_eq))))

def box34449_14_gram7 : Tree 11 := .close 37 0x8073708280728291826121303210328782a62196706487938193a273927380736072703286917691327021309387719496748793709394739073a75376919681a3987398759381939031
private theorem box34449_14_gram7_checked : box34449_14_gram7.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram7_run (by decide +kernel)

private def box34449_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram6_right.bind (run row34449Orientation.signs 8 0x6074706460727691968196717031719481939431))).map Grid.toRows)
private def box34449_14_gram8_run0 : Option (Grid 11) := box34449_14_gram8_run0Rows.map Grid.ofRows
private theorem box34449_14_gram8_run0_eq : (box34449_14_gram6_right.bind (run row34449Orientation.signs 8 0x6074706460727691968196717031719481939431)) = box34449_14_gram8_run0 := by decide +kernel

private def box34449_14_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram8_run0.bind (run row34449Orientation.signs 2 0x60747064))).map Grid.toRows)
private def box34449_14_gram8_run8 : Option (Grid 11) := box34449_14_gram8_run8Rows.map Grid.ofRows
private theorem box34449_14_gram8_run8_eq : (box34449_14_gram8_run0.bind (run row34449Orientation.signs 2 0x60747064)) = box34449_14_gram8_run8 := by decide +kernel

private theorem box34449_14_gram8_run : box34449_14_gram6_right.bind (run row34449Orientation.signs 10 0x6074706460727691968196717031719481939431) = box34449_14_gram8_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x6074706460727691968196717031719481939431 box34449_14_gram8_run0_eq (box34449_14_gram8_run8_eq)

def box34449_14_gram8 : Tree 11 := .close 10 0x6074706460727691968196717031719481939431
private theorem box34449_14_gram8_checked : box34449_14_gram8.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram8_run (by decide +kernel)

def box34449_14_gram6 : Tree 11 := .split 10 0x7681a951a795a165719486917591965196419431 3 9 (-124791770986843) box34449_14_gram7 box34449_14_gram8
private theorem box34449_14_gram6_checked : box34449_14_gram6.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram6_run box34449_14_gram6_left_eq box34449_14_gram6_right_eq box34449_14_gram7_checked box34449_14_gram8_checked

private def box34449_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram5_right.bind (run row34449Orientation.signs 4 0x7681879171949431))).map Grid.toRows)
private def box34449_14_gram9_run0 : Option (Grid 11) := box34449_14_gram9_run0Rows.map Grid.ofRows
private theorem box34449_14_gram9_run0_eq : (box34449_14_gram5_right.bind (run row34449Orientation.signs 4 0x7681879171949431)) = box34449_14_gram9_run0 := by decide +kernel

private theorem box34449_14_gram9_run : box34449_14_gram5_right.bind (run row34449Orientation.signs 4 0x7681879171949431) = box34449_14_gram9_run0 :=
  box34449_14_gram9_run0_eq

private def box34449_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram9_run0 0 0 3 9 (-124791770986843) false).map Grid.toRows)
private def box34449_14_gram9_left : Option (Grid 11) := box34449_14_gram9_leftRows.map Grid.ofRows
private theorem box34449_14_gram9_left_eq : splitChild? row34449Orientation.signs box34449_14_gram9_run0 0 0 3 9 (-124791770986843) false = box34449_14_gram9_left := by decide +kernel

private def box34449_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram9_run0 0 0 3 9 (-124791770986843) true).map Grid.toRows)
private def box34449_14_gram9_right : Option (Grid 11) := box34449_14_gram9_rightRows.map Grid.ofRows
private theorem box34449_14_gram9_right_eq : splitChild? row34449Orientation.signs box34449_14_gram9_run0 0 0 3 9 (-124791770986843) true = box34449_14_gram9_right := by decide +kernel

private def box34449_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram9_left.bind (run row34449Orientation.signs 8 0x96a893878793857396728610927380736072768132709387879371437043a3987398))).map Grid.toRows)
private def box34449_14_gram10_run0 : Option (Grid 11) := box34449_14_gram10_run0Rows.map Grid.ofRows
private theorem box34449_14_gram10_run0_eq : (box34449_14_gram9_left.bind (run row34449Orientation.signs 8 0x96a893878793857396728610927380736072768132709387879371437043a3987398)) = box34449_14_gram10_run0 := by decide +kernel

private def box34449_14_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram10_run0.bind (run row34449Orientation.signs 8 0x96a893878793857396728610927380736072))).map Grid.toRows)
private def box34449_14_gram10_run8 : Option (Grid 11) := box34449_14_gram10_run8Rows.map Grid.ofRows
private theorem box34449_14_gram10_run8_eq : (box34449_14_gram10_run0.bind (run row34449Orientation.signs 8 0x96a893878793857396728610927380736072)) = box34449_14_gram10_run8 := by decide +kernel

private def box34449_14_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram10_run8.bind (run row34449Orientation.signs 1 0x96a8))).map Grid.toRows)
private def box34449_14_gram10_run16 : Option (Grid 11) := box34449_14_gram10_run16Rows.map Grid.ofRows
private theorem box34449_14_gram10_run16_eq : (box34449_14_gram10_run8.bind (run row34449Orientation.signs 1 0x96a8)) = box34449_14_gram10_run16 := by decide +kernel

private theorem box34449_14_gram10_run : box34449_14_gram9_left.bind (run row34449Orientation.signs 17 0x96a893878793857396728610927380736072768132709387879371437043a3987398) = box34449_14_gram10_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x96a893878793857396728610927380736072768132709387879371437043a3987398 box34449_14_gram10_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x96a893878793857396728610927380736072 box34449_14_gram10_run8_eq (box34449_14_gram10_run16_eq))

private def box34449_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram10_run16 0 0 1 9 (40397740279893) false).map Grid.toRows)
private def box34449_14_gram10_left : Option (Grid 11) := box34449_14_gram10_leftRows.map Grid.ofRows
private theorem box34449_14_gram10_left_eq : splitChild? row34449Orientation.signs box34449_14_gram10_run16 0 0 1 9 (40397740279893) false = box34449_14_gram10_left := by decide +kernel

private def box34449_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram10_run16 0 0 1 9 (40397740279893) true).map Grid.toRows)
private def box34449_14_gram10_right : Option (Grid 11) := box34449_14_gram10_rightRows.map Grid.ofRows
private theorem box34449_14_gram10_right_eq : splitChild? row34449Orientation.signs box34449_14_gram10_run16 0 0 1 9 (40397740279893) true = box34449_14_gram10_right := by decide +kernel

private def box34449_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram10_left.bind (run row34449Orientation.signs 8 0x3120328782a621966194a2739273a753a7628791869176917591539196815341329096407194619481936072769154919681943190317180))).map Grid.toRows)
private def box34449_14_gram11_run0 : Option (Grid 11) := box34449_14_gram11_run0Rows.map Grid.ofRows
private theorem box34449_14_gram11_run0_eq : (box34449_14_gram10_left.bind (run row34449Orientation.signs 8 0x3120328782a621966194a2739273a753a7628791869176917591539196815341329096407194619481936072769154919681943190317180)) = box34449_14_gram11_run0 := by decide +kernel

private def box34449_14_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram11_run0.bind (run row34449Orientation.signs 8 0x3120328782a621966194a2739273a753a76287918691769175915391968153413290964071946194))).map Grid.toRows)
private def box34449_14_gram11_run8 : Option (Grid 11) := box34449_14_gram11_run8Rows.map Grid.ofRows
private theorem box34449_14_gram11_run8_eq : (box34449_14_gram11_run0.bind (run row34449Orientation.signs 8 0x3120328782a621966194a2739273a753a76287918691769175915391968153413290964071946194)) = box34449_14_gram11_run8 := by decide +kernel

private def box34449_14_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram11_run8.bind (run row34449Orientation.signs 8 0x3120328782a621966194a2739273a753a762879186917691))).map Grid.toRows)
private def box34449_14_gram11_run16 : Option (Grid 11) := box34449_14_gram11_run16Rows.map Grid.ofRows
private theorem box34449_14_gram11_run16_eq : (box34449_14_gram11_run8.bind (run row34449Orientation.signs 8 0x3120328782a621966194a2739273a753a762879186917691)) = box34449_14_gram11_run16 := by decide +kernel

private def box34449_14_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram11_run16.bind (run row34449Orientation.signs 4 0x3120328782a62196))).map Grid.toRows)
private def box34449_14_gram11_run24 : Option (Grid 11) := box34449_14_gram11_run24Rows.map Grid.ofRows
private theorem box34449_14_gram11_run24_eq : (box34449_14_gram11_run16.bind (run row34449Orientation.signs 4 0x3120328782a62196)) = box34449_14_gram11_run24 := by decide +kernel

private theorem box34449_14_gram11_run : box34449_14_gram10_left.bind (run row34449Orientation.signs 28 0x3120328782a621966194a2739273a753a7628791869176917591539196815341329096407194619481936072769154919681943190317180) = box34449_14_gram11_run24 :=
  run_from_eq row34449Orientation.signs 8 20 0x3120328782a621966194a2739273a753a7628791869176917591539196815341329096407194619481936072769154919681943190317180 box34449_14_gram11_run0_eq (run_from_eq row34449Orientation.signs 8 12 0x3120328782a621966194a2739273a753a76287918691769175915391968153413290964071946194 box34449_14_gram11_run8_eq (run_from_eq row34449Orientation.signs 8 4 0x3120328782a621966194a2739273a753a762879186917691 box34449_14_gram11_run16_eq (box34449_14_gram11_run24_eq)))

def box34449_14_gram11 : Tree 11 := .close 28 0x3120328782a621966194a2739273a753a7628791869176917591539196815341329096407194619481936072769154919681943190317180
private theorem box34449_14_gram11_checked : box34449_14_gram11.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram11_run (by decide +kernel)

private def box34449_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram10_right.bind (run row34449Orientation.signs 8 0x85a686a58691859196406540609481935043607276916591549150919681904194319031))).map Grid.toRows)
private def box34449_14_gram12_run0 : Option (Grid 11) := box34449_14_gram12_run0Rows.map Grid.ofRows
private theorem box34449_14_gram12_run0_eq : (box34449_14_gram10_right.bind (run row34449Orientation.signs 8 0x85a686a58691859196406540609481935043607276916591549150919681904194319031)) = box34449_14_gram12_run0 := by decide +kernel

private def box34449_14_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram12_run0.bind (run row34449Orientation.signs 8 0x85a686a586918591964065406094819350436072))).map Grid.toRows)
private def box34449_14_gram12_run8 : Option (Grid 11) := box34449_14_gram12_run8Rows.map Grid.ofRows
private theorem box34449_14_gram12_run8_eq : (box34449_14_gram12_run0.bind (run row34449Orientation.signs 8 0x85a686a586918591964065406094819350436072)) = box34449_14_gram12_run8 := by decide +kernel

private def box34449_14_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram12_run8.bind (run row34449Orientation.signs 2 0x85a686a5))).map Grid.toRows)
private def box34449_14_gram12_run16 : Option (Grid 11) := box34449_14_gram12_run16Rows.map Grid.ofRows
private theorem box34449_14_gram12_run16_eq : (box34449_14_gram12_run8.bind (run row34449Orientation.signs 2 0x85a686a5)) = box34449_14_gram12_run16 := by decide +kernel

private theorem box34449_14_gram12_run : box34449_14_gram10_right.bind (run row34449Orientation.signs 18 0x85a686a58691859196406540609481935043607276916591549150919681904194319031) = box34449_14_gram12_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x85a686a58691859196406540609481935043607276916591549150919681904194319031 box34449_14_gram12_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x85a686a586918591964065406094819350436072 box34449_14_gram12_run8_eq (box34449_14_gram12_run16_eq))

def box34449_14_gram12 : Tree 11 := .close 18 0x85a686a58691859196406540609481935043607276916591549150919681904194319031
private theorem box34449_14_gram12_checked : box34449_14_gram12.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram12_run (by decide +kernel)

def box34449_14_gram10 : Tree 11 := .split 17 0x96a893878793857396728610927380736072768132709387879371437043a3987398 1 9 (40397740279893) box34449_14_gram11 box34449_14_gram12
private theorem box34449_14_gram10_checked : box34449_14_gram10.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram10_run box34449_14_gram10_left_eq box34449_14_gram10_right_eq box34449_14_gram11_checked box34449_14_gram12_checked

private def box34449_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram9_right.bind (run row34449Orientation.signs 8 0x706276919681967171406140762060747064607270327691967132707064607276919681867171949674879381937093964194319031))).map Grid.toRows)
private def box34449_14_gram13_run0 : Option (Grid 11) := box34449_14_gram13_run0Rows.map Grid.ofRows
private theorem box34449_14_gram13_run0_eq : (box34449_14_gram9_right.bind (run row34449Orientation.signs 8 0x706276919681967171406140762060747064607270327691967132707064607276919681867171949674879381937093964194319031)) = box34449_14_gram13_run0 := by decide +kernel

private def box34449_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram13_run0.bind (run row34449Orientation.signs 8 0x7062769196819671714061407620607470646072703276919671327070646072769196818671))).map Grid.toRows)
private def box34449_14_gram13_run8 : Option (Grid 11) := box34449_14_gram13_run8Rows.map Grid.ofRows
private theorem box34449_14_gram13_run8_eq : (box34449_14_gram13_run0.bind (run row34449Orientation.signs 8 0x7062769196819671714061407620607470646072703276919671327070646072769196818671)) = box34449_14_gram13_run8 := by decide +kernel

private def box34449_14_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram13_run8.bind (run row34449Orientation.signs 8 0x70627691968196717140614076206074706460727032))).map Grid.toRows)
private def box34449_14_gram13_run16 : Option (Grid 11) := box34449_14_gram13_run16Rows.map Grid.ofRows
private theorem box34449_14_gram13_run16_eq : (box34449_14_gram13_run8.bind (run row34449Orientation.signs 8 0x70627691968196717140614076206074706460727032)) = box34449_14_gram13_run16 := by decide +kernel

private def box34449_14_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram13_run16.bind (run row34449Orientation.signs 3 0x706276919681))).map Grid.toRows)
private def box34449_14_gram13_run24 : Option (Grid 11) := box34449_14_gram13_run24Rows.map Grid.ofRows
private theorem box34449_14_gram13_run24_eq : (box34449_14_gram13_run16.bind (run row34449Orientation.signs 3 0x706276919681)) = box34449_14_gram13_run24 := by decide +kernel

private theorem box34449_14_gram13_run : box34449_14_gram9_right.bind (run row34449Orientation.signs 27 0x706276919681967171406140762060747064607270327691967132707064607276919681867171949674879381937093964194319031) = box34449_14_gram13_run24 :=
  run_from_eq row34449Orientation.signs 8 19 0x706276919681967171406140762060747064607270327691967132707064607276919681867171949674879381937093964194319031 box34449_14_gram13_run0_eq (run_from_eq row34449Orientation.signs 8 11 0x7062769196819671714061407620607470646072703276919671327070646072769196818671 box34449_14_gram13_run8_eq (run_from_eq row34449Orientation.signs 8 3 0x70627691968196717140614076206074706460727032 box34449_14_gram13_run16_eq (box34449_14_gram13_run24_eq)))

def box34449_14_gram13 : Tree 11 := .close 27 0x706276919681967171406140762060747064607270327691967132707064607276919681867171949674879381937093964194319031
private theorem box34449_14_gram13_checked : box34449_14_gram13.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram13_run (by decide +kernel)

def box34449_14_gram9 : Tree 11 := .split 4 0x7681879171949431 3 9 (-124791770986843) box34449_14_gram10 box34449_14_gram13
private theorem box34449_14_gram9_checked : box34449_14_gram9.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram9_run box34449_14_gram9_left_eq box34449_14_gram9_right_eq box34449_14_gram10_checked box34449_14_gram13_checked

def box34449_14_gram5 : Tree 11 := .split 1 0x8793 1 9 (28069434922940) box34449_14_gram6 box34449_14_gram9
private theorem box34449_14_gram5_checked : box34449_14_gram5.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram5_run box34449_14_gram5_left_eq box34449_14_gram5_right_eq box34449_14_gram6_checked box34449_14_gram9_checked

def box34449_14_gram3 : Tree 11 := .split 0 0x0 3 9 (-147544274909027) box34449_14_gram4 box34449_14_gram5
private theorem box34449_14_gram3_checked : box34449_14_gram3.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram3_run box34449_14_gram3_left_eq box34449_14_gram3_right_eq box34449_14_gram4_checked box34449_14_gram5_checked

private def box34449_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram2_right.bind (run row34449Orientation.signs 2 0xa3989341))).map Grid.toRows)
private def box34449_14_gram14_run0 : Option (Grid 11) := box34449_14_gram14_run0Rows.map Grid.ofRows
private theorem box34449_14_gram14_run0_eq : (box34449_14_gram2_right.bind (run row34449Orientation.signs 2 0xa3989341)) = box34449_14_gram14_run0 := by decide +kernel

private theorem box34449_14_gram14_run : box34449_14_gram2_right.bind (run row34449Orientation.signs 2 0xa3989341) = box34449_14_gram14_run0 :=
  box34449_14_gram14_run0_eq

private def box34449_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram14_run0 0 0 3 9 (-135801344120942) false).map Grid.toRows)
private def box34449_14_gram14_left : Option (Grid 11) := box34449_14_gram14_leftRows.map Grid.ofRows
private theorem box34449_14_gram14_left_eq : splitChild? row34449Orientation.signs box34449_14_gram14_run0 0 0 3 9 (-135801344120942) false = box34449_14_gram14_left := by decide +kernel

private def box34449_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram14_run0 0 0 3 9 (-135801344120942) true).map Grid.toRows)
private def box34449_14_gram14_right : Option (Grid 11) := box34449_14_gram14_rightRows.map Grid.ofRows
private theorem box34449_14_gram14_right_eq : splitChild? row34449Orientation.signs box34449_14_gram14_run0 0 0 3 9 (-135801344120942) true = box34449_14_gram14_right := by decide +kernel

private def box34449_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram14_left.bind (run row34449Orientation.signs 8 0x80648093907386436372607284917681903132708793947384739173714370437398))).map Grid.toRows)
private def box34449_14_gram15_run0 : Option (Grid 11) := box34449_14_gram15_run0Rows.map Grid.ofRows
private theorem box34449_14_gram15_run0_eq : (box34449_14_gram14_left.bind (run row34449Orientation.signs 8 0x80648093907386436372607284917681903132708793947384739173714370437398)) = box34449_14_gram15_run0 := by decide +kernel

private def box34449_14_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram15_run0.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176819031))).map Grid.toRows)
private def box34449_14_gram15_run8 : Option (Grid 11) := box34449_14_gram15_run8Rows.map Grid.ofRows
private theorem box34449_14_gram15_run8_eq : (box34449_14_gram15_run0.bind (run row34449Orientation.signs 8 0x806480939073864363726072849176819031)) = box34449_14_gram15_run8 := by decide +kernel

private def box34449_14_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram15_run8.bind (run row34449Orientation.signs 1 0x8064))).map Grid.toRows)
private def box34449_14_gram15_run16 : Option (Grid 11) := box34449_14_gram15_run16Rows.map Grid.ofRows
private theorem box34449_14_gram15_run16_eq : (box34449_14_gram15_run8.bind (run row34449Orientation.signs 1 0x8064)) = box34449_14_gram15_run16 := by decide +kernel

private theorem box34449_14_gram15_run : box34449_14_gram14_left.bind (run row34449Orientation.signs 17 0x80648093907386436372607284917681903132708793947384739173714370437398) = box34449_14_gram15_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x80648093907386436372607284917681903132708793947384739173714370437398 box34449_14_gram15_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x806480939073864363726072849176819031 box34449_14_gram15_run8_eq (box34449_14_gram15_run16_eq))

def box34449_14_gram15 : Tree 11 := .close 17 0x80648093907386436372607284917681903132708793947384739173714370437398
private theorem box34449_14_gram15_checked : box34449_14_gram15.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram15_run (by decide +kernel)

private def box34449_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram14_right.bind (run row34449Orientation.signs 2 0x85738793))).map Grid.toRows)
private def box34449_14_gram16_run0 : Option (Grid 11) := box34449_14_gram16_run0Rows.map Grid.ofRows
private theorem box34449_14_gram16_run0_eq : (box34449_14_gram14_right.bind (run row34449Orientation.signs 2 0x85738793)) = box34449_14_gram16_run0 := by decide +kernel

private theorem box34449_14_gram16_run : box34449_14_gram14_right.bind (run row34449Orientation.signs 2 0x85738793) = box34449_14_gram16_run0 :=
  box34449_14_gram16_run0_eq

private def box34449_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram16_run0 0 0 1 9 (77382656350752) false).map Grid.toRows)
private def box34449_14_gram16_left : Option (Grid 11) := box34449_14_gram16_leftRows.map Grid.ofRows
private theorem box34449_14_gram16_left_eq : splitChild? row34449Orientation.signs box34449_14_gram16_run0 0 0 1 9 (77382656350752) false = box34449_14_gram16_left := by decide +kernel

private def box34449_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram16_run0 0 0 1 9 (77382656350752) true).map Grid.toRows)
private def box34449_14_gram16_right : Option (Grid 11) := box34449_14_gram16_rightRows.map Grid.ofRows
private theorem box34449_14_gram16_right_eq : splitChild? row34449Orientation.signs box34449_14_gram16_run0 0 0 1 9 (77382656350752) true = box34449_14_gram16_right := by decide +kernel

private theorem box34449_14_gram17_run : box34449_14_gram16_left.bind (run row34449Orientation.signs 0 0x0) = box34449_14_gram16_left :=
  run_from_zero row34449Orientation.signs 0 box34449_14_gram16_left

private def box34449_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram16_left 0 0 3 9 (-118920305592800) false).map Grid.toRows)
private def box34449_14_gram17_left : Option (Grid 11) := box34449_14_gram17_leftRows.map Grid.ofRows
private theorem box34449_14_gram17_left_eq : splitChild? row34449Orientation.signs box34449_14_gram16_left 0 0 3 9 (-118920305592800) false = box34449_14_gram17_left := by decide +kernel

private def box34449_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram16_left 0 0 3 9 (-118920305592800) true).map Grid.toRows)
private def box34449_14_gram17_right : Option (Grid 11) := box34449_14_gram17_rightRows.map Grid.ofRows
private theorem box34449_14_gram17_right_eq : splitChild? row34449Orientation.signs box34449_14_gram16_left 0 0 3 9 (-118920305592800) true = box34449_14_gram17_right := by decide +kernel

private def box34449_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram17_left.bind (run row34449Orientation.signs 8 0x8670607276818793857371437043a3987398a795759371938093a953904194319031))).map Grid.toRows)
private def box34449_14_gram18_run0 : Option (Grid 11) := box34449_14_gram18_run0Rows.map Grid.ofRows
private theorem box34449_14_gram18_run0_eq : (box34449_14_gram17_left.bind (run row34449Orientation.signs 8 0x8670607276818793857371437043a3987398a795759371938093a953904194319031)) = box34449_14_gram18_run0 := by decide +kernel

private def box34449_14_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram18_run0.bind (run row34449Orientation.signs 8 0x8670607276818793857371437043a3987398))).map Grid.toRows)
private def box34449_14_gram18_run8 : Option (Grid 11) := box34449_14_gram18_run8Rows.map Grid.ofRows
private theorem box34449_14_gram18_run8_eq : (box34449_14_gram18_run0.bind (run row34449Orientation.signs 8 0x8670607276818793857371437043a3987398)) = box34449_14_gram18_run8 := by decide +kernel

private def box34449_14_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram18_run8.bind (run row34449Orientation.signs 1 0x8670))).map Grid.toRows)
private def box34449_14_gram18_run16 : Option (Grid 11) := box34449_14_gram18_run16Rows.map Grid.ofRows
private theorem box34449_14_gram18_run16_eq : (box34449_14_gram18_run8.bind (run row34449Orientation.signs 1 0x8670)) = box34449_14_gram18_run16 := by decide +kernel

private theorem box34449_14_gram18_run : box34449_14_gram17_left.bind (run row34449Orientation.signs 17 0x8670607276818793857371437043a3987398a795759371938093a953904194319031) = box34449_14_gram18_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x8670607276818793857371437043a3987398a795759371938093a953904194319031 box34449_14_gram18_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x8670607276818793857371437043a3987398 box34449_14_gram18_run8_eq (box34449_14_gram18_run16_eq))

private def box34449_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram18_run16 0 0 1 9 (65054350993799) false).map Grid.toRows)
private def box34449_14_gram18_left : Option (Grid 11) := box34449_14_gram18_leftRows.map Grid.ofRows
private theorem box34449_14_gram18_left_eq : splitChild? row34449Orientation.signs box34449_14_gram18_run16 0 0 1 9 (65054350993799) false = box34449_14_gram18_left := by decide +kernel

private def box34449_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram18_run16 0 0 1 9 (65054350993799) true).map Grid.toRows)
private def box34449_14_gram18_right : Option (Grid 11) := box34449_14_gram18_rightRows.map Grid.ofRows
private theorem box34449_14_gram18_right_eq : splitChild? row34449Orientation.signs box34449_14_gram18_run16 0 0 1 9 (65054350993799) true = box34449_14_gram18_right := by decide +kernel

private def box34449_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram18_left.bind (run row34449Orientation.signs 8 0x539885a686a586919640654065a8607286917691859196816081504196a871959674759381937093a9535491539194319031))).map Grid.toRows)
private def box34449_14_gram19_run0 : Option (Grid 11) := box34449_14_gram19_run0Rows.map Grid.ofRows
private theorem box34449_14_gram19_run0_eq : (box34449_14_gram18_left.bind (run row34449Orientation.signs 8 0x539885a686a586919640654065a8607286917691859196816081504196a871959674759381937093a9535491539194319031)) = box34449_14_gram19_run0 := by decide +kernel

private def box34449_14_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram19_run0.bind (run row34449Orientation.signs 8 0x539885a686a586919640654065a8607286917691859196816081504196a871959674))).map Grid.toRows)
private def box34449_14_gram19_run8 : Option (Grid 11) := box34449_14_gram19_run8Rows.map Grid.ofRows
private theorem box34449_14_gram19_run8_eq : (box34449_14_gram19_run0.bind (run row34449Orientation.signs 8 0x539885a686a586919640654065a8607286917691859196816081504196a871959674)) = box34449_14_gram19_run8 := by decide +kernel

private def box34449_14_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram19_run8.bind (run row34449Orientation.signs 8 0x539885a686a586919640654065a860728691))).map Grid.toRows)
private def box34449_14_gram19_run16 : Option (Grid 11) := box34449_14_gram19_run16Rows.map Grid.ofRows
private theorem box34449_14_gram19_run16_eq : (box34449_14_gram19_run8.bind (run row34449Orientation.signs 8 0x539885a686a586919640654065a860728691)) = box34449_14_gram19_run16 := by decide +kernel

private def box34449_14_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram19_run16.bind (run row34449Orientation.signs 1 0x5398))).map Grid.toRows)
private def box34449_14_gram19_run24 : Option (Grid 11) := box34449_14_gram19_run24Rows.map Grid.ofRows
private theorem box34449_14_gram19_run24_eq : (box34449_14_gram19_run16.bind (run row34449Orientation.signs 1 0x5398)) = box34449_14_gram19_run24 := by decide +kernel

private theorem box34449_14_gram19_run : box34449_14_gram18_left.bind (run row34449Orientation.signs 25 0x539885a686a586919640654065a8607286917691859196816081504196a871959674759381937093a9535491539194319031) = box34449_14_gram19_run24 :=
  run_from_eq row34449Orientation.signs 8 17 0x539885a686a586919640654065a8607286917691859196816081504196a871959674759381937093a9535491539194319031 box34449_14_gram19_run0_eq (run_from_eq row34449Orientation.signs 8 9 0x539885a686a586919640654065a8607286917691859196816081504196a871959674 box34449_14_gram19_run8_eq (run_from_eq row34449Orientation.signs 8 1 0x539885a686a586919640654065a860728691 box34449_14_gram19_run16_eq (box34449_14_gram19_run24_eq)))

def box34449_14_gram19 : Tree 11 := .close 25 0x539885a686a586919640654065a8607286917691859196816081504196a871959674759381937093a9535491539194319031
private theorem box34449_14_gram19_checked : box34449_14_gram19.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram19_run (by decide +kernel)

private def box34449_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram18_right.bind (run row34449Orientation.signs 8 0x6591968196a886703270706276816081a98571938093859190419431))).map Grid.toRows)
private def box34449_14_gram20_run0 : Option (Grid 11) := box34449_14_gram20_run0Rows.map Grid.ofRows
private theorem box34449_14_gram20_run0_eq : (box34449_14_gram18_right.bind (run row34449Orientation.signs 8 0x6591968196a886703270706276816081a98571938093859190419431)) = box34449_14_gram20_run0 := by decide +kernel

private def box34449_14_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram20_run0.bind (run row34449Orientation.signs 6 0x6591968196a8867032707062))).map Grid.toRows)
private def box34449_14_gram20_run8 : Option (Grid 11) := box34449_14_gram20_run8Rows.map Grid.ofRows
private theorem box34449_14_gram20_run8_eq : (box34449_14_gram20_run0.bind (run row34449Orientation.signs 6 0x6591968196a8867032707062)) = box34449_14_gram20_run8 := by decide +kernel

private theorem box34449_14_gram20_run : box34449_14_gram18_right.bind (run row34449Orientation.signs 14 0x6591968196a886703270706276816081a98571938093859190419431) = box34449_14_gram20_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x6591968196a886703270706276816081a98571938093859190419431 box34449_14_gram20_run0_eq (box34449_14_gram20_run8_eq)

private def box34449_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram20_run8 0 0 3 9 (-127360824856871) false).map Grid.toRows)
private def box34449_14_gram20_left : Option (Grid 11) := box34449_14_gram20_leftRows.map Grid.ofRows
private theorem box34449_14_gram20_left_eq : splitChild? row34449Orientation.signs box34449_14_gram20_run8 0 0 3 9 (-127360824856871) false = box34449_14_gram20_left := by decide +kernel

private def box34449_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram20_run8 0 0 3 9 (-127360824856871) true).map Grid.toRows)
private def box34449_14_gram20_right : Option (Grid 11) := box34449_14_gram20_rightRows.map Grid.ofRows
private theorem box34449_14_gram20_right_eq : splitChild? row34449Orientation.signs box34449_14_gram20_run8 0 0 3 9 (-127360824856871) true = box34449_14_gram20_right := by decide +kernel

private def box34449_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram20_left.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7537598a3987398a7648793a953a453549190419431))).map Grid.toRows)
private def box34449_14_gram21_run0 : Option (Grid 11) := box34449_14_gram21_run0Rows.map Grid.ofRows
private theorem box34449_14_gram21_run0_eq : (box34449_14_gram20_left.bind (run row34449Orientation.signs 8 0x942042a6a2739273a7537598a3987398a7648793a953a453549190419431)) = box34449_14_gram21_run0 := by decide +kernel

private def box34449_14_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram21_run0.bind (run row34449Orientation.signs 7 0x942042a6a2739273a7537598a398))).map Grid.toRows)
private def box34449_14_gram21_run8 : Option (Grid 11) := box34449_14_gram21_run8Rows.map Grid.ofRows
private theorem box34449_14_gram21_run8_eq : (box34449_14_gram21_run0.bind (run row34449Orientation.signs 7 0x942042a6a2739273a7537598a398)) = box34449_14_gram21_run8 := by decide +kernel

private theorem box34449_14_gram21_run : box34449_14_gram20_left.bind (run row34449Orientation.signs 15 0x942042a6a2739273a7537598a3987398a7648793a953a453549190419431) = box34449_14_gram21_run8 :=
  run_from_eq row34449Orientation.signs 8 7 0x942042a6a2739273a7537598a3987398a7648793a953a453549190419431 box34449_14_gram21_run0_eq (box34449_14_gram21_run8_eq)

def box34449_14_gram21 : Tree 11 := .close 15 0x942042a6a2739273a7537598a3987398a7648793a953a453549190419431
private theorem box34449_14_gram21_checked : box34449_14_gram21.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram21_run (by decide +kernel)

private def box34449_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram20_right.bind (run row34449Orientation.signs 8 0x70646072706276816081714086a565748793859375938193809370935491539194319031))).map Grid.toRows)
private def box34449_14_gram22_run0 : Option (Grid 11) := box34449_14_gram22_run0Rows.map Grid.ofRows
private theorem box34449_14_gram22_run0_eq : (box34449_14_gram20_right.bind (run row34449Orientation.signs 8 0x70646072706276816081714086a565748793859375938193809370935491539194319031)) = box34449_14_gram22_run0 := by decide +kernel

private def box34449_14_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram22_run0.bind (run row34449Orientation.signs 8 0x70646072706276816081714086a5657487938593))).map Grid.toRows)
private def box34449_14_gram22_run8 : Option (Grid 11) := box34449_14_gram22_run8Rows.map Grid.ofRows
private theorem box34449_14_gram22_run8_eq : (box34449_14_gram22_run0.bind (run row34449Orientation.signs 8 0x70646072706276816081714086a5657487938593)) = box34449_14_gram22_run8 := by decide +kernel

private def box34449_14_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram22_run8.bind (run row34449Orientation.signs 2 0x70646072))).map Grid.toRows)
private def box34449_14_gram22_run16 : Option (Grid 11) := box34449_14_gram22_run16Rows.map Grid.ofRows
private theorem box34449_14_gram22_run16_eq : (box34449_14_gram22_run8.bind (run row34449Orientation.signs 2 0x70646072)) = box34449_14_gram22_run16 := by decide +kernel

private theorem box34449_14_gram22_run : box34449_14_gram20_right.bind (run row34449Orientation.signs 18 0x70646072706276816081714086a565748793859375938193809370935491539194319031) = box34449_14_gram22_run16 :=
  run_from_eq row34449Orientation.signs 8 10 0x70646072706276816081714086a565748793859375938193809370935491539194319031 box34449_14_gram22_run0_eq (run_from_eq row34449Orientation.signs 8 2 0x70646072706276816081714086a5657487938593 box34449_14_gram22_run8_eq (box34449_14_gram22_run16_eq))

def box34449_14_gram22 : Tree 11 := .close 18 0x70646072706276816081714086a565748793859375938193809370935491539194319031
private theorem box34449_14_gram22_checked : box34449_14_gram22.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram22_run (by decide +kernel)

def box34449_14_gram20 : Tree 11 := .split 14 0x6591968196a886703270706276816081a98571938093859190419431 3 9 (-127360824856871) box34449_14_gram21 box34449_14_gram22
private theorem box34449_14_gram20_checked : box34449_14_gram20.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram20_run box34449_14_gram20_left_eq box34449_14_gram20_right_eq box34449_14_gram21_checked box34449_14_gram22_checked

def box34449_14_gram18 : Tree 11 := .split 17 0x8670607276818793857371437043a3987398a795759371938093a953904194319031 1 9 (65054350993799) box34449_14_gram19 box34449_14_gram20
private theorem box34449_14_gram18_checked : box34449_14_gram18.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram18_run box34449_14_gram18_left_eq box34449_14_gram18_right_eq box34449_14_gram19_checked box34449_14_gram20_checked

private def box34449_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram17_right.bind (run row34449Orientation.signs 8 0x96a8869196a89674768186717194879381937093a953539194319031))).map Grid.toRows)
private def box34449_14_gram23_run0 : Option (Grid 11) := box34449_14_gram23_run0Rows.map Grid.ofRows
private theorem box34449_14_gram23_run0_eq : (box34449_14_gram17_right.bind (run row34449Orientation.signs 8 0x96a8869196a89674768186717194879381937093a953539194319031)) = box34449_14_gram23_run0 := by decide +kernel

private def box34449_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram23_run0.bind (run row34449Orientation.signs 6 0x96a8869196a8967476818671))).map Grid.toRows)
private def box34449_14_gram23_run8 : Option (Grid 11) := box34449_14_gram23_run8Rows.map Grid.ofRows
private theorem box34449_14_gram23_run8_eq : (box34449_14_gram23_run0.bind (run row34449Orientation.signs 6 0x96a8869196a8967476818671)) = box34449_14_gram23_run8 := by decide +kernel

private theorem box34449_14_gram23_run : box34449_14_gram17_right.bind (run row34449Orientation.signs 14 0x96a8869196a89674768186717194879381937093a953539194319031) = box34449_14_gram23_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x96a8869196a89674768186717194879381937093a953539194319031 box34449_14_gram23_run0_eq (box34449_14_gram23_run8_eq)

private def box34449_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram23_run8 0 0 1 9 (65054350993799) false).map Grid.toRows)
private def box34449_14_gram23_left : Option (Grid 11) := box34449_14_gram23_leftRows.map Grid.ofRows
private theorem box34449_14_gram23_left_eq : splitChild? row34449Orientation.signs box34449_14_gram23_run8 0 0 1 9 (65054350993799) false = box34449_14_gram23_left := by decide +kernel

private def box34449_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram23_run8 0 0 1 9 (65054350993799) true).map Grid.toRows)
private def box34449_14_gram23_right : Option (Grid 11) := box34449_14_gram23_rightRows.map Grid.ofRows
private theorem box34449_14_gram23_right_eq : splitChild? row34449Orientation.signs box34449_14_gram23_run8 0 0 1 9 (65054350993799) true = box34449_14_gram23_right := by decide +kernel

private def box34449_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram23_left.bind (run row34449Orientation.signs 8 0x60747064607270327691968170813290718071949674819380937691968194319031))).map Grid.toRows)
private def box34449_14_gram24_run0 : Option (Grid 11) := box34449_14_gram24_run0Rows.map Grid.ofRows
private theorem box34449_14_gram24_run0_eq : (box34449_14_gram23_left.bind (run row34449Orientation.signs 8 0x60747064607270327691968170813290718071949674819380937691968194319031)) = box34449_14_gram24_run0 := by decide +kernel

private def box34449_14_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram24_run0.bind (run row34449Orientation.signs 8 0x607470646072703276919681708132907180))).map Grid.toRows)
private def box34449_14_gram24_run8 : Option (Grid 11) := box34449_14_gram24_run8Rows.map Grid.ofRows
private theorem box34449_14_gram24_run8_eq : (box34449_14_gram24_run0.bind (run row34449Orientation.signs 8 0x607470646072703276919681708132907180)) = box34449_14_gram24_run8 := by decide +kernel

private def box34449_14_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram24_run8.bind (run row34449Orientation.signs 1 0x6074))).map Grid.toRows)
private def box34449_14_gram24_run16 : Option (Grid 11) := box34449_14_gram24_run16Rows.map Grid.ofRows
private theorem box34449_14_gram24_run16_eq : (box34449_14_gram24_run8.bind (run row34449Orientation.signs 1 0x6074)) = box34449_14_gram24_run16 := by decide +kernel

private theorem box34449_14_gram24_run : box34449_14_gram23_left.bind (run row34449Orientation.signs 17 0x60747064607270327691968170813290718071949674819380937691968194319031) = box34449_14_gram24_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x60747064607270327691968170813290718071949674819380937691968194319031 box34449_14_gram24_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x607470646072703276919681708132907180 box34449_14_gram24_run8_eq (box34449_14_gram24_run16_eq))

def box34449_14_gram24 : Tree 11 := .close 17 0x60747064607270327691968170813290718071949674819380937691968194319031
private theorem box34449_14_gram24_checked : box34449_14_gram24.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram24_run (by decide +kernel)

private def box34449_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram23_right.bind (run row34449Orientation.signs 8 0x706460727062769196817081608186a5719496746574759381938093607276918591659154915391968194319031))).map Grid.toRows)
private def box34449_14_gram25_run0 : Option (Grid 11) := box34449_14_gram25_run0Rows.map Grid.ofRows
private theorem box34449_14_gram25_run0_eq : (box34449_14_gram23_right.bind (run row34449Orientation.signs 8 0x706460727062769196817081608186a5719496746574759381938093607276918591659154915391968194319031)) = box34449_14_gram25_run0 := by decide +kernel

private def box34449_14_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram25_run0.bind (run row34449Orientation.signs 8 0x706460727062769196817081608186a57194967465747593819380936072))).map Grid.toRows)
private def box34449_14_gram25_run8 : Option (Grid 11) := box34449_14_gram25_run8Rows.map Grid.ofRows
private theorem box34449_14_gram25_run8_eq : (box34449_14_gram25_run0.bind (run row34449Orientation.signs 8 0x706460727062769196817081608186a57194967465747593819380936072)) = box34449_14_gram25_run8 := by decide +kernel

private def box34449_14_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram25_run8.bind (run row34449Orientation.signs 7 0x7064607270627691968170816081))).map Grid.toRows)
private def box34449_14_gram25_run16 : Option (Grid 11) := box34449_14_gram25_run16Rows.map Grid.ofRows
private theorem box34449_14_gram25_run16_eq : (box34449_14_gram25_run8.bind (run row34449Orientation.signs 7 0x7064607270627691968170816081)) = box34449_14_gram25_run16 := by decide +kernel

private theorem box34449_14_gram25_run : box34449_14_gram23_right.bind (run row34449Orientation.signs 23 0x706460727062769196817081608186a5719496746574759381938093607276918591659154915391968194319031) = box34449_14_gram25_run16 :=
  run_from_eq row34449Orientation.signs 8 15 0x706460727062769196817081608186a5719496746574759381938093607276918591659154915391968194319031 box34449_14_gram25_run0_eq (run_from_eq row34449Orientation.signs 8 7 0x706460727062769196817081608186a57194967465747593819380936072 box34449_14_gram25_run8_eq (box34449_14_gram25_run16_eq))

def box34449_14_gram25 : Tree 11 := .close 23 0x706460727062769196817081608186a5719496746574759381938093607276918591659154915391968194319031
private theorem box34449_14_gram25_checked : box34449_14_gram25.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram25_run (by decide +kernel)

def box34449_14_gram23 : Tree 11 := .split 14 0x96a8869196a89674768186717194879381937093a953539194319031 1 9 (65054350993799) box34449_14_gram24 box34449_14_gram25
private theorem box34449_14_gram23_checked : box34449_14_gram23.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram23_run box34449_14_gram23_left_eq box34449_14_gram23_right_eq box34449_14_gram24_checked box34449_14_gram25_checked

def box34449_14_gram17 : Tree 11 := .split 0 0x0 3 9 (-118920305592800) box34449_14_gram18 box34449_14_gram23
private theorem box34449_14_gram17_checked : box34449_14_gram17.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram17_run box34449_14_gram17_left_eq box34449_14_gram17_right_eq box34449_14_gram18_checked box34449_14_gram23_checked

private def box34449_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram16_right.bind (run row34449Orientation.signs 1 0x2160))).map Grid.toRows)
private def box34449_14_gram26_run0 : Option (Grid 11) := box34449_14_gram26_run0Rows.map Grid.ofRows
private theorem box34449_14_gram26_run0_eq : (box34449_14_gram16_right.bind (run row34449Orientation.signs 1 0x2160)) = box34449_14_gram26_run0 := by decide +kernel

private theorem box34449_14_gram26_run : box34449_14_gram16_right.bind (run row34449Orientation.signs 1 0x2160) = box34449_14_gram26_run0 :=
  box34449_14_gram26_run0_eq

private def box34449_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram26_run0 0 0 3 9 (-118920305592800) false).map Grid.toRows)
private def box34449_14_gram26_left : Option (Grid 11) := box34449_14_gram26_leftRows.map Grid.ofRows
private theorem box34449_14_gram26_left_eq : splitChild? row34449Orientation.signs box34449_14_gram26_run0 0 0 3 9 (-118920305592800) false = box34449_14_gram26_left := by decide +kernel

private def box34449_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram26_run0 0 0 3 9 (-118920305592800) true).map Grid.toRows)
private def box34449_14_gram26_right : Option (Grid 11) := box34449_14_gram26_rightRows.map Grid.ofRows
private theorem box34449_14_gram26_right_eq : splitChild? row34449Orientation.signs box34449_14_gram26_run0 0 0 3 9 (-118920305592800) true = box34449_14_gram26_right := by decide +kernel

private def box34449_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram26_left.bind (run row34449Orientation.signs 8 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a2612180a98587937593a0838273a4537143704385916081a798a3987398a19571938093a953854390438491549190419431))).map Grid.toRows)
private def box34449_14_gram27_run0 : Option (Grid 11) := box34449_14_gram27_run0Rows.map Grid.ofRows
private theorem box34449_14_gram27_run0_eq : (box34449_14_gram26_left.bind (run row34449Orientation.signs 8 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a2612180a98587937593a0838273a4537143704385916081a798a3987398a19571938093a953854390438491549190419431)) = box34449_14_gram27_run0 := by decide +kernel

private def box34449_14_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram27_run0.bind (run row34449Orientation.signs 8 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a2612180a98587937593a0838273a4537143704385916081a798a3987398a1957193))).map Grid.toRows)
private def box34449_14_gram27_run8 : Option (Grid 11) := box34449_14_gram27_run8Rows.map Grid.ofRows
private theorem box34449_14_gram27_run8_eq : (box34449_14_gram27_run0.bind (run row34449Orientation.signs 8 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a2612180a98587937593a0838273a4537143704385916081a798a3987398a1957193)) = box34449_14_gram27_run8 := by decide +kernel

private def box34449_14_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram27_run8.bind (run row34449Orientation.signs 8 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a2612180a98587937593a0838273a4537143))).map Grid.toRows)
private def box34449_14_gram27_run16 : Option (Grid 11) := box34449_14_gram27_run16Rows.map Grid.ofRows
private theorem box34449_14_gram27_run16_eq : (box34449_14_gram27_run8.bind (run row34449Orientation.signs 8 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a2612180a98587937593a0838273a4537143)) = box34449_14_gram27_run16 := by decide +kernel

private def box34449_14_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram27_run16.bind (run row34449Orientation.signs 8 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a261))).map Grid.toRows)
private def box34449_14_gram27_run24 : Option (Grid 11) := box34449_14_gram27_run24Rows.map Grid.ofRows
private theorem box34449_14_gram27_run24_eq : (box34449_14_gram27_run16.bind (run row34449Orientation.signs 8 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a261)) = box34449_14_gram27_run24 := by decide +kernel

private def box34449_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram27_run24.bind (run row34449Orientation.signs 8 0x4290867096a8a27392736072a762706276816081a061a27386703270))).map Grid.toRows)
private def box34449_14_gram27_run32 : Option (Grid 11) := box34449_14_gram27_run32Rows.map Grid.ofRows
private theorem box34449_14_gram27_run32_eq : (box34449_14_gram27_run24.bind (run row34449Orientation.signs 8 0x4290867096a8a27392736072a762706276816081a061a27386703270)) = box34449_14_gram27_run32 := by decide +kernel

private def box34449_14_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram27_run32.bind (run row34449Orientation.signs 6 0x4290867096a8a27392736072))).map Grid.toRows)
private def box34449_14_gram27_run40 : Option (Grid 11) := box34449_14_gram27_run40Rows.map Grid.ofRows
private theorem box34449_14_gram27_run40_eq : (box34449_14_gram27_run32.bind (run row34449Orientation.signs 6 0x4290867096a8a27392736072)) = box34449_14_gram27_run40 := by decide +kernel

private theorem box34449_14_gram27_run : box34449_14_gram26_left.bind (run row34449Orientation.signs 46 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a2612180a98587937593a0838273a4537143704385916081a798a3987398a19571938093a953854390438491549190419431) = box34449_14_gram27_run40 :=
  run_from_eq row34449Orientation.signs 8 38 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a2612180a98587937593a0838273a4537143704385916081a798a3987398a19571938093a953854390438491549190419431 box34449_14_gram27_run0_eq (run_from_eq row34449Orientation.signs 8 30 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a2612180a98587937593a0838273a4537143704385916081a798a3987398a1957193 box34449_14_gram27_run8_eq (run_from_eq row34449Orientation.signs 8 22 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a2612180a98587937593a0838273a4537143 box34449_14_gram27_run16_eq (run_from_eq row34449Orientation.signs 8 14 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a261 box34449_14_gram27_run24_eq (run_from_eq row34449Orientation.signs 8 6 0x4290867096a8a27392736072a762706276816081a061a27386703270 box34449_14_gram27_run32_eq (box34449_14_gram27_run40_eq)))))

private def box34449_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram27_run40 0 0 1 9 (89710961707705) false).map Grid.toRows)
private def box34449_14_gram27_left : Option (Grid 11) := box34449_14_gram27_leftRows.map Grid.ofRows
private theorem box34449_14_gram27_left_eq : splitChild? row34449Orientation.signs box34449_14_gram27_run40 0 0 1 9 (89710961707705) false = box34449_14_gram27_left := by decide +kernel

private def box34449_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram27_run40 0 0 1 9 (89710961707705) true).map Grid.toRows)
private def box34449_14_gram27_right : Option (Grid 11) := box34449_14_gram27_rightRows.map Grid.ofRows
private theorem box34449_14_gram27_right_eq : splitChild? row34449Orientation.signs box34449_14_gram27_run40 0 0 1 9 (89710961707705) true = box34449_14_gram27_right := by decide +kernel

private def box34449_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram27_left.bind (run row34449Orientation.signs 8 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a2737092967290726072a762764296a19681a26142902180924096a882a642a6a1958093a273a753a453a76275915491a98190419431))).map Grid.toRows)
private def box34449_14_gram28_run0 : Option (Grid 11) := box34449_14_gram28_run0Rows.map Grid.ofRows
private theorem box34449_14_gram28_run0_eq : (box34449_14_gram27_left.bind (run row34449Orientation.signs 8 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a2737092967290726072a762764296a19681a26142902180924096a882a642a6a1958093a273a753a453a76275915491a98190419431)) = box34449_14_gram28_run0 := by decide +kernel

private def box34449_14_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram28_run0.bind (run row34449Orientation.signs 8 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a2737092967290726072a762764296a19681a26142902180924096a882a642a6a1958093a273))).map Grid.toRows)
private def box34449_14_gram28_run8 : Option (Grid 11) := box34449_14_gram28_run8Rows.map Grid.ofRows
private theorem box34449_14_gram28_run8_eq : (box34449_14_gram28_run0.bind (run row34449Orientation.signs 8 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a2737092967290726072a762764296a19681a26142902180924096a882a642a6a1958093a273)) = box34449_14_gram28_run8 := by decide +kernel

private def box34449_14_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram28_run8.bind (run row34449Orientation.signs 8 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a2737092967290726072a762764296a19681a2614290))).map Grid.toRows)
private def box34449_14_gram28_run16 : Option (Grid 11) := box34449_14_gram28_run16Rows.map Grid.ofRows
private theorem box34449_14_gram28_run16_eq : (box34449_14_gram28_run8.bind (run row34449Orientation.signs 8 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a2737092967290726072a762764296a19681a2614290)) = box34449_14_gram28_run16 := by decide +kernel

private def box34449_14_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram28_run16.bind (run row34449Orientation.signs 8 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a27370929672))).map Grid.toRows)
private def box34449_14_gram28_run24 : Option (Grid 11) := box34449_14_gram28_run24Rows.map Grid.ofRows
private theorem box34449_14_gram28_run24_eq : (box34449_14_gram28_run16.bind (run row34449Orientation.signs 8 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a27370929672)) = box34449_14_gram28_run24 := by decide +kernel

private def box34449_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram28_run24.bind (run row34449Orientation.signs 8 0xa981a9619621a160964092409140614042302130942094103210))).map Grid.toRows)
private def box34449_14_gram28_run32 : Option (Grid 11) := box34449_14_gram28_run32Rows.map Grid.ofRows
private theorem box34449_14_gram28_run32_eq : (box34449_14_gram28_run24.bind (run row34449Orientation.signs 8 0xa981a9619621a160964092409140614042302130942094103210)) = box34449_14_gram28_run32 := by decide +kernel

private def box34449_14_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram28_run32.bind (run row34449Orientation.signs 5 0xa981a9619621a1609640))).map Grid.toRows)
private def box34449_14_gram28_run40 : Option (Grid 11) := box34449_14_gram28_run40Rows.map Grid.ofRows
private theorem box34449_14_gram28_run40_eq : (box34449_14_gram28_run32.bind (run row34449Orientation.signs 5 0xa981a9619621a1609640)) = box34449_14_gram28_run40 := by decide +kernel

private theorem box34449_14_gram28_run : box34449_14_gram27_left.bind (run row34449Orientation.signs 45 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a2737092967290726072a762764296a19681a26142902180924096a882a642a6a1958093a273a753a453a76275915491a98190419431) = box34449_14_gram28_run40 :=
  run_from_eq row34449Orientation.signs 8 37 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a2737092967290726072a762764296a19681a26142902180924096a882a642a6a1958093a273a753a453a76275915491a98190419431 box34449_14_gram28_run0_eq (run_from_eq row34449Orientation.signs 8 29 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a2737092967290726072a762764296a19681a26142902180924096a882a642a6a1958093a273 box34449_14_gram28_run8_eq (run_from_eq row34449Orientation.signs 8 21 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a2737092967290726072a762764296a19681a2614290 box34449_14_gram28_run16_eq (run_from_eq row34449Orientation.signs 8 13 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a27370929672 box34449_14_gram28_run24_eq (run_from_eq row34449Orientation.signs 8 5 0xa981a9619621a160964092409140614042302130942094103210 box34449_14_gram28_run32_eq (box34449_14_gram28_run40_eq)))))

def box34449_14_gram28 : Tree 11 := .close 45 0xa981a9619621a1609640924091406140423021309420941032103297a08742a660948093a2737092967290726072a762764296a19681a26142902180924096a882a642a6a1958093a273a753a453a76275915491a98190419431
private theorem box34449_14_gram28_checked : box34449_14_gram28.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram28_run (by decide +kernel)

private def box34449_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram27_right.bind (run row34449Orientation.signs 8 0xa691a981a9619621964092409420961042a6a1956094967461747193a2739273a753a453a76275915491934190419431))).map Grid.toRows)
private def box34449_14_gram29_run0 : Option (Grid 11) := box34449_14_gram29_run0Rows.map Grid.ofRows
private theorem box34449_14_gram29_run0_eq : (box34449_14_gram27_right.bind (run row34449Orientation.signs 8 0xa691a981a9619621964092409420961042a6a1956094967461747193a2739273a753a453a76275915491934190419431)) = box34449_14_gram29_run0 := by decide +kernel

private def box34449_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram29_run0.bind (run row34449Orientation.signs 8 0xa691a981a9619621964092409420961042a6a1956094967461747193a2739273))).map Grid.toRows)
private def box34449_14_gram29_run8 : Option (Grid 11) := box34449_14_gram29_run8Rows.map Grid.ofRows
private theorem box34449_14_gram29_run8_eq : (box34449_14_gram29_run0.bind (run row34449Orientation.signs 8 0xa691a981a9619621964092409420961042a6a1956094967461747193a2739273)) = box34449_14_gram29_run8 := by decide +kernel

private def box34449_14_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram29_run8.bind (run row34449Orientation.signs 8 0xa691a981a96196219640924094209610))).map Grid.toRows)
private def box34449_14_gram29_run16 : Option (Grid 11) := box34449_14_gram29_run16Rows.map Grid.ofRows
private theorem box34449_14_gram29_run16_eq : (box34449_14_gram29_run8.bind (run row34449Orientation.signs 8 0xa691a981a96196219640924094209610)) = box34449_14_gram29_run16 := by decide +kernel

private theorem box34449_14_gram29_run : box34449_14_gram27_right.bind (run row34449Orientation.signs 24 0xa691a981a9619621964092409420961042a6a1956094967461747193a2739273a753a453a76275915491934190419431) = box34449_14_gram29_run16 :=
  run_from_eq row34449Orientation.signs 8 16 0xa691a981a9619621964092409420961042a6a1956094967461747193a2739273a753a453a76275915491934190419431 box34449_14_gram29_run0_eq (run_from_eq row34449Orientation.signs 8 8 0xa691a981a9619621964092409420961042a6a1956094967461747193a2739273 box34449_14_gram29_run8_eq (box34449_14_gram29_run16_eq))

def box34449_14_gram29 : Tree 11 := .close 24 0xa691a981a9619621964092409420961042a6a1956094967461747193a2739273a753a453a76275915491934190419431
private theorem box34449_14_gram29_checked : box34449_14_gram29.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram29_run (by decide +kernel)

def box34449_14_gram27 : Tree 11 := .split 46 0x4290867096a8a27392736072a762706276816081a061a27386703270a764a753607270627591a9817681a2612180a98587937593a0838273a4537143704385916081a798a3987398a19571938093a953854390438491549190419431 1 9 (89710961707705) box34449_14_gram28 box34449_14_gram29
private theorem box34449_14_gram27_checked : box34449_14_gram27.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram27_run box34449_14_gram27_left_eq box34449_14_gram27_right_eq box34449_14_gram28_checked box34449_14_gram29_checked

private theorem box34449_14_gram30_run : box34449_14_gram26_right.bind (run row34449Orientation.signs 0 0x0) = box34449_14_gram26_right :=
  run_from_zero row34449Orientation.signs 0 box34449_14_gram26_right

private def box34449_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram26_right 0 0 1 9 (89710961707705) false).map Grid.toRows)
private def box34449_14_gram30_left : Option (Grid 11) := box34449_14_gram30_leftRows.map Grid.ofRows
private theorem box34449_14_gram30_left_eq : splitChild? row34449Orientation.signs box34449_14_gram26_right 0 0 1 9 (89710961707705) false = box34449_14_gram30_left := by decide +kernel

private def box34449_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram26_right 0 0 1 9 (89710961707705) true).map Grid.toRows)
private def box34449_14_gram30_right : Option (Grid 11) := box34449_14_gram30_rightRows.map Grid.ofRows
private theorem box34449_14_gram30_right_eq : splitChild? row34449Orientation.signs box34449_14_gram26_right 0 0 1 9 (89710961707705) true = box34449_14_gram30_right := by decide +kernel

private theorem box34449_14_gram31_run : box34449_14_gram30_left.bind (run row34449Orientation.signs 0 0x0) = box34449_14_gram30_left :=
  run_from_zero row34449Orientation.signs 0 box34449_14_gram30_left

private def box34449_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram30_left 0 0 3 9 (-110479786328729) false).map Grid.toRows)
private def box34449_14_gram31_left : Option (Grid 11) := box34449_14_gram31_leftRows.map Grid.ofRows
private theorem box34449_14_gram31_left_eq : splitChild? row34449Orientation.signs box34449_14_gram30_left 0 0 3 9 (-110479786328729) false = box34449_14_gram31_left := by decide +kernel

private def box34449_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram30_left 0 0 3 9 (-110479786328729) true).map Grid.toRows)
private def box34449_14_gram31_right : Option (Grid 11) := box34449_14_gram31_rightRows.map Grid.ofRows
private theorem box34449_14_gram31_right_eq : splitChild? row34449Orientation.signs box34449_14_gram30_left 0 0 3 9 (-110479786328729) true = box34449_14_gram31_right := by decide +kernel

private def box34449_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram31_left.bind (run row34449Orientation.signs 8 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8a398a195a9538691a39896a571959674879375937093a95386a165a17681a3987398a1958193a9535391509194319031))).map Grid.toRows)
private def box34449_14_gram32_run0 : Option (Grid 11) := box34449_14_gram32_run0Rows.map Grid.ofRows
private theorem box34449_14_gram32_run0_eq : (box34449_14_gram31_left.bind (run row34449Orientation.signs 8 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8a398a195a9538691a39896a571959674879375937093a95386a165a17681a3987398a1958193a9535391509194319031)) = box34449_14_gram32_run0 := by decide +kernel

private def box34449_14_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram32_run0.bind (run row34449Orientation.signs 8 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8a398a195a9538691a39896a571959674879375937093a95386a165a17681a398))).map Grid.toRows)
private def box34449_14_gram32_run8 : Option (Grid 11) := box34449_14_gram32_run8Rows.map Grid.ofRows
private theorem box34449_14_gram32_run8_eq : (box34449_14_gram32_run0.bind (run row34449Orientation.signs 8 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8a398a195a9538691a39896a571959674879375937093a95386a165a17681a398)) = box34449_14_gram32_run8 := by decide +kernel

private def box34449_14_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram32_run8.bind (run row34449Orientation.signs 8 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8a398a195a9538691a39896a571959674))).map Grid.toRows)
private def box34449_14_gram32_run16 : Option (Grid 11) := box34449_14_gram32_run16Rows.map Grid.ofRows
private theorem box34449_14_gram32_run16_eq : (box34449_14_gram32_run8.bind (run row34449Orientation.signs 8 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8a398a195a9538691a39896a571959674)) = box34449_14_gram32_run16 := by decide +kernel

private def box34449_14_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram32_run16.bind (run row34449Orientation.signs 8 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8))).map Grid.toRows)
private def box34449_14_gram32_run24 : Option (Grid 11) := box34449_14_gram32_run24Rows.map Grid.ofRows
private theorem box34449_14_gram32_run24_eq : (box34449_14_gram32_run16.bind (run row34449Orientation.signs 8 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8)) = box34449_14_gram32_run24 := by decide +kernel

private def box34449_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram32_run24.bind (run row34449Orientation.signs 8 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691))).map Grid.toRows)
private def box34449_14_gram32_run32 : Option (Grid 11) := box34449_14_gram32_run32Rows.map Grid.ofRows
private theorem box34449_14_gram32_run32_eq : (box34449_14_gram32_run24.bind (run row34449Orientation.signs 8 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691)) = box34449_14_gram32_run32 := by decide +kernel

private def box34449_14_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram32_run32.bind (run row34449Orientation.signs 8 0x5064605465a3507360727062659154917690639096709470764063406140))).map Grid.toRows)
private def box34449_14_gram32_run40 : Option (Grid 11) := box34449_14_gram32_run40Rows.map Grid.ofRows
private theorem box34449_14_gram32_run40_eq : (box34449_14_gram32_run32.bind (run row34449Orientation.signs 8 0x5064605465a3507360727062659154917690639096709470764063406140)) = box34449_14_gram32_run40 := by decide +kernel

private def box34449_14_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram32_run40.bind (run row34449Orientation.signs 7 0x5064605465a35073607270626591))).map Grid.toRows)
private def box34449_14_gram32_run48 : Option (Grid 11) := box34449_14_gram32_run48Rows.map Grid.ofRows
private theorem box34449_14_gram32_run48_eq : (box34449_14_gram32_run40.bind (run row34449Orientation.signs 7 0x5064605465a35073607270626591)) = box34449_14_gram32_run48 := by decide +kernel

private theorem box34449_14_gram32_run : box34449_14_gram31_left.bind (run row34449Orientation.signs 55 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8a398a195a9538691a39896a571959674879375937093a95386a165a17681a3987398a1958193a9535391509194319031) = box34449_14_gram32_run48 :=
  run_from_eq row34449Orientation.signs 8 47 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8a398a195a9538691a39896a571959674879375937093a95386a165a17681a3987398a1958193a9535391509194319031 box34449_14_gram32_run0_eq (run_from_eq row34449Orientation.signs 8 39 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8a398a195a9538691a39896a571959674879375937093a95386a165a17681a398 box34449_14_gram32_run8_eq (run_from_eq row34449Orientation.signs 8 31 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8a398a195a9538691a39896a571959674 box34449_14_gram32_run16_eq (run_from_eq row34449Orientation.signs 8 23 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8 box34449_14_gram32_run24_eq (run_from_eq row34449Orientation.signs 8 15 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691 box34449_14_gram32_run32_eq (run_from_eq row34449Orientation.signs 8 7 0x5064605465a3507360727062659154917690639096709470764063406140 box34449_14_gram32_run40_eq (box34449_14_gram32_run48_eq))))))

def box34449_14_gram32 : Tree 11 := .close 55 0x5064605465a350736072706265915491769063909670947076406340614060949674907490736072706296a17691a19560949674a95396a19681768196a8a398a195a9538691a39896a571959674879375937093a95386a165a17681a3987398a1958193a9535391509194319031
private theorem box34449_14_gram32_checked : box34449_14_gram32.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram31_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram32_run (by decide +kernel)

private def box34449_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram31_right.bind (run row34449Orientation.signs 8 0x706460727062768170816081719487938193809394319031))).map Grid.toRows)
private def box34449_14_gram33_run0 : Option (Grid 11) := box34449_14_gram33_run0Rows.map Grid.ofRows
private theorem box34449_14_gram33_run0_eq : (box34449_14_gram31_right.bind (run row34449Orientation.signs 8 0x706460727062768170816081719487938193809394319031)) = box34449_14_gram33_run0 := by decide +kernel

private def box34449_14_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram33_run0.bind (run row34449Orientation.signs 4 0x7064607270627681))).map Grid.toRows)
private def box34449_14_gram33_run8 : Option (Grid 11) := box34449_14_gram33_run8Rows.map Grid.ofRows
private theorem box34449_14_gram33_run8_eq : (box34449_14_gram33_run0.bind (run row34449Orientation.signs 4 0x7064607270627681)) = box34449_14_gram33_run8 := by decide +kernel

private theorem box34449_14_gram33_run : box34449_14_gram31_right.bind (run row34449Orientation.signs 12 0x706460727062768170816081719487938193809394319031) = box34449_14_gram33_run8 :=
  run_from_eq row34449Orientation.signs 8 4 0x706460727062768170816081719487938193809394319031 box34449_14_gram33_run0_eq (box34449_14_gram33_run8_eq)

def box34449_14_gram33 : Tree 11 := .close 12 0x706460727062768170816081719487938193809394319031
private theorem box34449_14_gram33_checked : box34449_14_gram33.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram33_run (by decide +kernel)

def box34449_14_gram31 : Tree 11 := .split 0 0x0 3 9 (-110479786328729) box34449_14_gram32 box34449_14_gram33
private theorem box34449_14_gram31_checked : box34449_14_gram31.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram31_run box34449_14_gram31_left_eq box34449_14_gram31_right_eq box34449_14_gram32_checked box34449_14_gram33_checked

private def box34449_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram30_right.bind (run row34449Orientation.signs 6 0xa798a9855043859154919431))).map Grid.toRows)
private def box34449_14_gram34_run0 : Option (Grid 11) := box34449_14_gram34_run0Rows.map Grid.ofRows
private theorem box34449_14_gram34_run0_eq : (box34449_14_gram30_right.bind (run row34449Orientation.signs 6 0xa798a9855043859154919431)) = box34449_14_gram34_run0 := by decide +kernel

private theorem box34449_14_gram34_run : box34449_14_gram30_right.bind (run row34449Orientation.signs 6 0xa798a9855043859154919431) = box34449_14_gram34_run0 :=
  box34449_14_gram34_run0_eq

private def box34449_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram34_run0 0 0 3 9 (-110479786328729) false).map Grid.toRows)
private def box34449_14_gram34_left : Option (Grid 11) := box34449_14_gram34_leftRows.map Grid.ofRows
private theorem box34449_14_gram34_left_eq : splitChild? row34449Orientation.signs box34449_14_gram34_run0 0 0 3 9 (-110479786328729) false = box34449_14_gram34_left := by decide +kernel

private def box34449_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram34_run0 0 0 3 9 (-110479786328729) true).map Grid.toRows)
private def box34449_14_gram34_right : Option (Grid 11) := box34449_14_gram34_rightRows.map Grid.ofRows
private theorem box34449_14_gram34_right_eq : splitChild? row34449Orientation.signs box34449_14_gram34_run0 0 0 3 9 (-110479786328729) true = box34449_14_gram34_right := by decide +kernel

private def box34449_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram34_left.bind (run row34449Orientation.signs 8 0x82733210a75376812180879375938273a39873988093a95384919031))).map Grid.toRows)
private def box34449_14_gram35_run0 : Option (Grid 11) := box34449_14_gram35_run0Rows.map Grid.ofRows
private theorem box34449_14_gram35_run0_eq : (box34449_14_gram34_left.bind (run row34449Orientation.signs 8 0x82733210a75376812180879375938273a39873988093a95384919031)) = box34449_14_gram35_run0 := by decide +kernel

private def box34449_14_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram35_run0.bind (run row34449Orientation.signs 6 0x82733210a753768121808793))).map Grid.toRows)
private def box34449_14_gram35_run8 : Option (Grid 11) := box34449_14_gram35_run8Rows.map Grid.ofRows
private theorem box34449_14_gram35_run8_eq : (box34449_14_gram35_run0.bind (run row34449Orientation.signs 6 0x82733210a753768121808793)) = box34449_14_gram35_run8 := by decide +kernel

private theorem box34449_14_gram35_run : box34449_14_gram34_left.bind (run row34449Orientation.signs 14 0x82733210a75376812180879375938273a39873988093a95384919031) = box34449_14_gram35_run8 :=
  run_from_eq row34449Orientation.signs 8 6 0x82733210a75376812180879375938273a39873988093a95384919031 box34449_14_gram35_run0_eq (box34449_14_gram35_run8_eq)

private def box34449_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram35_run8 0 0 1 9 (95875114386181) false).map Grid.toRows)
private def box34449_14_gram35_left : Option (Grid 11) := box34449_14_gram35_leftRows.map Grid.ofRows
private theorem box34449_14_gram35_left_eq : splitChild? row34449Orientation.signs box34449_14_gram35_run8 0 0 1 9 (95875114386181) false = box34449_14_gram35_left := by decide +kernel

private def box34449_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram35_run8 0 0 1 9 (95875114386181) true).map Grid.toRows)
private def box34449_14_gram35_right : Option (Grid 11) := box34449_14_gram35_rightRows.map Grid.ofRows
private theorem box34449_14_gram35_right_eq : splitChild? row34449Orientation.signs box34449_14_gram35_run8 0 0 1 9 (95875114386181) true = box34449_14_gram35_right := by decide +kernel

private def box34449_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram35_left.bind (run row34449Orientation.signs 8 0x61a5a18282a165919681a2619621862121808297924042a6a27392738273321081432180a1959674a76484938093a453549190419431))).map Grid.toRows)
private def box34449_14_gram36_run0 : Option (Grid 11) := box34449_14_gram36_run0Rows.map Grid.ofRows
private theorem box34449_14_gram36_run0_eq : (box34449_14_gram35_left.bind (run row34449Orientation.signs 8 0x61a5a18282a165919681a2619621862121808297924042a6a27392738273321081432180a1959674a76484938093a453549190419431)) = box34449_14_gram36_run0 := by decide +kernel

private def box34449_14_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram36_run0.bind (run row34449Orientation.signs 8 0x61a5a18282a165919681a2619621862121808297924042a6a27392738273321081432180a195))).map Grid.toRows)
private def box34449_14_gram36_run8 : Option (Grid 11) := box34449_14_gram36_run8Rows.map Grid.ofRows
private theorem box34449_14_gram36_run8_eq : (box34449_14_gram36_run0.bind (run row34449Orientation.signs 8 0x61a5a18282a165919681a2619621862121808297924042a6a27392738273321081432180a195)) = box34449_14_gram36_run8 := by decide +kernel

private def box34449_14_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram36_run8.bind (run row34449Orientation.signs 8 0x61a5a18282a165919681a26196218621218082979240))).map Grid.toRows)
private def box34449_14_gram36_run16 : Option (Grid 11) := box34449_14_gram36_run16Rows.map Grid.ofRows
private theorem box34449_14_gram36_run16_eq : (box34449_14_gram36_run8.bind (run row34449Orientation.signs 8 0x61a5a18282a165919681a26196218621218082979240)) = box34449_14_gram36_run16 := by decide +kernel

private def box34449_14_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram36_run16.bind (run row34449Orientation.signs 3 0x61a5a18282a1))).map Grid.toRows)
private def box34449_14_gram36_run24 : Option (Grid 11) := box34449_14_gram36_run24Rows.map Grid.ofRows
private theorem box34449_14_gram36_run24_eq : (box34449_14_gram36_run16.bind (run row34449Orientation.signs 3 0x61a5a18282a1)) = box34449_14_gram36_run24 := by decide +kernel

private theorem box34449_14_gram36_run : box34449_14_gram35_left.bind (run row34449Orientation.signs 27 0x61a5a18282a165919681a2619621862121808297924042a6a27392738273321081432180a1959674a76484938093a453549190419431) = box34449_14_gram36_run24 :=
  run_from_eq row34449Orientation.signs 8 19 0x61a5a18282a165919681a2619621862121808297924042a6a27392738273321081432180a1959674a76484938093a453549190419431 box34449_14_gram36_run0_eq (run_from_eq row34449Orientation.signs 8 11 0x61a5a18282a165919681a2619621862121808297924042a6a27392738273321081432180a195 box34449_14_gram36_run8_eq (run_from_eq row34449Orientation.signs 8 3 0x61a5a18282a165919681a26196218621218082979240 box34449_14_gram36_run16_eq (box34449_14_gram36_run24_eq)))

def box34449_14_gram36 : Tree 11 := .close 27 0x61a5a18282a165919681a2619621862121808297924042a6a27392738273321081432180a1959674a76484938093a453549190419431
private theorem box34449_14_gram36_checked : box34449_14_gram36.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram36_run (by decide +kernel)

private def box34449_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram35_right.bind (run row34449Orientation.signs 8 0xa162a152a281a26121805240528782a642a6a273a753a453864386a1a26121805210a398a195a7647593849381938093a953a45354915391509190419431))).map Grid.toRows)
private def box34449_14_gram37_run0 : Option (Grid 11) := box34449_14_gram37_run0Rows.map Grid.ofRows
private theorem box34449_14_gram37_run0_eq : (box34449_14_gram35_right.bind (run row34449Orientation.signs 8 0xa162a152a281a26121805240528782a642a6a273a753a453864386a1a26121805210a398a195a7647593849381938093a953a45354915391509190419431)) = box34449_14_gram37_run0 := by decide +kernel

private def box34449_14_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram37_run0.bind (run row34449Orientation.signs 8 0xa162a152a281a26121805240528782a642a6a273a753a453864386a1a26121805210a398a195a764759384938193))).map Grid.toRows)
private def box34449_14_gram37_run8 : Option (Grid 11) := box34449_14_gram37_run8Rows.map Grid.ofRows
private theorem box34449_14_gram37_run8_eq : (box34449_14_gram37_run0.bind (run row34449Orientation.signs 8 0xa162a152a281a26121805240528782a642a6a273a753a453864386a1a26121805210a398a195a764759384938193)) = box34449_14_gram37_run8 := by decide +kernel

private def box34449_14_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram37_run8.bind (run row34449Orientation.signs 8 0xa162a152a281a26121805240528782a642a6a273a753a453864386a1a261))).map Grid.toRows)
private def box34449_14_gram37_run16 : Option (Grid 11) := box34449_14_gram37_run16Rows.map Grid.ofRows
private theorem box34449_14_gram37_run16_eq : (box34449_14_gram37_run8.bind (run row34449Orientation.signs 8 0xa162a152a281a26121805240528782a642a6a273a753a453864386a1a261)) = box34449_14_gram37_run16 := by decide +kernel

private def box34449_14_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram37_run16.bind (run row34449Orientation.signs 7 0xa162a152a281a261218052405287))).map Grid.toRows)
private def box34449_14_gram37_run24 : Option (Grid 11) := box34449_14_gram37_run24Rows.map Grid.ofRows
private theorem box34449_14_gram37_run24_eq : (box34449_14_gram37_run16.bind (run row34449Orientation.signs 7 0xa162a152a281a261218052405287)) = box34449_14_gram37_run24 := by decide +kernel

private theorem box34449_14_gram37_run : box34449_14_gram35_right.bind (run row34449Orientation.signs 31 0xa162a152a281a26121805240528782a642a6a273a753a453864386a1a26121805210a398a195a7647593849381938093a953a45354915391509190419431) = box34449_14_gram37_run24 :=
  run_from_eq row34449Orientation.signs 8 23 0xa162a152a281a26121805240528782a642a6a273a753a453864386a1a26121805210a398a195a7647593849381938093a953a45354915391509190419431 box34449_14_gram37_run0_eq (run_from_eq row34449Orientation.signs 8 15 0xa162a152a281a26121805240528782a642a6a273a753a453864386a1a26121805210a398a195a764759384938193 box34449_14_gram37_run8_eq (run_from_eq row34449Orientation.signs 8 7 0xa162a152a281a26121805240528782a642a6a273a753a453864386a1a261 box34449_14_gram37_run16_eq (box34449_14_gram37_run24_eq)))

def box34449_14_gram37 : Tree 11 := .close 31 0xa162a152a281a26121805240528782a642a6a273a753a453864386a1a26121805210a398a195a7647593849381938093a953a45354915391509190419431
private theorem box34449_14_gram37_checked : box34449_14_gram37.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram37_run (by decide +kernel)

def box34449_14_gram35 : Tree 11 := .split 14 0x82733210a75376812180879375938273a39873988093a95384919031 1 9 (95875114386181) box34449_14_gram36 box34449_14_gram37
private theorem box34449_14_gram35_checked : box34449_14_gram35.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram35_run box34449_14_gram35_left_eq box34449_14_gram35_right_eq box34449_14_gram36_checked box34449_14_gram37_checked

private def box34449_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram34_right.bind (run row34449Orientation.signs 3 0x827376818793))).map Grid.toRows)
private def box34449_14_gram38_run0 : Option (Grid 11) := box34449_14_gram38_run0Rows.map Grid.ofRows
private theorem box34449_14_gram38_run0_eq : (box34449_14_gram34_right.bind (run row34449Orientation.signs 3 0x827376818793)) = box34449_14_gram38_run0 := by decide +kernel

private theorem box34449_14_gram38_run : box34449_14_gram34_right.bind (run row34449Orientation.signs 3 0x827376818793) = box34449_14_gram38_run0 :=
  box34449_14_gram38_run0_eq

private def box34449_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram38_run0 0 0 1 9 (95875114386181) false).map Grid.toRows)
private def box34449_14_gram38_left : Option (Grid 11) := box34449_14_gram38_leftRows.map Grid.ofRows
private theorem box34449_14_gram38_left_eq : splitChild? row34449Orientation.signs box34449_14_gram38_run0 0 0 1 9 (95875114386181) false = box34449_14_gram38_left := by decide +kernel

private def box34449_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram38_run0 0 0 1 9 (95875114386181) true).map Grid.toRows)
private def box34449_14_gram38_right : Option (Grid 11) := box34449_14_gram38_rightRows.map Grid.ofRows
private theorem box34449_14_gram38_right_eq : splitChild? row34449Orientation.signs box34449_14_gram38_run0 0 0 1 9 (95875114386181) true = box34449_14_gram38_right := by decide +kernel

private def box34449_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram38_left.bind (run row34449Orientation.signs 8 0x6072769196816081867196a586a571947094967465748593759381938093a9535491539190419431))).map Grid.toRows)
private def box34449_14_gram39_run0 : Option (Grid 11) := box34449_14_gram39_run0Rows.map Grid.ofRows
private theorem box34449_14_gram39_run0_eq : (box34449_14_gram38_left.bind (run row34449Orientation.signs 8 0x6072769196816081867196a586a571947094967465748593759381938093a9535491539190419431)) = box34449_14_gram39_run0 := by decide +kernel

private def box34449_14_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram39_run0.bind (run row34449Orientation.signs 8 0x6072769196816081867196a586a571947094967465748593))).map Grid.toRows)
private def box34449_14_gram39_run8 : Option (Grid 11) := box34449_14_gram39_run8Rows.map Grid.ofRows
private theorem box34449_14_gram39_run8_eq : (box34449_14_gram39_run0.bind (run row34449Orientation.signs 8 0x6072769196816081867196a586a571947094967465748593)) = box34449_14_gram39_run8 := by decide +kernel

private def box34449_14_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram39_run8.bind (run row34449Orientation.signs 4 0x6072769196816081))).map Grid.toRows)
private def box34449_14_gram39_run16 : Option (Grid 11) := box34449_14_gram39_run16Rows.map Grid.ofRows
private theorem box34449_14_gram39_run16_eq : (box34449_14_gram39_run8.bind (run row34449Orientation.signs 4 0x6072769196816081)) = box34449_14_gram39_run16 := by decide +kernel

private theorem box34449_14_gram39_run : box34449_14_gram38_left.bind (run row34449Orientation.signs 20 0x6072769196816081867196a586a571947094967465748593759381938093a9535491539190419431) = box34449_14_gram39_run16 :=
  run_from_eq row34449Orientation.signs 8 12 0x6072769196816081867196a586a571947094967465748593759381938093a9535491539190419431 box34449_14_gram39_run0_eq (run_from_eq row34449Orientation.signs 8 4 0x6072769196816081867196a586a571947094967465748593 box34449_14_gram39_run8_eq (box34449_14_gram39_run16_eq))

def box34449_14_gram39 : Tree 11 := .close 20 0x6072769196816081867196a586a571947094967465748593759381938093a9535491539190419431
private theorem box34449_14_gram39_checked : box34449_14_gram39.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram39_run (by decide +kernel)

private def box34449_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram38_right.bind (run row34449Orientation.signs 6 0x827332102180809390419431))).map Grid.toRows)
private def box34449_14_gram40_run0 : Option (Grid 11) := box34449_14_gram40_run0Rows.map Grid.ofRows
private theorem box34449_14_gram40_run0_eq : (box34449_14_gram38_right.bind (run row34449Orientation.signs 6 0x827332102180809390419431)) = box34449_14_gram40_run0 := by decide +kernel

private theorem box34449_14_gram40_run : box34449_14_gram38_right.bind (run row34449Orientation.signs 6 0x827332102180809390419431) = box34449_14_gram40_run0 :=
  box34449_14_gram40_run0_eq

private def box34449_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram40_run0 0 0 3 9 (-106259526696694) false).map Grid.toRows)
private def box34449_14_gram40_left : Option (Grid 11) := box34449_14_gram40_leftRows.map Grid.ofRows
private theorem box34449_14_gram40_left_eq : splitChild? row34449Orientation.signs box34449_14_gram40_run0 0 0 3 9 (-106259526696694) false = box34449_14_gram40_left := by decide +kernel

private def box34449_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram40_run0 0 0 3 9 (-106259526696694) true).map Grid.toRows)
private def box34449_14_gram40_right : Option (Grid 11) := box34449_14_gram40_rightRows.map Grid.ofRows
private theorem box34449_14_gram40_right_eq : splitChild? row34449Orientation.signs box34449_14_gram40_run0 0 0 3 9 (-106259526696694) true = box34449_14_gram40_right := by decide +kernel

private def box34449_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram40_left.bind (run row34449Orientation.signs 8 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a261826186212180321096a882a69273827386a1a26121805210a3987398a1958793759381938093a95354915391509194319031))).map Grid.toRows)
private def box34449_14_gram41_run0 : Option (Grid 11) := box34449_14_gram41_run0Rows.map Grid.ofRows
private theorem box34449_14_gram41_run0_eq : (box34449_14_gram40_left.bind (run row34449Orientation.signs 8 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a261826186212180321096a882a69273827386a1a26121805210a3987398a1958793759381938093a95354915391509194319031)) = box34449_14_gram41_run0 := by decide +kernel

private def box34449_14_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram41_run0.bind (run row34449Orientation.signs 8 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a261826186212180321096a882a69273827386a1a26121805210a3987398a19587937593))).map Grid.toRows)
private def box34449_14_gram41_run8 : Option (Grid 11) := box34449_14_gram41_run8Rows.map Grid.ofRows
private theorem box34449_14_gram41_run8_eq : (box34449_14_gram41_run0.bind (run row34449Orientation.signs 8 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a261826186212180321096a882a69273827386a1a26121805210a3987398a19587937593)) = box34449_14_gram41_run8 := by decide +kernel

private def box34449_14_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram41_run8.bind (run row34449Orientation.signs 8 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a261826186212180321096a882a69273827386a1))).map Grid.toRows)
private def box34449_14_gram41_run16 : Option (Grid 11) := box34449_14_gram41_run16Rows.map Grid.ofRows
private theorem box34449_14_gram41_run16_eq : (box34449_14_gram41_run8.bind (run row34449Orientation.signs 8 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a261826186212180321096a882a69273827386a1)) = box34449_14_gram41_run16 := by decide +kernel

private def box34449_14_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram41_run16.bind (run row34449Orientation.signs 8 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a2618261))).map Grid.toRows)
private def box34449_14_gram41_run24 : Option (Grid 11) := box34449_14_gram41_run24Rows.map Grid.ofRows
private theorem box34449_14_gram41_run24_eq : (box34449_14_gram41_run16.bind (run row34449Orientation.signs 8 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a2618261)) = box34449_14_gram41_run24 := by decide +kernel

private def box34449_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram41_run24.bind (run row34449Orientation.signs 8 0xa895a965659465a3a973a7539672a762a35276918591))).map Grid.toRows)
private def box34449_14_gram41_run32 : Option (Grid 11) := box34449_14_gram41_run32Rows.map Grid.ofRows
private theorem box34449_14_gram41_run32_eq : (box34449_14_gram41_run24.bind (run row34449Orientation.signs 8 0xa895a965659465a3a973a7539672a762a35276918591)) = box34449_14_gram41_run32 := by decide +kernel

private def box34449_14_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram41_run32.bind (run row34449Orientation.signs 3 0xa895a9656594))).map Grid.toRows)
private def box34449_14_gram41_run40 : Option (Grid 11) := box34449_14_gram41_run40Rows.map Grid.ofRows
private theorem box34449_14_gram41_run40_eq : (box34449_14_gram41_run32.bind (run row34449Orientation.signs 3 0xa895a9656594)) = box34449_14_gram41_run40 := by decide +kernel

private theorem box34449_14_gram41_run : box34449_14_gram40_left.bind (run row34449Orientation.signs 43 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a261826186212180321096a882a69273827386a1a26121805210a3987398a1958793759381938093a95354915391509194319031) = box34449_14_gram41_run40 :=
  run_from_eq row34449Orientation.signs 8 35 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a261826186212180321096a882a69273827386a1a26121805210a3987398a1958793759381938093a95354915391509194319031 box34449_14_gram41_run0_eq (run_from_eq row34449Orientation.signs 8 27 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a261826186212180321096a882a69273827386a1a26121805210a3987398a19587937593 box34449_14_gram41_run8_eq (run_from_eq row34449Orientation.signs 8 19 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a261826186212180321096a882a69273827386a1 box34449_14_gram41_run16_eq (run_from_eq row34449Orientation.signs 8 11 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a2618261 box34449_14_gram41_run24_eq (run_from_eq row34449Orientation.signs 8 3 0xa895a965659465a3a973a7539672a762a35276918591 box34449_14_gram41_run32_eq (box34449_14_gram41_run40_eq)))))

def box34449_14_gram41 : Tree 11 := .close 43 0xa895a965659465a3a973a7539672a762a352769185916591639152919681a2819281a261826186212180321096a882a69273827386a1a26121805210a3987398a1958793759381938093a95354915391509194319031
private theorem box34449_14_gram41_checked : box34449_14_gram41.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram41_run (by decide +kernel)

private def box34449_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram40_right.bind (run row34449Orientation.signs 8 0x70627681608186a57194709460949674657485937593819380935491539194319031))).map Grid.toRows)
private def box34449_14_gram42_run0 : Option (Grid 11) := box34449_14_gram42_run0Rows.map Grid.ofRows
private theorem box34449_14_gram42_run0_eq : (box34449_14_gram40_right.bind (run row34449Orientation.signs 8 0x70627681608186a57194709460949674657485937593819380935491539194319031)) = box34449_14_gram42_run0 := by decide +kernel

private def box34449_14_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram42_run0.bind (run row34449Orientation.signs 8 0x70627681608186a571947094609496746574))).map Grid.toRows)
private def box34449_14_gram42_run8 : Option (Grid 11) := box34449_14_gram42_run8Rows.map Grid.ofRows
private theorem box34449_14_gram42_run8_eq : (box34449_14_gram42_run0.bind (run row34449Orientation.signs 8 0x70627681608186a571947094609496746574)) = box34449_14_gram42_run8 := by decide +kernel

private def box34449_14_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram42_run8.bind (run row34449Orientation.signs 1 0x7062))).map Grid.toRows)
private def box34449_14_gram42_run16 : Option (Grid 11) := box34449_14_gram42_run16Rows.map Grid.ofRows
private theorem box34449_14_gram42_run16_eq : (box34449_14_gram42_run8.bind (run row34449Orientation.signs 1 0x7062)) = box34449_14_gram42_run16 := by decide +kernel

private theorem box34449_14_gram42_run : box34449_14_gram40_right.bind (run row34449Orientation.signs 17 0x70627681608186a57194709460949674657485937593819380935491539194319031) = box34449_14_gram42_run16 :=
  run_from_eq row34449Orientation.signs 8 9 0x70627681608186a57194709460949674657485937593819380935491539194319031 box34449_14_gram42_run0_eq (run_from_eq row34449Orientation.signs 8 1 0x70627681608186a571947094609496746574 box34449_14_gram42_run8_eq (box34449_14_gram42_run16_eq))

def box34449_14_gram42 : Tree 11 := .close 17 0x70627681608186a57194709460949674657485937593819380935491539194319031
private theorem box34449_14_gram42_checked : box34449_14_gram42.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram42_run (by decide +kernel)

def box34449_14_gram40 : Tree 11 := .split 6 0x827332102180809390419431 3 9 (-106259526696694) box34449_14_gram41 box34449_14_gram42
private theorem box34449_14_gram40_checked : box34449_14_gram40.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram40_run box34449_14_gram40_left_eq box34449_14_gram40_right_eq box34449_14_gram41_checked box34449_14_gram42_checked

def box34449_14_gram38 : Tree 11 := .split 3 0x827376818793 1 9 (95875114386181) box34449_14_gram39 box34449_14_gram40
private theorem box34449_14_gram38_checked : box34449_14_gram38.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram38_run box34449_14_gram38_left_eq box34449_14_gram38_right_eq box34449_14_gram39_checked box34449_14_gram40_checked

def box34449_14_gram34 : Tree 11 := .split 6 0xa798a9855043859154919431 3 9 (-110479786328729) box34449_14_gram35 box34449_14_gram38
private theorem box34449_14_gram34_checked : box34449_14_gram34.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram34_run box34449_14_gram34_left_eq box34449_14_gram34_right_eq box34449_14_gram35_checked box34449_14_gram38_checked

def box34449_14_gram30 : Tree 11 := .split 0 0x0 1 9 (89710961707705) box34449_14_gram31 box34449_14_gram34
private theorem box34449_14_gram30_checked : box34449_14_gram30.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram30_run box34449_14_gram30_left_eq box34449_14_gram30_right_eq box34449_14_gram31_checked box34449_14_gram34_checked

def box34449_14_gram26 : Tree 11 := .split 1 0x2160 3 9 (-118920305592800) box34449_14_gram27 box34449_14_gram30
private theorem box34449_14_gram26_checked : box34449_14_gram26.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram26_run box34449_14_gram26_left_eq box34449_14_gram26_right_eq box34449_14_gram27_checked box34449_14_gram30_checked

def box34449_14_gram16 : Tree 11 := .split 2 0x85738793 1 9 (77382656350752) box34449_14_gram17 box34449_14_gram26
private theorem box34449_14_gram16_checked : box34449_14_gram16.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram16_run box34449_14_gram16_left_eq box34449_14_gram16_right_eq box34449_14_gram17_checked box34449_14_gram26_checked

def box34449_14_gram14 : Tree 11 := .split 2 0xa3989341 3 9 (-135801344120942) box34449_14_gram15 box34449_14_gram16
private theorem box34449_14_gram14_checked : box34449_14_gram14.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram14_run box34449_14_gram14_left_eq box34449_14_gram14_right_eq box34449_14_gram15_checked box34449_14_gram16_checked

def box34449_14_gram2 : Tree 11 := .split 2 0xa9539043 1 9 (52726045636846) box34449_14_gram3 box34449_14_gram14
private theorem box34449_14_gram2_checked : box34449_14_gram2.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram2_run box34449_14_gram2_left_eq box34449_14_gram2_right_eq box34449_14_gram3_checked box34449_14_gram14_checked

private def box34449_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram1_right.bind (run row34449Orientation.signs 2 0x87937593))).map Grid.toRows)
private def box34449_14_gram43_run0 : Option (Grid 11) := box34449_14_gram43_run0Rows.map Grid.ofRows
private theorem box34449_14_gram43_run0_eq : (box34449_14_gram1_right.bind (run row34449Orientation.signs 2 0x87937593)) = box34449_14_gram43_run0 := by decide +kernel

private theorem box34449_14_gram43_run : box34449_14_gram1_right.bind (run row34449Orientation.signs 2 0x87937593) = box34449_14_gram43_run0 :=
  box34449_14_gram43_run0_eq

private def box34449_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram43_run0 0 0 1 9 (52726045636846) false).map Grid.toRows)
private def box34449_14_gram43_left : Option (Grid 11) := box34449_14_gram43_leftRows.map Grid.ofRows
private theorem box34449_14_gram43_left_eq : splitChild? row34449Orientation.signs box34449_14_gram43_run0 0 0 1 9 (52726045636846) false = box34449_14_gram43_left := by decide +kernel

private def box34449_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram43_run0 0 0 1 9 (52726045636846) true).map Grid.toRows)
private def box34449_14_gram43_right : Option (Grid 11) := box34449_14_gram43_rightRows.map Grid.ofRows
private theorem box34449_14_gram43_right_eq : splitChild? row34449Orientation.signs box34449_14_gram43_run0 0 0 1 9 (52726045636846) true = box34449_14_gram43_right := by decide +kernel

private def box34449_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram43_left.bind (run row34449Orientation.signs 8 0x31203297736421939273769196819671867192317640634021306310321096742193927360727681327021607053879150417195504354919431))).map Grid.toRows)
private def box34449_14_gram44_run0 : Option (Grid 11) := box34449_14_gram44_run0Rows.map Grid.ofRows
private theorem box34449_14_gram44_run0_eq : (box34449_14_gram43_left.bind (run row34449Orientation.signs 8 0x31203297736421939273769196819671867192317640634021306310321096742193927360727681327021607053879150417195504354919431)) = box34449_14_gram44_run0 := by decide +kernel

private def box34449_14_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram44_run0.bind (run row34449Orientation.signs 8 0x312032977364219392737691968196718671923176406340213063103210967421939273607276813270))).map Grid.toRows)
private def box34449_14_gram44_run8 : Option (Grid 11) := box34449_14_gram44_run8Rows.map Grid.ofRows
private theorem box34449_14_gram44_run8_eq : (box34449_14_gram44_run0.bind (run row34449Orientation.signs 8 0x312032977364219392737691968196718671923176406340213063103210967421939273607276813270)) = box34449_14_gram44_run8 := by decide +kernel

private def box34449_14_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram44_run8.bind (run row34449Orientation.signs 8 0x3120329773642193927376919681967186719231764063402130))).map Grid.toRows)
private def box34449_14_gram44_run16 : Option (Grid 11) := box34449_14_gram44_run16Rows.map Grid.ofRows
private theorem box34449_14_gram44_run16_eq : (box34449_14_gram44_run8.bind (run row34449Orientation.signs 8 0x3120329773642193927376919681967186719231764063402130)) = box34449_14_gram44_run16 := by decide +kernel

private def box34449_14_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram44_run16.bind (run row34449Orientation.signs 5 0x31203297736421939273))).map Grid.toRows)
private def box34449_14_gram44_run24 : Option (Grid 11) := box34449_14_gram44_run24Rows.map Grid.ofRows
private theorem box34449_14_gram44_run24_eq : (box34449_14_gram44_run16.bind (run row34449Orientation.signs 5 0x31203297736421939273)) = box34449_14_gram44_run24 := by decide +kernel

private theorem box34449_14_gram44_run : box34449_14_gram43_left.bind (run row34449Orientation.signs 29 0x31203297736421939273769196819671867192317640634021306310321096742193927360727681327021607053879150417195504354919431) = box34449_14_gram44_run24 :=
  run_from_eq row34449Orientation.signs 8 21 0x31203297736421939273769196819671867192317640634021306310321096742193927360727681327021607053879150417195504354919431 box34449_14_gram44_run0_eq (run_from_eq row34449Orientation.signs 8 13 0x312032977364219392737691968196718671923176406340213063103210967421939273607276813270 box34449_14_gram44_run8_eq (run_from_eq row34449Orientation.signs 8 5 0x3120329773642193927376919681967186719231764063402130 box34449_14_gram44_run16_eq (box34449_14_gram44_run24_eq)))

def box34449_14_gram44 : Tree 11 := .close 29 0x31203297736421939273769196819671867192317640634021306310321096742193927360727681327021607053879150417195504354919431
private theorem box34449_14_gram44_checked : box34449_14_gram44.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram44_run (by decide +kernel)

private theorem box34449_14_gram45_run : box34449_14_gram43_right.bind (run row34449Orientation.signs 0 0x0) = box34449_14_gram43_right :=
  run_from_zero row34449Orientation.signs 0 box34449_14_gram43_right

private def box34449_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram43_right 0 0 3 9 (-52726045636846) false).map Grid.toRows)
private def box34449_14_gram45_left : Option (Grid 11) := box34449_14_gram45_leftRows.map Grid.ofRows
private theorem box34449_14_gram45_left_eq : splitChild? row34449Orientation.signs box34449_14_gram43_right 0 0 3 9 (-52726045636846) false = box34449_14_gram45_left := by decide +kernel

private def box34449_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram43_right 0 0 3 9 (-52726045636846) true).map Grid.toRows)
private def box34449_14_gram45_right : Option (Grid 11) := box34449_14_gram45_rightRows.map Grid.ofRows
private theorem box34449_14_gram45_right_eq : splitChild? row34449Orientation.signs box34449_14_gram43_right 0 0 3 9 (-52726045636846) true = box34449_14_gram45_right := by decide +kernel

private def box34449_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram45_left.bind (run row34449Orientation.signs 3 0x857387939043))).map Grid.toRows)
private def box34449_14_gram46_run0 : Option (Grid 11) := box34449_14_gram46_run0Rows.map Grid.ofRows
private theorem box34449_14_gram46_run0_eq : (box34449_14_gram45_left.bind (run row34449Orientation.signs 3 0x857387939043)) = box34449_14_gram46_run0 := by decide +kernel

private theorem box34449_14_gram46_run : box34449_14_gram45_left.bind (run row34449Orientation.signs 3 0x857387939043) = box34449_14_gram46_run0 :=
  box34449_14_gram46_run0_eq

private def box34449_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram46_run0 0 0 1 9 (77382656350752) false).map Grid.toRows)
private def box34449_14_gram46_left : Option (Grid 11) := box34449_14_gram46_leftRows.map Grid.ofRows
private theorem box34449_14_gram46_left_eq : splitChild? row34449Orientation.signs box34449_14_gram46_run0 0 0 1 9 (77382656350752) false = box34449_14_gram46_left := by decide +kernel

private def box34449_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram46_run0 0 0 1 9 (77382656350752) true).map Grid.toRows)
private def box34449_14_gram46_right : Option (Grid 11) := box34449_14_gram46_rightRows.map Grid.ofRows
private theorem box34449_14_gram46_right_eq : splitChild? row34449Orientation.signs box34449_14_gram46_run0 0 0 1 9 (77382656350752) true = box34449_14_gram46_right := by decide +kernel

private def box34449_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram46_left.bind (run row34449Orientation.signs 8 0x8691213096747681964087919031719490439431))).map Grid.toRows)
private def box34449_14_gram47_run0 : Option (Grid 11) := box34449_14_gram47_run0Rows.map Grid.ofRows
private theorem box34449_14_gram47_run0_eq : (box34449_14_gram46_left.bind (run row34449Orientation.signs 8 0x8691213096747681964087919031719490439431)) = box34449_14_gram47_run0 := by decide +kernel

private def box34449_14_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram47_run0.bind (run row34449Orientation.signs 2 0x86912130))).map Grid.toRows)
private def box34449_14_gram47_run8 : Option (Grid 11) := box34449_14_gram47_run8Rows.map Grid.ofRows
private theorem box34449_14_gram47_run8_eq : (box34449_14_gram47_run0.bind (run row34449Orientation.signs 2 0x86912130)) = box34449_14_gram47_run8 := by decide +kernel

private theorem box34449_14_gram47_run : box34449_14_gram46_left.bind (run row34449Orientation.signs 10 0x8691213096747681964087919031719490439431) = box34449_14_gram47_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x8691213096747681964087919031719490439431 box34449_14_gram47_run0_eq (box34449_14_gram47_run8_eq)

private def box34449_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram47_run8 0 0 3 9 (-77382656350752) false).map Grid.toRows)
private def box34449_14_gram47_left : Option (Grid 11) := box34449_14_gram47_leftRows.map Grid.ofRows
private theorem box34449_14_gram47_left_eq : splitChild? row34449Orientation.signs box34449_14_gram47_run8 0 0 3 9 (-77382656350752) false = box34449_14_gram47_left := by decide +kernel

private def box34449_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram47_run8 0 0 3 9 (-77382656350752) true).map Grid.toRows)
private def box34449_14_gram47_right : Option (Grid 11) := box34449_14_gram47_rightRows.map Grid.ofRows
private theorem box34449_14_gram47_right_eq : splitChild? row34449Orientation.signs box34449_14_gram47_run8 0 0 3 9 (-77382656350752) true = box34449_14_gram47_right := by decide +kernel

private def box34449_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram47_left.bind (run row34449Orientation.signs 8 0x86a5869165919671764065a87064719360728691769185919681719496748193709394319031))).map Grid.toRows)
private def box34449_14_gram48_run0 : Option (Grid 11) := box34449_14_gram48_run0Rows.map Grid.ofRows
private theorem box34449_14_gram48_run0_eq : (box34449_14_gram47_left.bind (run row34449Orientation.signs 8 0x86a5869165919671764065a87064719360728691769185919681719496748193709394319031)) = box34449_14_gram48_run0 := by decide +kernel

private def box34449_14_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram48_run0.bind (run row34449Orientation.signs 8 0x86a5869165919671764065a870647193607286917691))).map Grid.toRows)
private def box34449_14_gram48_run8 : Option (Grid 11) := box34449_14_gram48_run8Rows.map Grid.ofRows
private theorem box34449_14_gram48_run8_eq : (box34449_14_gram48_run0.bind (run row34449Orientation.signs 8 0x86a5869165919671764065a870647193607286917691)) = box34449_14_gram48_run8 := by decide +kernel

private def box34449_14_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram48_run8.bind (run row34449Orientation.signs 3 0x86a586916591))).map Grid.toRows)
private def box34449_14_gram48_run16 : Option (Grid 11) := box34449_14_gram48_run16Rows.map Grid.ofRows
private theorem box34449_14_gram48_run16_eq : (box34449_14_gram48_run8.bind (run row34449Orientation.signs 3 0x86a586916591)) = box34449_14_gram48_run16 := by decide +kernel

private theorem box34449_14_gram48_run : box34449_14_gram47_left.bind (run row34449Orientation.signs 19 0x86a5869165919671764065a87064719360728691769185919681719496748193709394319031) = box34449_14_gram48_run16 :=
  run_from_eq row34449Orientation.signs 8 11 0x86a5869165919671764065a87064719360728691769185919681719496748193709394319031 box34449_14_gram48_run0_eq (run_from_eq row34449Orientation.signs 8 3 0x86a5869165919671764065a870647193607286917691 box34449_14_gram48_run8_eq (box34449_14_gram48_run16_eq))

def box34449_14_gram48 : Tree 11 := .close 19 0x86a5869165919671764065a87064719360728691769185919681719496748193709394319031
private theorem box34449_14_gram48_checked : box34449_14_gram48.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram48_run (by decide +kernel)

private def box34449_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram47_right.bind (run row34449Orientation.signs 8 0x43213240214021303210429721977194927394319230))).map Grid.toRows)
private def box34449_14_gram49_run0 : Option (Grid 11) := box34449_14_gram49_run0Rows.map Grid.ofRows
private theorem box34449_14_gram49_run0_eq : (box34449_14_gram47_right.bind (run row34449Orientation.signs 8 0x43213240214021303210429721977194927394319230)) = box34449_14_gram49_run0 := by decide +kernel

private def box34449_14_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram49_run0.bind (run row34449Orientation.signs 3 0x432132402140))).map Grid.toRows)
private def box34449_14_gram49_run8 : Option (Grid 11) := box34449_14_gram49_run8Rows.map Grid.ofRows
private theorem box34449_14_gram49_run8_eq : (box34449_14_gram49_run0.bind (run row34449Orientation.signs 3 0x432132402140)) = box34449_14_gram49_run8 := by decide +kernel

private theorem box34449_14_gram49_run : box34449_14_gram47_right.bind (run row34449Orientation.signs 11 0x43213240214021303210429721977194927394319230) = box34449_14_gram49_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x43213240214021303210429721977194927394319230 box34449_14_gram49_run0_eq (box34449_14_gram49_run8_eq)

def box34449_14_gram49 : Tree 11 := .close 11 0x43213240214021303210429721977194927394319230
private theorem box34449_14_gram49_checked : box34449_14_gram49.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram49_run (by decide +kernel)

def box34449_14_gram47 : Tree 11 := .split 10 0x8691213096747681964087919031719490439431 3 9 (-77382656350752) box34449_14_gram48 box34449_14_gram49
private theorem box34449_14_gram47_checked : box34449_14_gram47.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram47_run box34449_14_gram47_left_eq box34449_14_gram47_right_eq box34449_14_gram48_checked box34449_14_gram49_checked

private def box34449_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram46_right.bind (run row34449Orientation.signs 2 0x90419431))).map Grid.toRows)
private def box34449_14_gram50_run0 : Option (Grid 11) := box34449_14_gram50_run0Rows.map Grid.ofRows
private theorem box34449_14_gram50_run0_eq : (box34449_14_gram46_right.bind (run row34449Orientation.signs 2 0x90419431)) = box34449_14_gram50_run0 := by decide +kernel

private theorem box34449_14_gram50_run : box34449_14_gram46_right.bind (run row34449Orientation.signs 2 0x90419431) = box34449_14_gram50_run0 :=
  box34449_14_gram50_run0_eq

private def box34449_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram50_run0 0 0 3 9 (-77382656350752) false).map Grid.toRows)
private def box34449_14_gram50_left : Option (Grid 11) := box34449_14_gram50_leftRows.map Grid.ofRows
private theorem box34449_14_gram50_left_eq : splitChild? row34449Orientation.signs box34449_14_gram50_run0 0 0 3 9 (-77382656350752) false = box34449_14_gram50_left := by decide +kernel

private def box34449_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram50_run0 0 0 3 9 (-77382656350752) true).map Grid.toRows)
private def box34449_14_gram50_right : Option (Grid 11) := box34449_14_gram50_rightRows.map Grid.ofRows
private theorem box34449_14_gram50_right_eq : splitChild? row34449Orientation.signs box34449_14_gram50_run0 0 0 3 9 (-77382656350752) true = box34449_14_gram50_right := by decide +kernel

private def box34449_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram50_left.bind (run row34449Orientation.signs 2 0x76818793))).map Grid.toRows)
private def box34449_14_gram51_run0 : Option (Grid 11) := box34449_14_gram51_run0Rows.map Grid.ofRows
private theorem box34449_14_gram51_run0_eq : (box34449_14_gram50_left.bind (run row34449Orientation.signs 2 0x76818793)) = box34449_14_gram51_run0 := by decide +kernel

private theorem box34449_14_gram51_run : box34449_14_gram50_left.bind (run row34449Orientation.signs 2 0x76818793) = box34449_14_gram51_run0 :=
  box34449_14_gram51_run0_eq

private def box34449_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram51_run0 0 0 1 9 (89710961707705) false).map Grid.toRows)
private def box34449_14_gram51_left : Option (Grid 11) := box34449_14_gram51_leftRows.map Grid.ofRows
private theorem box34449_14_gram51_left_eq : splitChild? row34449Orientation.signs box34449_14_gram51_run0 0 0 1 9 (89710961707705) false = box34449_14_gram51_left := by decide +kernel

private def box34449_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram51_run0 0 0 1 9 (89710961707705) true).map Grid.toRows)
private def box34449_14_gram51_right : Option (Grid 11) := box34449_14_gram51_rightRows.map Grid.ofRows
private theorem box34449_14_gram51_right_eq : splitChild? row34449Orientation.signs box34449_14_gram51_run0 0 0 1 9 (89710961707705) true = box34449_14_gram51_right := by decide +kernel

private def box34449_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram51_left.bind (run row34449Orientation.signs 8 0x7064607276919681764086a57064607276918591659196817081967186719640719496748193809394319031))).map Grid.toRows)
private def box34449_14_gram52_run0 : Option (Grid 11) := box34449_14_gram52_run0Rows.map Grid.ofRows
private theorem box34449_14_gram52_run0_eq : (box34449_14_gram51_left.bind (run row34449Orientation.signs 8 0x7064607276919681764086a57064607276918591659196817081967186719640719496748193809394319031)) = box34449_14_gram52_run0 := by decide +kernel

private def box34449_14_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram52_run0.bind (run row34449Orientation.signs 8 0x7064607276919681764086a570646072769185916591968170819671))).map Grid.toRows)
private def box34449_14_gram52_run8 : Option (Grid 11) := box34449_14_gram52_run8Rows.map Grid.ofRows
private theorem box34449_14_gram52_run8_eq : (box34449_14_gram52_run0.bind (run row34449Orientation.signs 8 0x7064607276919681764086a570646072769185916591968170819671)) = box34449_14_gram52_run8 := by decide +kernel

private def box34449_14_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram52_run8.bind (run row34449Orientation.signs 6 0x7064607276919681764086a5))).map Grid.toRows)
private def box34449_14_gram52_run16 : Option (Grid 11) := box34449_14_gram52_run16Rows.map Grid.ofRows
private theorem box34449_14_gram52_run16_eq : (box34449_14_gram52_run8.bind (run row34449Orientation.signs 6 0x7064607276919681764086a5)) = box34449_14_gram52_run16 := by decide +kernel

private theorem box34449_14_gram52_run : box34449_14_gram51_left.bind (run row34449Orientation.signs 22 0x7064607276919681764086a57064607276918591659196817081967186719640719496748193809394319031) = box34449_14_gram52_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x7064607276919681764086a57064607276918591659196817081967186719640719496748193809394319031 box34449_14_gram52_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x7064607276919681764086a570646072769185916591968170819671 box34449_14_gram52_run8_eq (box34449_14_gram52_run16_eq))

def box34449_14_gram52 : Tree 11 := .close 22 0x7064607276919681764086a57064607276918591659196817081967186719640719496748193809394319031
private theorem box34449_14_gram52_checked : box34449_14_gram52.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram52_run (by decide +kernel)

private def box34449_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram51_right.bind (run row34449Orientation.signs 5 0xa9817681719481939431))).map Grid.toRows)
private def box34449_14_gram53_run0 : Option (Grid 11) := box34449_14_gram53_run0Rows.map Grid.ofRows
private theorem box34449_14_gram53_run0_eq : (box34449_14_gram51_right.bind (run row34449Orientation.signs 5 0xa9817681719481939431)) = box34449_14_gram53_run0 := by decide +kernel

private theorem box34449_14_gram53_run : box34449_14_gram51_right.bind (run row34449Orientation.signs 5 0xa9817681719481939431) = box34449_14_gram53_run0 :=
  box34449_14_gram53_run0_eq

private def box34449_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram53_run0 0 0 3 9 (-89710961707705) false).map Grid.toRows)
private def box34449_14_gram53_left : Option (Grid 11) := box34449_14_gram53_leftRows.map Grid.ofRows
private theorem box34449_14_gram53_left_eq : splitChild? row34449Orientation.signs box34449_14_gram53_run0 0 0 3 9 (-89710961707705) false = box34449_14_gram53_left := by decide +kernel

private def box34449_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram53_run0 0 0 3 9 (-89710961707705) true).map Grid.toRows)
private def box34449_14_gram53_right : Option (Grid 11) := box34449_14_gram53_rightRows.map Grid.ofRows
private theorem box34449_14_gram53_right_eq : splitChild? row34449Orientation.signs box34449_14_gram53_run0 0 0 3 9 (-89710961707705) true = box34449_14_gram53_right := by decide +kernel

private def box34449_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram53_left.bind (run row34449Orientation.signs 8 0x706460727062769196816081867196a586a5a985719470949674657485937593819380935491539194319031))).map Grid.toRows)
private def box34449_14_gram54_run0 : Option (Grid 11) := box34449_14_gram54_run0Rows.map Grid.ofRows
private theorem box34449_14_gram54_run0_eq : (box34449_14_gram53_left.bind (run row34449Orientation.signs 8 0x706460727062769196816081867196a586a5a985719470949674657485937593819380935491539194319031)) = box34449_14_gram54_run0 := by decide +kernel

private def box34449_14_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram54_run0.bind (run row34449Orientation.signs 8 0x706460727062769196816081867196a586a5a9857194709496746574))).map Grid.toRows)
private def box34449_14_gram54_run8 : Option (Grid 11) := box34449_14_gram54_run8Rows.map Grid.ofRows
private theorem box34449_14_gram54_run8_eq : (box34449_14_gram54_run0.bind (run row34449Orientation.signs 8 0x706460727062769196816081867196a586a5a9857194709496746574)) = box34449_14_gram54_run8 := by decide +kernel

private def box34449_14_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram54_run8.bind (run row34449Orientation.signs 6 0x706460727062769196816081))).map Grid.toRows)
private def box34449_14_gram54_run16 : Option (Grid 11) := box34449_14_gram54_run16Rows.map Grid.ofRows
private theorem box34449_14_gram54_run16_eq : (box34449_14_gram54_run8.bind (run row34449Orientation.signs 6 0x706460727062769196816081)) = box34449_14_gram54_run16 := by decide +kernel

private theorem box34449_14_gram54_run : box34449_14_gram53_left.bind (run row34449Orientation.signs 22 0x706460727062769196816081867196a586a5a985719470949674657485937593819380935491539194319031) = box34449_14_gram54_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x706460727062769196816081867196a586a5a985719470949674657485937593819380935491539194319031 box34449_14_gram54_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x706460727062769196816081867196a586a5a9857194709496746574 box34449_14_gram54_run8_eq (box34449_14_gram54_run16_eq))

def box34449_14_gram54 : Tree 11 := .close 22 0x706460727062769196816081867196a586a5a985719470949674657485937593819380935491539194319031
private theorem box34449_14_gram54_checked : box34449_14_gram54.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram53_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram54_run (by decide +kernel)

private def box34449_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram53_right.bind (run row34449Orientation.signs 8 0x7062768170816081867186a57194657485937593819380935491539194319031))).map Grid.toRows)
private def box34449_14_gram55_run0 : Option (Grid 11) := box34449_14_gram55_run0Rows.map Grid.ofRows
private theorem box34449_14_gram55_run0_eq : (box34449_14_gram53_right.bind (run row34449Orientation.signs 8 0x7062768170816081867186a57194657485937593819380935491539194319031)) = box34449_14_gram55_run0 := by decide +kernel

private def box34449_14_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram55_run0.bind (run row34449Orientation.signs 8 0x7062768170816081867186a571946574))).map Grid.toRows)
private def box34449_14_gram55_run8 : Option (Grid 11) := box34449_14_gram55_run8Rows.map Grid.ofRows
private theorem box34449_14_gram55_run8_eq : (box34449_14_gram55_run0.bind (run row34449Orientation.signs 8 0x7062768170816081867186a571946574)) = box34449_14_gram55_run8 := by decide +kernel

private theorem box34449_14_gram55_run : box34449_14_gram53_right.bind (run row34449Orientation.signs 16 0x7062768170816081867186a57194657485937593819380935491539194319031) = box34449_14_gram55_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x7062768170816081867186a57194657485937593819380935491539194319031 box34449_14_gram55_run0_eq (box34449_14_gram55_run8_eq)

def box34449_14_gram55 : Tree 11 := .close 16 0x7062768170816081867186a57194657485937593819380935491539194319031
private theorem box34449_14_gram55_checked : box34449_14_gram55.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram55_run (by decide +kernel)

def box34449_14_gram53 : Tree 11 := .split 5 0xa9817681719481939431 3 9 (-89710961707705) box34449_14_gram54 box34449_14_gram55
private theorem box34449_14_gram53_checked : box34449_14_gram53.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram53_run box34449_14_gram53_left_eq box34449_14_gram53_right_eq box34449_14_gram54_checked box34449_14_gram55_checked

def box34449_14_gram51 : Tree 11 := .split 2 0x76818793 1 9 (89710961707705) box34449_14_gram52 box34449_14_gram53
private theorem box34449_14_gram51_checked : box34449_14_gram51.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram51_run box34449_14_gram51_left_eq box34449_14_gram51_right_eq box34449_14_gram52_checked box34449_14_gram53_checked

private def box34449_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram50_right.bind (run row34449Orientation.signs 8 0x85a686a56591968196718671764065a871936072703276818671329071949674879385938193709392735391964194319031))).map Grid.toRows)
private def box34449_14_gram56_run0 : Option (Grid 11) := box34449_14_gram56_run0Rows.map Grid.ofRows
private theorem box34449_14_gram56_run0_eq : (box34449_14_gram50_right.bind (run row34449Orientation.signs 8 0x85a686a56591968196718671764065a871936072703276818671329071949674879385938193709392735391964194319031)) = box34449_14_gram56_run0 := by decide +kernel

private def box34449_14_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram56_run0.bind (run row34449Orientation.signs 8 0x85a686a56591968196718671764065a8719360727032768186713290719496748793))).map Grid.toRows)
private def box34449_14_gram56_run8 : Option (Grid 11) := box34449_14_gram56_run8Rows.map Grid.ofRows
private theorem box34449_14_gram56_run8_eq : (box34449_14_gram56_run0.bind (run row34449Orientation.signs 8 0x85a686a56591968196718671764065a8719360727032768186713290719496748793)) = box34449_14_gram56_run8 := by decide +kernel

private def box34449_14_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram56_run8.bind (run row34449Orientation.signs 8 0x85a686a56591968196718671764065a87193))).map Grid.toRows)
private def box34449_14_gram56_run16 : Option (Grid 11) := box34449_14_gram56_run16Rows.map Grid.ofRows
private theorem box34449_14_gram56_run16_eq : (box34449_14_gram56_run8.bind (run row34449Orientation.signs 8 0x85a686a56591968196718671764065a87193)) = box34449_14_gram56_run16 := by decide +kernel

private def box34449_14_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram56_run16.bind (run row34449Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box34449_14_gram56_run24 : Option (Grid 11) := box34449_14_gram56_run24Rows.map Grid.ofRows
private theorem box34449_14_gram56_run24_eq : (box34449_14_gram56_run16.bind (run row34449Orientation.signs 1 0x85a6)) = box34449_14_gram56_run24 := by decide +kernel

private theorem box34449_14_gram56_run : box34449_14_gram50_right.bind (run row34449Orientation.signs 25 0x85a686a56591968196718671764065a871936072703276818671329071949674879385938193709392735391964194319031) = box34449_14_gram56_run24 :=
  run_from_eq row34449Orientation.signs 8 17 0x85a686a56591968196718671764065a871936072703276818671329071949674879385938193709392735391964194319031 box34449_14_gram56_run0_eq (run_from_eq row34449Orientation.signs 8 9 0x85a686a56591968196718671764065a8719360727032768186713290719496748793 box34449_14_gram56_run8_eq (run_from_eq row34449Orientation.signs 8 1 0x85a686a56591968196718671764065a87193 box34449_14_gram56_run16_eq (box34449_14_gram56_run24_eq)))

def box34449_14_gram56 : Tree 11 := .close 25 0x85a686a56591968196718671764065a871936072703276818671329071949674879385938193709392735391964194319031
private theorem box34449_14_gram56_checked : box34449_14_gram56.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram56_run (by decide +kernel)

def box34449_14_gram50 : Tree 11 := .split 2 0x90419431 3 9 (-77382656350752) box34449_14_gram51 box34449_14_gram56
private theorem box34449_14_gram50_checked : box34449_14_gram50.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram50_run box34449_14_gram50_left_eq box34449_14_gram50_right_eq box34449_14_gram51_checked box34449_14_gram56_checked

def box34449_14_gram46 : Tree 11 := .split 3 0x857387939043 1 9 (77382656350752) box34449_14_gram47 box34449_14_gram50
private theorem box34449_14_gram46_checked : box34449_14_gram46.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram46_run box34449_14_gram46_left_eq box34449_14_gram46_right_eq box34449_14_gram47_checked box34449_14_gram50_checked

private def box34449_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram45_right.bind (run row34449Orientation.signs 8 0x3120329721939273329092309031907390439431))).map Grid.toRows)
private def box34449_14_gram57_run0 : Option (Grid 11) := box34449_14_gram57_run0Rows.map Grid.ofRows
private theorem box34449_14_gram57_run0_eq : (box34449_14_gram45_right.bind (run row34449Orientation.signs 8 0x3120329721939273329092309031907390439431)) = box34449_14_gram57_run0 := by decide +kernel

private def box34449_14_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram57_run0.bind (run row34449Orientation.signs 2 0x31203297))).map Grid.toRows)
private def box34449_14_gram57_run8 : Option (Grid 11) := box34449_14_gram57_run8Rows.map Grid.ofRows
private theorem box34449_14_gram57_run8_eq : (box34449_14_gram57_run0.bind (run row34449Orientation.signs 2 0x31203297)) = box34449_14_gram57_run8 := by decide +kernel

private theorem box34449_14_gram57_run : box34449_14_gram45_right.bind (run row34449Orientation.signs 10 0x3120329721939273329092309031907390439431) = box34449_14_gram57_run8 :=
  run_from_eq row34449Orientation.signs 8 2 0x3120329721939273329092309031907390439431 box34449_14_gram57_run0_eq (box34449_14_gram57_run8_eq)

def box34449_14_gram57 : Tree 11 := .close 10 0x3120329721939273329092309031907390439431
private theorem box34449_14_gram57_checked : box34449_14_gram57.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram57_run (by decide +kernel)

def box34449_14_gram45 : Tree 11 := .split 0 0x0 3 9 (-52726045636846) box34449_14_gram46 box34449_14_gram57
private theorem box34449_14_gram45_checked : box34449_14_gram45.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram45_run box34449_14_gram45_left_eq box34449_14_gram45_right_eq box34449_14_gram46_checked box34449_14_gram57_checked

def box34449_14_gram43 : Tree 11 := .split 2 0x87937593 1 9 (52726045636846) box34449_14_gram44 box34449_14_gram45
private theorem box34449_14_gram43_checked : box34449_14_gram43.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram43_run box34449_14_gram43_left_eq box34449_14_gram43_right_eq box34449_14_gram44_checked box34449_14_gram45_checked

def box34449_14_gram1 : Tree 11 := .split 0 0x0 3 9 (-102039267064658) box34449_14_gram2 box34449_14_gram43
private theorem box34449_14_gram1_checked : box34449_14_gram1.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram1_run box34449_14_gram1_left_eq box34449_14_gram1_right_eq box34449_14_gram2_checked box34449_14_gram43_checked

private def box34449_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram0_right.bind (run row34449Orientation.signs 1 0xa981))).map Grid.toRows)
private def box34449_14_gram58_run0 : Option (Grid 11) := box34449_14_gram58_run0Rows.map Grid.ofRows
private theorem box34449_14_gram58_run0_eq : (box34449_14_gram0_right.bind (run row34449Orientation.signs 1 0xa981)) = box34449_14_gram58_run0 := by decide +kernel

private theorem box34449_14_gram58_run : box34449_14_gram0_right.bind (run row34449Orientation.signs 1 0xa981) = box34449_14_gram58_run0 :=
  box34449_14_gram58_run0_eq

private def box34449_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram58_run0 0 0 3 9 (-79178144905454) false).map Grid.toRows)
private def box34449_14_gram58_left : Option (Grid 11) := box34449_14_gram58_leftRows.map Grid.ofRows
private theorem box34449_14_gram58_left_eq : splitChild? row34449Orientation.signs box34449_14_gram58_run0 0 0 3 9 (-79178144905454) false = box34449_14_gram58_left := by decide +kernel

private def box34449_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram58_run0 0 0 3 9 (-79178144905454) true).map Grid.toRows)
private def box34449_14_gram58_right : Option (Grid 11) := box34449_14_gram58_rightRows.map Grid.ofRows
private theorem box34449_14_gram58_right_eq : splitChild? row34449Orientation.signs box34449_14_gram58_run0 0 0 3 9 (-79178144905454) true = box34449_14_gram58_right := by decide +kernel

private def box34449_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram58_left.bind (run row34449Orientation.signs 2 0x71939043))).map Grid.toRows)
private def box34449_14_gram59_run0 : Option (Grid 11) := box34449_14_gram59_run0Rows.map Grid.ofRows
private theorem box34449_14_gram59_run0_eq : (box34449_14_gram58_left.bind (run row34449Orientation.signs 2 0x71939043)) = box34449_14_gram59_run0 := by decide +kernel

private theorem box34449_14_gram59_run : box34449_14_gram58_left.bind (run row34449Orientation.signs 2 0x71939043) = box34449_14_gram59_run0 :=
  box34449_14_gram59_run0_eq

private def box34449_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram59_run0 0 0 1 9 (143614028950556) false).map Grid.toRows)
private def box34449_14_gram59_left : Option (Grid 11) := box34449_14_gram59_leftRows.map Grid.ofRows
private theorem box34449_14_gram59_left_eq : splitChild? row34449Orientation.signs box34449_14_gram59_run0 0 0 1 9 (143614028950556) false = box34449_14_gram59_left := by decide +kernel

private def box34449_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram59_run0 0 0 1 9 (143614028950556) true).map Grid.toRows)
private def box34449_14_gram59_right : Option (Grid 11) := box34449_14_gram59_rightRows.map Grid.ofRows
private theorem box34449_14_gram59_right_eq : splitChild? row34449Orientation.signs box34449_14_gram59_run0 0 0 1 9 (143614028950556) true = box34449_14_gram59_right := by decide +kernel

private def box34449_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram59_left.bind (run row34449Orientation.signs 4 0x86a1a19590419431))).map Grid.toRows)
private def box34449_14_gram60_run0 : Option (Grid 11) := box34449_14_gram60_run0Rows.map Grid.ofRows
private theorem box34449_14_gram60_run0_eq : (box34449_14_gram59_left.bind (run row34449Orientation.signs 4 0x86a1a19590419431)) = box34449_14_gram60_run0 := by decide +kernel

private theorem box34449_14_gram60_run : box34449_14_gram59_left.bind (run row34449Orientation.signs 4 0x86a1a19590419431) = box34449_14_gram60_run0 :=
  box34449_14_gram60_run0_eq

private def box34449_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram60_run0 0 0 3 9 (-108506940771042) false).map Grid.toRows)
private def box34449_14_gram60_left : Option (Grid 11) := box34449_14_gram60_leftRows.map Grid.ofRows
private theorem box34449_14_gram60_left_eq : splitChild? row34449Orientation.signs box34449_14_gram60_run0 0 0 3 9 (-108506940771042) false = box34449_14_gram60_left := by decide +kernel

private def box34449_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram60_run0 0 0 3 9 (-108506940771042) true).map Grid.toRows)
private def box34449_14_gram60_right : Option (Grid 11) := box34449_14_gram60_rightRows.map Grid.ofRows
private theorem box34449_14_gram60_right_eq : splitChild? row34449Orientation.signs box34449_14_gram60_run0 0 0 3 9 (-108506940771042) true = box34449_14_gram60_right := by decide +kernel

private def box34449_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram60_left.bind (run row34449Orientation.signs 8 0x8072706282618790218082706120607482738073706276816081904160218790218094708270809382738143706286a1768160819341904194318790849073982197a195719380937093a95391439043934190419431))).map Grid.toRows)
private def box34449_14_gram61_run0 : Option (Grid 11) := box34449_14_gram61_run0Rows.map Grid.ofRows
private theorem box34449_14_gram61_run0_eq : (box34449_14_gram60_left.bind (run row34449Orientation.signs 8 0x8072706282618790218082706120607482738073706276816081904160218790218094708270809382738143706286a1768160819341904194318790849073982197a195719380937093a95391439043934190419431)) = box34449_14_gram61_run0 := by decide +kernel

private def box34449_14_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram61_run0.bind (run row34449Orientation.signs 8 0x8072706282618790218082706120607482738073706276816081904160218790218094708270809382738143706286a1768160819341904194318790849073982197a1957193))).map Grid.toRows)
private def box34449_14_gram61_run8 : Option (Grid 11) := box34449_14_gram61_run8Rows.map Grid.ofRows
private theorem box34449_14_gram61_run8_eq : (box34449_14_gram61_run0.bind (run row34449Orientation.signs 8 0x8072706282618790218082706120607482738073706276816081904160218790218094708270809382738143706286a1768160819341904194318790849073982197a1957193)) = box34449_14_gram61_run8 := by decide +kernel

private def box34449_14_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram61_run8.bind (run row34449Orientation.signs 8 0x8072706282618790218082706120607482738073706276816081904160218790218094708270809382738143706286a1768160819341))).map Grid.toRows)
private def box34449_14_gram61_run16 : Option (Grid 11) := box34449_14_gram61_run16Rows.map Grid.ofRows
private theorem box34449_14_gram61_run16_eq : (box34449_14_gram61_run8.bind (run row34449Orientation.signs 8 0x8072706282618790218082706120607482738073706276816081904160218790218094708270809382738143706286a1768160819341)) = box34449_14_gram61_run16 := by decide +kernel

private def box34449_14_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram61_run16.bind (run row34449Orientation.signs 8 0x8072706282618790218082706120607482738073706276816081904160218790218094708270))).map Grid.toRows)
private def box34449_14_gram61_run24 : Option (Grid 11) := box34449_14_gram61_run24Rows.map Grid.ofRows
private theorem box34449_14_gram61_run24_eq : (box34449_14_gram61_run16.bind (run row34449Orientation.signs 8 0x8072706282618790218082706120607482738073706276816081904160218790218094708270)) = box34449_14_gram61_run24 := by decide +kernel

private def box34449_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram61_run24.bind (run row34449Orientation.signs 8 0x80727062826187902180827061206074827380737062))).map Grid.toRows)
private def box34449_14_gram61_run32 : Option (Grid 11) := box34449_14_gram61_run32Rows.map Grid.ofRows
private theorem box34449_14_gram61_run32_eq : (box34449_14_gram61_run24.bind (run row34449Orientation.signs 8 0x80727062826187902180827061206074827380737062)) = box34449_14_gram61_run32 := by decide +kernel

private def box34449_14_gram61_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram61_run32.bind (run row34449Orientation.signs 3 0x807270628261))).map Grid.toRows)
private def box34449_14_gram61_run40 : Option (Grid 11) := box34449_14_gram61_run40Rows.map Grid.ofRows
private theorem box34449_14_gram61_run40_eq : (box34449_14_gram61_run32.bind (run row34449Orientation.signs 3 0x807270628261)) = box34449_14_gram61_run40 := by decide +kernel

private theorem box34449_14_gram61_run : box34449_14_gram60_left.bind (run row34449Orientation.signs 43 0x8072706282618790218082706120607482738073706276816081904160218790218094708270809382738143706286a1768160819341904194318790849073982197a195719380937093a95391439043934190419431) = box34449_14_gram61_run40 :=
  run_from_eq row34449Orientation.signs 8 35 0x8072706282618790218082706120607482738073706276816081904160218790218094708270809382738143706286a1768160819341904194318790849073982197a195719380937093a95391439043934190419431 box34449_14_gram61_run0_eq (run_from_eq row34449Orientation.signs 8 27 0x8072706282618790218082706120607482738073706276816081904160218790218094708270809382738143706286a1768160819341904194318790849073982197a1957193 box34449_14_gram61_run8_eq (run_from_eq row34449Orientation.signs 8 19 0x8072706282618790218082706120607482738073706276816081904160218790218094708270809382738143706286a1768160819341 box34449_14_gram61_run16_eq (run_from_eq row34449Orientation.signs 8 11 0x8072706282618790218082706120607482738073706276816081904160218790218094708270 box34449_14_gram61_run24_eq (run_from_eq row34449Orientation.signs 8 3 0x80727062826187902180827061206074827380737062 box34449_14_gram61_run32_eq (box34449_14_gram61_run40_eq)))))

def box34449_14_gram61 : Tree 11 := .close 43 0x8072706282618790218082706120607482738073706276816081904160218790218094708270809382738143706286a1768160819341904194318790849073982197a195719380937093a95391439043934190419431
private theorem box34449_14_gram61_checked : box34449_14_gram61.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram60_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram61_run (by decide +kernel)

private def box34449_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram60_right.bind (run row34449Orientation.signs 7 0x2160857382737681608187938093))).map Grid.toRows)
private def box34449_14_gram62_run0 : Option (Grid 11) := box34449_14_gram62_run0Rows.map Grid.ofRows
private theorem box34449_14_gram62_run0_eq : (box34449_14_gram60_right.bind (run row34449Orientation.signs 7 0x2160857382737681608187938093)) = box34449_14_gram62_run0 := by decide +kernel

private theorem box34449_14_gram62_run : box34449_14_gram60_right.bind (run row34449Orientation.signs 7 0x2160857382737681608187938093) = box34449_14_gram62_run0 :=
  box34449_14_gram62_run0_eq

private def box34449_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram62_run0 0 0 1 9 (122826648007607) false).map Grid.toRows)
private def box34449_14_gram62_left : Option (Grid 11) := box34449_14_gram62_leftRows.map Grid.ofRows
private theorem box34449_14_gram62_left_eq : splitChild? row34449Orientation.signs box34449_14_gram62_run0 0 0 1 9 (122826648007607) false = box34449_14_gram62_left := by decide +kernel

private def box34449_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram62_run0 0 0 1 9 (122826648007607) true).map Grid.toRows)
private def box34449_14_gram62_right : Option (Grid 11) := box34449_14_gram62_rightRows.map Grid.ofRows
private theorem box34449_14_gram62_right_eq : splitChild? row34449Orientation.signs box34449_14_gram62_run0 0 0 1 9 (122826648007607) true = box34449_14_gram62_right := by decide +kernel

private def box34449_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram62_left.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043706276816081904187909470714084938043706276816081904194707140849380437062768160819470714084938043706276816081947071408493809370627681608190419470847071408093706276816081904194707140713080937062768160819051904150417180947080937062549176816081904171809470809370626081905150418093549190419431))).map Grid.toRows)
private def box34449_14_gram63_run0 : Option (Grid 11) := box34449_14_gram63_run0Rows.map Grid.ofRows
private theorem box34449_14_gram63_run0_eq : (box34449_14_gram62_left.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043706276816081904187909470714084938043706276816081904194707140849380437062768160819470714084938043706276816081947071408493809370627681608190419470847071408093706276816081904194707140713080937062768160819051904150417180947080937062549176816081904171809470809370626081905150418093549190419431)) = box34449_14_gram63_run0 := by decide +kernel

private def box34449_14_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_run0.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a26190416021879084909470714032102197804370627681608190418790947071408493927380437062768160819041879094707140849380437062768160819041947071408493804370627681608194707140849380437062768160819470714084938093706276816081904194708470714080937062768160819041947071407130809370627681608190519041504171809470809370625491768160819041718094708093))).map Grid.toRows)
private def box34449_14_gram63_run8 : Option (Grid 11) := box34449_14_gram63_run8Rows.map Grid.ofRows
private theorem box34449_14_gram63_run8_eq : (box34449_14_gram63_run0.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a26190416021879084909470714032102197804370627681608190418790947071408493927380437062768160819041879094707140849380437062768160819041947071408493804370627681608194707140849380437062768160819470714084938093706276816081904194708470714080937062768160819041947071407130809370627681608190519041504171809470809370625491768160819041718094708093)) = box34449_14_gram63_run8 := by decide +kernel

private def box34449_14_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_run8.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a261904160218790849094707140321021978043706276816081904187909470714084939273804370627681608190418790947071408493804370627681608190419470714084938043706276816081947071408493804370627681608194707140849380937062768160819041947084707140809370627681608190419470714071308093706276816081905190415041718094708093))).map Grid.toRows)
private def box34449_14_gram63_run16 : Option (Grid 11) := box34449_14_gram63_run16Rows.map Grid.ofRows
private theorem box34449_14_gram63_run16_eq : (box34449_14_gram63_run8.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a261904160218790849094707140321021978043706276816081904187909470714084939273804370627681608190418790947071408493804370627681608190419470714084938043706276816081947071408493804370627681608194707140849380937062768160819041947084707140809370627681608190419470714071308093706276816081905190415041718094708093)) = box34449_14_gram63_run16 := by decide +kernel

private def box34449_14_gram63_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_run16.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043706276816081904187909470714084938043706276816081904194707140849380437062768160819470714084938043706276816081947071408493809370627681608190419470847071408093706276816081904194707140713080937062))).map Grid.toRows)
private def box34449_14_gram63_run24 : Option (Grid 11) := box34449_14_gram63_run24Rows.map Grid.ofRows
private theorem box34449_14_gram63_run24_eq : (box34449_14_gram63_run16.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043706276816081904187909470714084938043706276816081904194707140849380437062768160819470714084938043706276816081947071408493809370627681608190419470847071408093706276816081904194707140713080937062)) = box34449_14_gram63_run24 := by decide +kernel

private def box34449_14_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_run24.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a26190416021879084909470714032102197804370627681608190418790947071408493927380437062768160819041879094707140849380437062768160819041947071408493804370627681608194707140849380437062768160819470714084938093706276816081904194708470714080937062))).map Grid.toRows)
private def box34449_14_gram63_run32 : Option (Grid 11) := box34449_14_gram63_run32Rows.map Grid.ofRows
private theorem box34449_14_gram63_run32_eq : (box34449_14_gram63_run24.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a26190416021879084909470714032102197804370627681608190418790947071408493927380437062768160819041879094707140849380437062768160819041947071408493804370627681608194707140849380437062768160819470714084938093706276816081904194708470714080937062)) = box34449_14_gram63_run32 := by decide +kernel

private def box34449_14_gram63_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_run32.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a261904160218790849094707140321021978043706276816081904187909470714084939273804370627681608190418790947071408493804370627681608190419470714084938043706276816081947071408493804370627681608194707140849380937062))).map Grid.toRows)
private def box34449_14_gram63_run40 : Option (Grid 11) := box34449_14_gram63_run40Rows.map Grid.ofRows
private theorem box34449_14_gram63_run40_eq : (box34449_14_gram63_run32.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a261904160218790849094707140321021978043706276816081904187909470714084939273804370627681608190418790947071408493804370627681608190419470714084938043706276816081947071408493804370627681608194707140849380937062)) = box34449_14_gram63_run40 := by decide +kernel

private def box34449_14_gram63_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_run40.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043706276816081904187909470714084938043706276816081904194707140849380437062768160819470714084938043))).map Grid.toRows)
private def box34449_14_gram63_run48 : Option (Grid 11) := box34449_14_gram63_run48Rows.map Grid.ofRows
private theorem box34449_14_gram63_run48_eq : (box34449_14_gram63_run40.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043706276816081904187909470714084938043706276816081904194707140849380437062768160819470714084938043)) = box34449_14_gram63_run48 := by decide +kernel

private def box34449_14_gram63_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_run48.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a26190416021879084909470714032102197804370627681608190418790947071408493927380437062768160819041879094707140849380437062768160819041947071408493))).map Grid.toRows)
private def box34449_14_gram63_run56 : Option (Grid 11) := box34449_14_gram63_run56Rows.map Grid.ofRows
private theorem box34449_14_gram63_run56_eq : (box34449_14_gram63_run48.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a26190416021879084909470714032102197804370627681608190418790947071408493927380437062768160819041879094707140849380437062768160819041947071408493)) = box34449_14_gram63_run56 := by decide +kernel

private def box34449_14_gram63_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_run56.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a261904160218790849094707140321021978043706276816081904187909470714084939273804370627681608190418790947071408493))).map Grid.toRows)
private def box34449_14_gram63_run64 : Option (Grid 11) := box34449_14_gram63_run64Rows.map Grid.ofRows
private theorem box34449_14_gram63_run64_eq : (box34449_14_gram63_run56.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a261904160218790849094707140321021978043706276816081904187909470714084939273804370627681608190418790947071408493)) = box34449_14_gram63_run64 := by decide +kernel

private def box34449_14_gram63_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_run64.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043))).map Grid.toRows)
private def box34449_14_gram63_run72 : Option (Grid 11) := box34449_14_gram63_run72Rows.map Grid.ofRows
private theorem box34449_14_gram63_run72_eq : (box34449_14_gram63_run64.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043)) = box34449_14_gram63_run72 := by decide +kernel

private def box34449_14_gram63_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_run72.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a26190416021879084909470714032102197804370627681))).map Grid.toRows)
private def box34449_14_gram63_run80 : Option (Grid 11) := box34449_14_gram63_run80Rows.map Grid.ofRows
private theorem box34449_14_gram63_run80_eq : (box34449_14_gram63_run72.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a26190416021879084909470714032102197804370627681)) = box34449_14_gram63_run80 := by decide +kernel

private def box34449_14_gram63_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_run80.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a261904160218790))).map Grid.toRows)
private def box34449_14_gram63_run88 : Option (Grid 11) := box34449_14_gram63_run88Rows.map Grid.ofRows
private theorem box34449_14_gram63_run88_eq : (box34449_14_gram63_run80.bind (run row34449Orientation.signs 8 0x219782a66074827381438043706276816081a261904160218790)) = box34449_14_gram63_run88 := by decide +kernel

private def box34449_14_gram63_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_run88.bind (run row34449Orientation.signs 5 0x219782a6607482738143))).map Grid.toRows)
private def box34449_14_gram63_run96 : Option (Grid 11) := box34449_14_gram63_run96Rows.map Grid.ofRows
private theorem box34449_14_gram63_run96_eq : (box34449_14_gram63_run88.bind (run row34449Orientation.signs 5 0x219782a6607482738143)) = box34449_14_gram63_run96 := by decide +kernel

private theorem box34449_14_gram63_run : box34449_14_gram62_left.bind (run row34449Orientation.signs 101 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043706276816081904187909470714084938043706276816081904194707140849380437062768160819470714084938043706276816081947071408493809370627681608190419470847071408093706276816081904194707140713080937062768160819051904150417180947080937062549176816081904171809470809370626081905150418093549190419431) = box34449_14_gram63_run96 :=
  run_from_eq row34449Orientation.signs 8 93 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043706276816081904187909470714084938043706276816081904194707140849380437062768160819470714084938043706276816081947071408493809370627681608190419470847071408093706276816081904194707140713080937062768160819051904150417180947080937062549176816081904171809470809370626081905150418093549190419431 box34449_14_gram63_run0_eq (run_from_eq row34449Orientation.signs 8 85 0x219782a66074827381438043706276816081a26190416021879084909470714032102197804370627681608190418790947071408493927380437062768160819041879094707140849380437062768160819041947071408493804370627681608194707140849380437062768160819470714084938093706276816081904194708470714080937062768160819041947071407130809370627681608190519041504171809470809370625491768160819041718094708093 box34449_14_gram63_run8_eq (run_from_eq row34449Orientation.signs 8 77 0x219782a66074827381438043706276816081a261904160218790849094707140321021978043706276816081904187909470714084939273804370627681608190418790947071408493804370627681608190419470714084938043706276816081947071408493804370627681608194707140849380937062768160819041947084707140809370627681608190419470714071308093706276816081905190415041718094708093 box34449_14_gram63_run16_eq (run_from_eq row34449Orientation.signs 8 69 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043706276816081904187909470714084938043706276816081904194707140849380437062768160819470714084938043706276816081947071408493809370627681608190419470847071408093706276816081904194707140713080937062 box34449_14_gram63_run24_eq (run_from_eq row34449Orientation.signs 8 61 0x219782a66074827381438043706276816081a26190416021879084909470714032102197804370627681608190418790947071408493927380437062768160819041879094707140849380437062768160819041947071408493804370627681608194707140849380437062768160819470714084938093706276816081904194708470714080937062 box34449_14_gram63_run32_eq (run_from_eq row34449Orientation.signs 8 53 0x219782a66074827381438043706276816081a261904160218790849094707140321021978043706276816081904187909470714084939273804370627681608190418790947071408493804370627681608190419470714084938043706276816081947071408493804370627681608194707140849380937062 box34449_14_gram63_run40_eq (run_from_eq row34449Orientation.signs 8 45 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043706276816081904187909470714084938043706276816081904194707140849380437062768160819470714084938043 box34449_14_gram63_run48_eq (run_from_eq row34449Orientation.signs 8 37 0x219782a66074827381438043706276816081a26190416021879084909470714032102197804370627681608190418790947071408493927380437062768160819041879094707140849380437062768160819041947071408493 box34449_14_gram63_run56_eq (run_from_eq row34449Orientation.signs 8 29 0x219782a66074827381438043706276816081a261904160218790849094707140321021978043706276816081904187909470714084939273804370627681608190418790947071408493 box34449_14_gram63_run64_eq (run_from_eq row34449Orientation.signs 8 21 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043 box34449_14_gram63_run72_eq (run_from_eq row34449Orientation.signs 8 13 0x219782a66074827381438043706276816081a26190416021879084909470714032102197804370627681 box34449_14_gram63_run80_eq (run_from_eq row34449Orientation.signs 8 5 0x219782a66074827381438043706276816081a261904160218790 box34449_14_gram63_run88_eq (box34449_14_gram63_run96_eq))))))))))))

private def box34449_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram63_run96 0 0 3 9 (-93842542838248) false).map Grid.toRows)
private def box34449_14_gram63_left : Option (Grid 11) := box34449_14_gram63_leftRows.map Grid.ofRows
private theorem box34449_14_gram63_left_eq : splitChild? row34449Orientation.signs box34449_14_gram63_run96 0 0 3 9 (-93842542838248) false = box34449_14_gram63_left := by decide +kernel

private def box34449_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram63_run96 0 0 3 9 (-93842542838248) true).map Grid.toRows)
private def box34449_14_gram63_right : Option (Grid 11) := box34449_14_gram63_rightRows.map Grid.ofRows
private theorem box34449_14_gram63_right_eq : splitChild? row34449Orientation.signs box34449_14_gram63_run96 0 0 3 9 (-93842542838248) true = box34449_14_gram63_right := by decide +kernel

private def box34449_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_left.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152a281a261826152618621879021305210321065a821973287a1955094859380939283927382739043867270625491a98176818261904186218790947071403210))).map Grid.toRows)
private def box34449_14_gram64_run0 : Option (Grid 11) := box34449_14_gram64_run0Rows.map Grid.ofRows
private theorem box34449_14_gram64_run0_eq : (box34449_14_gram63_left.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152a281a261826152618621879021305210321065a821973287a1955094859380939283927382739043867270625491a98176818261904186218790947071403210)) = box34449_14_gram64_run0 := by decide +kernel

private def box34449_14_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram64_run0.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152a281a261826152618621879021305210321065a821973287a1955094859380939283927382739043867270625491a981))).map Grid.toRows)
private def box34449_14_gram64_run8 : Option (Grid 11) := box34449_14_gram64_run8Rows.map Grid.ofRows
private theorem box34449_14_gram64_run8_eq : (box34449_14_gram64_run0.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152a281a261826152618621879021305210321065a821973287a1955094859380939283927382739043867270625491a981)) = box34449_14_gram64_run8 := by decide +kernel

private def box34449_14_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram64_run8.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152a281a261826152618621879021305210321065a821973287a195509485938093))).map Grid.toRows)
private def box34449_14_gram64_run16 : Option (Grid 11) := box34449_14_gram64_run16Rows.map Grid.ofRows
private theorem box34449_14_gram64_run16_eq : (box34449_14_gram64_run8.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152a281a261826152618621879021305210321065a821973287a195509485938093)) = box34449_14_gram64_run16 := by decide +kernel

private def box34449_14_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram64_run16.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152a281a261826152618621879021305210))).map Grid.toRows)
private def box34449_14_gram64_run24 : Option (Grid 11) := box34449_14_gram64_run24Rows.map Grid.ofRows
private theorem box34449_14_gram64_run24_eq : (box34449_14_gram64_run16.bind (run row34449Orientation.signs 8 0x108381a2a1828072a152a281a261826152618621879021305210)) = box34449_14_gram64_run24 := by decide +kernel

private def box34449_14_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram64_run24.bind (run row34449Orientation.signs 5 0x108381a2a1828072a152))).map Grid.toRows)
private def box34449_14_gram64_run32 : Option (Grid 11) := box34449_14_gram64_run32Rows.map Grid.ofRows
private theorem box34449_14_gram64_run32_eq : (box34449_14_gram64_run24.bind (run row34449Orientation.signs 5 0x108381a2a1828072a152)) = box34449_14_gram64_run32 := by decide +kernel

private theorem box34449_14_gram64_run : box34449_14_gram63_left.bind (run row34449Orientation.signs 37 0x108381a2a1828072a152a281a261826152618621879021305210321065a821973287a1955094859380939283927382739043867270625491a98176818261904186218790947071403210) = box34449_14_gram64_run32 :=
  run_from_eq row34449Orientation.signs 8 29 0x108381a2a1828072a152a281a261826152618621879021305210321065a821973287a1955094859380939283927382739043867270625491a98176818261904186218790947071403210 box34449_14_gram64_run0_eq (run_from_eq row34449Orientation.signs 8 21 0x108381a2a1828072a152a281a261826152618621879021305210321065a821973287a1955094859380939283927382739043867270625491a981 box34449_14_gram64_run8_eq (run_from_eq row34449Orientation.signs 8 13 0x108381a2a1828072a152a281a261826152618621879021305210321065a821973287a195509485938093 box34449_14_gram64_run16_eq (run_from_eq row34449Orientation.signs 8 5 0x108381a2a1828072a152a281a261826152618621879021305210 box34449_14_gram64_run24_eq (box34449_14_gram64_run32_eq))))

def box34449_14_gram64 : Tree 11 := .close 37 0x108381a2a1828072a152a281a261826152618621879021305210321065a821973287a1955094859380939283927382739043867270625491a98176818261904186218790947071403210
private theorem box34449_14_gram64_checked : box34449_14_gram64.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram63_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram64_run (by decide +kernel)

private def box34449_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram63_right.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121306120521065a832876094509496748593968382739453904386725491826186218790947063403210))).map Grid.toRows)
private def box34449_14_gram65_run0 : Option (Grid 11) := box34449_14_gram65_run0Rows.map Grid.ofRows
private theorem box34449_14_gram65_run0_eq : (box34449_14_gram63_right.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121306120521065a832876094509496748593968382739453904386725491826186218790947063403210)) = box34449_14_gram65_run0 := by decide +kernel

private def box34449_14_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram65_run0.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121306120521065a8328760945094967485939683827394539043))).map Grid.toRows)
private def box34449_14_gram65_run8 : Option (Grid 11) := box34449_14_gram65_run8Rows.map Grid.ofRows
private theorem box34449_14_gram65_run8_eq : (box34449_14_gram65_run0.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121306120521065a8328760945094967485939683827394539043)) = box34449_14_gram65_run8 := by decide +kernel

private def box34449_14_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram65_run8.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121306120521065a83287))).map Grid.toRows)
private def box34449_14_gram65_run16 : Option (Grid 11) := box34449_14_gram65_run16Rows.map Grid.ofRows
private theorem box34449_14_gram65_run16_eq : (box34449_14_gram65_run8.bind (run row34449Orientation.signs 8 0xa162a152a281a261526121306120521065a83287)) = box34449_14_gram65_run16 := by decide +kernel

private def box34449_14_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram65_run16.bind (run row34449Orientation.signs 2 0xa162a152))).map Grid.toRows)
private def box34449_14_gram65_run24 : Option (Grid 11) := box34449_14_gram65_run24Rows.map Grid.ofRows
private theorem box34449_14_gram65_run24_eq : (box34449_14_gram65_run16.bind (run row34449Orientation.signs 2 0xa162a152)) = box34449_14_gram65_run24 := by decide +kernel

private theorem box34449_14_gram65_run : box34449_14_gram63_right.bind (run row34449Orientation.signs 26 0xa162a152a281a261526121306120521065a832876094509496748593968382739453904386725491826186218790947063403210) = box34449_14_gram65_run24 :=
  run_from_eq row34449Orientation.signs 8 18 0xa162a152a281a261526121306120521065a832876094509496748593968382739453904386725491826186218790947063403210 box34449_14_gram65_run0_eq (run_from_eq row34449Orientation.signs 8 10 0xa162a152a281a261526121306120521065a8328760945094967485939683827394539043 box34449_14_gram65_run8_eq (run_from_eq row34449Orientation.signs 8 2 0xa162a152a281a261526121306120521065a83287 box34449_14_gram65_run16_eq (box34449_14_gram65_run24_eq)))

def box34449_14_gram65 : Tree 11 := .close 26 0xa162a152a281a261526121306120521065a832876094509496748593968382739453904386725491826186218790947063403210
private theorem box34449_14_gram65_checked : box34449_14_gram65.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram65_run (by decide +kernel)

def box34449_14_gram63 : Tree 11 := .split 101 0x219782a66074827381438043706276816081a2619041602187908490947071403210219780437062768160819041879094707140849392738043706276816081904187909470714084938043706276816081904194707140849380437062768160819470714084938043706276816081947071408493809370627681608190419470847071408093706276816081904194707140713080937062768160819051904150417180947080937062549176816081904171809470809370626081905150418093549190419431 3 9 (-93842542838248) box34449_14_gram64 box34449_14_gram65
private theorem box34449_14_gram63_checked : box34449_14_gram63.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram63_run box34449_14_gram63_left_eq box34449_14_gram63_right_eq box34449_14_gram64_checked box34449_14_gram65_checked

private def box34449_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram62_right.bind (run row34449Orientation.signs 8 0x3120329892838273826121809270327082a68093706286a16081a2619051a195509480935491a98190419431))).map Grid.toRows)
private def box34449_14_gram66_run0 : Option (Grid 11) := box34449_14_gram66_run0Rows.map Grid.ofRows
private theorem box34449_14_gram66_run0_eq : (box34449_14_gram62_right.bind (run row34449Orientation.signs 8 0x3120329892838273826121809270327082a68093706286a16081a2619051a195509480935491a98190419431)) = box34449_14_gram66_run0 := by decide +kernel

private def box34449_14_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram66_run0.bind (run row34449Orientation.signs 8 0x3120329892838273826121809270327082a68093706286a16081a261))).map Grid.toRows)
private def box34449_14_gram66_run8 : Option (Grid 11) := box34449_14_gram66_run8Rows.map Grid.ofRows
private theorem box34449_14_gram66_run8_eq : (box34449_14_gram66_run0.bind (run row34449Orientation.signs 8 0x3120329892838273826121809270327082a68093706286a16081a261)) = box34449_14_gram66_run8 := by decide +kernel

private def box34449_14_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram66_run8.bind (run row34449Orientation.signs 6 0x312032989283827382612180))).map Grid.toRows)
private def box34449_14_gram66_run16 : Option (Grid 11) := box34449_14_gram66_run16Rows.map Grid.ofRows
private theorem box34449_14_gram66_run16_eq : (box34449_14_gram66_run8.bind (run row34449Orientation.signs 6 0x312032989283827382612180)) = box34449_14_gram66_run16 := by decide +kernel

private theorem box34449_14_gram66_run : box34449_14_gram62_right.bind (run row34449Orientation.signs 22 0x3120329892838273826121809270327082a68093706286a16081a2619051a195509480935491a98190419431) = box34449_14_gram66_run16 :=
  run_from_eq row34449Orientation.signs 8 14 0x3120329892838273826121809270327082a68093706286a16081a2619051a195509480935491a98190419431 box34449_14_gram66_run0_eq (run_from_eq row34449Orientation.signs 8 6 0x3120329892838273826121809270327082a68093706286a16081a261 box34449_14_gram66_run8_eq (box34449_14_gram66_run16_eq))

def box34449_14_gram66 : Tree 11 := .close 22 0x3120329892838273826121809270327082a68093706286a16081a2619051a195509480935491a98190419431
private theorem box34449_14_gram66_checked : box34449_14_gram66.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram66_run (by decide +kernel)

def box34449_14_gram62 : Tree 11 := .split 7 0x2160857382737681608187938093 1 9 (122826648007607) box34449_14_gram63 box34449_14_gram66
private theorem box34449_14_gram62_checked : box34449_14_gram62.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram62_run box34449_14_gram62_left_eq box34449_14_gram62_right_eq box34449_14_gram63_checked box34449_14_gram66_checked

def box34449_14_gram60 : Tree 11 := .split 4 0x86a1a19590419431 3 9 (-108506940771042) box34449_14_gram61 box34449_14_gram62
private theorem box34449_14_gram60_checked : box34449_14_gram60.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram60_run box34449_14_gram60_left_eq box34449_14_gram60_right_eq box34449_14_gram61_checked box34449_14_gram62_checked

private def box34449_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram59_right.bind (run row34449Orientation.signs 1 0x9031))).map Grid.toRows)
private def box34449_14_gram67_run0 : Option (Grid 11) := box34449_14_gram67_run0Rows.map Grid.ofRows
private theorem box34449_14_gram67_run0_eq : (box34449_14_gram59_right.bind (run row34449Orientation.signs 1 0x9031)) = box34449_14_gram67_run0 := by decide +kernel

private theorem box34449_14_gram67_run : box34449_14_gram59_right.bind (run row34449Orientation.signs 1 0x9031) = box34449_14_gram67_run0 :=
  box34449_14_gram67_run0_eq

def box34449_14_gram67 : Tree 11 := .close 1 0x9031
private theorem box34449_14_gram67_checked : box34449_14_gram67.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram67_run (by decide +kernel)

def box34449_14_gram59 : Tree 11 := .split 2 0x71939043 1 9 (143614028950556) box34449_14_gram60 box34449_14_gram67
private theorem box34449_14_gram59_checked : box34449_14_gram59.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram59_run box34449_14_gram59_left_eq box34449_14_gram59_right_eq box34449_14_gram60_checked box34449_14_gram67_checked

private theorem box34449_14_gram68_run : box34449_14_gram58_right.bind (run row34449Orientation.signs 0 0x0) = box34449_14_gram58_right :=
  run_from_zero row34449Orientation.signs 0 box34449_14_gram58_right

private def box34449_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram58_right 0 0 1 9 (151352488492470) false).map Grid.toRows)
private def box34449_14_gram68_left : Option (Grid 11) := box34449_14_gram68_leftRows.map Grid.ofRows
private theorem box34449_14_gram68_left_eq : splitChild? row34449Orientation.signs box34449_14_gram58_right 0 0 1 9 (151352488492470) false = box34449_14_gram68_left := by decide +kernel

private def box34449_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram58_right 0 0 1 9 (151352488492470) true).map Grid.toRows)
private def box34449_14_gram68_right : Option (Grid 11) := box34449_14_gram68_rightRows.map Grid.ofRows
private theorem box34449_14_gram68_right_eq : splitChild? row34449Orientation.signs box34449_14_gram58_right 0 0 1 9 (151352488492470) true = box34449_14_gram68_right := by decide +kernel

private def box34449_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram68_left.bind (run row34449Orientation.signs 3 0x86a165a1a195))).map Grid.toRows)
private def box34449_14_gram69_run0 : Option (Grid 11) := box34449_14_gram69_run0Rows.map Grid.ofRows
private theorem box34449_14_gram69_run0_eq : (box34449_14_gram68_left.bind (run row34449Orientation.signs 3 0x86a165a1a195)) = box34449_14_gram69_run0 := by decide +kernel

private theorem box34449_14_gram69_run : box34449_14_gram68_left.bind (run row34449Orientation.signs 3 0x86a165a1a195) = box34449_14_gram69_run0 :=
  box34449_14_gram69_run0_eq

private def box34449_14_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram69_run0 0 0 3 9 (-41295484557244) false).map Grid.toRows)
private def box34449_14_gram69_left : Option (Grid 11) := box34449_14_gram69_leftRows.map Grid.ofRows
private theorem box34449_14_gram69_left_eq : splitChild? row34449Orientation.signs box34449_14_gram69_run0 0 0 3 9 (-41295484557244) false = box34449_14_gram69_left := by decide +kernel

private def box34449_14_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram69_run0 0 0 3 9 (-41295484557244) true).map Grid.toRows)
private def box34449_14_gram69_right : Option (Grid 11) := box34449_14_gram69_rightRows.map Grid.ofRows
private theorem box34449_14_gram69_right_eq : splitChild? row34449Orientation.signs box34449_14_gram69_run0 0 0 3 9 (-41295484557244) true = box34449_14_gram69_right := by decide +kernel

private def box34449_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram69_left.bind (run row34449Orientation.signs 4 0x8573879375939043))).map Grid.toRows)
private def box34449_14_gram70_run0 : Option (Grid 11) := box34449_14_gram70_run0Rows.map Grid.ofRows
private theorem box34449_14_gram70_run0_eq : (box34449_14_gram69_left.bind (run row34449Orientation.signs 4 0x8573879375939043)) = box34449_14_gram70_run0 := by decide +kernel

private theorem box34449_14_gram70_run : box34449_14_gram69_left.bind (run row34449Orientation.signs 4 0x8573879375939043) = box34449_14_gram70_run0 :=
  box34449_14_gram70_run0_eq

private def box34449_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram70_run0 0 0 1 9 (126695877778564) false).map Grid.toRows)
private def box34449_14_gram70_left : Option (Grid 11) := box34449_14_gram70_leftRows.map Grid.ofRows
private theorem box34449_14_gram70_left_eq : splitChild? row34449Orientation.signs box34449_14_gram70_run0 0 0 1 9 (126695877778564) false = box34449_14_gram70_left := by decide +kernel

private def box34449_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram70_run0 0 0 1 9 (126695877778564) true).map Grid.toRows)
private def box34449_14_gram70_right : Option (Grid 11) := box34449_14_gram70_rightRows.map Grid.ofRows
private theorem box34449_14_gram70_right_eq : splitChild? row34449Orientation.signs box34449_14_gram70_run0 0 0 1 9 (126695877778564) true = box34449_14_gram70_right := by decide +kernel

private def box34449_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram70_left.bind (run row34449Orientation.signs 3 0x719590419431))).map Grid.toRows)
private def box34449_14_gram71_run0 : Option (Grid 11) := box34449_14_gram71_run0Rows.map Grid.ofRows
private theorem box34449_14_gram71_run0_eq : (box34449_14_gram70_left.bind (run row34449Orientation.signs 3 0x719590419431)) = box34449_14_gram71_run0 := by decide +kernel

private theorem box34449_14_gram71_run : box34449_14_gram70_left.bind (run row34449Orientation.signs 3 0x719590419431) = box34449_14_gram71_run0 :=
  box34449_14_gram71_run0_eq

private def box34449_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram71_run0 0 0 3 9 (-60236814731349) false).map Grid.toRows)
private def box34449_14_gram71_left : Option (Grid 11) := box34449_14_gram71_leftRows.map Grid.ofRows
private theorem box34449_14_gram71_left_eq : splitChild? row34449Orientation.signs box34449_14_gram71_run0 0 0 3 9 (-60236814731349) false = box34449_14_gram71_left := by decide +kernel

private def box34449_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram71_run0 0 0 3 9 (-60236814731349) true).map Grid.toRows)
private def box34449_14_gram71_right : Option (Grid 11) := box34449_14_gram71_rightRows.map Grid.ofRows
private theorem box34449_14_gram71_right_eq : splitChild? row34449Orientation.signs box34449_14_gram71_run0 0 0 3 9 (-60236814731349) true = box34449_14_gram71_right := by decide +kernel

private def box34449_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram71_left.bind (run row34449Orientation.signs 8 0x70646072706260817690968096708670764096a59674657490746074809390736072706276816081a9858793859380937093549194319031))).map Grid.toRows)
private def box34449_14_gram72_run0 : Option (Grid 11) := box34449_14_gram72_run0Rows.map Grid.ofRows
private theorem box34449_14_gram72_run0_eq : (box34449_14_gram71_left.bind (run row34449Orientation.signs 8 0x70646072706260817690968096708670764096a59674657490746074809390736072706276816081a9858793859380937093549194319031)) = box34449_14_gram72_run0 := by decide +kernel

private def box34449_14_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram72_run0.bind (run row34449Orientation.signs 8 0x70646072706260817690968096708670764096a59674657490746074809390736072706276816081))).map Grid.toRows)
private def box34449_14_gram72_run8 : Option (Grid 11) := box34449_14_gram72_run8Rows.map Grid.ofRows
private theorem box34449_14_gram72_run8_eq : (box34449_14_gram72_run0.bind (run row34449Orientation.signs 8 0x70646072706260817690968096708670764096a59674657490746074809390736072706276816081)) = box34449_14_gram72_run8 := by decide +kernel

private def box34449_14_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram72_run8.bind (run row34449Orientation.signs 8 0x70646072706260817690968096708670764096a596746574))).map Grid.toRows)
private def box34449_14_gram72_run16 : Option (Grid 11) := box34449_14_gram72_run16Rows.map Grid.ofRows
private theorem box34449_14_gram72_run16_eq : (box34449_14_gram72_run8.bind (run row34449Orientation.signs 8 0x70646072706260817690968096708670764096a596746574)) = box34449_14_gram72_run16 := by decide +kernel

private def box34449_14_gram72_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram72_run16.bind (run row34449Orientation.signs 4 0x7064607270626081))).map Grid.toRows)
private def box34449_14_gram72_run24 : Option (Grid 11) := box34449_14_gram72_run24Rows.map Grid.ofRows
private theorem box34449_14_gram72_run24_eq : (box34449_14_gram72_run16.bind (run row34449Orientation.signs 4 0x7064607270626081)) = box34449_14_gram72_run24 := by decide +kernel

private theorem box34449_14_gram72_run : box34449_14_gram71_left.bind (run row34449Orientation.signs 28 0x70646072706260817690968096708670764096a59674657490746074809390736072706276816081a9858793859380937093549194319031) = box34449_14_gram72_run24 :=
  run_from_eq row34449Orientation.signs 8 20 0x70646072706260817690968096708670764096a59674657490746074809390736072706276816081a9858793859380937093549194319031 box34449_14_gram72_run0_eq (run_from_eq row34449Orientation.signs 8 12 0x70646072706260817690968096708670764096a59674657490746074809390736072706276816081 box34449_14_gram72_run8_eq (run_from_eq row34449Orientation.signs 8 4 0x70646072706260817690968096708670764096a596746574 box34449_14_gram72_run16_eq (box34449_14_gram72_run24_eq)))

def box34449_14_gram72 : Tree 11 := .close 28 0x70646072706260817690968096708670764096a59674657490746074809390736072706276816081a9858793859380937093549194319031
private theorem box34449_14_gram72_checked : box34449_14_gram72.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram71_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram72_run (by decide +kernel)

private def box34449_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram71_right.bind (run row34449Orientation.signs 8 0x76206074706460727681719487938193709394319031))).map Grid.toRows)
private def box34449_14_gram73_run0 : Option (Grid 11) := box34449_14_gram73_run0Rows.map Grid.ofRows
private theorem box34449_14_gram73_run0_eq : (box34449_14_gram71_right.bind (run row34449Orientation.signs 8 0x76206074706460727681719487938193709394319031)) = box34449_14_gram73_run0 := by decide +kernel

private def box34449_14_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram73_run0.bind (run row34449Orientation.signs 3 0x762060747064))).map Grid.toRows)
private def box34449_14_gram73_run8 : Option (Grid 11) := box34449_14_gram73_run8Rows.map Grid.ofRows
private theorem box34449_14_gram73_run8_eq : (box34449_14_gram73_run0.bind (run row34449Orientation.signs 3 0x762060747064)) = box34449_14_gram73_run8 := by decide +kernel

private theorem box34449_14_gram73_run : box34449_14_gram71_right.bind (run row34449Orientation.signs 11 0x76206074706460727681719487938193709394319031) = box34449_14_gram73_run8 :=
  run_from_eq row34449Orientation.signs 8 3 0x76206074706460727681719487938193709394319031 box34449_14_gram73_run0_eq (box34449_14_gram73_run8_eq)

def box34449_14_gram73 : Tree 11 := .close 11 0x76206074706460727681719487938193709394319031
private theorem box34449_14_gram73_checked : box34449_14_gram73.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram73_run (by decide +kernel)

def box34449_14_gram71 : Tree 11 := .split 3 0x719590419431 3 9 (-60236814731349) box34449_14_gram72 box34449_14_gram73
private theorem box34449_14_gram71_checked : box34449_14_gram71.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram71_run box34449_14_gram71_left_eq box34449_14_gram71_right_eq box34449_14_gram72_checked box34449_14_gram73_checked

private def box34449_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram70_right.bind (run row34449Orientation.signs 8 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081a2619051947021606340607450748093907360727062768160817186809386a1905190415041a1955491a98194519431))).map Grid.toRows)
private def box34449_14_gram74_run0 : Option (Grid 11) := box34449_14_gram74_run0Rows.map Grid.ofRows
private theorem box34449_14_gram74_run0_eq : (box34449_14_gram70_right.bind (run row34449Orientation.signs 8 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081a2619051947021606340607450748093907360727062768160817186809386a1905190415041a1955491a98194519431)) = box34449_14_gram74_run0 := by decide +kernel

private def box34449_14_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram74_run0.bind (run row34449Orientation.signs 8 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081a2619051947021606340607450748093907360727062768160817186809386a1))).map Grid.toRows)
private def box34449_14_gram74_run8 : Option (Grid 11) := box34449_14_gram74_run8Rows.map Grid.ofRows
private theorem box34449_14_gram74_run8_eq : (box34449_14_gram74_run0.bind (run row34449Orientation.signs 8 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081a2619051947021606340607450748093907360727062768160817186809386a1)) = box34449_14_gram74_run8 := by decide +kernel

private def box34449_14_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram74_run8.bind (run row34449Orientation.signs 8 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081a2619051947021606340607450748093))).map Grid.toRows)
private def box34449_14_gram74_run16 : Option (Grid 11) := box34449_14_gram74_run16Rows.map Grid.ofRows
private theorem box34449_14_gram74_run16_eq : (box34449_14_gram74_run8.bind (run row34449Orientation.signs 8 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081a2619051947021606340607450748093)) = box34449_14_gram74_run16 := by decide +kernel

private def box34449_14_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram74_run16.bind (run row34449Orientation.signs 8 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081))).map Grid.toRows)
private def box34449_14_gram74_run24 : Option (Grid 11) := box34449_14_gram74_run24Rows.map Grid.ofRows
private theorem box34449_14_gram74_run24_eq : (box34449_14_gram74_run16.bind (run row34449Orientation.signs 8 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081)) = box34449_14_gram74_run24 := by decide +kernel

private def box34449_14_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram74_run24.bind (run row34449Orientation.signs 8 0x876276818761826187908290927021707140762082a6609496749074))).map Grid.toRows)
private def box34449_14_gram74_run32 : Option (Grid 11) := box34449_14_gram74_run32Rows.map Grid.ofRows
private theorem box34449_14_gram74_run32_eq : (box34449_14_gram74_run24.bind (run row34449Orientation.signs 8 0x876276818761826187908290927021707140762082a6609496749074)) = box34449_14_gram74_run32 := by decide +kernel

private def box34449_14_gram74_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram74_run32.bind (run row34449Orientation.signs 6 0x876276818761826187908290))).map Grid.toRows)
private def box34449_14_gram74_run40 : Option (Grid 11) := box34449_14_gram74_run40Rows.map Grid.ofRows
private theorem box34449_14_gram74_run40_eq : (box34449_14_gram74_run32.bind (run row34449Orientation.signs 6 0x876276818761826187908290)) = box34449_14_gram74_run40 := by decide +kernel

private theorem box34449_14_gram74_run : box34449_14_gram70_right.bind (run row34449Orientation.signs 46 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081a2619051947021606340607450748093907360727062768160817186809386a1905190415041a1955491a98194519431) = box34449_14_gram74_run40 :=
  run_from_eq row34449Orientation.signs 8 38 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081a2619051947021606340607450748093907360727062768160817186809386a1905190415041a1955491a98194519431 box34449_14_gram74_run0_eq (run_from_eq row34449Orientation.signs 8 30 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081a2619051947021606340607450748093907360727062768160817186809386a1 box34449_14_gram74_run8_eq (run_from_eq row34449Orientation.signs 8 22 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081a2619051947021606340607450748093 box34449_14_gram74_run16_eq (run_from_eq row34449Orientation.signs 8 14 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081 box34449_14_gram74_run24_eq (run_from_eq row34449Orientation.signs 8 6 0x876276818761826187908290927021707140762082a6609496749074 box34449_14_gram74_run32_eq (box34449_14_gram74_run40_eq)))))

def box34449_14_gram74 : Tree 11 := .close 46 0x876276818761826187908290927021707140762082a660949674907470548093968390739453706254916081a2619051947021606340607450748093907360727062768160817186809386a1905190415041a1955491a98194519431
private theorem box34449_14_gram74_checked : box34449_14_gram74.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram74_run (by decide +kernel)

def box34449_14_gram70 : Tree 11 := .split 4 0x8573879375939043 1 9 (126695877778564) box34449_14_gram71 box34449_14_gram74
private theorem box34449_14_gram70_checked : box34449_14_gram70.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram69_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram70_run box34449_14_gram70_left_eq box34449_14_gram70_right_eq box34449_14_gram71_checked box34449_14_gram74_checked

private def box34449_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram69_right.bind (run row34449Orientation.signs 8 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a9212130321021939273a261a25121303210529321939273329021309273907370323290927332909031905150735297759392739073))).map Grid.toRows)
private def box34449_14_gram75_run0 : Option (Grid 11) := box34449_14_gram75_run0Rows.map Grid.ofRows
private theorem box34449_14_gram75_run0_eq : (box34449_14_gram69_right.bind (run row34449Orientation.signs 8 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a9212130321021939273a261a25121303210529321939273329021309273907370323290927332909031905150735297759392739073)) = box34449_14_gram75_run0 := by decide +kernel

private def box34449_14_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram75_run0.bind (run row34449Orientation.signs 8 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a9212130321021939273a261a251213032105293219392733290213092739073703232909273))).map Grid.toRows)
private def box34449_14_gram75_run8 : Option (Grid 11) := box34449_14_gram75_run8Rows.map Grid.ofRows
private theorem box34449_14_gram75_run8_eq : (box34449_14_gram75_run0.bind (run row34449Orientation.signs 8 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a9212130321021939273a261a251213032105293219392733290213092739073703232909273)) = box34449_14_gram75_run8 := by decide +kernel

private def box34449_14_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram75_run8.bind (run row34449Orientation.signs 8 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a9212130321021939273a261a2512130321052932193))).map Grid.toRows)
private def box34449_14_gram75_run16 : Option (Grid 11) := box34449_14_gram75_run16Rows.map Grid.ofRows
private theorem box34449_14_gram75_run16_eq : (box34449_14_gram75_run8.bind (run row34449Orientation.signs 8 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a9212130321021939273a261a2512130321052932193)) = box34449_14_gram75_run16 := by decide +kernel

private def box34449_14_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram75_run16.bind (run row34449Orientation.signs 8 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a92121303210))).map Grid.toRows)
private def box34449_14_gram75_run24 : Option (Grid 11) := box34449_14_gram75_run24Rows.map Grid.ofRows
private theorem box34449_14_gram75_run24_eq : (box34449_14_gram75_run16.bind (run row34449Orientation.signs 8 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a92121303210)) = box34449_14_gram75_run24 := by decide +kernel

private def box34449_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram75_run24.bind (run row34449Orientation.signs 8 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251))).map Grid.toRows)
private def box34449_14_gram75_run32 : Option (Grid 11) := box34449_14_gram75_run32Rows.map Grid.ofRows
private theorem box34449_14_gram75_run32_eq : (box34449_14_gram75_run24.bind (run row34449Orientation.signs 8 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251)) = box34449_14_gram75_run32 := by decide +kernel

private def box34449_14_gram75_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram75_run32.bind (run row34449Orientation.signs 8 0x9283927382a1a261a2512130321021a5a195529392738273a261))).map Grid.toRows)
private def box34449_14_gram75_run40 : Option (Grid 11) := box34449_14_gram75_run40Rows.map Grid.ofRows
private theorem box34449_14_gram75_run40_eq : (box34449_14_gram75_run32.bind (run row34449Orientation.signs 8 0x9283927382a1a261a2512130321021a5a195529392738273a261)) = box34449_14_gram75_run40 := by decide +kernel

private def box34449_14_gram75_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram75_run40.bind (run row34449Orientation.signs 5 0x9283927382a1a261a251))).map Grid.toRows)
private def box34449_14_gram75_run48 : Option (Grid 11) := box34449_14_gram75_run48Rows.map Grid.ofRows
private theorem box34449_14_gram75_run48_eq : (box34449_14_gram75_run40.bind (run row34449Orientation.signs 5 0x9283927382a1a261a251)) = box34449_14_gram75_run48 := by decide +kernel

private theorem box34449_14_gram75_run : box34449_14_gram69_right.bind (run row34449Orientation.signs 53 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a9212130321021939273a261a25121303210529321939273329021309273907370323290927332909031905150735297759392739073) = box34449_14_gram75_run48 :=
  run_from_eq row34449Orientation.signs 8 45 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a9212130321021939273a261a25121303210529321939273329021309273907370323290927332909031905150735297759392739073 box34449_14_gram75_run0_eq (run_from_eq row34449Orientation.signs 8 37 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a9212130321021939273a261a251213032105293219392733290213092739073703232909273 box34449_14_gram75_run8_eq (run_from_eq row34449Orientation.signs 8 29 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a9212130321021939273a261a2512130321052932193 box34449_14_gram75_run16_eq (run_from_eq row34449Orientation.signs 8 21 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a92121303210 box34449_14_gram75_run24_eq (run_from_eq row34449Orientation.signs 8 13 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251 box34449_14_gram75_run32_eq (run_from_eq row34449Orientation.signs 8 5 0x9283927382a1a261a2512130321021a5a195529392738273a261 box34449_14_gram75_run40_eq (box34449_14_gram75_run48_eq))))))

def box34449_14_gram75 : Tree 11 := .close 53 0x9283927382a1a261a2512130321021a5a195529392738273a261a92121303210a19521939273a261a251a92121303210a195a261a9212130321021939273a261a25121303210529321939273329021309273907370323290927332909031905150735297759392739073
private theorem box34449_14_gram75_checked : box34449_14_gram75.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram69_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram75_run (by decide +kernel)

def box34449_14_gram69 : Tree 11 := .split 3 0x86a165a1a195 3 9 (-41295484557244) box34449_14_gram70 box34449_14_gram75
private theorem box34449_14_gram69_checked : box34449_14_gram69.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram68_left = true :=
  Tree.checkToFrom_split_eq box34449_14_gram69_run box34449_14_gram69_left_eq box34449_14_gram69_right_eq box34449_14_gram70_checked box34449_14_gram75_checked

private def box34449_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram68_right.bind (run row34449Orientation.signs 6 0xa195a951a1957193a9819451))).map Grid.toRows)
private def box34449_14_gram76_run0 : Option (Grid 11) := box34449_14_gram76_run0Rows.map Grid.ofRows
private theorem box34449_14_gram76_run0_eq : (box34449_14_gram68_right.bind (run row34449Orientation.signs 6 0xa195a951a1957193a9819451)) = box34449_14_gram76_run0 := by decide +kernel

private theorem box34449_14_gram76_run : box34449_14_gram68_right.bind (run row34449Orientation.signs 6 0xa195a951a1957193a9819451) = box34449_14_gram76_run0 :=
  box34449_14_gram76_run0_eq

private def box34449_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram76_run0 0 0 3 9 (-41295484557244) false).map Grid.toRows)
private def box34449_14_gram76_left : Option (Grid 11) := box34449_14_gram76_leftRows.map Grid.ofRows
private theorem box34449_14_gram76_left_eq : splitChild? row34449Orientation.signs box34449_14_gram76_run0 0 0 3 9 (-41295484557244) false = box34449_14_gram76_left := by decide +kernel

private def box34449_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram76_run0 0 0 3 9 (-41295484557244) true).map Grid.toRows)
private def box34449_14_gram76_right : Option (Grid 11) := box34449_14_gram76_rightRows.map Grid.ofRows
private theorem box34449_14_gram76_right_eq : splitChild? row34449Orientation.signs box34449_14_gram76_run0 0 0 3 9 (-41295484557244) true = box34449_14_gram76_right := by decide +kernel

private def box34449_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram76_left.bind (run row34449Orientation.signs 8 0x54909470907450737062768160816031879375938093904386a1549190419431))).map Grid.toRows)
private def box34449_14_gram77_run0 : Option (Grid 11) := box34449_14_gram77_run0Rows.map Grid.ofRows
private theorem box34449_14_gram77_run0_eq : (box34449_14_gram76_left.bind (run row34449Orientation.signs 8 0x54909470907450737062768160816031879375938093904386a1549190419431)) = box34449_14_gram77_run0 := by decide +kernel

private def box34449_14_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram77_run0.bind (run row34449Orientation.signs 8 0x54909470907450737062768160816031))).map Grid.toRows)
private def box34449_14_gram77_run8 : Option (Grid 11) := box34449_14_gram77_run8Rows.map Grid.ofRows
private theorem box34449_14_gram77_run8_eq : (box34449_14_gram77_run0.bind (run row34449Orientation.signs 8 0x54909470907450737062768160816031)) = box34449_14_gram77_run8 := by decide +kernel

private theorem box34449_14_gram77_run : box34449_14_gram76_left.bind (run row34449Orientation.signs 16 0x54909470907450737062768160816031879375938093904386a1549190419431) = box34449_14_gram77_run8 :=
  run_from_eq row34449Orientation.signs 8 8 0x54909470907450737062768160816031879375938093904386a1549190419431 box34449_14_gram77_run0_eq (box34449_14_gram77_run8_eq)

def box34449_14_gram77 : Tree 11 := .close 16 0x54909470907450737062768160816031879375938093904386a1549190419431
private theorem box34449_14_gram77_checked : box34449_14_gram77.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram76_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram77_run (by decide +kernel)

private def box34449_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram76_right.bind (run row34449Orientation.signs 7 0xa19586a1a951a19587937593a951))).map Grid.toRows)
private def box34449_14_gram78_run0 : Option (Grid 11) := box34449_14_gram78_run0Rows.map Grid.ofRows
private theorem box34449_14_gram78_run0_eq : (box34449_14_gram76_right.bind (run row34449Orientation.signs 7 0xa19586a1a951a19587937593a951)) = box34449_14_gram78_run0 := by decide +kernel

private theorem box34449_14_gram78_run : box34449_14_gram76_right.bind (run row34449Orientation.signs 7 0xa19586a1a951a19587937593a951) = box34449_14_gram78_run0 :=
  box34449_14_gram78_run0_eq

private def box34449_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram78_run0 0 0 1 9 (176009099206376) false).map Grid.toRows)
private def box34449_14_gram78_left : Option (Grid 11) := box34449_14_gram78_leftRows.map Grid.ofRows
private theorem box34449_14_gram78_left_eq : splitChild? row34449Orientation.signs box34449_14_gram78_run0 0 0 1 9 (176009099206376) false = box34449_14_gram78_left := by decide +kernel

private def box34449_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row34449Orientation.signs box34449_14_gram78_run0 0 0 1 9 (176009099206376) true).map Grid.toRows)
private def box34449_14_gram78_right : Option (Grid 11) := box34449_14_gram78_rightRows.map Grid.ofRows
private theorem box34449_14_gram78_right_eq : splitChild? row34449Orientation.signs box34449_14_gram78_run0 0 0 1 9 (176009099206376) true = box34449_14_gram78_right := by decide +kernel

private def box34449_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram78_left.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a16381a951a1956375967486a165a17681a95196a8a195705486a1a9515041a19571548493809394535491a95194319031))).map Grid.toRows)
private def box34449_14_gram79_run0 : Option (Grid 11) := box34449_14_gram79_run0Rows.map Grid.ofRows
private theorem box34449_14_gram79_run0_eq : (box34449_14_gram78_left.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a16381a951a1956375967486a165a17681a95196a8a195705486a1a9515041a19571548493809394535491a95194319031)) = box34449_14_gram79_run0 := by decide +kernel

private def box34449_14_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run0.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a16381a951a1956375967486a165a17681a95196a8a195705486a1a9515041a195))).map Grid.toRows)
private def box34449_14_gram79_run8 : Option (Grid 11) := box34449_14_gram79_run8Rows.map Grid.ofRows
private theorem box34449_14_gram79_run8_eq : (box34449_14_gram79_run0.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a16381a951a1956375967486a165a17681a95196a8a195705486a1a9515041a195)) = box34449_14_gram79_run8 := by decide +kernel

private def box34449_14_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run8.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a16381a951a1956375967486a165a17681))).map Grid.toRows)
private def box34449_14_gram79_run16 : Option (Grid 11) := box34449_14_gram79_run16Rows.map Grid.ofRows
private theorem box34449_14_gram79_run16_eq : (box34449_14_gram79_run8.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a16381a951a1956375967486a165a17681)) = box34449_14_gram79_run16 := by decide +kernel

private def box34449_14_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run16.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a1))).map Grid.toRows)
private def box34449_14_gram79_run24 : Option (Grid 11) := box34449_14_gram79_run24Rows.map Grid.ofRows
private theorem box34449_14_gram79_run24_eq : (box34449_14_gram79_run16.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a1)) = box34449_14_gram79_run24 := by decide +kernel

private def box34449_14_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run24.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381))).map Grid.toRows)
private def box34449_14_gram79_run32 : Option (Grid 11) := box34449_14_gram79_run32Rows.map Grid.ofRows
private theorem box34449_14_gram79_run32_eq : (box34449_14_gram79_run24.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381)) = box34449_14_gram79_run32 := by decide +kernel

private def box34449_14_gram79_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run32.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195))).map Grid.toRows)
private def box34449_14_gram79_run40 : Option (Grid 11) := box34449_14_gram79_run40Rows.map Grid.ofRows
private theorem box34449_14_gram79_run40_eq : (box34449_14_gram79_run32.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195)) = box34449_14_gram79_run40 := by decide +kernel

private def box34449_14_gram79_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run40.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a19563759674705476936072))).map Grid.toRows)
private def box34449_14_gram79_run48 : Option (Grid 11) := box34449_14_gram79_run48Rows.map Grid.ofRows
private theorem box34449_14_gram79_run48_eq : (box34449_14_gram79_run40.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a19563759674705476936072)) = box34449_14_gram79_run48 := by decide +kernel

private def box34449_14_gram79_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run48.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a1))).map Grid.toRows)
private def box34449_14_gram79_run56 : Option (Grid 11) := box34449_14_gram79_run56Rows.map Grid.ofRows
private theorem box34449_14_gram79_run56_eq : (box34449_14_gram79_run48.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a1)) = box34449_14_gram79_run56 := by decide +kernel

private def box34449_14_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run56.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a1))).map Grid.toRows)
private def box34449_14_gram79_run64 : Option (Grid 11) := box34449_14_gram79_run64Rows.map Grid.ofRows
private theorem box34449_14_gram79_run64_eq : (box34449_14_gram79_run56.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a1)) = box34449_14_gram79_run64 := by decide +kernel

private def box34449_14_gram79_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run64.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a1))).map Grid.toRows)
private def box34449_14_gram79_run72 : Option (Grid 11) := box34449_14_gram79_run72Rows.map Grid.ofRows
private theorem box34449_14_gram79_run72_eq : (box34449_14_gram79_run64.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a1)) = box34449_14_gram79_run72 := by decide +kernel

private def box34449_14_gram79_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run72.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1))).map Grid.toRows)
private def box34449_14_gram79_run80 : Option (Grid 11) := box34449_14_gram79_run80Rows.map Grid.ofRows
private theorem box34449_14_gram79_run80_eq : (box34449_14_gram79_run72.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1)) = box34449_14_gram79_run80 := by decide +kernel

private def box34449_14_gram79_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run80.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310))).map Grid.toRows)
private def box34449_14_gram79_run88 : Option (Grid 11) := box34449_14_gram79_run88Rows.map Grid.ofRows
private theorem box34449_14_gram79_run88_eq : (box34449_14_gram79_run80.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310)) = box34449_14_gram79_run88 := by decide +kernel

private def box34449_14_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run88.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072))).map Grid.toRows)
private def box34449_14_gram79_run96 : Option (Grid 11) := box34449_14_gram79_run96Rows.map Grid.ofRows
private theorem box34449_14_gram79_run96_eq : (box34449_14_gram79_run88.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072)) = box34449_14_gram79_run96 := by decide +kernel

private def box34449_14_gram79_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run96.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a261905132702160764063406310618460845074))).map Grid.toRows)
private def box34449_14_gram79_run104 : Option (Grid 11) := box34449_14_gram79_run104Rows.map Grid.ofRows
private theorem box34449_14_gram79_run104_eq : (box34449_14_gram79_run96.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a261905132702160764063406310618460845074)) = box34449_14_gram79_run104 := by decide +kernel

private def box34449_14_gram79_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run104.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a2619051))).map Grid.toRows)
private def box34449_14_gram79_run112 : Option (Grid 11) := box34449_14_gram79_run112Rows.map Grid.ofRows
private theorem box34449_14_gram79_run112_eq : (box34449_14_gram79_run104.bind (run row34449Orientation.signs 8 0x209690746074769396839673927396726072706286a192a1a2619051)) = box34449_14_gram79_run112 := by decide +kernel

private def box34449_14_gram79_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram79_run112.bind (run row34449Orientation.signs 6 0x209690746074769396839673))).map Grid.toRows)
private def box34449_14_gram79_run120 : Option (Grid 11) := box34449_14_gram79_run120Rows.map Grid.ofRows
private theorem box34449_14_gram79_run120_eq : (box34449_14_gram79_run112.bind (run row34449Orientation.signs 6 0x209690746074769396839673)) = box34449_14_gram79_run120 := by decide +kernel

private theorem box34449_14_gram79_run : box34449_14_gram78_left.bind (run row34449Orientation.signs 126 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a16381a951a1956375967486a165a17681a95196a8a195705486a1a9515041a19571548493809394535491a95194319031) = box34449_14_gram79_run120 :=
  run_from_eq row34449Orientation.signs 8 118 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a16381a951a1956375967486a165a17681a95196a8a195705486a1a9515041a19571548493809394535491a95194319031 box34449_14_gram79_run0_eq (run_from_eq row34449Orientation.signs 8 110 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a16381a951a1956375967486a165a17681a95196a8a195705486a1a9515041a195 box34449_14_gram79_run8_eq (run_from_eq row34449Orientation.signs 8 102 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a16381a951a1956375967486a165a17681 box34449_14_gram79_run16_eq (run_from_eq row34449Orientation.signs 8 94 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a1 box34449_14_gram79_run24_eq (run_from_eq row34449Orientation.signs 8 86 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381 box34449_14_gram79_run32_eq (run_from_eq row34449Orientation.signs 8 78 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195 box34449_14_gram79_run40_eq (run_from_eq row34449Orientation.signs 8 70 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a19563759674705476936072 box34449_14_gram79_run48_eq (run_from_eq row34449Orientation.signs 8 62 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a1 box34449_14_gram79_run56_eq (run_from_eq row34449Orientation.signs 8 54 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a1 box34449_14_gram79_run64_eq (run_from_eq row34449Orientation.signs 8 46 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a1 box34449_14_gram79_run72_eq (run_from_eq row34449Orientation.signs 8 38 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1 box34449_14_gram79_run80_eq (run_from_eq row34449Orientation.signs 8 30 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310 box34449_14_gram79_run88_eq (run_from_eq row34449Orientation.signs 8 22 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072 box34449_14_gram79_run96_eq (run_from_eq row34449Orientation.signs 8 14 0x209690746074769396839673927396726072706286a192a1a261905132702160764063406310618460845074 box34449_14_gram79_run104_eq (run_from_eq row34449Orientation.signs 8 6 0x209690746074769396839673927396726072706286a192a1a2619051 box34449_14_gram79_run112_eq (box34449_14_gram79_run120_eq)))))))))))))))

def box34449_14_gram79 : Tree 11 := .close 126 0x209690746074769396839673927396726072706286a192a1a26190513270216076406340631061846084507480647054769380939273907350736072706250a17681a0616340714084306310608496748064705476936072703250a1a06132708430631070547693607296a150a1a0618061a95170547693607296a186a150a1a061967470547693607250a16381a061a1956375967470547693607296a186a165a150a16381a061a951a195637596747693607296a186a165a16381a951a19563759674769396a186a165a16381a951a1956375967486a165a17681a95196a8a195705486a1a9515041a19571548493809394535491a95194319031
private theorem box34449_14_gram79_checked : box34449_14_gram79.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram78_left = true :=
  Tree.checkToFrom_close_eq box34449_14_gram79_run (by decide +kernel)

private def box34449_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram78_right.bind (run row34449Orientation.signs 8 0x706276a16081a7617640714076a5a1956574a7647054a79375936072706286a165a176816081a951a751a4517140a1957354705480935491a981a951945190419431))).map Grid.toRows)
private def box34449_14_gram80_run0 : Option (Grid 11) := box34449_14_gram80_run0Rows.map Grid.ofRows
private theorem box34449_14_gram80_run0_eq : (box34449_14_gram78_right.bind (run row34449Orientation.signs 8 0x706276a16081a7617640714076a5a1956574a7647054a79375936072706286a165a176816081a951a751a4517140a1957354705480935491a981a951945190419431)) = box34449_14_gram80_run0 := by decide +kernel

private def box34449_14_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram80_run0.bind (run row34449Orientation.signs 8 0x706276a16081a7617640714076a5a1956574a7647054a79375936072706286a165a176816081a951a751a4517140a1957354))).map Grid.toRows)
private def box34449_14_gram80_run8 : Option (Grid 11) := box34449_14_gram80_run8Rows.map Grid.ofRows
private theorem box34449_14_gram80_run8_eq : (box34449_14_gram80_run0.bind (run row34449Orientation.signs 8 0x706276a16081a7617640714076a5a1956574a7647054a79375936072706286a165a176816081a951a751a4517140a1957354)) = box34449_14_gram80_run8 := by decide +kernel

private def box34449_14_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram80_run8.bind (run row34449Orientation.signs 8 0x706276a16081a7617640714076a5a1956574a7647054a79375936072706286a165a1))).map Grid.toRows)
private def box34449_14_gram80_run16 : Option (Grid 11) := box34449_14_gram80_run16Rows.map Grid.ofRows
private theorem box34449_14_gram80_run16_eq : (box34449_14_gram80_run8.bind (run row34449Orientation.signs 8 0x706276a16081a7617640714076a5a1956574a7647054a79375936072706286a165a1)) = box34449_14_gram80_run16 := by decide +kernel

private def box34449_14_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram80_run16.bind (run row34449Orientation.signs 8 0x706276a16081a7617640714076a5a1956574))).map Grid.toRows)
private def box34449_14_gram80_run24 : Option (Grid 11) := box34449_14_gram80_run24Rows.map Grid.ofRows
private theorem box34449_14_gram80_run24_eq : (box34449_14_gram80_run16.bind (run row34449Orientation.signs 8 0x706276a16081a7617640714076a5a1956574)) = box34449_14_gram80_run24 := by decide +kernel

private def box34449_14_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box34449_14_gram80_run24.bind (run row34449Orientation.signs 1 0x7062))).map Grid.toRows)
private def box34449_14_gram80_run32 : Option (Grid 11) := box34449_14_gram80_run32Rows.map Grid.ofRows
private theorem box34449_14_gram80_run32_eq : (box34449_14_gram80_run24.bind (run row34449Orientation.signs 1 0x7062)) = box34449_14_gram80_run32 := by decide +kernel

private theorem box34449_14_gram80_run : box34449_14_gram78_right.bind (run row34449Orientation.signs 33 0x706276a16081a7617640714076a5a1956574a7647054a79375936072706286a165a176816081a951a751a4517140a1957354705480935491a981a951945190419431) = box34449_14_gram80_run32 :=
  run_from_eq row34449Orientation.signs 8 25 0x706276a16081a7617640714076a5a1956574a7647054a79375936072706286a165a176816081a951a751a4517140a1957354705480935491a981a951945190419431 box34449_14_gram80_run0_eq (run_from_eq row34449Orientation.signs 8 17 0x706276a16081a7617640714076a5a1956574a7647054a79375936072706286a165a176816081a951a751a4517140a1957354 box34449_14_gram80_run8_eq (run_from_eq row34449Orientation.signs 8 9 0x706276a16081a7617640714076a5a1956574a7647054a79375936072706286a165a1 box34449_14_gram80_run16_eq (run_from_eq row34449Orientation.signs 8 1 0x706276a16081a7617640714076a5a1956574 box34449_14_gram80_run24_eq (box34449_14_gram80_run32_eq))))

def box34449_14_gram80 : Tree 11 := .close 33 0x706276a16081a7617640714076a5a1956574a7647054a79375936072706286a165a176816081a951a751a4517140a1957354705480935491a981a951945190419431
private theorem box34449_14_gram80_checked : box34449_14_gram80.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box34449_14_gram80_run (by decide +kernel)

def box34449_14_gram78 : Tree 11 := .split 7 0xa19586a1a951a19587937593a951 1 9 (176009099206376) box34449_14_gram79 box34449_14_gram80
private theorem box34449_14_gram78_checked : box34449_14_gram78.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram78_run box34449_14_gram78_left_eq box34449_14_gram78_right_eq box34449_14_gram79_checked box34449_14_gram80_checked

def box34449_14_gram76 : Tree 11 := .split 6 0xa195a951a1957193a9819451 3 9 (-41295484557244) box34449_14_gram77 box34449_14_gram78
private theorem box34449_14_gram76_checked : box34449_14_gram76.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram68_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram76_run box34449_14_gram76_left_eq box34449_14_gram76_right_eq box34449_14_gram77_checked box34449_14_gram78_checked

def box34449_14_gram68 : Tree 11 := .split 0 0x0 1 9 (151352488492470) box34449_14_gram69 box34449_14_gram76
private theorem box34449_14_gram68_checked : box34449_14_gram68.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram68_run box34449_14_gram68_left_eq box34449_14_gram68_right_eq box34449_14_gram69_checked box34449_14_gram76_checked

def box34449_14_gram58 : Tree 11 := .split 1 0xa981 3 9 (-79178144905454) box34449_14_gram59 box34449_14_gram68
private theorem box34449_14_gram58_checked : box34449_14_gram58.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box34449_14_gram58_run box34449_14_gram58_left_eq box34449_14_gram58_right_eq box34449_14_gram59_checked box34449_14_gram68_checked

def box34449_14_gram0 : Tree 11 := .split 2 0x70323270 1 9 (102039267064658) box34449_14_gram1 box34449_14_gram58
private theorem box34449_14_gram0_checked : box34449_14_gram0.checkToFrom row34449Orientation.signs (fun _ => false) box34449_14_start = true :=
  Tree.checkToFrom_split_eq box34449_14_gram0_run box34449_14_gram0_left_eq box34449_14_gram0_right_eq box34449_14_gram1_checked box34449_14_gram58_checked

def box34449_14 : CoherenceTree 11 := .box box34449_14_gram0

theorem box34449_14_checked : box34449_14.withAngles row34449Pattern row34449Orientation.signs row34449Cuts
    (fun _ _ => false) (200235844854287, 200665709920282) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row34449Pattern) (s := row34449Orientation.signs) (cuts := row34449Cuts)
    (finish := (fun _ _ => false)) (b := (200235844854287, 200665709920282)) (t := box34449_14_gram0)
    box34449_14_start_eq box34449_14_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
