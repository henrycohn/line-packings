module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box08.Bounds

/-! # Gram checks for row 27658 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_8_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram43_right.bind (run row27658Orientation.signs 10 0x7054547171545471715454717154547171545471))).map Grid.toRows)
private def box27658_8_gram129_run0 : Option (Grid 12) := box27658_8_gram129_run0Rows.map Grid.ofRows
private theorem box27658_8_gram129_run0_eq : (box27658_8_gram43_right.bind (run row27658Orientation.signs 10 0x7054547171545471715454717154547171545471)) = box27658_8_gram129_run0 := by decide +kernel

private theorem box27658_8_gram129_run : box27658_8_gram43_right.bind (run row27658Orientation.signs 10 0x7054547171545471715454717154547171545471) = box27658_8_gram129_run0 :=
  box27658_8_gram129_run0_eq

private def box27658_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram129_run0 0 0 0 7 (70554100199946) false).map Grid.toRows)
private def box27658_8_gram129_left : Option (Grid 12) := box27658_8_gram129_leftRows.map Grid.ofRows
private theorem box27658_8_gram129_left_eq : splitChild? row27658Orientation.signs box27658_8_gram129_run0 0 0 0 7 (70554100199946) false = box27658_8_gram129_left := by decide +kernel

private def box27658_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram129_run0 0 0 0 7 (70554100199946) true).map Grid.toRows)
private def box27658_8_gram129_right : Option (Grid 12) := box27658_8_gram129_rightRows.map Grid.ofRows
private theorem box27658_8_gram129_right_eq : splitChild? row27658Orientation.signs box27658_8_gram129_run0 0 0 0 7 (70554100199946) true = box27658_8_gram129_right := by decide +kernel

private def box27658_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram129_left.bind (run row27658Orientation.signs 3 0x312032707310))).map Grid.toRows)
private def box27658_8_gram130_run0 : Option (Grid 12) := box27658_8_gram130_run0Rows.map Grid.ofRows
private theorem box27658_8_gram130_run0_eq : (box27658_8_gram129_left.bind (run row27658Orientation.signs 3 0x312032707310)) = box27658_8_gram130_run0 := by decide +kernel

private theorem box27658_8_gram130_run : box27658_8_gram129_left.bind (run row27658Orientation.signs 3 0x312032707310) = box27658_8_gram130_run0 :=
  box27658_8_gram130_run0_eq

def box27658_8_gram130 : Tree 12 := .close 3 0x312032707310
private theorem box27658_8_gram130_checked : box27658_8_gram130.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram129_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram130_run (by decide +kernel)

private def box27658_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram129_right.bind (run row27658Orientation.signs 9 0x847121303210213050747154407132707310))).map Grid.toRows)
private def box27658_8_gram131_run0 : Option (Grid 12) := box27658_8_gram131_run0Rows.map Grid.ofRows
private theorem box27658_8_gram131_run0_eq : (box27658_8_gram129_right.bind (run row27658Orientation.signs 9 0x847121303210213050747154407132707310)) = box27658_8_gram131_run0 := by decide +kernel

private theorem box27658_8_gram131_run : box27658_8_gram129_right.bind (run row27658Orientation.signs 9 0x847121303210213050747154407132707310) = box27658_8_gram131_run0 :=
  box27658_8_gram131_run0_eq

private def box27658_8_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram131_run0 0 0 0 7 (91929754506948) false).map Grid.toRows)
private def box27658_8_gram131_left : Option (Grid 12) := box27658_8_gram131_leftRows.map Grid.ofRows
private theorem box27658_8_gram131_left_eq : splitChild? row27658Orientation.signs box27658_8_gram131_run0 0 0 0 7 (91929754506948) false = box27658_8_gram131_left := by decide +kernel

private def box27658_8_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram131_run0 0 0 0 7 (91929754506948) true).map Grid.toRows)
private def box27658_8_gram131_right : Option (Grid 12) := box27658_8_gram131_rightRows.map Grid.ofRows
private theorem box27658_8_gram131_right_eq : splitChild? row27658Orientation.signs box27658_8_gram131_run0 0 0 0 7 (91929754506948) true = box27658_8_gram131_right := by decide +kernel

private def box27658_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram131_left.bind (run row27658Orientation.signs 29 0x21b8b296b1849253b6436452813282715271427143509540b1402130531052103210b384b084b083807343715071407142515021327021707310))).map Grid.toRows)
private def box27658_8_gram132_run0 : Option (Grid 12) := box27658_8_gram132_run0Rows.map Grid.ofRows
private theorem box27658_8_gram132_run0_eq : (box27658_8_gram131_left.bind (run row27658Orientation.signs 29 0x21b8b296b1849253b6436452813282715271427143509540b1402130531052103210b384b084b083807343715071407142515021327021707310)) = box27658_8_gram132_run0 := by decide +kernel

private theorem box27658_8_gram132_run : box27658_8_gram131_left.bind (run row27658Orientation.signs 29 0x21b8b296b1849253b6436452813282715271427143509540b1402130531052103210b384b084b083807343715071407142515021327021707310) = box27658_8_gram132_run0 :=
  box27658_8_gram132_run0_eq

def box27658_8_gram132 : Tree 12 := .close 29 0x21b8b296b1849253b6436452813282715271427143509540b1402130531052103210b384b084b083807343715071407142515021327021707310
private theorem box27658_8_gram132_checked : box27658_8_gram132.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram131_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram132_run (by decide +kernel)

private def box27658_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram131_right.bind (run row27658Orientation.signs 31 0xb296b642b296925395403210b284b643b2818271527142714051b290b1702170435021305310b0846493b083617380734253437180715071407132707310))).map Grid.toRows)
private def box27658_8_gram133_run0 : Option (Grid 12) := box27658_8_gram133_run0Rows.map Grid.ofRows
private theorem box27658_8_gram133_run0_eq : (box27658_8_gram131_right.bind (run row27658Orientation.signs 31 0xb296b642b296925395403210b284b643b2818271527142714051b290b1702170435021305310b0846493b083617380734253437180715071407132707310)) = box27658_8_gram133_run0 := by decide +kernel

private theorem box27658_8_gram133_run : box27658_8_gram131_right.bind (run row27658Orientation.signs 31 0xb296b642b296925395403210b284b643b2818271527142714051b290b1702170435021305310b0846493b083617380734253437180715071407132707310) = box27658_8_gram133_run0 :=
  box27658_8_gram133_run0_eq

private def box27658_8_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram133_run0 0 0 0 7 (102617581660449) false).map Grid.toRows)
private def box27658_8_gram133_left : Option (Grid 12) := box27658_8_gram133_leftRows.map Grid.ofRows
private theorem box27658_8_gram133_left_eq : splitChild? row27658Orientation.signs box27658_8_gram133_run0 0 0 0 7 (102617581660449) false = box27658_8_gram133_left := by decide +kernel

private def box27658_8_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_8_gram133_run0 0 0 0 7 (102617581660449) true).map Grid.toRows)
private def box27658_8_gram133_right : Option (Grid 12) := box27658_8_gram133_rightRows.map Grid.ofRows
private theorem box27658_8_gram133_right_eq : splitChild? row27658Orientation.signs box27658_8_gram133_run0 0 0 0 7 (102617581660449) true = box27658_8_gram133_right := by decide +kernel

private def box27658_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram133_left.bind (run row27658Orientation.signs 17 0x32b8b397b796b296b3849253b6427632437182715271427176213270217097407310))).map Grid.toRows)
private def box27658_8_gram134_run0 : Option (Grid 12) := box27658_8_gram134_run0Rows.map Grid.ofRows
private theorem box27658_8_gram134_run0_eq : (box27658_8_gram133_left.bind (run row27658Orientation.signs 17 0x32b8b397b796b296b3849253b6427632437182715271427176213270217097407310)) = box27658_8_gram134_run0 := by decide +kernel

private theorem box27658_8_gram134_run : box27658_8_gram133_left.bind (run row27658Orientation.signs 17 0x32b8b397b796b296b3849253b6427632437182715271427176213270217097407310) = box27658_8_gram134_run0 :=
  box27658_8_gram134_run0_eq

def box27658_8_gram134 : Tree 12 := .close 17 0x32b8b397b796b296b3849253b6427632437182715271427176213270217097407310
private theorem box27658_8_gram134_checked : box27658_8_gram134.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram133_left = true :=
  Tree.checkToFrom_close_eq box27658_8_gram134_run (by decide +kernel)

private def box27658_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_8_gram133_right.bind (run row27658Orientation.signs 20 0xb182b17281328271b740b296b184b08480739253b642813282715271427140713270b17021707310))).map Grid.toRows)
private def box27658_8_gram135_run0 : Option (Grid 12) := box27658_8_gram135_run0Rows.map Grid.ofRows
private theorem box27658_8_gram135_run0_eq : (box27658_8_gram133_right.bind (run row27658Orientation.signs 20 0xb182b17281328271b740b296b184b08480739253b642813282715271427140713270b17021707310)) = box27658_8_gram135_run0 := by decide +kernel

private theorem box27658_8_gram135_run : box27658_8_gram133_right.bind (run row27658Orientation.signs 20 0xb182b17281328271b740b296b184b08480739253b642813282715271427140713270b17021707310) = box27658_8_gram135_run0 :=
  box27658_8_gram135_run0_eq

def box27658_8_gram135 : Tree 12 := .close 20 0xb182b17281328271b740b296b184b08480739253b642813282715271427140713270b17021707310
private theorem box27658_8_gram135_checked : box27658_8_gram135.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram133_right = true :=
  Tree.checkToFrom_close_eq box27658_8_gram135_run (by decide +kernel)

def box27658_8_gram133 : Tree 12 := .split 31 0xb296b642b296925395403210b284b643b2818271527142714051b290b1702170435021305310b0846493b083617380734253437180715071407132707310 0 7 (102617581660449) box27658_8_gram134 box27658_8_gram135
private theorem box27658_8_gram133_checked : box27658_8_gram133.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram131_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram133_run box27658_8_gram133_left_eq box27658_8_gram133_right_eq box27658_8_gram134_checked box27658_8_gram135_checked

def box27658_8_gram131 : Tree 12 := .split 9 0x847121303210213050747154407132707310 0 7 (91929754506948) box27658_8_gram132 box27658_8_gram133
private theorem box27658_8_gram131_checked : box27658_8_gram131.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram129_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram131_run box27658_8_gram131_left_eq box27658_8_gram131_right_eq box27658_8_gram132_checked box27658_8_gram133_checked

def box27658_8_gram129 : Tree 12 := .split 10 0x7054547171545471715454717154547171545471 0 7 (70554100199946) box27658_8_gram130 box27658_8_gram131
theorem box27658_8_gram129_checked : box27658_8_gram129.checkToFrom row27658Orientation.signs (fun _ => false) box27658_8_gram43_right = true :=
  Tree.checkToFrom_split_eq box27658_8_gram129_run box27658_8_gram129_left_eq box27658_8_gram129_right_eq box27658_8_gram130_checked box27658_8_gram131_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
