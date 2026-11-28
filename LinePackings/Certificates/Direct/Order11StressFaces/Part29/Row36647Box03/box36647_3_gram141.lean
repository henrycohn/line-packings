module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_3_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram107_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_3_gram141_run0 : Option (Grid 11) := box36647_3_gram141_run0Rows.map Grid.ofRows
private theorem box36647_3_gram141_run0_eq : (box36647_3_gram107_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_3_gram141_run0 := by decide +kernel

private theorem box36647_3_gram141_run : box36647_3_gram107_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_3_gram141_run0 :=
  box36647_3_gram141_run0_eq

private def box36647_3_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram141_run0 0 0 4 5 (67299320061414) false).map Grid.toRows)
private def box36647_3_gram141_left : Option (Grid 11) := box36647_3_gram141_leftRows.map Grid.ofRows
private theorem box36647_3_gram141_left_eq : splitChild? row36647Orientation.signs box36647_3_gram141_run0 0 0 4 5 (67299320061414) false = box36647_3_gram141_left := by decide +kernel

private def box36647_3_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram141_run0 0 0 4 5 (67299320061414) true).map Grid.toRows)
private def box36647_3_gram141_right : Option (Grid 11) := box36647_3_gram141_rightRows.map Grid.ofRows
private theorem box36647_3_gram141_right_eq : splitChild? row36647Orientation.signs box36647_3_gram141_run0 0 0 4 5 (67299320061414) true = box36647_3_gram141_right := by decide +kernel

private def box36647_3_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram141_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_3_gram142_run0 : Option (Grid 11) := box36647_3_gram142_run0Rows.map Grid.ofRows
private theorem box36647_3_gram142_run0_eq : (box36647_3_gram141_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_3_gram142_run0 := by decide +kernel

private theorem box36647_3_gram142_run : box36647_3_gram141_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_3_gram142_run0 :=
  box36647_3_gram142_run0_eq

private def box36647_3_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram142_run0 0 0 4 6 (-118754469714583) false).map Grid.toRows)
private def box36647_3_gram142_left : Option (Grid 11) := box36647_3_gram142_leftRows.map Grid.ofRows
private theorem box36647_3_gram142_left_eq : splitChild? row36647Orientation.signs box36647_3_gram142_run0 0 0 4 6 (-118754469714583) false = box36647_3_gram142_left := by decide +kernel

private def box36647_3_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram142_run0 0 0 4 6 (-118754469714583) true).map Grid.toRows)
private def box36647_3_gram142_right : Option (Grid 11) := box36647_3_gram142_rightRows.map Grid.ofRows
private theorem box36647_3_gram142_right_eq : splitChild? row36647Orientation.signs box36647_3_gram142_run0 0 0 4 6 (-118754469714583) true = box36647_3_gram142_right := by decide +kernel

private def box36647_3_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram142_left.bind (run row36647Orientation.signs 8 0x6542425121a6426561949154615242a69564))).map Grid.toRows)
private def box36647_3_gram143_run0 : Option (Grid 11) := box36647_3_gram143_run0Rows.map Grid.ofRows
private theorem box36647_3_gram143_run0_eq : (box36647_3_gram142_left.bind (run row36647Orientation.signs 8 0x6542425121a6426561949154615242a69564)) = box36647_3_gram143_run0 := by decide +kernel

private def box36647_3_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram143_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_3_gram143_run8 : Option (Grid 11) := box36647_3_gram143_run8Rows.map Grid.ofRows
private theorem box36647_3_gram143_run8_eq : (box36647_3_gram143_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_3_gram143_run8 := by decide +kernel

private theorem box36647_3_gram143_run : box36647_3_gram142_left.bind (run row36647Orientation.signs 9 0x6542425121a6426561949154615242a69564) = box36647_3_gram143_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a6426561949154615242a69564 box36647_3_gram143_run0_eq (box36647_3_gram143_run8_eq)

def box36647_3_gram143 : Tree 11 := .close 9 0x6542425121a6426561949154615242a69564
private theorem box36647_3_gram143_checked : box36647_3_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram142_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram143_run (by decide +kernel)

private def box36647_3_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram142_right.bind (run row36647Orientation.signs 5 0x425121a5a26542656542))).map Grid.toRows)
private def box36647_3_gram144_run0 : Option (Grid 11) := box36647_3_gram144_run0Rows.map Grid.ofRows
private theorem box36647_3_gram144_run0_eq : (box36647_3_gram142_right.bind (run row36647Orientation.signs 5 0x425121a5a26542656542)) = box36647_3_gram144_run0 := by decide +kernel

private theorem box36647_3_gram144_run : box36647_3_gram142_right.bind (run row36647Orientation.signs 5 0x425121a5a26542656542) = box36647_3_gram144_run0 :=
  box36647_3_gram144_run0_eq

def box36647_3_gram144 : Tree 11 := .close 5 0x425121a5a26542656542
private theorem box36647_3_gram144_checked : box36647_3_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram142_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram144_run (by decide +kernel)

def box36647_3_gram142 : Tree 11 := .split 1 0x4251 4 6 (-118754469714583) box36647_3_gram143 box36647_3_gram144
private theorem box36647_3_gram142_checked : box36647_3_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram141_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram142_run box36647_3_gram142_left_eq box36647_3_gram142_right_eq box36647_3_gram143_checked box36647_3_gram144_checked

private def box36647_3_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram141_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_3_gram145_run0 : Option (Grid 11) := box36647_3_gram145_run0Rows.map Grid.ofRows
private theorem box36647_3_gram145_run0_eq : (box36647_3_gram141_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_3_gram145_run0 := by decide +kernel

private theorem box36647_3_gram145_run : box36647_3_gram141_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_3_gram145_run0 :=
  box36647_3_gram145_run0_eq

private def box36647_3_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram145_run0 0 0 4 6 (-118754469714583) false).map Grid.toRows)
private def box36647_3_gram145_left : Option (Grid 11) := box36647_3_gram145_leftRows.map Grid.ofRows
private theorem box36647_3_gram145_left_eq : splitChild? row36647Orientation.signs box36647_3_gram145_run0 0 0 4 6 (-118754469714583) false = box36647_3_gram145_left := by decide +kernel

private def box36647_3_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram145_run0 0 0 4 6 (-118754469714583) true).map Grid.toRows)
private def box36647_3_gram145_right : Option (Grid 11) := box36647_3_gram145_rightRows.map Grid.ofRows
private theorem box36647_3_gram145_right_eq : splitChild? row36647Orientation.signs box36647_3_gram145_run0 0 0 4 6 (-118754469714583) true = box36647_3_gram145_right := by decide +kernel

private def box36647_3_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram145_left.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_3_gram146_run0 : Option (Grid 11) := box36647_3_gram146_run0Rows.map Grid.ofRows
private theorem box36647_3_gram146_run0_eq : (box36647_3_gram145_left.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_3_gram146_run0 := by decide +kernel

private theorem box36647_3_gram146_run : box36647_3_gram145_left.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_3_gram146_run0 :=
  box36647_3_gram146_run0_eq

private def box36647_3_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram146_run0 0 0 5 6 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram146_left : Option (Grid 11) := box36647_3_gram146_leftRows.map Grid.ofRows
private theorem box36647_3_gram146_left_eq : splitChild? row36647Orientation.signs box36647_3_gram146_run0 0 0 5 6 (118754469714581) false = box36647_3_gram146_left := by decide +kernel

private def box36647_3_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram146_run0 0 0 5 6 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram146_right : Option (Grid 11) := box36647_3_gram146_rightRows.map Grid.ofRows
private theorem box36647_3_gram146_right_eq : splitChild? row36647Orientation.signs box36647_3_gram146_run0 0 0 5 6 (118754469714581) true = box36647_3_gram146_right := by decide +kernel

private def box36647_3_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram146_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152))).map Grid.toRows)
private def box36647_3_gram147_run0 : Option (Grid 11) := box36647_3_gram147_run0Rows.map Grid.ofRows
private theorem box36647_3_gram147_run0_eq : (box36647_3_gram146_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152)) = box36647_3_gram147_run0 := by decide +kernel

private theorem box36647_3_gram147_run : box36647_3_gram146_left.bind (run row36647Orientation.signs 5 0x425121a6a26542656152) = box36647_3_gram147_run0 :=
  box36647_3_gram147_run0_eq

def box36647_3_gram147 : Tree 11 := .close 5 0x425121a6a26542656152
private theorem box36647_3_gram147_checked : box36647_3_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram146_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram147_run (by decide +kernel)

private def box36647_3_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram146_right.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265))).map Grid.toRows)
private def box36647_3_gram148_run0 : Option (Grid 11) := box36647_3_gram148_run0Rows.map Grid.ofRows
private theorem box36647_3_gram148_run0_eq : (box36647_3_gram146_right.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265)) = box36647_3_gram148_run0 := by decide +kernel

private theorem box36647_3_gram148_run : box36647_3_gram146_right.bind (run row36647Orientation.signs 6 0x6542425142a621a5a465a265) = box36647_3_gram148_run0 :=
  box36647_3_gram148_run0_eq

def box36647_3_gram148 : Tree 11 := .close 6 0x6542425142a621a5a465a265
private theorem box36647_3_gram148_checked : box36647_3_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram146_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram148_run (by decide +kernel)

def box36647_3_gram146 : Tree 11 := .split 4 0x6194915442a69564 5 6 (118754469714581) box36647_3_gram147 box36647_3_gram148
private theorem box36647_3_gram146_checked : box36647_3_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram145_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram146_run box36647_3_gram146_left_eq box36647_3_gram146_right_eq box36647_3_gram147_checked box36647_3_gram148_checked

private def box36647_3_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram145_right.bind (run row36647Orientation.signs 4 0x6452654242a6a465))).map Grid.toRows)
private def box36647_3_gram149_run0 : Option (Grid 11) := box36647_3_gram149_run0Rows.map Grid.ofRows
private theorem box36647_3_gram149_run0_eq : (box36647_3_gram145_right.bind (run row36647Orientation.signs 4 0x6452654242a6a465)) = box36647_3_gram149_run0 := by decide +kernel

private theorem box36647_3_gram149_run : box36647_3_gram145_right.bind (run row36647Orientation.signs 4 0x6452654242a6a465) = box36647_3_gram149_run0 :=
  box36647_3_gram149_run0_eq

def box36647_3_gram149 : Tree 11 := .close 4 0x6452654242a6a465
private theorem box36647_3_gram149_checked : box36647_3_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram145_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram149_run (by decide +kernel)

def box36647_3_gram145 : Tree 11 := .split 1 0x4251 4 6 (-118754469714583) box36647_3_gram146 box36647_3_gram149
private theorem box36647_3_gram145_checked : box36647_3_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram141_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram145_run box36647_3_gram145_left_eq box36647_3_gram145_right_eq box36647_3_gram146_checked box36647_3_gram149_checked

def box36647_3_gram141 : Tree 11 := .split 1 0x42a6 4 5 (67299320061414) box36647_3_gram142 box36647_3_gram145
theorem box36647_3_gram141_checked : box36647_3_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram107_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram141_run box36647_3_gram141_left_eq box36647_3_gram141_right_eq box36647_3_gram142_checked box36647_3_gram145_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
