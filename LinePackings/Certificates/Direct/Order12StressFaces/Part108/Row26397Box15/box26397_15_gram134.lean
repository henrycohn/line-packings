module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26397Box15.Bounds

/-! # Gram checks for row 26397 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26397_15_gram134_run : box26397_15_gram114_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram114_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram114_right

private def box26397_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram114_right 0 0 2 4 (-67394756856869) false).map Grid.toRows)
private def box26397_15_gram134_left : Option (Grid 12) := box26397_15_gram134_leftRows.map Grid.ofRows
private theorem box26397_15_gram134_left_eq : splitChild? row26397Orientation.signs box26397_15_gram114_right 0 0 2 4 (-67394756856869) false = box26397_15_gram134_left := by decide +kernel

private def box26397_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram114_right 0 0 2 4 (-67394756856869) true).map Grid.toRows)
private def box26397_15_gram134_right : Option (Grid 12) := box26397_15_gram134_rightRows.map Grid.ofRows
private theorem box26397_15_gram134_right_eq : splitChild? row26397Orientation.signs box26397_15_gram114_right 0 0 2 4 (-67394756856869) true = box26397_15_gram134_right := by decide +kernel

private theorem box26397_15_gram135_run : box26397_15_gram134_left.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram134_left :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram134_left

private def box26397_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram134_left 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box26397_15_gram135_left : Option (Grid 12) := box26397_15_gram135_leftRows.map Grid.ofRows
private theorem box26397_15_gram135_left_eq : splitChild? row26397Orientation.signs box26397_15_gram134_left 0 0 4 7 (-52354182665582) false = box26397_15_gram135_left := by decide +kernel

private def box26397_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram134_left 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box26397_15_gram135_right : Option (Grid 12) := box26397_15_gram135_rightRows.map Grid.ofRows
private theorem box26397_15_gram135_right_eq : splitChild? row26397Orientation.signs box26397_15_gram134_left 0 0 4 7 (-52354182665582) true = box26397_15_gram135_right := by decide +kernel

private def box26397_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram135_left.bind (run row26397Orientation.signs 2 0xa7849274))).map Grid.toRows)
private def box26397_15_gram136_run0 : Option (Grid 12) := box26397_15_gram136_run0Rows.map Grid.ofRows
private theorem box26397_15_gram136_run0_eq : (box26397_15_gram135_left.bind (run row26397Orientation.signs 2 0xa7849274)) = box26397_15_gram136_run0 := by decide +kernel

private theorem box26397_15_gram136_run : box26397_15_gram135_left.bind (run row26397Orientation.signs 2 0xa7849274) = box26397_15_gram136_run0 :=
  box26397_15_gram136_run0_eq

private def box26397_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram136_run0 0 0 2 4 (-86153949308502) false).map Grid.toRows)
private def box26397_15_gram136_left : Option (Grid 12) := box26397_15_gram136_leftRows.map Grid.ofRows
private theorem box26397_15_gram136_left_eq : splitChild? row26397Orientation.signs box26397_15_gram136_run0 0 0 2 4 (-86153949308502) false = box26397_15_gram136_left := by decide +kernel

private def box26397_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram136_run0 0 0 2 4 (-86153949308502) true).map Grid.toRows)
private def box26397_15_gram136_right : Option (Grid 12) := box26397_15_gram136_rightRows.map Grid.ofRows
private theorem box26397_15_gram136_right_eq : splitChild? row26397Orientation.signs box26397_15_gram136_run0 0 0 2 4 (-86153949308502) true = box26397_15_gram136_right := by decide +kernel

private theorem box26397_15_gram137_run : box26397_15_gram136_left.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram136_left :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram136_left

private def box26397_15_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram136_left 0 0 4 7 (-63593088021572) false).map Grid.toRows)
private def box26397_15_gram137_left : Option (Grid 12) := box26397_15_gram137_leftRows.map Grid.ofRows
private theorem box26397_15_gram137_left_eq : splitChild? row26397Orientation.signs box26397_15_gram136_left 0 0 4 7 (-63593088021572) false = box26397_15_gram137_left := by decide +kernel

private def box26397_15_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram136_left 0 0 4 7 (-63593088021572) true).map Grid.toRows)
private def box26397_15_gram137_right : Option (Grid 12) := box26397_15_gram137_rightRows.map Grid.ofRows
private theorem box26397_15_gram137_right_eq : splitChild? row26397Orientation.signs box26397_15_gram136_left 0 0 4 7 (-63593088021572) true = box26397_15_gram137_right := by decide +kernel

private def box26397_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram137_left.bind (run row26397Orientation.signs 1 0x9274))).map Grid.toRows)
private def box26397_15_gram138_run0 : Option (Grid 12) := box26397_15_gram138_run0Rows.map Grid.ofRows
private theorem box26397_15_gram138_run0_eq : (box26397_15_gram137_left.bind (run row26397Orientation.signs 1 0x9274)) = box26397_15_gram138_run0 := by decide +kernel

private theorem box26397_15_gram138_run : box26397_15_gram137_left.bind (run row26397Orientation.signs 1 0x9274) = box26397_15_gram138_run0 :=
  box26397_15_gram138_run0_eq

private def box26397_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram138_run0 0 0 2 4 (-95533545534319) false).map Grid.toRows)
private def box26397_15_gram138_left : Option (Grid 12) := box26397_15_gram138_leftRows.map Grid.ofRows
private theorem box26397_15_gram138_left_eq : splitChild? row26397Orientation.signs box26397_15_gram138_run0 0 0 2 4 (-95533545534319) false = box26397_15_gram138_left := by decide +kernel

private def box26397_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram138_run0 0 0 2 4 (-95533545534319) true).map Grid.toRows)
private def box26397_15_gram138_right : Option (Grid 12) := box26397_15_gram138_rightRows.map Grid.ofRows
private theorem box26397_15_gram138_right_eq : splitChild? row26397Orientation.signs box26397_15_gram138_run0 0 0 2 4 (-95533545534319) true = box26397_15_gram138_right := by decide +kernel

private theorem box26397_15_gram139_run : box26397_15_gram138_left.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram138_left :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram138_left

private def box26397_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram138_left 0 0 4 7 (-69212540699567) false).map Grid.toRows)
private def box26397_15_gram139_left : Option (Grid 12) := box26397_15_gram139_leftRows.map Grid.ofRows
private theorem box26397_15_gram139_left_eq : splitChild? row26397Orientation.signs box26397_15_gram138_left 0 0 4 7 (-69212540699567) false = box26397_15_gram139_left := by decide +kernel

private def box26397_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram138_left 0 0 4 7 (-69212540699567) true).map Grid.toRows)
private def box26397_15_gram139_right : Option (Grid 12) := box26397_15_gram139_rightRows.map Grid.ofRows
private theorem box26397_15_gram139_right_eq : splitChild? row26397Orientation.signs box26397_15_gram138_left 0 0 4 7 (-69212540699567) true = box26397_15_gram139_right := by decide +kernel

private def box26397_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram139_left.bind (run row26397Orientation.signs 7 0x7420706460929042967492747642))).map Grid.toRows)
private def box26397_15_gram140_run0 : Option (Grid 12) := box26397_15_gram140_run0Rows.map Grid.ofRows
private theorem box26397_15_gram140_run0_eq : (box26397_15_gram139_left.bind (run row26397Orientation.signs 7 0x7420706460929042967492747642)) = box26397_15_gram140_run0 := by decide +kernel

private theorem box26397_15_gram140_run : box26397_15_gram139_left.bind (run row26397Orientation.signs 7 0x7420706460929042967492747642) = box26397_15_gram140_run0 :=
  box26397_15_gram140_run0_eq

def box26397_15_gram140 : Tree 12 := .close 7 0x7420706460929042967492747642
private theorem box26397_15_gram140_checked : box26397_15_gram140.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram139_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram140_run (by decide +kernel)

private def box26397_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram139_right.bind (run row26397Orientation.signs 3 0x907490727042))).map Grid.toRows)
private def box26397_15_gram141_run0 : Option (Grid 12) := box26397_15_gram141_run0Rows.map Grid.ofRows
private theorem box26397_15_gram141_run0_eq : (box26397_15_gram139_right.bind (run row26397Orientation.signs 3 0x907490727042)) = box26397_15_gram141_run0 := by decide +kernel

private theorem box26397_15_gram141_run : box26397_15_gram139_right.bind (run row26397Orientation.signs 3 0x907490727042) = box26397_15_gram141_run0 :=
  box26397_15_gram141_run0_eq

def box26397_15_gram141 : Tree 12 := .close 3 0x907490727042
private theorem box26397_15_gram141_checked : box26397_15_gram141.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram139_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram141_run (by decide +kernel)

def box26397_15_gram139 : Tree 12 := .split 0 0x0 4 7 (-69212540699567) box26397_15_gram140 box26397_15_gram141
private theorem box26397_15_gram139_checked : box26397_15_gram139.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram138_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram139_run box26397_15_gram139_left_eq box26397_15_gram139_right_eq box26397_15_gram140_checked box26397_15_gram141_checked

private def box26397_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram138_right.bind (run row26397Orientation.signs 3 0x907290427042))).map Grid.toRows)
private def box26397_15_gram142_run0 : Option (Grid 12) := box26397_15_gram142_run0Rows.map Grid.ofRows
private theorem box26397_15_gram142_run0_eq : (box26397_15_gram138_right.bind (run row26397Orientation.signs 3 0x907290427042)) = box26397_15_gram142_run0 := by decide +kernel

private theorem box26397_15_gram142_run : box26397_15_gram138_right.bind (run row26397Orientation.signs 3 0x907290427042) = box26397_15_gram142_run0 :=
  box26397_15_gram142_run0_eq

def box26397_15_gram142 : Tree 12 := .close 3 0x907290427042
private theorem box26397_15_gram142_checked : box26397_15_gram142.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram138_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram142_run (by decide +kernel)

def box26397_15_gram138 : Tree 12 := .split 1 0x9274 2 4 (-95533545534319) box26397_15_gram139 box26397_15_gram142
private theorem box26397_15_gram138_checked : box26397_15_gram138.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram137_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram138_run box26397_15_gram138_left_eq box26397_15_gram138_right_eq box26397_15_gram139_checked box26397_15_gram142_checked

private def box26397_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram137_right.bind (run row26397Orientation.signs 29 0x90a550a4a074a054a793a4935093549195419041a49074907390934091409130a487a08780b6b076709460949674b07490746074907276427042))).map Grid.toRows)
private def box26397_15_gram143_run0 : Option (Grid 12) := box26397_15_gram143_run0Rows.map Grid.ofRows
private theorem box26397_15_gram143_run0_eq : (box26397_15_gram137_right.bind (run row26397Orientation.signs 29 0x90a550a4a074a054a793a4935093549195419041a49074907390934091409130a487a08780b6b076709460949674b07490746074907276427042)) = box26397_15_gram143_run0 := by decide +kernel

private theorem box26397_15_gram143_run : box26397_15_gram137_right.bind (run row26397Orientation.signs 29 0x90a550a4a074a054a793a4935093549195419041a49074907390934091409130a487a08780b6b076709460949674b07490746074907276427042) = box26397_15_gram143_run0 :=
  box26397_15_gram143_run0_eq

def box26397_15_gram143 : Tree 12 := .close 29 0x90a550a4a074a054a793a4935093549195419041a49074907390934091409130a487a08780b6b076709460949674b07490746074907276427042
private theorem box26397_15_gram143_checked : box26397_15_gram143.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram137_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram143_run (by decide +kernel)

def box26397_15_gram137 : Tree 12 := .split 0 0x0 4 7 (-63593088021572) box26397_15_gram138 box26397_15_gram143
private theorem box26397_15_gram137_checked : box26397_15_gram137.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram136_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram137_run box26397_15_gram137_left_eq box26397_15_gram137_right_eq box26397_15_gram138_checked box26397_15_gram143_checked

private def box26397_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram136_right.bind (run row26397Orientation.signs 3 0x709490727042))).map Grid.toRows)
private def box26397_15_gram144_run0 : Option (Grid 12) := box26397_15_gram144_run0Rows.map Grid.ofRows
private theorem box26397_15_gram144_run0_eq : (box26397_15_gram136_right.bind (run row26397Orientation.signs 3 0x709490727042)) = box26397_15_gram144_run0 := by decide +kernel

private theorem box26397_15_gram144_run : box26397_15_gram136_right.bind (run row26397Orientation.signs 3 0x709490727042) = box26397_15_gram144_run0 :=
  box26397_15_gram144_run0_eq

def box26397_15_gram144 : Tree 12 := .close 3 0x709490727042
private theorem box26397_15_gram144_checked : box26397_15_gram144.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram136_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram144_run (by decide +kernel)

def box26397_15_gram136 : Tree 12 := .split 2 0xa7849274 2 4 (-86153949308502) box26397_15_gram137 box26397_15_gram144
private theorem box26397_15_gram136_checked : box26397_15_gram136.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram135_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram136_run box26397_15_gram136_left_eq box26397_15_gram136_right_eq box26397_15_gram137_checked box26397_15_gram144_checked

private theorem box26397_15_gram145_run : box26397_15_gram135_right.bind (run row26397Orientation.signs 0 0x0) = box26397_15_gram135_right :=
  run_from_zero row26397Orientation.signs 0 box26397_15_gram135_right

private def box26397_15_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram135_right 0 0 2 4 (-86153949308502) false).map Grid.toRows)
private def box26397_15_gram145_left : Option (Grid 12) := box26397_15_gram145_leftRows.map Grid.ofRows
private theorem box26397_15_gram145_left_eq : splitChild? row26397Orientation.signs box26397_15_gram135_right 0 0 2 4 (-86153949308502) false = box26397_15_gram145_left := by decide +kernel

private def box26397_15_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26397Orientation.signs box26397_15_gram135_right 0 0 2 4 (-86153949308502) true).map Grid.toRows)
private def box26397_15_gram145_right : Option (Grid 12) := box26397_15_gram145_rightRows.map Grid.ofRows
private theorem box26397_15_gram145_right_eq : splitChild? row26397Orientation.signs box26397_15_gram135_right 0 0 2 4 (-86153949308502) true = box26397_15_gram145_right := by decide +kernel

private def box26397_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram145_left.bind (run row26397Orientation.signs 32 0xa142a432a132a2b1a471b271a271a741324071403210a4b871b884b7a287b187a1b5b174ba73b7818471827173417041b340214071b8b1742174b0747340714071307320b4767642714270423240))).map Grid.toRows)
private def box26397_15_gram146_run0 : Option (Grid 12) := box26397_15_gram146_run0Rows.map Grid.ofRows
private theorem box26397_15_gram146_run0_eq : (box26397_15_gram145_left.bind (run row26397Orientation.signs 32 0xa142a432a132a2b1a471b271a271a741324071403210a4b871b884b7a287b187a1b5b174ba73b7818471827173417041b340214071b8b1742174b0747340714071307320b4767642714270423240)) = box26397_15_gram146_run0 := by decide +kernel

private def box26397_15_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram146_run0.bind (run row26397Orientation.signs 7 0xa142a432a132a2b1a471b271a271))).map Grid.toRows)
private def box26397_15_gram146_run32 : Option (Grid 12) := box26397_15_gram146_run32Rows.map Grid.ofRows
private theorem box26397_15_gram146_run32_eq : (box26397_15_gram146_run0.bind (run row26397Orientation.signs 7 0xa142a432a132a2b1a471b271a271)) = box26397_15_gram146_run32 := by decide +kernel

private theorem box26397_15_gram146_run : box26397_15_gram145_left.bind (run row26397Orientation.signs 39 0xa142a432a132a2b1a471b271a271a741324071403210a4b871b884b7a287b187a1b5b174ba73b7818471827173417041b340214071b8b1742174b0747340714071307320b4767642714270423240) = box26397_15_gram146_run32 :=
  run_from_eq row26397Orientation.signs 32 7 0xa142a432a132a2b1a471b271a271a741324071403210a4b871b884b7a287b187a1b5b174ba73b7818471827173417041b340214071b8b1742174b0747340714071307320b4767642714270423240 box26397_15_gram146_run0_eq (box26397_15_gram146_run32_eq)

def box26397_15_gram146 : Tree 12 := .close 39 0xa142a432a132a2b1a471b271a271a741324071403210a4b871b884b7a287b187a1b5b174ba73b7818471827173417041b340214071b8b1742174b0747340714071307320b4767642714270423240
private theorem box26397_15_gram146_checked : box26397_15_gram146.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram145_left = true :=
  Tree.checkToFrom_close_eq box26397_15_gram146_run (by decide +kernel)

private def box26397_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram145_right.bind (run row26397Orientation.signs 7 0x3210324021402130327073407042))).map Grid.toRows)
private def box26397_15_gram147_run0 : Option (Grid 12) := box26397_15_gram147_run0Rows.map Grid.ofRows
private theorem box26397_15_gram147_run0_eq : (box26397_15_gram145_right.bind (run row26397Orientation.signs 7 0x3210324021402130327073407042)) = box26397_15_gram147_run0 := by decide +kernel

private theorem box26397_15_gram147_run : box26397_15_gram145_right.bind (run row26397Orientation.signs 7 0x3210324021402130327073407042) = box26397_15_gram147_run0 :=
  box26397_15_gram147_run0_eq

def box26397_15_gram147 : Tree 12 := .close 7 0x3210324021402130327073407042
private theorem box26397_15_gram147_checked : box26397_15_gram147.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram145_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram147_run (by decide +kernel)

def box26397_15_gram145 : Tree 12 := .split 0 0x0 2 4 (-86153949308502) box26397_15_gram146 box26397_15_gram147
private theorem box26397_15_gram145_checked : box26397_15_gram145.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram135_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram145_run box26397_15_gram145_left_eq box26397_15_gram145_right_eq box26397_15_gram146_checked box26397_15_gram147_checked

def box26397_15_gram135 : Tree 12 := .split 0 0x0 4 7 (-52354182665582) box26397_15_gram136 box26397_15_gram145
private theorem box26397_15_gram135_checked : box26397_15_gram135.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram134_left = true :=
  Tree.checkToFrom_split_eq box26397_15_gram135_run box26397_15_gram135_left_eq box26397_15_gram135_right_eq box26397_15_gram136_checked box26397_15_gram145_checked

private def box26397_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26397_15_gram134_right.bind (run row26397Orientation.signs 27 0xa094a074a453a043907254719241a470a7402140213075a9a0879174a7938073a4535471734170417531327073407140712092747042))).map Grid.toRows)
private def box26397_15_gram148_run0 : Option (Grid 12) := box26397_15_gram148_run0Rows.map Grid.ofRows
private theorem box26397_15_gram148_run0_eq : (box26397_15_gram134_right.bind (run row26397Orientation.signs 27 0xa094a074a453a043907254719241a470a7402140213075a9a0879174a7938073a4535471734170417531327073407140712092747042)) = box26397_15_gram148_run0 := by decide +kernel

private theorem box26397_15_gram148_run : box26397_15_gram134_right.bind (run row26397Orientation.signs 27 0xa094a074a453a043907254719241a470a7402140213075a9a0879174a7938073a4535471734170417531327073407140712092747042) = box26397_15_gram148_run0 :=
  box26397_15_gram148_run0_eq

def box26397_15_gram148 : Tree 12 := .close 27 0xa094a074a453a043907254719241a470a7402140213075a9a0879174a7938073a4535471734170417531327073407140712092747042
private theorem box26397_15_gram148_checked : box26397_15_gram148.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram134_right = true :=
  Tree.checkToFrom_close_eq box26397_15_gram148_run (by decide +kernel)

def box26397_15_gram134 : Tree 12 := .split 0 0x0 2 4 (-67394756856869) box26397_15_gram135 box26397_15_gram148
theorem box26397_15_gram134_checked : box26397_15_gram134.checkToFrom row26397Orientation.signs (fun _ => false) box26397_15_gram114_right = true :=
  Tree.checkToFrom_split_eq box26397_15_gram134_run box26397_15_gram134_left_eq box26397_15_gram134_right_eq box26397_15_gram135_checked box26397_15_gram148_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
