module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27014 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27014_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27014Pattern row27014Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27014_2_start : Option (Grid 12) := box27014_2_startRows.map Grid.ofRows
private theorem box27014_2_start_eq : (some (angleStart row27014Pattern row27014Cuts (204526754952379, 204896190859312))) = box27014_2_start := by decide +kernel

private def box27014_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_start.bind (run row27014Orientation.signs 8 0x92b7b287635261528531502132802150))).map Grid.toRows)
private def box27014_2_gram0_run0 : Option (Grid 12) := box27014_2_gram0_run0Rows.map Grid.ofRows
private theorem box27014_2_gram0_run0_eq : (box27014_2_start.bind (run row27014Orientation.signs 8 0x92b7b287635261528531502132802150)) = box27014_2_gram0_run0 := by decide +kernel

private theorem box27014_2_gram0_run : box27014_2_start.bind (run row27014Orientation.signs 8 0x92b7b287635261528531502132802150) = box27014_2_gram0_run0 :=
  box27014_2_gram0_run0_eq

private def box27014_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram0_run0 0 0 0 6 (110324860391599) false).map Grid.toRows)
private def box27014_2_gram0_left : Option (Grid 12) := box27014_2_gram0_leftRows.map Grid.ofRows
private theorem box27014_2_gram0_left_eq : splitChild? row27014Orientation.signs box27014_2_gram0_run0 0 0 0 6 (110324860391599) false = box27014_2_gram0_left := by decide +kernel

private def box27014_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram0_run0 0 0 0 6 (110324860391599) true).map Grid.toRows)
private def box27014_2_gram0_right : Option (Grid 12) := box27014_2_gram0_rightRows.map Grid.ofRows
private theorem box27014_2_gram0_right_eq : splitChild? row27014Orientation.signs box27014_2_gram0_run0 0 0 0 6 (110324860391599) true = box27014_2_gram0_right := by decide +kernel

private theorem box27014_2_gram1_run : box27014_2_gram0_left.bind (run row27014Orientation.signs 0 0x0) = box27014_2_gram0_left :=
  run_from_zero row27014Orientation.signs 0 box27014_2_gram0_left

private def box27014_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram0_left 0 0 4 6 (-110324860391599) false).map Grid.toRows)
private def box27014_2_gram1_left : Option (Grid 12) := box27014_2_gram1_leftRows.map Grid.ofRows
private theorem box27014_2_gram1_left_eq : splitChild? row27014Orientation.signs box27014_2_gram0_left 0 0 4 6 (-110324860391599) false = box27014_2_gram1_left := by decide +kernel

private def box27014_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram0_left 0 0 4 6 (-110324860391599) true).map Grid.toRows)
private def box27014_2_gram1_right : Option (Grid 12) := box27014_2_gram1_rightRows.map Grid.ofRows
private theorem box27014_2_gram1_right_eq : splitChild? row27014Orientation.signs box27014_2_gram0_left 0 0 4 6 (-110324860391599) true = box27014_2_gram1_right := by decide +kernel

private theorem box27014_2_gram2_run : box27014_2_gram1_left.bind (run row27014Orientation.signs 0 0x0) = box27014_2_gram1_left :=
  run_from_zero row27014Orientation.signs 0 box27014_2_gram1_left

private def box27014_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram1_left 0 0 0 6 (63039195157742) false).map Grid.toRows)
private def box27014_2_gram2_left : Option (Grid 12) := box27014_2_gram2_leftRows.map Grid.ofRows
private theorem box27014_2_gram2_left_eq : splitChild? row27014Orientation.signs box27014_2_gram1_left 0 0 0 6 (63039195157742) false = box27014_2_gram2_left := by decide +kernel

private def box27014_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram1_left 0 0 0 6 (63039195157742) true).map Grid.toRows)
private def box27014_2_gram2_right : Option (Grid 12) := box27014_2_gram2_rightRows.map Grid.ofRows
private theorem box27014_2_gram2_right_eq : splitChild? row27014Orientation.signs box27014_2_gram1_left 0 0 0 6 (63039195157742) true = box27014_2_gram2_right := by decide +kernel

private def box27014_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram2_left.bind (run row27014Orientation.signs 3 0x652050624260))).map Grid.toRows)
private def box27014_2_gram3_run0 : Option (Grid 12) := box27014_2_gram3_run0Rows.map Grid.ofRows
private theorem box27014_2_gram3_run0_eq : (box27014_2_gram2_left.bind (run row27014Orientation.signs 3 0x652050624260)) = box27014_2_gram3_run0 := by decide +kernel

private theorem box27014_2_gram3_run : box27014_2_gram2_left.bind (run row27014Orientation.signs 3 0x652050624260) = box27014_2_gram3_run0 :=
  box27014_2_gram3_run0_eq

private def box27014_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram3_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27014_2_gram3_left : Option (Grid 12) := box27014_2_gram3_leftRows.map Grid.ofRows
private theorem box27014_2_gram3_left_eq : splitChild? row27014Orientation.signs box27014_2_gram3_run0 0 0 4 6 (-157610525625456) false = box27014_2_gram3_left := by decide +kernel

private def box27014_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram3_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27014_2_gram3_right : Option (Grid 12) := box27014_2_gram3_rightRows.map Grid.ofRows
private theorem box27014_2_gram3_right_eq : splitChild? row27014Orientation.signs box27014_2_gram3_run0 0 0 4 6 (-157610525625456) true = box27014_2_gram3_right := by decide +kernel

private def box27014_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram3_left.bind (run row27014Orientation.signs 3 0x936463106140))).map Grid.toRows)
private def box27014_2_gram4_run0 : Option (Grid 12) := box27014_2_gram4_run0Rows.map Grid.ofRows
private theorem box27014_2_gram4_run0_eq : (box27014_2_gram3_left.bind (run row27014Orientation.signs 3 0x936463106140)) = box27014_2_gram4_run0 := by decide +kernel

private theorem box27014_2_gram4_run : box27014_2_gram3_left.bind (run row27014Orientation.signs 3 0x936463106140) = box27014_2_gram4_run0 :=
  box27014_2_gram4_run0_eq

private def box27014_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram4_run0 0 0 0 6 (39396362540814) false).map Grid.toRows)
private def box27014_2_gram4_left : Option (Grid 12) := box27014_2_gram4_leftRows.map Grid.ofRows
private theorem box27014_2_gram4_left_eq : splitChild? row27014Orientation.signs box27014_2_gram4_run0 0 0 0 6 (39396362540814) false = box27014_2_gram4_left := by decide +kernel

private def box27014_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram4_run0 0 0 0 6 (39396362540814) true).map Grid.toRows)
private def box27014_2_gram4_right : Option (Grid 12) := box27014_2_gram4_rightRows.map Grid.ofRows
private theorem box27014_2_gram4_right_eq : splitChild? row27014Orientation.signs box27014_2_gram4_run0 0 0 0 6 (39396362540814) true = box27014_2_gram4_right := by decide +kernel

private def box27014_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram4_left.bind (run row27014Orientation.signs 8 0x60949064908398639062806163406140))).map Grid.toRows)
private def box27014_2_gram5_run0 : Option (Grid 12) := box27014_2_gram5_run0Rows.map Grid.ofRows
private theorem box27014_2_gram5_run0_eq : (box27014_2_gram4_left.bind (run row27014Orientation.signs 8 0x60949064908398639062806163406140)) = box27014_2_gram5_run0 := by decide +kernel

private theorem box27014_2_gram5_run : box27014_2_gram4_left.bind (run row27014Orientation.signs 8 0x60949064908398639062806163406140) = box27014_2_gram5_run0 :=
  box27014_2_gram5_run0_eq

def box27014_2_gram5 : Tree 12 := .close 8 0x60949064908398639062806163406140
private theorem box27014_2_gram5_checked : box27014_2_gram5.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27014_2_gram5_run (by decide +kernel)

private def box27014_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram4_right.bind (run row27014Orientation.signs 32 0x43214260326021602140429660949083986392539062806142313260216063406140609493649253906232606310609492539043906293649253326063406140))).map Grid.toRows)
private def box27014_2_gram6_run0 : Option (Grid 12) := box27014_2_gram6_run0Rows.map Grid.ofRows
private theorem box27014_2_gram6_run0_eq : (box27014_2_gram4_right.bind (run row27014Orientation.signs 32 0x43214260326021602140429660949083986392539062806142313260216063406140609493649253906232606310609492539043906293649253326063406140)) = box27014_2_gram6_run0 := by decide +kernel

private theorem box27014_2_gram6_run : box27014_2_gram4_right.bind (run row27014Orientation.signs 32 0x43214260326021602140429660949083986392539062806142313260216063406140609493649253906232606310609492539043906293649253326063406140) = box27014_2_gram6_run0 :=
  box27014_2_gram6_run0_eq

def box27014_2_gram6 : Tree 12 := .close 32 0x43214260326021602140429660949083986392539062806142313260216063406140609493649253906232606310609492539043906293649253326063406140
private theorem box27014_2_gram6_checked : box27014_2_gram6.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram6_run (by decide +kernel)

def box27014_2_gram4 : Tree 12 := .split 3 0x936463106140 0 6 (39396362540814) box27014_2_gram5 box27014_2_gram6
private theorem box27014_2_gram4_checked : box27014_2_gram4.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box27014_2_gram4_run box27014_2_gram4_left_eq box27014_2_gram4_right_eq box27014_2_gram5_checked box27014_2_gram6_checked

private def box27014_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram3_right.bind (run row27014Orientation.signs 24 0x504250414231216021505240324061405420541032106052504250414231546021603250215061404296614350415460))).map Grid.toRows)
private def box27014_2_gram7_run0 : Option (Grid 12) := box27014_2_gram7_run0Rows.map Grid.ofRows
private theorem box27014_2_gram7_run0_eq : (box27014_2_gram3_right.bind (run row27014Orientation.signs 24 0x504250414231216021505240324061405420541032106052504250414231546021603250215061404296614350415460)) = box27014_2_gram7_run0 := by decide +kernel

private theorem box27014_2_gram7_run : box27014_2_gram3_right.bind (run row27014Orientation.signs 24 0x504250414231216021505240324061405420541032106052504250414231546021603250215061404296614350415460) = box27014_2_gram7_run0 :=
  box27014_2_gram7_run0_eq

def box27014_2_gram7 : Tree 12 := .close 24 0x504250414231216021505240324061405420541032106052504250414231546021603250215061404296614350415460
private theorem box27014_2_gram7_checked : box27014_2_gram7.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram7_run (by decide +kernel)

def box27014_2_gram3 : Tree 12 := .split 3 0x652050624260 4 6 (-157610525625456) box27014_2_gram4 box27014_2_gram7
private theorem box27014_2_gram3_checked : box27014_2_gram3.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box27014_2_gram3_run box27014_2_gram3_left_eq box27014_2_gram3_right_eq box27014_2_gram4_checked box27014_2_gram7_checked

private theorem box27014_2_gram8_run : box27014_2_gram2_right.bind (run row27014Orientation.signs 0 0x0) = box27014_2_gram2_right :=
  run_from_zero row27014Orientation.signs 0 box27014_2_gram2_right

private def box27014_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram2_right 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27014_2_gram8_left : Option (Grid 12) := box27014_2_gram8_leftRows.map Grid.ofRows
private theorem box27014_2_gram8_left_eq : splitChild? row27014Orientation.signs box27014_2_gram2_right 0 0 4 6 (-157610525625456) false = box27014_2_gram8_left := by decide +kernel

private def box27014_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram2_right 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27014_2_gram8_right : Option (Grid 12) := box27014_2_gram8_rightRows.map Grid.ofRows
private theorem box27014_2_gram8_right_eq : splitChild? row27014Orientation.signs box27014_2_gram2_right 0 0 4 6 (-157610525625456) true = box27014_2_gram8_right := by decide +kernel

private def box27014_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram8_left.bind (run row27014Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27014_2_gram9_run0 : Option (Grid 12) := box27014_2_gram9_run0Rows.map Grid.ofRows
private theorem box27014_2_gram9_run0_eq : (box27014_2_gram8_left.bind (run row27014Orientation.signs 1 0x6394)) = box27014_2_gram9_run0 := by decide +kernel

private theorem box27014_2_gram9_run : box27014_2_gram8_left.bind (run row27014Orientation.signs 1 0x6394) = box27014_2_gram9_run0 :=
  box27014_2_gram9_run0_eq

private def box27014_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram9_run0 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27014_2_gram9_left : Option (Grid 12) := box27014_2_gram9_leftRows.map Grid.ofRows
private theorem box27014_2_gram9_left_eq : splitChild? row27014Orientation.signs box27014_2_gram9_run0 0 0 0 6 (86682027774670) false = box27014_2_gram9_left := by decide +kernel

private def box27014_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram9_run0 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27014_2_gram9_right : Option (Grid 12) := box27014_2_gram9_rightRows.map Grid.ofRows
private theorem box27014_2_gram9_right_eq : splitChild? row27014Orientation.signs box27014_2_gram9_run0 0 0 0 6 (86682027774670) true = box27014_2_gram9_right := by decide +kernel

private def box27014_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram9_left.bind (run row27014Orientation.signs 4 0x9043936490626340))).map Grid.toRows)
private def box27014_2_gram10_run0 : Option (Grid 12) := box27014_2_gram10_run0Rows.map Grid.ofRows
private theorem box27014_2_gram10_run0_eq : (box27014_2_gram9_left.bind (run row27014Orientation.signs 4 0x9043936490626340)) = box27014_2_gram10_run0 := by decide +kernel

private theorem box27014_2_gram10_run : box27014_2_gram9_left.bind (run row27014Orientation.signs 4 0x9043936490626340) = box27014_2_gram10_run0 :=
  box27014_2_gram10_run0_eq

private def box27014_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram10_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27014_2_gram10_left : Option (Grid 12) := box27014_2_gram10_leftRows.map Grid.ofRows
private theorem box27014_2_gram10_left_eq : splitChild? row27014Orientation.signs box27014_2_gram10_run0 0 0 4 6 (-181253358242384) false = box27014_2_gram10_left := by decide +kernel

private def box27014_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram10_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27014_2_gram10_right : Option (Grid 12) := box27014_2_gram10_rightRows.map Grid.ofRows
private theorem box27014_2_gram10_right_eq : splitChild? row27014Orientation.signs box27014_2_gram10_run0 0 0 4 6 (-181253358242384) true = box27014_2_gram10_right := by decide +kernel

private def box27014_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram10_left.bind (run row27014Orientation.signs 5 0x90319340914093649064))).map Grid.toRows)
private def box27014_2_gram11_run0 : Option (Grid 12) := box27014_2_gram11_run0Rows.map Grid.ofRows
private theorem box27014_2_gram11_run0_eq : (box27014_2_gram10_left.bind (run row27014Orientation.signs 5 0x90319340914093649064)) = box27014_2_gram11_run0 := by decide +kernel

private theorem box27014_2_gram11_run : box27014_2_gram10_left.bind (run row27014Orientation.signs 5 0x90319340914093649064) = box27014_2_gram11_run0 :=
  box27014_2_gram11_run0_eq

def box27014_2_gram11 : Tree 12 := .close 5 0x90319340914093649064
private theorem box27014_2_gram11_checked : box27014_2_gram11.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box27014_2_gram11_run (by decide +kernel)

private def box27014_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram10_right.bind (run row27014Orientation.signs 4 0x3094936490646340))).map Grid.toRows)
private def box27014_2_gram12_run0 : Option (Grid 12) := box27014_2_gram12_run0Rows.map Grid.ofRows
private theorem box27014_2_gram12_run0_eq : (box27014_2_gram10_right.bind (run row27014Orientation.signs 4 0x3094936490646340)) = box27014_2_gram12_run0 := by decide +kernel

private theorem box27014_2_gram12_run : box27014_2_gram10_right.bind (run row27014Orientation.signs 4 0x3094936490646340) = box27014_2_gram12_run0 :=
  box27014_2_gram12_run0_eq

def box27014_2_gram12 : Tree 12 := .close 4 0x3094936490646340
private theorem box27014_2_gram12_checked : box27014_2_gram12.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram12_run (by decide +kernel)

def box27014_2_gram10 : Tree 12 := .split 4 0x9043936490626340 4 6 (-181253358242384) box27014_2_gram11 box27014_2_gram12
private theorem box27014_2_gram10_checked : box27014_2_gram10.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box27014_2_gram10_run box27014_2_gram10_left_eq box27014_2_gram10_right_eq box27014_2_gram11_checked box27014_2_gram12_checked

private def box27014_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram9_right.bind (run row27014Orientation.signs 4 0x9143936490626340))).map Grid.toRows)
private def box27014_2_gram13_run0 : Option (Grid 12) := box27014_2_gram13_run0Rows.map Grid.ofRows
private theorem box27014_2_gram13_run0_eq : (box27014_2_gram9_right.bind (run row27014Orientation.signs 4 0x9143936490626340)) = box27014_2_gram13_run0 := by decide +kernel

private theorem box27014_2_gram13_run : box27014_2_gram9_right.bind (run row27014Orientation.signs 4 0x9143936490626340) = box27014_2_gram13_run0 :=
  box27014_2_gram13_run0_eq

private def box27014_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram13_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27014_2_gram13_left : Option (Grid 12) := box27014_2_gram13_leftRows.map Grid.ofRows
private theorem box27014_2_gram13_left_eq : splitChild? row27014Orientation.signs box27014_2_gram13_run0 0 0 4 6 (-181253358242384) false = box27014_2_gram13_left := by decide +kernel

private def box27014_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram13_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27014_2_gram13_right : Option (Grid 12) := box27014_2_gram13_rightRows.map Grid.ofRows
private theorem box27014_2_gram13_right_eq : splitChild? row27014Orientation.signs box27014_2_gram13_run0 0 0 4 6 (-181253358242384) true = box27014_2_gram13_right := by decide +kernel

private def box27014_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram13_left.bind (run row27014Orientation.signs 8 0x91409130908698649364906484606340))).map Grid.toRows)
private def box27014_2_gram14_run0 : Option (Grid 12) := box27014_2_gram14_run0Rows.map Grid.ofRows
private theorem box27014_2_gram14_run0_eq : (box27014_2_gram13_left.bind (run row27014Orientation.signs 8 0x91409130908698649364906484606340)) = box27014_2_gram14_run0 := by decide +kernel

private theorem box27014_2_gram14_run : box27014_2_gram13_left.bind (run row27014Orientation.signs 8 0x91409130908698649364906484606340) = box27014_2_gram14_run0 :=
  box27014_2_gram14_run0_eq

def box27014_2_gram14 : Tree 12 := .close 8 0x91409130908698649364906484606340
private theorem box27014_2_gram14_checked : box27014_2_gram14.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box27014_2_gram14_run (by decide +kernel)

private def box27014_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram13_right.bind (run row27014Orientation.signs 4 0x3094936490646340))).map Grid.toRows)
private def box27014_2_gram15_run0 : Option (Grid 12) := box27014_2_gram15_run0Rows.map Grid.ofRows
private theorem box27014_2_gram15_run0_eq : (box27014_2_gram13_right.bind (run row27014Orientation.signs 4 0x3094936490646340)) = box27014_2_gram15_run0 := by decide +kernel

private theorem box27014_2_gram15_run : box27014_2_gram13_right.bind (run row27014Orientation.signs 4 0x3094936490646340) = box27014_2_gram15_run0 :=
  box27014_2_gram15_run0_eq

def box27014_2_gram15 : Tree 12 := .close 4 0x3094936490646340
private theorem box27014_2_gram15_checked : box27014_2_gram15.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram15_run (by decide +kernel)

def box27014_2_gram13 : Tree 12 := .split 4 0x9143936490626340 4 6 (-181253358242384) box27014_2_gram14 box27014_2_gram15
private theorem box27014_2_gram13_checked : box27014_2_gram13.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box27014_2_gram13_run box27014_2_gram13_left_eq box27014_2_gram13_right_eq box27014_2_gram14_checked box27014_2_gram15_checked

def box27014_2_gram9 : Tree 12 := .split 1 0x6394 0 6 (86682027774670) box27014_2_gram10 box27014_2_gram13
private theorem box27014_2_gram9_checked : box27014_2_gram9.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box27014_2_gram9_run box27014_2_gram9_left_eq box27014_2_gram9_right_eq box27014_2_gram10_checked box27014_2_gram13_checked

private def box27014_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram8_right.bind (run row27014Orientation.signs 4 0x4296936461436340))).map Grid.toRows)
private def box27014_2_gram16_run0 : Option (Grid 12) := box27014_2_gram16_run0Rows.map Grid.ofRows
private theorem box27014_2_gram16_run0_eq : (box27014_2_gram8_right.bind (run row27014Orientation.signs 4 0x4296936461436340)) = box27014_2_gram16_run0 := by decide +kernel

private theorem box27014_2_gram16_run : box27014_2_gram8_right.bind (run row27014Orientation.signs 4 0x4296936461436340) = box27014_2_gram16_run0 :=
  box27014_2_gram16_run0_eq

private def box27014_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram16_run0 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27014_2_gram16_left : Option (Grid 12) := box27014_2_gram16_leftRows.map Grid.ofRows
private theorem box27014_2_gram16_left_eq : splitChild? row27014Orientation.signs box27014_2_gram16_run0 0 0 0 6 (86682027774670) false = box27014_2_gram16_left := by decide +kernel

private def box27014_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram16_run0 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27014_2_gram16_right : Option (Grid 12) := box27014_2_gram16_rightRows.map Grid.ofRows
private theorem box27014_2_gram16_right_eq : splitChild? row27014Orientation.signs box27014_2_gram16_run0 0 0 0 6 (86682027774670) true = box27014_2_gram16_right := by decide +kernel

private def box27014_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram16_left.bind (run row27014Orientation.signs 9 0x914091309064908398639062806163406140))).map Grid.toRows)
private def box27014_2_gram17_run0 : Option (Grid 12) := box27014_2_gram17_run0Rows.map Grid.ofRows
private theorem box27014_2_gram17_run0_eq : (box27014_2_gram16_left.bind (run row27014Orientation.signs 9 0x914091309064908398639062806163406140)) = box27014_2_gram17_run0 := by decide +kernel

private theorem box27014_2_gram17_run : box27014_2_gram16_left.bind (run row27014Orientation.signs 9 0x914091309064908398639062806163406140) = box27014_2_gram17_run0 :=
  box27014_2_gram17_run0_eq

def box27014_2_gram17 : Tree 12 := .close 9 0x914091309064908398639062806163406140
private theorem box27014_2_gram17_checked : box27014_2_gram17.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box27014_2_gram17_run (by decide +kernel)

private def box27014_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram16_right.bind (run row27014Orientation.signs 4 0x4231426021606140))).map Grid.toRows)
private def box27014_2_gram18_run0 : Option (Grid 12) := box27014_2_gram18_run0Rows.map Grid.ofRows
private theorem box27014_2_gram18_run0_eq : (box27014_2_gram16_right.bind (run row27014Orientation.signs 4 0x4231426021606140)) = box27014_2_gram18_run0 := by decide +kernel

private theorem box27014_2_gram18_run : box27014_2_gram16_right.bind (run row27014Orientation.signs 4 0x4231426021606140) = box27014_2_gram18_run0 :=
  box27014_2_gram18_run0_eq

def box27014_2_gram18 : Tree 12 := .close 4 0x4231426021606140
private theorem box27014_2_gram18_checked : box27014_2_gram18.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram18_run (by decide +kernel)

def box27014_2_gram16 : Tree 12 := .split 4 0x4296936461436340 0 6 (86682027774670) box27014_2_gram17 box27014_2_gram18
private theorem box27014_2_gram16_checked : box27014_2_gram16.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box27014_2_gram16_run box27014_2_gram16_left_eq box27014_2_gram16_right_eq box27014_2_gram17_checked box27014_2_gram18_checked

def box27014_2_gram8 : Tree 12 := .split 0 0x0 4 6 (-157610525625456) box27014_2_gram9 box27014_2_gram16
private theorem box27014_2_gram8_checked : box27014_2_gram8.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box27014_2_gram8_run box27014_2_gram8_left_eq box27014_2_gram8_right_eq box27014_2_gram9_checked box27014_2_gram16_checked

def box27014_2_gram2 : Tree 12 := .split 0 0x0 0 6 (63039195157742) box27014_2_gram3 box27014_2_gram8
private theorem box27014_2_gram2_checked : box27014_2_gram2.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box27014_2_gram2_run box27014_2_gram2_left_eq box27014_2_gram2_right_eq box27014_2_gram3_checked box27014_2_gram8_checked

private theorem box27014_2_gram19_run : box27014_2_gram1_right.bind (run row27014Orientation.signs 0 0x0) = box27014_2_gram1_right :=
  run_from_zero row27014Orientation.signs 0 box27014_2_gram1_right

private def box27014_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram1_right 0 0 0 6 (63039195157742) false).map Grid.toRows)
private def box27014_2_gram19_left : Option (Grid 12) := box27014_2_gram19_leftRows.map Grid.ofRows
private theorem box27014_2_gram19_left_eq : splitChild? row27014Orientation.signs box27014_2_gram1_right 0 0 0 6 (63039195157742) false = box27014_2_gram19_left := by decide +kernel

private def box27014_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram1_right 0 0 0 6 (63039195157742) true).map Grid.toRows)
private def box27014_2_gram19_right : Option (Grid 12) := box27014_2_gram19_rightRows.map Grid.ofRows
private theorem box27014_2_gram19_right_eq : splitChild? row27014Orientation.signs box27014_2_gram1_right 0 0 0 6 (63039195157742) true = box27014_2_gram19_right := by decide +kernel

private def box27014_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram19_left.bind (run row27014Orientation.signs 32 0xa265a253a382a8528532a8213250654052406520421085a64296a386a265a1655041423154604260216064506350325021506540614065206143605250415460654063406520))).map Grid.toRows)
private def box27014_2_gram20_run0 : Option (Grid 12) := box27014_2_gram20_run0Rows.map Grid.ofRows
private theorem box27014_2_gram20_run0_eq : (box27014_2_gram19_left.bind (run row27014Orientation.signs 32 0xa265a253a382a8528532a8213250654052406520421085a64296a386a265a1655041423154604260216064506350325021506540614065206143605250415460654063406520)) = box27014_2_gram20_run0 := by decide +kernel

private def box27014_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram20_run0.bind (run row27014Orientation.signs 3 0xa265a253a382))).map Grid.toRows)
private def box27014_2_gram20_run32 : Option (Grid 12) := box27014_2_gram20_run32Rows.map Grid.ofRows
private theorem box27014_2_gram20_run32_eq : (box27014_2_gram20_run0.bind (run row27014Orientation.signs 3 0xa265a253a382)) = box27014_2_gram20_run32 := by decide +kernel

private theorem box27014_2_gram20_run : box27014_2_gram19_left.bind (run row27014Orientation.signs 35 0xa265a253a382a8528532a8213250654052406520421085a64296a386a265a1655041423154604260216064506350325021506540614065206143605250415460654063406520) = box27014_2_gram20_run32 :=
  run_from_eq row27014Orientation.signs 32 3 0xa265a253a382a8528532a8213250654052406520421085a64296a386a265a1655041423154604260216064506350325021506540614065206143605250415460654063406520 box27014_2_gram20_run0_eq (box27014_2_gram20_run32_eq)

def box27014_2_gram20 : Tree 12 := .close 35 0xa265a253a382a8528532a8213250654052406520421085a64296a386a265a1655041423154604260216064506350325021506540614065206143605250415460654063406520
private theorem box27014_2_gram20_checked : box27014_2_gram20.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box27014_2_gram20_run (by decide +kernel)

private def box27014_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram19_right.bind (run row27014Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27014_2_gram21_run0 : Option (Grid 12) := box27014_2_gram21_run0Rows.map Grid.ofRows
private theorem box27014_2_gram21_run0_eq : (box27014_2_gram19_right.bind (run row27014Orientation.signs 2 0x61436340)) = box27014_2_gram21_run0 := by decide +kernel

private theorem box27014_2_gram21_run : box27014_2_gram19_right.bind (run row27014Orientation.signs 2 0x61436340) = box27014_2_gram21_run0 :=
  box27014_2_gram21_run0_eq

private def box27014_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram21_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27014_2_gram21_left : Option (Grid 12) := box27014_2_gram21_leftRows.map Grid.ofRows
private theorem box27014_2_gram21_left_eq : splitChild? row27014Orientation.signs box27014_2_gram21_run0 0 0 4 6 (-63039195157743) false = box27014_2_gram21_left := by decide +kernel

private def box27014_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram21_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27014_2_gram21_right : Option (Grid 12) := box27014_2_gram21_rightRows.map Grid.ofRows
private theorem box27014_2_gram21_right_eq : splitChild? row27014Orientation.signs box27014_2_gram21_run0 0 0 4 6 (-63039195157743) true = box27014_2_gram21_right := by decide +kernel

private def box27014_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram21_left.bind (run row27014Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27014_2_gram22_run0 : Option (Grid 12) := box27014_2_gram22_run0Rows.map Grid.ofRows
private theorem box27014_2_gram22_run0_eq : (box27014_2_gram21_left.bind (run row27014Orientation.signs 1 0x4296)) = box27014_2_gram22_run0 := by decide +kernel

private theorem box27014_2_gram22_run : box27014_2_gram21_left.bind (run row27014Orientation.signs 1 0x4296) = box27014_2_gram22_run0 :=
  box27014_2_gram22_run0_eq

private def box27014_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram22_run0 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27014_2_gram22_left : Option (Grid 12) := box27014_2_gram22_leftRows.map Grid.ofRows
private theorem box27014_2_gram22_left_eq : splitChild? row27014Orientation.signs box27014_2_gram22_run0 0 0 0 6 (86682027774670) false = box27014_2_gram22_left := by decide +kernel

private def box27014_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram22_run0 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27014_2_gram22_right : Option (Grid 12) := box27014_2_gram22_rightRows.map Grid.ofRows
private theorem box27014_2_gram22_right_eq : splitChild? row27014Orientation.signs box27014_2_gram22_run0 0 0 0 6 (86682027774670) true = box27014_2_gram22_right := by decide +kernel

private def box27014_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram22_left.bind (run row27014Orientation.signs 8 0x40214260214042302130321021606140))).map Grid.toRows)
private def box27014_2_gram23_run0 : Option (Grid 12) := box27014_2_gram23_run0Rows.map Grid.ofRows
private theorem box27014_2_gram23_run0_eq : (box27014_2_gram22_left.bind (run row27014Orientation.signs 8 0x40214260214042302130321021606140)) = box27014_2_gram23_run0 := by decide +kernel

private theorem box27014_2_gram23_run : box27014_2_gram22_left.bind (run row27014Orientation.signs 8 0x40214260214042302130321021606140) = box27014_2_gram23_run0 :=
  box27014_2_gram23_run0_eq

def box27014_2_gram23 : Tree 12 := .close 8 0x40214260214042302130321021606140
private theorem box27014_2_gram23_checked : box27014_2_gram23.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box27014_2_gram23_run (by decide +kernel)

private def box27014_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram22_right.bind (run row27014Orientation.signs 5 0x20414231426021606140))).map Grid.toRows)
private def box27014_2_gram24_run0 : Option (Grid 12) := box27014_2_gram24_run0Rows.map Grid.ofRows
private theorem box27014_2_gram24_run0_eq : (box27014_2_gram22_right.bind (run row27014Orientation.signs 5 0x20414231426021606140)) = box27014_2_gram24_run0 := by decide +kernel

private theorem box27014_2_gram24_run : box27014_2_gram22_right.bind (run row27014Orientation.signs 5 0x20414231426021606140) = box27014_2_gram24_run0 :=
  box27014_2_gram24_run0_eq

def box27014_2_gram24 : Tree 12 := .close 5 0x20414231426021606140
private theorem box27014_2_gram24_checked : box27014_2_gram24.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram24_run (by decide +kernel)

def box27014_2_gram22 : Tree 12 := .split 1 0x4296 0 6 (86682027774670) box27014_2_gram23 box27014_2_gram24
private theorem box27014_2_gram22_checked : box27014_2_gram22.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box27014_2_gram22_run box27014_2_gram22_left_eq box27014_2_gram22_right_eq box27014_2_gram23_checked box27014_2_gram24_checked

private def box27014_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram21_right.bind (run row27014Orientation.signs 32 0x9341934091409310914390629341903193109253914395629062928193416540321052a69143934190415041546065402130321091439341504154606540914365329341502154602130321093649164216063406140))).map Grid.toRows)
private def box27014_2_gram25_run0 : Option (Grid 12) := box27014_2_gram25_run0Rows.map Grid.ofRows
private theorem box27014_2_gram25_run0_eq : (box27014_2_gram21_right.bind (run row27014Orientation.signs 32 0x9341934091409310914390629341903193109253914395629062928193416540321052a69143934190415041546065402130321091439341504154606540914365329341502154602130321093649164216063406140)) = box27014_2_gram25_run0 := by decide +kernel

private def box27014_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram25_run0.bind (run row27014Orientation.signs 11 0x93419340914093109143906293419031931092539143))).map Grid.toRows)
private def box27014_2_gram25_run32 : Option (Grid 12) := box27014_2_gram25_run32Rows.map Grid.ofRows
private theorem box27014_2_gram25_run32_eq : (box27014_2_gram25_run0.bind (run row27014Orientation.signs 11 0x93419340914093109143906293419031931092539143)) = box27014_2_gram25_run32 := by decide +kernel

private theorem box27014_2_gram25_run : box27014_2_gram21_right.bind (run row27014Orientation.signs 43 0x9341934091409310914390629341903193109253914395629062928193416540321052a69143934190415041546065402130321091439341504154606540914365329341502154602130321093649164216063406140) = box27014_2_gram25_run32 :=
  run_from_eq row27014Orientation.signs 32 11 0x9341934091409310914390629341903193109253914395629062928193416540321052a69143934190415041546065402130321091439341504154606540914365329341502154602130321093649164216063406140 box27014_2_gram25_run0_eq (box27014_2_gram25_run32_eq)

def box27014_2_gram25 : Tree 12 := .close 43 0x9341934091409310914390629341903193109253914395629062928193416540321052a69143934190415041546065402130321091439341504154606540914365329341502154602130321093649164216063406140
private theorem box27014_2_gram25_checked : box27014_2_gram25.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram25_run (by decide +kernel)

def box27014_2_gram21 : Tree 12 := .split 2 0x61436340 4 6 (-63039195157743) box27014_2_gram22 box27014_2_gram25
private theorem box27014_2_gram21_checked : box27014_2_gram21.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box27014_2_gram21_run box27014_2_gram21_left_eq box27014_2_gram21_right_eq box27014_2_gram22_checked box27014_2_gram25_checked

def box27014_2_gram19 : Tree 12 := .split 0 0x0 0 6 (63039195157742) box27014_2_gram20 box27014_2_gram21
private theorem box27014_2_gram19_checked : box27014_2_gram19.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box27014_2_gram19_run box27014_2_gram19_left_eq box27014_2_gram19_right_eq box27014_2_gram20_checked box27014_2_gram21_checked

def box27014_2_gram1 : Tree 12 := .split 0 0x0 4 6 (-110324860391599) box27014_2_gram2 box27014_2_gram19
private theorem box27014_2_gram1_checked : box27014_2_gram1.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27014_2_gram1_run box27014_2_gram1_left_eq box27014_2_gram1_right_eq box27014_2_gram2_checked box27014_2_gram19_checked

private def box27014_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram0_right.bind (run row27014Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27014_2_gram26_run0 : Option (Grid 12) := box27014_2_gram26_run0Rows.map Grid.ofRows
private theorem box27014_2_gram26_run0_eq : (box27014_2_gram0_right.bind (run row27014Orientation.signs 1 0x6120)) = box27014_2_gram26_run0 := by decide +kernel

private theorem box27014_2_gram26_run : box27014_2_gram0_right.bind (run row27014Orientation.signs 1 0x6120) = box27014_2_gram26_run0 :=
  box27014_2_gram26_run0_eq

private def box27014_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram26_run0 0 0 4 6 (-110324860391599) false).map Grid.toRows)
private def box27014_2_gram26_left : Option (Grid 12) := box27014_2_gram26_leftRows.map Grid.ofRows
private theorem box27014_2_gram26_left_eq : splitChild? row27014Orientation.signs box27014_2_gram26_run0 0 0 4 6 (-110324860391599) false = box27014_2_gram26_left := by decide +kernel

private def box27014_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram26_run0 0 0 4 6 (-110324860391599) true).map Grid.toRows)
private def box27014_2_gram26_right : Option (Grid 12) := box27014_2_gram26_rightRows.map Grid.ofRows
private theorem box27014_2_gram26_right_eq : splitChild? row27014Orientation.signs box27014_2_gram26_run0 0 0 4 6 (-110324860391599) true = box27014_2_gram26_right := by decide +kernel

private theorem box27014_2_gram27_run : box27014_2_gram26_left.bind (run row27014Orientation.signs 0 0x0) = box27014_2_gram26_left :=
  run_from_zero row27014Orientation.signs 0 box27014_2_gram26_left

private def box27014_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram26_left 0 0 0 6 (157610525625455) false).map Grid.toRows)
private def box27014_2_gram27_left : Option (Grid 12) := box27014_2_gram27_leftRows.map Grid.ofRows
private theorem box27014_2_gram27_left_eq : splitChild? row27014Orientation.signs box27014_2_gram26_left 0 0 0 6 (157610525625455) false = box27014_2_gram27_left := by decide +kernel

private def box27014_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram26_left 0 0 0 6 (157610525625455) true).map Grid.toRows)
private def box27014_2_gram27_right : Option (Grid 12) := box27014_2_gram27_rightRows.map Grid.ofRows
private theorem box27014_2_gram27_right_eq : splitChild? row27014Orientation.signs box27014_2_gram26_left 0 0 0 6 (157610525625455) true = box27014_2_gram27_right := by decide +kernel

private theorem box27014_2_gram28_run : box27014_2_gram27_left.bind (run row27014Orientation.signs 0 0x0) = box27014_2_gram27_left :=
  run_from_zero row27014Orientation.signs 0 box27014_2_gram27_left

private def box27014_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram27_left 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27014_2_gram28_left : Option (Grid 12) := box27014_2_gram28_leftRows.map Grid.ofRows
private theorem box27014_2_gram28_left_eq : splitChild? row27014Orientation.signs box27014_2_gram27_left 0 0 4 6 (-157610525625456) false = box27014_2_gram28_left := by decide +kernel

private def box27014_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram27_left 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27014_2_gram28_right : Option (Grid 12) := box27014_2_gram28_rightRows.map Grid.ofRows
private theorem box27014_2_gram28_right_eq : splitChild? row27014Orientation.signs box27014_2_gram27_left 0 0 4 6 (-157610525625456) true = box27014_2_gram28_right := by decide +kernel

private def box27014_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram28_left.bind (run row27014Orientation.signs 2 0x42966394))).map Grid.toRows)
private def box27014_2_gram29_run0 : Option (Grid 12) := box27014_2_gram29_run0Rows.map Grid.ofRows
private theorem box27014_2_gram29_run0_eq : (box27014_2_gram28_left.bind (run row27014Orientation.signs 2 0x42966394)) = box27014_2_gram29_run0 := by decide +kernel

private theorem box27014_2_gram29_run : box27014_2_gram28_left.bind (run row27014Orientation.signs 2 0x42966394) = box27014_2_gram29_run0 :=
  box27014_2_gram29_run0_eq

private def box27014_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram29_run0 0 0 0 6 (133967693008527) false).map Grid.toRows)
private def box27014_2_gram29_left : Option (Grid 12) := box27014_2_gram29_leftRows.map Grid.ofRows
private theorem box27014_2_gram29_left_eq : splitChild? row27014Orientation.signs box27014_2_gram29_run0 0 0 0 6 (133967693008527) false = box27014_2_gram29_left := by decide +kernel

private def box27014_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram29_run0 0 0 0 6 (133967693008527) true).map Grid.toRows)
private def box27014_2_gram29_right : Option (Grid 12) := box27014_2_gram29_rightRows.map Grid.ofRows
private theorem box27014_2_gram29_right_eq : splitChild? row27014Orientation.signs box27014_2_gram29_run0 0 0 0 6 (133967693008527) true = box27014_2_gram29_right := by decide +kernel

private def box27014_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram29_left.bind (run row27014Orientation.signs 22 0x3240321042969281324121404230321098643241423184212140914342312140321093644231216063406140))).map Grid.toRows)
private def box27014_2_gram30_run0 : Option (Grid 12) := box27014_2_gram30_run0Rows.map Grid.ofRows
private theorem box27014_2_gram30_run0_eq : (box27014_2_gram29_left.bind (run row27014Orientation.signs 22 0x3240321042969281324121404230321098643241423184212140914342312140321093644231216063406140)) = box27014_2_gram30_run0 := by decide +kernel

private theorem box27014_2_gram30_run : box27014_2_gram29_left.bind (run row27014Orientation.signs 22 0x3240321042969281324121404230321098643241423184212140914342312140321093644231216063406140) = box27014_2_gram30_run0 :=
  box27014_2_gram30_run0_eq

def box27014_2_gram30 : Tree 12 := .close 22 0x3240321042969281324121404230321098643241423184212140914342312140321093644231216063406140
private theorem box27014_2_gram30_checked : box27014_2_gram30.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box27014_2_gram30_run (by decide +kernel)

private def box27014_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram29_right.bind (run row27014Orientation.signs 17 0x82408420429692538043428084203210936480438061423184602160634061406120))).map Grid.toRows)
private def box27014_2_gram31_run0 : Option (Grid 12) := box27014_2_gram31_run0Rows.map Grid.ofRows
private theorem box27014_2_gram31_run0_eq : (box27014_2_gram29_right.bind (run row27014Orientation.signs 17 0x82408420429692538043428084203210936480438061423184602160634061406120)) = box27014_2_gram31_run0 := by decide +kernel

private theorem box27014_2_gram31_run : box27014_2_gram29_right.bind (run row27014Orientation.signs 17 0x82408420429692538043428084203210936480438061423184602160634061406120) = box27014_2_gram31_run0 :=
  box27014_2_gram31_run0_eq

def box27014_2_gram31 : Tree 12 := .close 17 0x82408420429692538043428084203210936480438061423184602160634061406120
private theorem box27014_2_gram31_checked : box27014_2_gram31.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram31_run (by decide +kernel)

def box27014_2_gram29 : Tree 12 := .split 2 0x42966394 0 6 (133967693008527) box27014_2_gram30 box27014_2_gram31
private theorem box27014_2_gram29_checked : box27014_2_gram29.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box27014_2_gram29_run box27014_2_gram29_left_eq box27014_2_gram29_right_eq box27014_2_gram30_checked box27014_2_gram31_checked

private def box27014_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram28_right.bind (run row27014Orientation.signs 6 0x906292539143904393646340))).map Grid.toRows)
private def box27014_2_gram32_run0 : Option (Grid 12) := box27014_2_gram32_run0Rows.map Grid.ofRows
private theorem box27014_2_gram32_run0_eq : (box27014_2_gram28_right.bind (run row27014Orientation.signs 6 0x906292539143904393646340)) = box27014_2_gram32_run0 := by decide +kernel

private theorem box27014_2_gram32_run : box27014_2_gram28_right.bind (run row27014Orientation.signs 6 0x906292539143904393646340) = box27014_2_gram32_run0 :=
  box27014_2_gram32_run0_eq

private def box27014_2_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram32_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27014_2_gram32_left : Option (Grid 12) := box27014_2_gram32_leftRows.map Grid.ofRows
private theorem box27014_2_gram32_left_eq : splitChild? row27014Orientation.signs box27014_2_gram32_run0 0 0 4 6 (-133967693008528) false = box27014_2_gram32_left := by decide +kernel

private def box27014_2_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram32_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27014_2_gram32_right : Option (Grid 12) := box27014_2_gram32_rightRows.map Grid.ofRows
private theorem box27014_2_gram32_right_eq : splitChild? row27014Orientation.signs box27014_2_gram32_run0 0 0 4 6 (-133967693008528) true = box27014_2_gram32_right := by decide +kernel

private def box27014_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram32_left.bind (run row27014Orientation.signs 5 0x31909340914093649064))).map Grid.toRows)
private def box27014_2_gram33_run0 : Option (Grid 12) := box27014_2_gram33_run0Rows.map Grid.ofRows
private theorem box27014_2_gram33_run0_eq : (box27014_2_gram32_left.bind (run row27014Orientation.signs 5 0x31909340914093649064)) = box27014_2_gram33_run0 := by decide +kernel

private theorem box27014_2_gram33_run : box27014_2_gram32_left.bind (run row27014Orientation.signs 5 0x31909340914093649064) = box27014_2_gram33_run0 :=
  box27014_2_gram33_run0_eq

def box27014_2_gram33 : Tree 12 := .close 5 0x31909340914093649064
private theorem box27014_2_gram33_checked : box27014_2_gram33.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram32_left = true :=
  Tree.checkToFrom_close_eq box27014_2_gram33_run (by decide +kernel)

private def box27014_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram32_right.bind (run row27014Orientation.signs 5 0x94309310936490646340))).map Grid.toRows)
private def box27014_2_gram34_run0 : Option (Grid 12) := box27014_2_gram34_run0Rows.map Grid.ofRows
private theorem box27014_2_gram34_run0_eq : (box27014_2_gram32_right.bind (run row27014Orientation.signs 5 0x94309310936490646340)) = box27014_2_gram34_run0 := by decide +kernel

private theorem box27014_2_gram34_run : box27014_2_gram32_right.bind (run row27014Orientation.signs 5 0x94309310936490646340) = box27014_2_gram34_run0 :=
  box27014_2_gram34_run0_eq

def box27014_2_gram34 : Tree 12 := .close 5 0x94309310936490646340
private theorem box27014_2_gram34_checked : box27014_2_gram34.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram32_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram34_run (by decide +kernel)

def box27014_2_gram32 : Tree 12 := .split 6 0x906292539143904393646340 4 6 (-133967693008528) box27014_2_gram33 box27014_2_gram34
private theorem box27014_2_gram32_checked : box27014_2_gram32.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram28_right = true :=
  Tree.checkToFrom_split_eq box27014_2_gram32_run box27014_2_gram32_left_eq box27014_2_gram32_right_eq box27014_2_gram33_checked box27014_2_gram34_checked

def box27014_2_gram28 : Tree 12 := .split 0 0x0 4 6 (-157610525625456) box27014_2_gram29 box27014_2_gram32
private theorem box27014_2_gram28_checked : box27014_2_gram28.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box27014_2_gram28_run box27014_2_gram28_left_eq box27014_2_gram28_right_eq box27014_2_gram29_checked box27014_2_gram32_checked

private def box27014_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram27_right.bind (run row27014Orientation.signs 6 0x423142103210218090628062))).map Grid.toRows)
private def box27014_2_gram35_run0 : Option (Grid 12) := box27014_2_gram35_run0Rows.map Grid.ofRows
private theorem box27014_2_gram35_run0_eq : (box27014_2_gram27_right.bind (run row27014Orientation.signs 6 0x423142103210218090628062)) = box27014_2_gram35_run0 := by decide +kernel

private theorem box27014_2_gram35_run : box27014_2_gram27_right.bind (run row27014Orientation.signs 6 0x423142103210218090628062) = box27014_2_gram35_run0 :=
  box27014_2_gram35_run0_eq

private def box27014_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram35_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27014_2_gram35_left : Option (Grid 12) := box27014_2_gram35_leftRows.map Grid.ofRows
private theorem box27014_2_gram35_left_eq : splitChild? row27014Orientation.signs box27014_2_gram35_run0 0 0 4 6 (-157610525625456) false = box27014_2_gram35_left := by decide +kernel

private def box27014_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram35_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27014_2_gram35_right : Option (Grid 12) := box27014_2_gram35_rightRows.map Grid.ofRows
private theorem box27014_2_gram35_right_eq : splitChild? row27014Orientation.signs box27014_2_gram35_run0 0 0 4 6 (-157610525625456) true = box27014_2_gram35_right := by decide +kernel

private def box27014_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram35_left.bind (run row27014Orientation.signs 11 0x31949182928021808240429690869864814380438460))).map Grid.toRows)
private def box27014_2_gram36_run0 : Option (Grid 12) := box27014_2_gram36_run0Rows.map Grid.ofRows
private theorem box27014_2_gram36_run0_eq : (box27014_2_gram35_left.bind (run row27014Orientation.signs 11 0x31949182928021808240429690869864814380438460)) = box27014_2_gram36_run0 := by decide +kernel

private theorem box27014_2_gram36_run : box27014_2_gram35_left.bind (run row27014Orientation.signs 11 0x31949182928021808240429690869864814380438460) = box27014_2_gram36_run0 :=
  box27014_2_gram36_run0_eq

def box27014_2_gram36 : Tree 12 := .close 11 0x31949182928021808240429690869864814380438460
private theorem box27014_2_gram36_checked : box27014_2_gram36.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box27014_2_gram36_run (by decide +kernel)

private def box27014_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram35_right.bind (run row27014Orientation.signs 3 0x824084204296))).map Grid.toRows)
private def box27014_2_gram37_run0 : Option (Grid 12) := box27014_2_gram37_run0Rows.map Grid.ofRows
private theorem box27014_2_gram37_run0_eq : (box27014_2_gram35_right.bind (run row27014Orientation.signs 3 0x824084204296)) = box27014_2_gram37_run0 := by decide +kernel

private theorem box27014_2_gram37_run : box27014_2_gram35_right.bind (run row27014Orientation.signs 3 0x824084204296) = box27014_2_gram37_run0 :=
  box27014_2_gram37_run0_eq

def box27014_2_gram37 : Tree 12 := .close 3 0x824084204296
private theorem box27014_2_gram37_checked : box27014_2_gram37.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram37_run (by decide +kernel)

def box27014_2_gram35 : Tree 12 := .split 6 0x423142103210218090628062 4 6 (-157610525625456) box27014_2_gram36 box27014_2_gram37
private theorem box27014_2_gram35_checked : box27014_2_gram35.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box27014_2_gram35_run box27014_2_gram35_left_eq box27014_2_gram35_right_eq box27014_2_gram36_checked box27014_2_gram37_checked

def box27014_2_gram27 : Tree 12 := .split 0 0x0 0 6 (157610525625455) box27014_2_gram28 box27014_2_gram35
private theorem box27014_2_gram27_checked : box27014_2_gram27.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box27014_2_gram27_run box27014_2_gram27_left_eq box27014_2_gram27_right_eq box27014_2_gram28_checked box27014_2_gram35_checked

private theorem box27014_2_gram38_run : box27014_2_gram26_right.bind (run row27014Orientation.signs 0 0x0) = box27014_2_gram26_right :=
  run_from_zero row27014Orientation.signs 0 box27014_2_gram26_right

private def box27014_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram26_right 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27014_2_gram38_left : Option (Grid 12) := box27014_2_gram38_leftRows.map Grid.ofRows
private theorem box27014_2_gram38_left_eq : splitChild? row27014Orientation.signs box27014_2_gram26_right 0 0 4 6 (-63039195157743) false = box27014_2_gram38_left := by decide +kernel

private def box27014_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram26_right 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27014_2_gram38_right : Option (Grid 12) := box27014_2_gram38_rightRows.map Grid.ofRows
private theorem box27014_2_gram38_right_eq : splitChild? row27014Orientation.signs box27014_2_gram26_right 0 0 4 6 (-63039195157743) true = box27014_2_gram38_right := by decide +kernel

private def box27014_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram38_left.bind (run row27014Orientation.signs 3 0x614363404296))).map Grid.toRows)
private def box27014_2_gram39_run0 : Option (Grid 12) := box27014_2_gram39_run0Rows.map Grid.ofRows
private theorem box27014_2_gram39_run0_eq : (box27014_2_gram38_left.bind (run row27014Orientation.signs 3 0x614363404296)) = box27014_2_gram39_run0 := by decide +kernel

private theorem box27014_2_gram39_run : box27014_2_gram38_left.bind (run row27014Orientation.signs 3 0x614363404296) = box27014_2_gram39_run0 :=
  box27014_2_gram39_run0_eq

private def box27014_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram39_run0 0 0 0 6 (154524767559402) false).map Grid.toRows)
private def box27014_2_gram39_left : Option (Grid 12) := box27014_2_gram39_leftRows.map Grid.ofRows
private theorem box27014_2_gram39_left_eq : splitChild? row27014Orientation.signs box27014_2_gram39_run0 0 0 0 6 (154524767559402) false = box27014_2_gram39_left := by decide +kernel

private def box27014_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram39_run0 0 0 0 6 (154524767559402) true).map Grid.toRows)
private def box27014_2_gram39_right : Option (Grid 12) := box27014_2_gram39_rightRows.map Grid.ofRows
private theorem box27014_2_gram39_right_eq : splitChild? row27014Orientation.signs box27014_2_gram39_run0 0 0 0 6 (154524767559402) true = box27014_2_gram39_right := by decide +kernel

private def box27014_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram39_left.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_2_gram40_run0 : Option (Grid 12) := box27014_2_gram40_run0Rows.map Grid.ofRows
private theorem box27014_2_gram40_run0_eq : (box27014_2_gram39_left.bind (run row27014Orientation.signs 1 0x9062)) = box27014_2_gram40_run0 := by decide +kernel

private theorem box27014_2_gram40_run : box27014_2_gram39_left.bind (run row27014Orientation.signs 1 0x9062) = box27014_2_gram40_run0 :=
  box27014_2_gram40_run0_eq

private def box27014_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram40_run0 0 0 4 6 (-86682027774671) false).map Grid.toRows)
private def box27014_2_gram40_left : Option (Grid 12) := box27014_2_gram40_leftRows.map Grid.ofRows
private theorem box27014_2_gram40_left_eq : splitChild? row27014Orientation.signs box27014_2_gram40_run0 0 0 4 6 (-86682027774671) false = box27014_2_gram40_left := by decide +kernel

private def box27014_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram40_run0 0 0 4 6 (-86682027774671) true).map Grid.toRows)
private def box27014_2_gram40_right : Option (Grid 12) := box27014_2_gram40_rightRows.map Grid.ofRows
private theorem box27014_2_gram40_right_eq : splitChild? row27014Orientation.signs box27014_2_gram40_run0 0 0 4 6 (-86682027774671) true = box27014_2_gram40_right := by decide +kernel

private def box27014_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram40_left.bind (run row27014Orientation.signs 7 0x3190934091409364916490646140))).map Grid.toRows)
private def box27014_2_gram41_run0 : Option (Grid 12) := box27014_2_gram41_run0Rows.map Grid.ofRows
private theorem box27014_2_gram41_run0_eq : (box27014_2_gram40_left.bind (run row27014Orientation.signs 7 0x3190934091409364916490646140)) = box27014_2_gram41_run0 := by decide +kernel

private theorem box27014_2_gram41_run : box27014_2_gram40_left.bind (run row27014Orientation.signs 7 0x3190934091409364916490646140) = box27014_2_gram41_run0 :=
  box27014_2_gram41_run0_eq

def box27014_2_gram41 : Tree 12 := .close 7 0x3190934091409364916490646140
private theorem box27014_2_gram41_checked : box27014_2_gram41.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box27014_2_gram41_run (by decide +kernel)

private def box27014_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram40_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140))).map Grid.toRows)
private def box27014_2_gram42_run0 : Option (Grid 12) := box27014_2_gram42_run0Rows.map Grid.ofRows
private theorem box27014_2_gram42_run0_eq : (box27014_2_gram40_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140)) = box27014_2_gram42_run0 := by decide +kernel

private theorem box27014_2_gram42_run : box27014_2_gram40_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140) = box27014_2_gram42_run0 :=
  box27014_2_gram42_run0_eq

def box27014_2_gram42 : Tree 12 := .close 6 0x913093109364916490646140
private theorem box27014_2_gram42_checked : box27014_2_gram42.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram42_run (by decide +kernel)

def box27014_2_gram40 : Tree 12 := .split 1 0x9062 4 6 (-86682027774671) box27014_2_gram41 box27014_2_gram42
private theorem box27014_2_gram40_checked : box27014_2_gram40.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box27014_2_gram40_run box27014_2_gram40_left_eq box27014_2_gram40_right_eq box27014_2_gram41_checked box27014_2_gram42_checked

private def box27014_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram39_right.bind (run row27014Orientation.signs 14 0x43213240213042103210429692533241328021804210936480626340))).map Grid.toRows)
private def box27014_2_gram43_run0 : Option (Grid 12) := box27014_2_gram43_run0Rows.map Grid.ofRows
private theorem box27014_2_gram43_run0_eq : (box27014_2_gram39_right.bind (run row27014Orientation.signs 14 0x43213240213042103210429692533241328021804210936480626340)) = box27014_2_gram43_run0 := by decide +kernel

private theorem box27014_2_gram43_run : box27014_2_gram39_right.bind (run row27014Orientation.signs 14 0x43213240213042103210429692533241328021804210936480626340) = box27014_2_gram43_run0 :=
  box27014_2_gram43_run0_eq

def box27014_2_gram43 : Tree 12 := .close 14 0x43213240213042103210429692533241328021804210936480626340
private theorem box27014_2_gram43_checked : box27014_2_gram43.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram43_run (by decide +kernel)

def box27014_2_gram39 : Tree 12 := .split 3 0x614363404296 0 6 (154524767559402) box27014_2_gram40 box27014_2_gram43
private theorem box27014_2_gram39_checked : box27014_2_gram39.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box27014_2_gram39_run box27014_2_gram39_left_eq box27014_2_gram39_right_eq box27014_2_gram40_checked box27014_2_gram43_checked

private def box27014_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram38_right.bind (run row27014Orientation.signs 18 0x91439341914393419143934191439341914393419143a496429693649064614360436340))).map Grid.toRows)
private def box27014_2_gram44_run0 : Option (Grid 12) := box27014_2_gram44_run0Rows.map Grid.ofRows
private theorem box27014_2_gram44_run0_eq : (box27014_2_gram38_right.bind (run row27014Orientation.signs 18 0x91439341914393419143934191439341914393419143a496429693649064614360436340)) = box27014_2_gram44_run0 := by decide +kernel

private theorem box27014_2_gram44_run : box27014_2_gram38_right.bind (run row27014Orientation.signs 18 0x91439341914393419143934191439341914393419143a496429693649064614360436340) = box27014_2_gram44_run0 :=
  box27014_2_gram44_run0_eq

private def box27014_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram44_run0 0 0 0 6 (140879366742153) false).map Grid.toRows)
private def box27014_2_gram44_left : Option (Grid 12) := box27014_2_gram44_leftRows.map Grid.ofRows
private theorem box27014_2_gram44_left_eq : splitChild? row27014Orientation.signs box27014_2_gram44_run0 0 0 0 6 (140879366742153) false = box27014_2_gram44_left := by decide +kernel

private def box27014_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_2_gram44_run0 0 0 0 6 (140879366742153) true).map Grid.toRows)
private def box27014_2_gram44_right : Option (Grid 12) := box27014_2_gram44_rightRows.map Grid.ofRows
private theorem box27014_2_gram44_right_eq : splitChild? row27014Orientation.signs box27014_2_gram44_run0 0 0 0 6 (140879366742153) true = box27014_2_gram44_right := by decide +kernel

private def box27014_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram44_left.bind (run row27014Orientation.signs 22 0x9043906293419140931092769062764292819031426091404230213032109062768192819861903121606140))).map Grid.toRows)
private def box27014_2_gram45_run0 : Option (Grid 12) := box27014_2_gram45_run0Rows.map Grid.ofRows
private theorem box27014_2_gram45_run0_eq : (box27014_2_gram44_left.bind (run row27014Orientation.signs 22 0x9043906293419140931092769062764292819031426091404230213032109062768192819861903121606140)) = box27014_2_gram45_run0 := by decide +kernel

private theorem box27014_2_gram45_run : box27014_2_gram44_left.bind (run row27014Orientation.signs 22 0x9043906293419140931092769062764292819031426091404230213032109062768192819861903121606140) = box27014_2_gram45_run0 :=
  box27014_2_gram45_run0_eq

def box27014_2_gram45 : Tree 12 := .close 22 0x9043906293419140931092769062764292819031426091404230213032109062768192819861903121606140
private theorem box27014_2_gram45_checked : box27014_2_gram45.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram44_left = true :=
  Tree.checkToFrom_close_eq box27014_2_gram45_run (by decide +kernel)

private def box27014_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_2_gram44_right.bind (run row27014Orientation.signs 16 0xa094a06490629281a061a45190312180a460a160546380636143a06263406140))).map Grid.toRows)
private def box27014_2_gram46_run0 : Option (Grid 12) := box27014_2_gram46_run0Rows.map Grid.ofRows
private theorem box27014_2_gram46_run0_eq : (box27014_2_gram44_right.bind (run row27014Orientation.signs 16 0xa094a06490629281a061a45190312180a460a160546380636143a06263406140)) = box27014_2_gram46_run0 := by decide +kernel

private theorem box27014_2_gram46_run : box27014_2_gram44_right.bind (run row27014Orientation.signs 16 0xa094a06490629281a061a45190312180a460a160546380636143a06263406140) = box27014_2_gram46_run0 :=
  box27014_2_gram46_run0_eq

def box27014_2_gram46 : Tree 12 := .close 16 0xa094a06490629281a061a45190312180a460a160546380636143a06263406140
private theorem box27014_2_gram46_checked : box27014_2_gram46.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram44_right = true :=
  Tree.checkToFrom_close_eq box27014_2_gram46_run (by decide +kernel)

def box27014_2_gram44 : Tree 12 := .split 18 0x91439341914393419143934191439341914393419143a496429693649064614360436340 0 6 (140879366742153) box27014_2_gram45 box27014_2_gram46
private theorem box27014_2_gram44_checked : box27014_2_gram44.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box27014_2_gram44_run box27014_2_gram44_left_eq box27014_2_gram44_right_eq box27014_2_gram45_checked box27014_2_gram46_checked

def box27014_2_gram38 : Tree 12 := .split 0 0x0 4 6 (-63039195157743) box27014_2_gram39 box27014_2_gram44
private theorem box27014_2_gram38_checked : box27014_2_gram38.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box27014_2_gram38_run box27014_2_gram38_left_eq box27014_2_gram38_right_eq box27014_2_gram39_checked box27014_2_gram44_checked

def box27014_2_gram26 : Tree 12 := .split 1 0x6120 4 6 (-110324860391599) box27014_2_gram27 box27014_2_gram38
private theorem box27014_2_gram26_checked : box27014_2_gram26.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27014_2_gram26_run box27014_2_gram26_left_eq box27014_2_gram26_right_eq box27014_2_gram27_checked box27014_2_gram38_checked

def box27014_2_gram0 : Tree 12 := .split 8 0x92b7b287635261528531502132802150 0 6 (110324860391599) box27014_2_gram1 box27014_2_gram26
private theorem box27014_2_gram0_checked : box27014_2_gram0.checkToFrom row27014Orientation.signs (fun _ => false) box27014_2_start = true :=
  Tree.checkToFrom_split_eq box27014_2_gram0_run box27014_2_gram0_left_eq box27014_2_gram0_right_eq box27014_2_gram1_checked box27014_2_gram26_checked

def box27014_2 : CoherenceTree 12 := .box box27014_2_gram0

theorem box27014_2_checked : box27014_2.withAngles row27014Pattern row27014Orientation.signs row27014Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27014Pattern) (s := row27014Orientation.signs) (cuts := row27014Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27014_2_gram0)
    box27014_2_start_eq box27014_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
