module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box15.Bounds

/-! # Gram checks for row 17606 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17606_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram16_left.bind (run row17606Orientation.signs 7 0x4031431040314310403143104051))).map Grid.toRows)
private def box17606_15_gram17_run0 : Option (Grid 12) := box17606_15_gram17_run0Rows.map Grid.ofRows
private theorem box17606_15_gram17_run0_eq : (box17606_15_gram16_left.bind (run row17606Orientation.signs 7 0x4031431040314310403143104051)) = box17606_15_gram17_run0 := by decide +kernel

private theorem box17606_15_gram17_run : box17606_15_gram16_left.bind (run row17606Orientation.signs 7 0x4031431040314310403143104051) = box17606_15_gram17_run0 :=
  box17606_15_gram17_run0_eq

private def box17606_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram17_run0 0 0 1 5 (77740127095028) false).map Grid.toRows)
private def box17606_15_gram17_left : Option (Grid 12) := box17606_15_gram17_leftRows.map Grid.ofRows
private theorem box17606_15_gram17_left_eq : splitChild? row17606Orientation.signs box17606_15_gram17_run0 0 0 1 5 (77740127095028) false = box17606_15_gram17_left := by decide +kernel

private def box17606_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram17_run0 0 0 1 5 (77740127095028) true).map Grid.toRows)
private def box17606_15_gram17_right : Option (Grid 12) := box17606_15_gram17_rightRows.map Grid.ofRows
private theorem box17606_15_gram17_right_eq : splitChild? row17606Orientation.signs box17606_15_gram17_run0 0 0 1 5 (77740127095028) true = box17606_15_gram17_right := by decide +kernel

private def box17606_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram17_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310))).map Grid.toRows)
private def box17606_15_gram18_run0 : Option (Grid 12) := box17606_15_gram18_run0Rows.map Grid.ofRows
private theorem box17606_15_gram18_run0_eq : (box17606_15_gram17_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310)) = box17606_15_gram18_run0 := by decide +kernel

private theorem box17606_15_gram18_run : box17606_15_gram17_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310) = box17606_15_gram18_run0 :=
  box17606_15_gram18_run0_eq

def box17606_15_gram18 : Tree 12 := .close 9 0x946064509430431060524051504140314310
private theorem box17606_15_gram18_checked : box17606_15_gram18.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram18_run (by decide +kernel)

private def box17606_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram17_right.bind (run row17606Orientation.signs 9 0x82b1403121504310504140314310b1544051))).map Grid.toRows)
private def box17606_15_gram19_run0 : Option (Grid 12) := box17606_15_gram19_run0Rows.map Grid.ofRows
private theorem box17606_15_gram19_run0_eq : (box17606_15_gram17_right.bind (run row17606Orientation.signs 9 0x82b1403121504310504140314310b1544051)) = box17606_15_gram19_run0 := by decide +kernel

private theorem box17606_15_gram19_run : box17606_15_gram17_right.bind (run row17606Orientation.signs 9 0x82b1403121504310504140314310b1544051) = box17606_15_gram19_run0 :=
  box17606_15_gram19_run0_eq

private def box17606_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram19_run0 0 0 0 5 (151766874281059) false).map Grid.toRows)
private def box17606_15_gram19_left : Option (Grid 12) := box17606_15_gram19_leftRows.map Grid.ofRows
private theorem box17606_15_gram19_left_eq : splitChild? row17606Orientation.signs box17606_15_gram19_run0 0 0 0 5 (151766874281059) false = box17606_15_gram19_left := by decide +kernel

private def box17606_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram19_run0 0 0 0 5 (151766874281059) true).map Grid.toRows)
private def box17606_15_gram19_right : Option (Grid 12) := box17606_15_gram19_rightRows.map Grid.ofRows
private theorem box17606_15_gram19_right_eq : splitChild? row17606Orientation.signs box17606_15_gram19_run0 0 0 0 5 (151766874281059) true = box17606_15_gram19_right := by decide +kernel

private def box17606_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram19_left.bind (run row17606Orientation.signs 6 0x403194606052852121504310))).map Grid.toRows)
private def box17606_15_gram20_run0 : Option (Grid 12) := box17606_15_gram20_run0Rows.map Grid.ofRows
private theorem box17606_15_gram20_run0_eq : (box17606_15_gram19_left.bind (run row17606Orientation.signs 6 0x403194606052852121504310)) = box17606_15_gram20_run0 := by decide +kernel

private theorem box17606_15_gram20_run : box17606_15_gram19_left.bind (run row17606Orientation.signs 6 0x403194606052852121504310) = box17606_15_gram20_run0 :=
  box17606_15_gram20_run0_eq

private def box17606_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram20_run0 0 0 1 5 (99733248854096) false).map Grid.toRows)
private def box17606_15_gram20_left : Option (Grid 12) := box17606_15_gram20_leftRows.map Grid.ofRows
private theorem box17606_15_gram20_left_eq : splitChild? row17606Orientation.signs box17606_15_gram20_run0 0 0 1 5 (99733248854096) false = box17606_15_gram20_left := by decide +kernel

private def box17606_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_15_gram20_run0 0 0 1 5 (99733248854096) true).map Grid.toRows)
private def box17606_15_gram20_right : Option (Grid 12) := box17606_15_gram20_rightRows.map Grid.ofRows
private theorem box17606_15_gram20_right_eq : splitChild? row17606Orientation.signs box17606_15_gram20_run0 0 0 1 5 (99733248854096) true = box17606_15_gram20_right := by decide +kernel

private def box17606_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram20_left.bind (run row17606Orientation.signs 7 0x985398519560954085b140515310))).map Grid.toRows)
private def box17606_15_gram21_run0 : Option (Grid 12) := box17606_15_gram21_run0Rows.map Grid.ofRows
private theorem box17606_15_gram21_run0_eq : (box17606_15_gram20_left.bind (run row17606Orientation.signs 7 0x985398519560954085b140515310)) = box17606_15_gram21_run0 := by decide +kernel

private theorem box17606_15_gram21_run : box17606_15_gram20_left.bind (run row17606Orientation.signs 7 0x985398519560954085b140515310) = box17606_15_gram21_run0 :=
  box17606_15_gram21_run0_eq

def box17606_15_gram21 : Tree 12 := .close 7 0x985398519560954085b140515310
private theorem box17606_15_gram21_checked : box17606_15_gram21.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box17606_15_gram21_run (by decide +kernel)

private def box17606_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram20_right.bind (run row17606Orientation.signs 19 0x51b8859698658652958186908295869380939183985385b182b1956095406340b15440515310))).map Grid.toRows)
private def box17606_15_gram22_run0 : Option (Grid 12) := box17606_15_gram22_run0Rows.map Grid.ofRows
private theorem box17606_15_gram22_run0_eq : (box17606_15_gram20_right.bind (run row17606Orientation.signs 19 0x51b8859698658652958186908295869380939183985385b182b1956095406340b15440515310)) = box17606_15_gram22_run0 := by decide +kernel

private theorem box17606_15_gram22_run : box17606_15_gram20_right.bind (run row17606Orientation.signs 19 0x51b8859698658652958186908295869380939183985385b182b1956095406340b15440515310) = box17606_15_gram22_run0 :=
  box17606_15_gram22_run0_eq

def box17606_15_gram22 : Tree 12 := .close 19 0x51b8859698658652958186908295869380939183985385b182b1956095406340b15440515310
private theorem box17606_15_gram22_checked : box17606_15_gram22.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram22_run (by decide +kernel)

def box17606_15_gram20 : Tree 12 := .split 6 0x403194606052852121504310 1 5 (99733248854096) box17606_15_gram21 box17606_15_gram22
private theorem box17606_15_gram20_checked : box17606_15_gram20.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram20_run box17606_15_gram20_left_eq box17606_15_gram20_right_eq box17606_15_gram21_checked box17606_15_gram22_checked

private def box17606_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram19_right.bind (run row17606Orientation.signs 32 0x209592659065958198515041403195604310918598539043605285b1405150414031956094609540514053104310904360525041403194604310605240514031852121504310))).map Grid.toRows)
private def box17606_15_gram23_run0 : Option (Grid 12) := box17606_15_gram23_run0Rows.map Grid.ofRows
private theorem box17606_15_gram23_run0_eq : (box17606_15_gram19_right.bind (run row17606Orientation.signs 32 0x209592659065958198515041403195604310918598539043605285b1405150414031956094609540514053104310904360525041403194604310605240514031852121504310)) = box17606_15_gram23_run0 := by decide +kernel

private def box17606_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_15_gram23_run0.bind (run row17606Orientation.signs 3 0x209592659065))).map Grid.toRows)
private def box17606_15_gram23_run32 : Option (Grid 12) := box17606_15_gram23_run32Rows.map Grid.ofRows
private theorem box17606_15_gram23_run32_eq : (box17606_15_gram23_run0.bind (run row17606Orientation.signs 3 0x209592659065)) = box17606_15_gram23_run32 := by decide +kernel

private theorem box17606_15_gram23_run : box17606_15_gram19_right.bind (run row17606Orientation.signs 35 0x209592659065958198515041403195604310918598539043605285b1405150414031956094609540514053104310904360525041403194604310605240514031852121504310) = box17606_15_gram23_run32 :=
  run_from_eq row17606Orientation.signs 32 3 0x209592659065958198515041403195604310918598539043605285b1405150414031956094609540514053104310904360525041403194604310605240514031852121504310 box17606_15_gram23_run0_eq (box17606_15_gram23_run32_eq)

def box17606_15_gram23 : Tree 12 := .close 35 0x209592659065958198515041403195604310918598539043605285b1405150414031956094609540514053104310904360525041403194604310605240514031852121504310
private theorem box17606_15_gram23_checked : box17606_15_gram23.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box17606_15_gram23_run (by decide +kernel)

def box17606_15_gram19 : Tree 12 := .split 9 0x82b1403121504310504140314310b1544051 0 5 (151766874281059) box17606_15_gram20 box17606_15_gram23
private theorem box17606_15_gram19_checked : box17606_15_gram19.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box17606_15_gram19_run box17606_15_gram19_left_eq box17606_15_gram19_right_eq box17606_15_gram20_checked box17606_15_gram23_checked

def box17606_15_gram17 : Tree 12 := .split 7 0x4031431040314310403143104051 1 5 (77740127095028) box17606_15_gram18 box17606_15_gram19
theorem box17606_15_gram17_checked : box17606_15_gram17.checkToFrom row17606Orientation.signs (fun _ => false) box17606_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box17606_15_gram17_run box17606_15_gram17_left_eq box17606_15_gram17_right_eq box17606_15_gram18_checked box17606_15_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
