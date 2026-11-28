module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box03.Bounds

/-! # Gram checks for row 27031 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_3_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram346_right.bind (run row27031Orientation.signs 2 0x70a2a230))).map Grid.toRows)
private def box27031_3_gram442_run0 : Option (Grid 12) := box27031_3_gram442_run0Rows.map Grid.ofRows
private theorem box27031_3_gram442_run0_eq : (box27031_3_gram346_right.bind (run row27031Orientation.signs 2 0x70a2a230)) = box27031_3_gram442_run0 := by decide +kernel

private theorem box27031_3_gram442_run : box27031_3_gram346_right.bind (run row27031Orientation.signs 2 0x70a2a230) = box27031_3_gram442_run0 :=
  box27031_3_gram442_run0_eq

private def box27031_3_gram442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram442_run0 0 0 4 7 (-111046945961444) false).map Grid.toRows)
private def box27031_3_gram442_left : Option (Grid 12) := box27031_3_gram442_leftRows.map Grid.ofRows
private theorem box27031_3_gram442_left_eq : splitChild? row27031Orientation.signs box27031_3_gram442_run0 0 0 4 7 (-111046945961444) false = box27031_3_gram442_left := by decide +kernel

private def box27031_3_gram442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram442_run0 0 0 4 7 (-111046945961444) true).map Grid.toRows)
private def box27031_3_gram442_right : Option (Grid 12) := box27031_3_gram442_rightRows.map Grid.ofRows
private theorem box27031_3_gram442_right_eq : splitChild? row27031Orientation.signs box27031_3_gram442_run0 0 0 4 7 (-111046945961444) true = box27031_3_gram442_right := by decide +kernel

private def box27031_3_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram442_left.bind (run row27031Orientation.signs 32 0xa051504154a0a451a051504154a0a140a43054a1a451a0515041a14054a1a451a0515041a12054a1a1402130a120321032a0a4302130a04332a0a497a043a470))).map Grid.toRows)
private def box27031_3_gram443_run0 : Option (Grid 12) := box27031_3_gram443_run0Rows.map Grid.ofRows
private theorem box27031_3_gram443_run0_eq : (box27031_3_gram442_left.bind (run row27031Orientation.signs 32 0xa051504154a0a451a051504154a0a140a43054a1a451a0515041a14054a1a451a0515041a12054a1a1402130a120321032a0a4302130a04332a0a497a043a470)) = box27031_3_gram443_run0 := by decide +kernel

private theorem box27031_3_gram443_run : box27031_3_gram442_left.bind (run row27031Orientation.signs 32 0xa051504154a0a451a051504154a0a140a43054a1a451a0515041a14054a1a451a0515041a12054a1a1402130a120321032a0a4302130a04332a0a497a043a470) = box27031_3_gram443_run0 :=
  box27031_3_gram443_run0_eq

def box27031_3_gram443 : Tree 12 := .close 32 0xa051504154a0a451a051504154a0a140a43054a1a451a0515041a14054a1a451a0515041a12054a1a1402130a120321032a0a4302130a04332a0a497a043a470
private theorem box27031_3_gram443_checked : box27031_3_gram443.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram442_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram443_run (by decide +kernel)

private theorem box27031_3_gram444_run : box27031_3_gram442_right.bind (run row27031Orientation.signs 0 0x0) = box27031_3_gram442_right :=
  run_from_zero row27031Orientation.signs 0 box27031_3_gram442_right

private def box27031_3_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram442_right 0 0 0 10 (127916759797439) false).map Grid.toRows)
private def box27031_3_gram444_left : Option (Grid 12) := box27031_3_gram444_leftRows.map Grid.ofRows
private theorem box27031_3_gram444_left_eq : splitChild? row27031Orientation.signs box27031_3_gram442_right 0 0 0 10 (127916759797439) false = box27031_3_gram444_left := by decide +kernel

private def box27031_3_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_3_gram442_right 0 0 0 10 (127916759797439) true).map Grid.toRows)
private def box27031_3_gram444_right : Option (Grid 12) := box27031_3_gram444_rightRows.map Grid.ofRows
private theorem box27031_3_gram444_right_eq : splitChild? row27031Orientation.signs box27031_3_gram442_right 0 0 0 10 (127916759797439) true = box27031_3_gram444_right := by decide +kernel

private def box27031_3_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram444_left.bind (run row27031Orientation.signs 12 0xa051504154a054a1a45150212130a1203210213032a0a430))).map Grid.toRows)
private def box27031_3_gram445_run0 : Option (Grid 12) := box27031_3_gram445_run0Rows.map Grid.ofRows
private theorem box27031_3_gram445_run0_eq : (box27031_3_gram444_left.bind (run row27031Orientation.signs 12 0xa051504154a054a1a45150212130a1203210213032a0a430)) = box27031_3_gram445_run0 := by decide +kernel

private theorem box27031_3_gram445_run : box27031_3_gram444_left.bind (run row27031Orientation.signs 12 0xa051504154a054a1a45150212130a1203210213032a0a430) = box27031_3_gram445_run0 :=
  box27031_3_gram445_run0_eq

def box27031_3_gram445 : Tree 12 := .close 12 0xa051504154a054a1a45150212130a1203210213032a0a430
private theorem box27031_3_gram445_checked : box27031_3_gram445.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram444_left = true :=
  Tree.checkToFrom_close_eq box27031_3_gram445_run (by decide +kernel)

private def box27031_3_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_3_gram444_right.bind (run row27031Orientation.signs 9 0xa15454a3a453a14354a1a451a430a320a120))).map Grid.toRows)
private def box27031_3_gram446_run0 : Option (Grid 12) := box27031_3_gram446_run0Rows.map Grid.ofRows
private theorem box27031_3_gram446_run0_eq : (box27031_3_gram444_right.bind (run row27031Orientation.signs 9 0xa15454a3a453a14354a1a451a430a320a120)) = box27031_3_gram446_run0 := by decide +kernel

private theorem box27031_3_gram446_run : box27031_3_gram444_right.bind (run row27031Orientation.signs 9 0xa15454a3a453a14354a1a451a430a320a120) = box27031_3_gram446_run0 :=
  box27031_3_gram446_run0_eq

def box27031_3_gram446 : Tree 12 := .close 9 0xa15454a3a453a14354a1a451a430a320a120
private theorem box27031_3_gram446_checked : box27031_3_gram446.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram444_right = true :=
  Tree.checkToFrom_close_eq box27031_3_gram446_run (by decide +kernel)

def box27031_3_gram444 : Tree 12 := .split 0 0x0 0 10 (127916759797439) box27031_3_gram445 box27031_3_gram446
private theorem box27031_3_gram444_checked : box27031_3_gram444.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram442_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram444_run box27031_3_gram444_left_eq box27031_3_gram444_right_eq box27031_3_gram445_checked box27031_3_gram446_checked

def box27031_3_gram442 : Tree 12 := .split 2 0x70a2a230 4 7 (-111046945961444) box27031_3_gram443 box27031_3_gram444
theorem box27031_3_gram442_checked : box27031_3_gram442.checkToFrom row27031Orientation.signs (fun _ => false) box27031_3_gram346_right = true :=
  Tree.checkToFrom_split_eq box27031_3_gram442_run box27031_3_gram442_left_eq box27031_3_gram442_right_eq box27031_3_gram443_checked box27031_3_gram444_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
