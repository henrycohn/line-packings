module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.Bounds

/-! # Gram checks for row 11439 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_0_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram0_right.bind (run row11439Orientation.signs 1 0x6052))).map Grid.toRows)
private def box11439_0_gram54_run0 : Option (Grid 12) := box11439_0_gram54_run0Rows.map Grid.ofRows
private theorem box11439_0_gram54_run0_eq : (box11439_0_gram0_right.bind (run row11439Orientation.signs 1 0x6052)) = box11439_0_gram54_run0 := by decide +kernel

private theorem box11439_0_gram54_run : box11439_0_gram0_right.bind (run row11439Orientation.signs 1 0x6052) = box11439_0_gram54_run0 :=
  box11439_0_gram54_run0_eq

private def box11439_0_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram54_run0 0 0 3 10 (-108883598559678) false).map Grid.toRows)
private def box11439_0_gram54_left : Option (Grid 12) := box11439_0_gram54_leftRows.map Grid.ofRows
private theorem box11439_0_gram54_left_eq : splitChild? row11439Orientation.signs box11439_0_gram54_run0 0 0 3 10 (-108883598559678) false = box11439_0_gram54_left := by decide +kernel

private def box11439_0_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram54_run0 0 0 3 10 (-108883598559678) true).map Grid.toRows)
private def box11439_0_gram54_right : Option (Grid 12) := box11439_0_gram54_rightRows.map Grid.ofRows
private theorem box11439_0_gram54_right_eq : splitChild? row11439Orientation.signs box11439_0_gram54_run0 0 0 3 10 (-108883598559678) true = box11439_0_gram54_right := by decide +kernel

private theorem box11439_0_gram55_run : box11439_0_gram54_left.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram54_left :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram54_left

private def box11439_0_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram54_left 0 0 3 5 (-77661377087125) false).map Grid.toRows)
private def box11439_0_gram55_left : Option (Grid 12) := box11439_0_gram55_leftRows.map Grid.ofRows
private theorem box11439_0_gram55_left_eq : splitChild? row11439Orientation.signs box11439_0_gram54_left 0 0 3 5 (-77661377087125) false = box11439_0_gram55_left := by decide +kernel

private def box11439_0_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram54_left 0 0 3 5 (-77661377087125) true).map Grid.toRows)
private def box11439_0_gram55_right : Option (Grid 12) := box11439_0_gram55_rightRows.map Grid.ofRows
private theorem box11439_0_gram55_right_eq : splitChild? row11439Orientation.signs box11439_0_gram54_left 0 0 3 5 (-77661377087125) true = box11439_0_gram55_right := by decide +kernel

private def box11439_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram55_left.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_0_gram56_run0 : Option (Grid 12) := box11439_0_gram56_run0Rows.map Grid.ofRows
private theorem box11439_0_gram56_run0_eq : (box11439_0_gram55_left.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_0_gram56_run0 := by decide +kernel

private theorem box11439_0_gram56_run : box11439_0_gram55_left.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_0_gram56_run0 :=
  box11439_0_gram56_run0_eq

def box11439_0_gram56 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_0_gram56_checked : box11439_0_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram55_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram56_run (by decide +kernel)

private theorem box11439_0_gram57_run : box11439_0_gram55_right.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram55_right :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram55_right

private def box11439_0_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram55_right 0 0 0 5 (156520458802562) false).map Grid.toRows)
private def box11439_0_gram57_left : Option (Grid 12) := box11439_0_gram57_leftRows.map Grid.ofRows
private theorem box11439_0_gram57_left_eq : splitChild? row11439Orientation.signs box11439_0_gram55_right 0 0 0 5 (156520458802562) false = box11439_0_gram57_left := by decide +kernel

private def box11439_0_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram55_right 0 0 0 5 (156520458802562) true).map Grid.toRows)
private def box11439_0_gram57_right : Option (Grid 12) := box11439_0_gram57_rightRows.map Grid.ofRows
private theorem box11439_0_gram57_right_eq : splitChild? row11439Orientation.signs box11439_0_gram55_right 0 0 0 5 (156520458802562) true = box11439_0_gram57_right := by decide +kernel

private theorem box11439_0_gram58_run : box11439_0_gram57_left.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram57_left :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram57_left

private def box11439_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram57_left 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box11439_0_gram58_left : Option (Grid 12) := box11439_0_gram58_leftRows.map Grid.ofRows
private theorem box11439_0_gram58_left_eq : splitChild? row11439Orientation.signs box11439_0_gram57_left 0 0 3 10 (-156520458802562) false = box11439_0_gram58_left := by decide +kernel

private def box11439_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram57_left 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box11439_0_gram58_right : Option (Grid 12) := box11439_0_gram58_rightRows.map Grid.ofRows
private theorem box11439_0_gram58_right_eq : splitChild? row11439Orientation.signs box11439_0_gram57_left 0 0 3 10 (-156520458802562) true = box11439_0_gram58_right := by decide +kernel

private def box11439_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram58_left.bind (run row11439Orientation.signs 2 0x87a3a753))).map Grid.toRows)
private def box11439_0_gram59_run0 : Option (Grid 12) := box11439_0_gram59_run0Rows.map Grid.ofRows
private theorem box11439_0_gram59_run0_eq : (box11439_0_gram58_left.bind (run row11439Orientation.signs 2 0x87a3a753)) = box11439_0_gram59_run0 := by decide +kernel

private theorem box11439_0_gram59_run : box11439_0_gram58_left.bind (run row11439Orientation.signs 2 0x87a3a753) = box11439_0_gram59_run0 :=
  box11439_0_gram59_run0_eq

private def box11439_0_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram59_run0 0 0 3 5 (-46427475789595) false).map Grid.toRows)
private def box11439_0_gram59_left : Option (Grid 12) := box11439_0_gram59_leftRows.map Grid.ofRows
private theorem box11439_0_gram59_left_eq : splitChild? row11439Orientation.signs box11439_0_gram59_run0 0 0 3 5 (-46427475789595) false = box11439_0_gram59_left := by decide +kernel

private def box11439_0_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram59_run0 0 0 3 5 (-46427475789595) true).map Grid.toRows)
private def box11439_0_gram59_right : Option (Grid 12) := box11439_0_gram59_rightRows.map Grid.ofRows
private theorem box11439_0_gram59_right_eq : splitChild? row11439Orientation.signs box11439_0_gram59_run0 0 0 3 5 (-46427475789595) true = box11439_0_gram59_right := by decide +kernel

private def box11439_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram59_left.bind (run row11439Orientation.signs 1 0x85a3))).map Grid.toRows)
private def box11439_0_gram60_run0 : Option (Grid 12) := box11439_0_gram60_run0Rows.map Grid.ofRows
private theorem box11439_0_gram60_run0_eq : (box11439_0_gram59_left.bind (run row11439Orientation.signs 1 0x85a3)) = box11439_0_gram60_run0 := by decide +kernel

private theorem box11439_0_gram60_run : box11439_0_gram59_left.bind (run row11439Orientation.signs 1 0x85a3) = box11439_0_gram60_run0 :=
  box11439_0_gram60_run0_eq

private def box11439_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram60_run0 0 0 0 5 (132702028681120) false).map Grid.toRows)
private def box11439_0_gram60_left : Option (Grid 12) := box11439_0_gram60_leftRows.map Grid.ofRows
private theorem box11439_0_gram60_left_eq : splitChild? row11439Orientation.signs box11439_0_gram60_run0 0 0 0 5 (132702028681120) false = box11439_0_gram60_left := by decide +kernel

private def box11439_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram60_run0 0 0 0 5 (132702028681120) true).map Grid.toRows)
private def box11439_0_gram60_right : Option (Grid 12) := box11439_0_gram60_rightRows.map Grid.ofRows
private theorem box11439_0_gram60_right_eq : splitChild? row11439Orientation.signs box11439_0_gram60_run0 0 0 0 5 (132702028681120) true = box11439_0_gram60_right := by decide +kernel

private def box11439_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram60_left.bind (run row11439Orientation.signs 4 0xa385853053a88530))).map Grid.toRows)
private def box11439_0_gram61_run0 : Option (Grid 12) := box11439_0_gram61_run0Rows.map Grid.ofRows
private theorem box11439_0_gram61_run0_eq : (box11439_0_gram60_left.bind (run row11439Orientation.signs 4 0xa385853053a88530)) = box11439_0_gram61_run0 := by decide +kernel

private theorem box11439_0_gram61_run : box11439_0_gram60_left.bind (run row11439Orientation.signs 4 0xa385853053a88530) = box11439_0_gram61_run0 :=
  box11439_0_gram61_run0_eq

def box11439_0_gram61 : Tree 12 := .close 4 0xa385853053a88530
private theorem box11439_0_gram61_checked : box11439_0_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram60_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram61_run (by decide +kernel)

private def box11439_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram60_right.bind (run row11439Orientation.signs 2 0xa3858530))).map Grid.toRows)
private def box11439_0_gram62_run0 : Option (Grid 12) := box11439_0_gram62_run0Rows.map Grid.ofRows
private theorem box11439_0_gram62_run0_eq : (box11439_0_gram60_right.bind (run row11439Orientation.signs 2 0xa3858530)) = box11439_0_gram62_run0 := by decide +kernel

private theorem box11439_0_gram62_run : box11439_0_gram60_right.bind (run row11439Orientation.signs 2 0xa3858530) = box11439_0_gram62_run0 :=
  box11439_0_gram62_run0_eq

def box11439_0_gram62 : Tree 12 := .close 2 0xa3858530
private theorem box11439_0_gram62_checked : box11439_0_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram60_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram62_run (by decide +kernel)

def box11439_0_gram60 : Tree 12 := .split 1 0x85a3 0 5 (132702028681120) box11439_0_gram61 box11439_0_gram62
private theorem box11439_0_gram60_checked : box11439_0_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram59_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram60_run box11439_0_gram60_left_eq box11439_0_gram60_right_eq box11439_0_gram61_checked box11439_0_gram62_checked

private def box11439_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram59_right.bind (run row11439Orientation.signs 32 0x53a8a38570838573827387537053607276a13270612053a887a3a1832130a3857083857387a38073a75332708170a3857083857387a3a3858573705387a353a8a385857387a3a3858573))).map Grid.toRows)
private def box11439_0_gram63_run0 : Option (Grid 12) := box11439_0_gram63_run0Rows.map Grid.ofRows
private theorem box11439_0_gram63_run0_eq : (box11439_0_gram59_right.bind (run row11439Orientation.signs 32 0x53a8a38570838573827387537053607276a13270612053a887a3a1832130a3857083857387a38073a75332708170a3857083857387a3a3858573705387a353a8a385857387a3a3858573)) = box11439_0_gram63_run0 := by decide +kernel

private def box11439_0_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram63_run0.bind (run row11439Orientation.signs 5 0x53a8a385708385738273))).map Grid.toRows)
private def box11439_0_gram63_run32 : Option (Grid 12) := box11439_0_gram63_run32Rows.map Grid.ofRows
private theorem box11439_0_gram63_run32_eq : (box11439_0_gram63_run0.bind (run row11439Orientation.signs 5 0x53a8a385708385738273)) = box11439_0_gram63_run32 := by decide +kernel

private theorem box11439_0_gram63_run : box11439_0_gram59_right.bind (run row11439Orientation.signs 37 0x53a8a38570838573827387537053607276a13270612053a887a3a1832130a3857083857387a38073a75332708170a3857083857387a3a3858573705387a353a8a385857387a3a3858573) = box11439_0_gram63_run32 :=
  run_from_eq row11439Orientation.signs 32 5 0x53a8a38570838573827387537053607276a13270612053a887a3a1832130a3857083857387a38073a75332708170a3857083857387a3a3858573705387a353a8a385857387a3a3858573 box11439_0_gram63_run0_eq (box11439_0_gram63_run32_eq)

private def box11439_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram63_run32 0 0 0 5 (132702028681120) false).map Grid.toRows)
private def box11439_0_gram63_left : Option (Grid 12) := box11439_0_gram63_leftRows.map Grid.ofRows
private theorem box11439_0_gram63_left_eq : splitChild? row11439Orientation.signs box11439_0_gram63_run32 0 0 0 5 (132702028681120) false = box11439_0_gram63_left := by decide +kernel

private def box11439_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram63_run32 0 0 0 5 (132702028681120) true).map Grid.toRows)
private def box11439_0_gram63_right : Option (Grid 12) := box11439_0_gram63_rightRows.map Grid.ofRows
private theorem box11439_0_gram63_right_eq : splitChild? row11439Orientation.signs box11439_0_gram63_run32 0 0 0 5 (132702028681120) true = box11439_0_gram63_right := by decide +kernel

private def box11439_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram63_left.bind (run row11439Orientation.signs 32 0x6082865280526052653265a08250852063a860a8a08782a6a3857083857380738672605276a187a065a08250612082a6a183a0738073a7537253705361726072a052a271827186703250215051302130))).map Grid.toRows)
private def box11439_0_gram64_run0 : Option (Grid 12) := box11439_0_gram64_run0Rows.map Grid.ofRows
private theorem box11439_0_gram64_run0_eq : (box11439_0_gram63_left.bind (run row11439Orientation.signs 32 0x6082865280526052653265a08250852063a860a8a08782a6a3857083857380738672605276a187a065a08250612082a6a183a0738073a7537253705361726072a052a271827186703250215051302130)) = box11439_0_gram64_run0 := by decide +kernel

private def box11439_0_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram64_run0.bind (run row11439Orientation.signs 8 0x6082865280526052653265a082508520))).map Grid.toRows)
private def box11439_0_gram64_run32 : Option (Grid 12) := box11439_0_gram64_run32Rows.map Grid.ofRows
private theorem box11439_0_gram64_run32_eq : (box11439_0_gram64_run0.bind (run row11439Orientation.signs 8 0x6082865280526052653265a082508520)) = box11439_0_gram64_run32 := by decide +kernel

private theorem box11439_0_gram64_run : box11439_0_gram63_left.bind (run row11439Orientation.signs 40 0x6082865280526052653265a08250852063a860a8a08782a6a3857083857380738672605276a187a065a08250612082a6a183a0738073a7537253705361726072a052a271827186703250215051302130) = box11439_0_gram64_run32 :=
  run_from_eq row11439Orientation.signs 32 8 0x6082865280526052653265a08250852063a860a8a08782a6a3857083857380738672605276a187a065a08250612082a6a183a0738073a7537253705361726072a052a271827186703250215051302130 box11439_0_gram64_run0_eq (box11439_0_gram64_run32_eq)

def box11439_0_gram64 : Tree 12 := .close 40 0x6082865280526052653265a08250852063a860a8a08782a6a3857083857380738672605276a187a065a08250612082a6a183a0738073a7537253705361726072a052a271827186703250215051302130
private theorem box11439_0_gram64_checked : box11439_0_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram63_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram64_run (by decide +kernel)

private def box11439_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram63_right.bind (run row11439Orientation.signs 8 0x1075708387a0a08380737053a052a271))).map Grid.toRows)
private def box11439_0_gram65_run0 : Option (Grid 12) := box11439_0_gram65_run0Rows.map Grid.ofRows
private theorem box11439_0_gram65_run0_eq : (box11439_0_gram63_right.bind (run row11439Orientation.signs 8 0x1075708387a0a08380737053a052a271)) = box11439_0_gram65_run0 := by decide +kernel

private theorem box11439_0_gram65_run : box11439_0_gram63_right.bind (run row11439Orientation.signs 8 0x1075708387a0a08380737053a052a271) = box11439_0_gram65_run0 :=
  box11439_0_gram65_run0_eq

def box11439_0_gram65 : Tree 12 := .close 8 0x1075708387a0a08380737053a052a271
private theorem box11439_0_gram65_checked : box11439_0_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram65_run (by decide +kernel)

def box11439_0_gram63 : Tree 12 := .split 37 0x53a8a38570838573827387537053607276a13270612053a887a3a1832130a3857083857387a38073a75332708170a3857083857387a3a3858573705387a353a8a385857387a3a3858573 0 5 (132702028681120) box11439_0_gram64 box11439_0_gram65
private theorem box11439_0_gram63_checked : box11439_0_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram59_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram63_run box11439_0_gram63_left_eq box11439_0_gram63_right_eq box11439_0_gram64_checked box11439_0_gram65_checked

def box11439_0_gram59 : Tree 12 := .split 2 0x87a3a753 3 5 (-46427475789595) box11439_0_gram60 box11439_0_gram63
private theorem box11439_0_gram59_checked : box11439_0_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram58_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram59_run box11439_0_gram59_left_eq box11439_0_gram59_right_eq box11439_0_gram60_checked box11439_0_gram63_checked

private def box11439_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram58_right.bind (run row11439Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box11439_0_gram66_run0 : Option (Grid 12) := box11439_0_gram66_run0Rows.map Grid.ofRows
private theorem box11439_0_gram66_run0_eq : (box11439_0_gram58_right.bind (run row11439Orientation.signs 1 0x87a3)) = box11439_0_gram66_run0 := by decide +kernel

private theorem box11439_0_gram66_run : box11439_0_gram58_right.bind (run row11439Orientation.signs 1 0x87a3) = box11439_0_gram66_run0 :=
  box11439_0_gram66_run0_eq

private def box11439_0_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram66_run0 0 0 3 5 (-45635627580518) false).map Grid.toRows)
private def box11439_0_gram66_left : Option (Grid 12) := box11439_0_gram66_leftRows.map Grid.ofRows
private theorem box11439_0_gram66_left_eq : splitChild? row11439Orientation.signs box11439_0_gram66_run0 0 0 3 5 (-45635627580518) false = box11439_0_gram66_left := by decide +kernel

private def box11439_0_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram66_run0 0 0 3 5 (-45635627580518) true).map Grid.toRows)
private def box11439_0_gram66_right : Option (Grid 12) := box11439_0_gram66_rightRows.map Grid.ofRows
private theorem box11439_0_gram66_right_eq : splitChild? row11439Orientation.signs box11439_0_gram66_run0 0 0 3 5 (-45635627580518) true = box11439_0_gram66_right := by decide +kernel

private def box11439_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram66_left.bind (run row11439Orientation.signs 16 0xa1835183a0734031817043107083807387534031431085a3a753425370534053))).map Grid.toRows)
private def box11439_0_gram67_run0 : Option (Grid 12) := box11439_0_gram67_run0Rows.map Grid.ofRows
private theorem box11439_0_gram67_run0_eq : (box11439_0_gram66_left.bind (run row11439Orientation.signs 16 0xa1835183a0734031817043107083807387534031431085a3a753425370534053)) = box11439_0_gram67_run0 := by decide +kernel

private theorem box11439_0_gram67_run : box11439_0_gram66_left.bind (run row11439Orientation.signs 16 0xa1835183a0734031817043107083807387534031431085a3a753425370534053) = box11439_0_gram67_run0 :=
  box11439_0_gram67_run0_eq

private def box11439_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram67_run0 0 0 0 5 (132702028681120) false).map Grid.toRows)
private def box11439_0_gram67_left : Option (Grid 12) := box11439_0_gram67_leftRows.map Grid.ofRows
private theorem box11439_0_gram67_left_eq : splitChild? row11439Orientation.signs box11439_0_gram67_run0 0 0 0 5 (132702028681120) false = box11439_0_gram67_left := by decide +kernel

private def box11439_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram67_run0 0 0 0 5 (132702028681120) true).map Grid.toRows)
private def box11439_0_gram67_right : Option (Grid 12) := box11439_0_gram67_rightRows.map Grid.ofRows
private theorem box11439_0_gram67_right_eq : splitChild? row11439Orientation.signs box11439_0_gram67_run0 0 0 0 5 (132702028681120) true = box11439_0_gram67_right := by decide +kernel

private def box11439_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram67_left.bind (run row11439Orientation.signs 31 0x312021a4a18381728271a24187a042508230a1302130321082a572a532a5a073a05240a1a241a7802150a18351838753a052a24142508150215085305130))).map Grid.toRows)
private def box11439_0_gram68_run0 : Option (Grid 12) := box11439_0_gram68_run0Rows.map Grid.ofRows
private theorem box11439_0_gram68_run0_eq : (box11439_0_gram67_left.bind (run row11439Orientation.signs 31 0x312021a4a18381728271a24187a042508230a1302130321082a572a532a5a073a05240a1a241a7802150a18351838753a052a24142508150215085305130)) = box11439_0_gram68_run0 := by decide +kernel

private theorem box11439_0_gram68_run : box11439_0_gram67_left.bind (run row11439Orientation.signs 31 0x312021a4a18381728271a24187a042508230a1302130321082a572a532a5a073a05240a1a241a7802150a18351838753a052a24142508150215085305130) = box11439_0_gram68_run0 :=
  box11439_0_gram68_run0_eq

def box11439_0_gram68 : Tree 12 := .close 31 0x312021a4a18381728271a24187a042508230a1302130321082a572a532a5a073a05240a1a241a7802150a18351838753a052a24142508150215085305130
private theorem box11439_0_gram68_checked : box11439_0_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram67_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram68_run (by decide +kernel)

private def box11439_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram67_right.bind (run row11439Orientation.signs 11 0x80a787a570a5a785a052a241a7214250215085305130))).map Grid.toRows)
private def box11439_0_gram69_run0 : Option (Grid 12) := box11439_0_gram69_run0Rows.map Grid.ofRows
private theorem box11439_0_gram69_run0_eq : (box11439_0_gram67_right.bind (run row11439Orientation.signs 11 0x80a787a570a5a785a052a241a7214250215085305130)) = box11439_0_gram69_run0 := by decide +kernel

private theorem box11439_0_gram69_run : box11439_0_gram67_right.bind (run row11439Orientation.signs 11 0x80a787a570a5a785a052a241a7214250215085305130) = box11439_0_gram69_run0 :=
  box11439_0_gram69_run0_eq

def box11439_0_gram69 : Tree 12 := .close 11 0x80a787a570a5a785a052a241a7214250215085305130
private theorem box11439_0_gram69_checked : box11439_0_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram67_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram69_run (by decide +kernel)

def box11439_0_gram67 : Tree 12 := .split 16 0xa1835183a0734031817043107083807387534031431085a3a753425370534053 0 5 (132702028681120) box11439_0_gram68 box11439_0_gram69
private theorem box11439_0_gram67_checked : box11439_0_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram66_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram67_run box11439_0_gram67_left_eq box11439_0_gram67_right_eq box11439_0_gram68_checked box11439_0_gram69_checked

private def box11439_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram66_right.bind (run row11439Orientation.signs 4 0x82a585a3a7538753))).map Grid.toRows)
private def box11439_0_gram70_run0 : Option (Grid 12) := box11439_0_gram70_run0Rows.map Grid.ofRows
private theorem box11439_0_gram70_run0_eq : (box11439_0_gram66_right.bind (run row11439Orientation.signs 4 0x82a585a3a7538753)) = box11439_0_gram70_run0 := by decide +kernel

private theorem box11439_0_gram70_run : box11439_0_gram66_right.bind (run row11439Orientation.signs 4 0x82a585a3a7538753) = box11439_0_gram70_run0 :=
  box11439_0_gram70_run0_eq

private def box11439_0_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram70_run0 0 0 0 5 (132702028681120) false).map Grid.toRows)
private def box11439_0_gram70_left : Option (Grid 12) := box11439_0_gram70_leftRows.map Grid.ofRows
private theorem box11439_0_gram70_left_eq : splitChild? row11439Orientation.signs box11439_0_gram70_run0 0 0 0 5 (132702028681120) false = box11439_0_gram70_left := by decide +kernel

private def box11439_0_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram70_run0 0 0 0 5 (132702028681120) true).map Grid.toRows)
private def box11439_0_gram70_right : Option (Grid 12) := box11439_0_gram70_rightRows.map Grid.ofRows
private theorem box11439_0_gram70_right_eq : splitChild? row11439Orientation.signs box11439_0_gram70_run0 0 0 0 5 (132702028681120) true = box11439_0_gram70_right := by decide +kernel

private def box11439_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram70_left.bind (run row11439Orientation.signs 25 0x10a440a3a1834053a0438172a352a05243214021213032a54253a24340314321435042503250823021303210405121505130))).map Grid.toRows)
private def box11439_0_gram71_run0 : Option (Grid 12) := box11439_0_gram71_run0Rows.map Grid.ofRows
private theorem box11439_0_gram71_run0_eq : (box11439_0_gram70_left.bind (run row11439Orientation.signs 25 0x10a440a3a1834053a0438172a352a05243214021213032a54253a24340314321435042503250823021303210405121505130)) = box11439_0_gram71_run0 := by decide +kernel

private theorem box11439_0_gram71_run : box11439_0_gram70_left.bind (run row11439Orientation.signs 25 0x10a440a3a1834053a0438172a352a05243214021213032a54253a24340314321435042503250823021303210405121505130) = box11439_0_gram71_run0 :=
  box11439_0_gram71_run0_eq

def box11439_0_gram71 : Tree 12 := .close 25 0x10a440a3a1834053a0438172a352a05243214021213032a54253a24340314321435042503250823021303210405121505130
private theorem box11439_0_gram71_checked : box11439_0_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram70_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram71_run (by decide +kernel)

private def box11439_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram70_right.bind (run row11439Orientation.signs 32 0x1075708387a0a71070a8a043a05240a1432142503240a253a04340a1a2414321425032402130432032a5a183a07340a1a241a78032708170425070a8a183a073a052a24140314321327081702170425070a8a052a241403142504310a183403181702170431070534053))).map Grid.toRows)
private def box11439_0_gram72_run0 : Option (Grid 12) := box11439_0_gram72_run0Rows.map Grid.ofRows
private theorem box11439_0_gram72_run0_eq : (box11439_0_gram70_right.bind (run row11439Orientation.signs 32 0x1075708387a0a71070a8a043a05240a1432142503240a253a04340a1a2414321425032402130432032a5a183a07340a1a241a78032708170425070a8a183a073a052a24140314321327081702170425070a8a052a241403142504310a183403181702170431070534053)) = box11439_0_gram72_run0 := by decide +kernel

private def box11439_0_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram72_run0.bind (run row11439Orientation.signs 21 0x1075708387a0a71070a8a043a05240a1432142503240a253a04340a1a2414321425032402130432032a5))).map Grid.toRows)
private def box11439_0_gram72_run32 : Option (Grid 12) := box11439_0_gram72_run32Rows.map Grid.ofRows
private theorem box11439_0_gram72_run32_eq : (box11439_0_gram72_run0.bind (run row11439Orientation.signs 21 0x1075708387a0a71070a8a043a05240a1432142503240a253a04340a1a2414321425032402130432032a5)) = box11439_0_gram72_run32 := by decide +kernel

private theorem box11439_0_gram72_run : box11439_0_gram70_right.bind (run row11439Orientation.signs 53 0x1075708387a0a71070a8a043a05240a1432142503240a253a04340a1a2414321425032402130432032a5a183a07340a1a241a78032708170425070a8a183a073a052a24140314321327081702170425070a8a052a241403142504310a183403181702170431070534053) = box11439_0_gram72_run32 :=
  run_from_eq row11439Orientation.signs 32 21 0x1075708387a0a71070a8a043a05240a1432142503240a253a04340a1a2414321425032402130432032a5a183a07340a1a241a78032708170425070a8a183a073a052a24140314321327081702170425070a8a052a241403142504310a183403181702170431070534053 box11439_0_gram72_run0_eq (box11439_0_gram72_run32_eq)

def box11439_0_gram72 : Tree 12 := .close 53 0x1075708387a0a71070a8a043a05240a1432142503240a253a04340a1a2414321425032402130432032a5a183a07340a1a241a78032708170425070a8a183a073a052a24140314321327081702170425070a8a052a241403142504310a183403181702170431070534053
private theorem box11439_0_gram72_checked : box11439_0_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram70_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram72_run (by decide +kernel)

def box11439_0_gram70 : Tree 12 := .split 4 0x82a585a3a7538753 0 5 (132702028681120) box11439_0_gram71 box11439_0_gram72
private theorem box11439_0_gram70_checked : box11439_0_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram66_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram70_run box11439_0_gram70_left_eq box11439_0_gram70_right_eq box11439_0_gram71_checked box11439_0_gram72_checked

def box11439_0_gram66 : Tree 12 := .split 1 0x87a3 3 5 (-45635627580518) box11439_0_gram67 box11439_0_gram70
private theorem box11439_0_gram66_checked : box11439_0_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram58_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram66_run box11439_0_gram66_left_eq box11439_0_gram66_right_eq box11439_0_gram67_checked box11439_0_gram70_checked

def box11439_0_gram58 : Tree 12 := .split 0 0x0 3 10 (-156520458802562) box11439_0_gram59 box11439_0_gram66
private theorem box11439_0_gram58_checked : box11439_0_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram57_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram58_run box11439_0_gram58_left_eq box11439_0_gram58_right_eq box11439_0_gram59_checked box11439_0_gram66_checked

private def box11439_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram57_right.bind (run row11439Orientation.signs 5 0x513053a8853053a88530))).map Grid.toRows)
private def box11439_0_gram73_run0 : Option (Grid 12) := box11439_0_gram73_run0Rows.map Grid.ofRows
private theorem box11439_0_gram73_run0_eq : (box11439_0_gram57_right.bind (run row11439Orientation.signs 5 0x513053a8853053a88530)) = box11439_0_gram73_run0 := by decide +kernel

private theorem box11439_0_gram73_run : box11439_0_gram57_right.bind (run row11439Orientation.signs 5 0x513053a8853053a88530) = box11439_0_gram73_run0 :=
  box11439_0_gram73_run0_eq

def box11439_0_gram73 : Tree 12 := .close 5 0x513053a8853053a88530
private theorem box11439_0_gram73_checked : box11439_0_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram57_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram73_run (by decide +kernel)

def box11439_0_gram57 : Tree 12 := .split 0 0x0 0 5 (156520458802562) box11439_0_gram58 box11439_0_gram73
private theorem box11439_0_gram57_checked : box11439_0_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram55_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram57_run box11439_0_gram57_left_eq box11439_0_gram57_right_eq box11439_0_gram58_checked box11439_0_gram73_checked

def box11439_0_gram55 : Tree 12 := .split 0 0x0 3 5 (-77661377087125) box11439_0_gram56 box11439_0_gram57
private theorem box11439_0_gram55_checked : box11439_0_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram54_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram55_run box11439_0_gram55_left_eq box11439_0_gram55_right_eq box11439_0_gram56_checked box11439_0_gram57_checked

private theorem box11439_0_gram74_run : box11439_0_gram54_right.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram54_right :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram54_right

private def box11439_0_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram54_right 0 0 3 5 (-77661377087125) false).map Grid.toRows)
private def box11439_0_gram74_left : Option (Grid 12) := box11439_0_gram74_leftRows.map Grid.ofRows
private theorem box11439_0_gram74_left_eq : splitChild? row11439Orientation.signs box11439_0_gram54_right 0 0 3 5 (-77661377087125) false = box11439_0_gram74_left := by decide +kernel

private def box11439_0_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram54_right 0 0 3 5 (-77661377087125) true).map Grid.toRows)
private def box11439_0_gram74_right : Option (Grid 12) := box11439_0_gram74_rightRows.map Grid.ofRows
private theorem box11439_0_gram74_right_eq : splitChild? row11439Orientation.signs box11439_0_gram54_right 0 0 3 5 (-77661377087125) true = box11439_0_gram74_right := by decide +kernel

private def box11439_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram74_left.bind (run row11439Orientation.signs 16 0xa043a052a34250424031425032404310a2435043403143104253405340314350))).map Grid.toRows)
private def box11439_0_gram75_run0 : Option (Grid 12) := box11439_0_gram75_run0Rows.map Grid.ofRows
private theorem box11439_0_gram75_run0_eq : (box11439_0_gram74_left.bind (run row11439Orientation.signs 16 0xa043a052a34250424031425032404310a2435043403143104253405340314350)) = box11439_0_gram75_run0 := by decide +kernel

private theorem box11439_0_gram75_run : box11439_0_gram74_left.bind (run row11439Orientation.signs 16 0xa043a052a34250424031425032404310a2435043403143104253405340314350) = box11439_0_gram75_run0 :=
  box11439_0_gram75_run0_eq

def box11439_0_gram75 : Tree 12 := .close 16 0xa043a052a34250424031425032404310a2435043403143104253405340314350
private theorem box11439_0_gram75_checked : box11439_0_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram74_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram75_run (by decide +kernel)

private theorem box11439_0_gram76_run : box11439_0_gram74_right.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram74_right :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram74_right

private def box11439_0_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram74_right 0 0 0 5 (156520458802562) false).map Grid.toRows)
private def box11439_0_gram76_left : Option (Grid 12) := box11439_0_gram76_leftRows.map Grid.ofRows
private theorem box11439_0_gram76_left_eq : splitChild? row11439Orientation.signs box11439_0_gram74_right 0 0 0 5 (156520458802562) false = box11439_0_gram76_left := by decide +kernel

private def box11439_0_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram74_right 0 0 0 5 (156520458802562) true).map Grid.toRows)
private def box11439_0_gram76_right : Option (Grid 12) := box11439_0_gram76_rightRows.map Grid.ofRows
private theorem box11439_0_gram76_right_eq : splitChild? row11439Orientation.signs box11439_0_gram74_right 0 0 0 5 (156520458802562) true = box11439_0_gram76_right := by decide +kernel

private theorem box11439_0_gram77_run : box11439_0_gram76_left.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram76_left :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram76_left

private def box11439_0_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram76_left 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box11439_0_gram77_left : Option (Grid 12) := box11439_0_gram77_leftRows.map Grid.ofRows
private theorem box11439_0_gram77_left_eq : splitChild? row11439Orientation.signs box11439_0_gram76_left 0 0 3 10 (-61246738316794) false = box11439_0_gram77_left := by decide +kernel

private def box11439_0_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram76_left 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box11439_0_gram77_right : Option (Grid 12) := box11439_0_gram77_rightRows.map Grid.ofRows
private theorem box11439_0_gram77_right_eq : splitChild? row11439Orientation.signs box11439_0_gram76_left 0 0 3 10 (-61246738316794) true = box11439_0_gram77_right := by decide +kernel

private theorem box11439_0_gram78_run : box11439_0_gram77_left.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram77_left :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram77_left

private def box11439_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram77_left 0 0 3 5 (-45635627580518) false).map Grid.toRows)
private def box11439_0_gram78_left : Option (Grid 12) := box11439_0_gram78_leftRows.map Grid.ofRows
private theorem box11439_0_gram78_left_eq : splitChild? row11439Orientation.signs box11439_0_gram77_left 0 0 3 5 (-45635627580518) false = box11439_0_gram78_left := by decide +kernel

private def box11439_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram77_left 0 0 3 5 (-45635627580518) true).map Grid.toRows)
private def box11439_0_gram78_right : Option (Grid 12) := box11439_0_gram78_rightRows.map Grid.ofRows
private theorem box11439_0_gram78_right_eq : splitChild? row11439Orientation.signs box11439_0_gram77_left 0 0 3 5 (-45635627580518) true = box11439_0_gram78_right := by decide +kernel

private def box11439_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram78_left.bind (run row11439Orientation.signs 32 0x10a440a3a043a352a152a0525132a271324140312130432032a5a183a2434031327081704250431070a570838753a05240314310a27585a3a7534253a053405340314350))).map Grid.toRows)
private def box11439_0_gram79_run0 : Option (Grid 12) := box11439_0_gram79_run0Rows.map Grid.ofRows
private theorem box11439_0_gram79_run0_eq : (box11439_0_gram78_left.bind (run row11439Orientation.signs 32 0x10a440a3a043a352a152a0525132a271324140312130432032a5a183a2434031327081704250431070a570838753a05240314310a27585a3a7534253a053405340314350)) = box11439_0_gram79_run0 := by decide +kernel

private def box11439_0_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram79_run0.bind (run row11439Orientation.signs 2 0x10a440a3))).map Grid.toRows)
private def box11439_0_gram79_run32 : Option (Grid 12) := box11439_0_gram79_run32Rows.map Grid.ofRows
private theorem box11439_0_gram79_run32_eq : (box11439_0_gram79_run0.bind (run row11439Orientation.signs 2 0x10a440a3)) = box11439_0_gram79_run32 := by decide +kernel

private theorem box11439_0_gram79_run : box11439_0_gram78_left.bind (run row11439Orientation.signs 34 0x10a440a3a043a352a152a0525132a271324140312130432032a5a183a2434031327081704250431070a570838753a05240314310a27585a3a7534253a053405340314350) = box11439_0_gram79_run32 :=
  run_from_eq row11439Orientation.signs 32 2 0x10a440a3a043a352a152a0525132a271324140312130432032a5a183a2434031327081704250431070a570838753a05240314310a27585a3a7534253a053405340314350 box11439_0_gram79_run0_eq (box11439_0_gram79_run32_eq)

def box11439_0_gram79 : Tree 12 := .close 34 0x10a440a3a043a352a152a0525132a271324140312130432032a5a183a2434031327081704250431070a570838753a05240314310a27585a3a7534253a053405340314350
private theorem box11439_0_gram79_checked : box11439_0_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram78_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram79_run (by decide +kernel)

private theorem box11439_0_gram80_run : box11439_0_gram78_right.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram78_right :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram78_right

private def box11439_0_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram78_right 0 0 0 5 (132702028681120) false).map Grid.toRows)
private def box11439_0_gram80_left : Option (Grid 12) := box11439_0_gram80_leftRows.map Grid.ofRows
private theorem box11439_0_gram80_left_eq : splitChild? row11439Orientation.signs box11439_0_gram78_right 0 0 0 5 (132702028681120) false = box11439_0_gram80_left := by decide +kernel

private def box11439_0_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram78_right 0 0 0 5 (132702028681120) true).map Grid.toRows)
private def box11439_0_gram80_right : Option (Grid 12) := box11439_0_gram80_rightRows.map Grid.ofRows
private theorem box11439_0_gram80_right_eq : splitChild? row11439Orientation.signs box11439_0_gram78_right 0 0 0 5 (132702028681120) true = box11439_0_gram80_right := by decide +kernel

private def box11439_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram80_left.bind (run row11439Orientation.signs 11 0xa253a243432143504250325021303210405121505130))).map Grid.toRows)
private def box11439_0_gram81_run0 : Option (Grid 12) := box11439_0_gram81_run0Rows.map Grid.ofRows
private theorem box11439_0_gram81_run0_eq : (box11439_0_gram80_left.bind (run row11439Orientation.signs 11 0xa253a243432143504250325021303210405121505130)) = box11439_0_gram81_run0 := by decide +kernel

private theorem box11439_0_gram81_run : box11439_0_gram80_left.bind (run row11439Orientation.signs 11 0xa253a243432143504250325021303210405121505130) = box11439_0_gram81_run0 :=
  box11439_0_gram81_run0_eq

def box11439_0_gram81 : Tree 12 := .close 11 0xa253a243432143504250325021303210405121505130
private theorem box11439_0_gram81_checked : box11439_0_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram80_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram81_run (by decide +kernel)

private def box11439_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram80_right.bind (run row11439Orientation.signs 20 0x3241213032a5a24332412130432032a5a24340314321425032104031217043107053405340314350))).map Grid.toRows)
private def box11439_0_gram82_run0 : Option (Grid 12) := box11439_0_gram82_run0Rows.map Grid.ofRows
private theorem box11439_0_gram82_run0_eq : (box11439_0_gram80_right.bind (run row11439Orientation.signs 20 0x3241213032a5a24332412130432032a5a24340314321425032104031217043107053405340314350)) = box11439_0_gram82_run0 := by decide +kernel

private theorem box11439_0_gram82_run : box11439_0_gram80_right.bind (run row11439Orientation.signs 20 0x3241213032a5a24332412130432032a5a24340314321425032104031217043107053405340314350) = box11439_0_gram82_run0 :=
  box11439_0_gram82_run0_eq

def box11439_0_gram82 : Tree 12 := .close 20 0x3241213032a5a24332412130432032a5a24340314321425032104031217043107053405340314350
private theorem box11439_0_gram82_checked : box11439_0_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram80_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram82_run (by decide +kernel)

def box11439_0_gram80 : Tree 12 := .split 0 0x0 0 5 (132702028681120) box11439_0_gram81 box11439_0_gram82
private theorem box11439_0_gram80_checked : box11439_0_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram78_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram80_run box11439_0_gram80_left_eq box11439_0_gram80_right_eq box11439_0_gram81_checked box11439_0_gram82_checked

def box11439_0_gram78 : Tree 12 := .split 0 0x0 3 5 (-45635627580518) box11439_0_gram79 box11439_0_gram80
private theorem box11439_0_gram78_checked : box11439_0_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram77_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram78_run box11439_0_gram78_left_eq box11439_0_gram78_right_eq box11439_0_gram79_checked box11439_0_gram80_checked

private def box11439_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram77_right.bind (run row11439Orientation.signs 4 0x4250403143a5a183))).map Grid.toRows)
private def box11439_0_gram83_run0 : Option (Grid 12) := box11439_0_gram83_run0Rows.map Grid.ofRows
private theorem box11439_0_gram83_run0_eq : (box11439_0_gram77_right.bind (run row11439Orientation.signs 4 0x4250403143a5a183)) = box11439_0_gram83_run0 := by decide +kernel

private theorem box11439_0_gram83_run : box11439_0_gram77_right.bind (run row11439Orientation.signs 4 0x4250403143a5a183) = box11439_0_gram83_run0 :=
  box11439_0_gram83_run0_eq

private def box11439_0_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram83_run0 0 0 3 5 (-45635627580518) false).map Grid.toRows)
private def box11439_0_gram83_left : Option (Grid 12) := box11439_0_gram83_leftRows.map Grid.ofRows
private theorem box11439_0_gram83_left_eq : splitChild? row11439Orientation.signs box11439_0_gram83_run0 0 0 3 5 (-45635627580518) false = box11439_0_gram83_left := by decide +kernel

private def box11439_0_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram83_run0 0 0 3 5 (-45635627580518) true).map Grid.toRows)
private def box11439_0_gram83_right : Option (Grid 12) := box11439_0_gram83_rightRows.map Grid.ofRows
private theorem box11439_0_gram83_right_eq : splitChild? row11439Orientation.signs box11439_0_gram83_run0 0 0 3 5 (-45635627580518) true = box11439_0_gram83_right := by decide +kernel

private def box11439_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram83_left.bind (run row11439Orientation.signs 18 0xa352a342a432a271324142502130432042a774a532a5a275a154a7534053403143505130))).map Grid.toRows)
private def box11439_0_gram84_run0 : Option (Grid 12) := box11439_0_gram84_run0Rows.map Grid.ofRows
private theorem box11439_0_gram84_run0_eq : (box11439_0_gram83_left.bind (run row11439Orientation.signs 18 0xa352a342a432a271324142502130432042a774a532a5a275a154a7534053403143505130)) = box11439_0_gram84_run0 := by decide +kernel

private theorem box11439_0_gram84_run : box11439_0_gram83_left.bind (run row11439Orientation.signs 18 0xa352a342a432a271324142502130432042a774a532a5a275a154a7534053403143505130) = box11439_0_gram84_run0 :=
  box11439_0_gram84_run0_eq

def box11439_0_gram84 : Tree 12 := .close 18 0xa352a342a432a271324142502130432042a774a532a5a275a154a7534053403143505130
private theorem box11439_0_gram84_checked : box11439_0_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram83_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram84_run (by decide +kernel)

private def box11439_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram83_right.bind (run row11439Orientation.signs 2 0x32707053))).map Grid.toRows)
private def box11439_0_gram85_run0 : Option (Grid 12) := box11439_0_gram85_run0Rows.map Grid.ofRows
private theorem box11439_0_gram85_run0_eq : (box11439_0_gram83_right.bind (run row11439Orientation.signs 2 0x32707053)) = box11439_0_gram85_run0 := by decide +kernel

private theorem box11439_0_gram85_run : box11439_0_gram83_right.bind (run row11439Orientation.signs 2 0x32707053) = box11439_0_gram85_run0 :=
  box11439_0_gram85_run0_eq

private def box11439_0_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram85_run0 0 0 0 5 (132702028681120) false).map Grid.toRows)
private def box11439_0_gram85_left : Option (Grid 12) := box11439_0_gram85_leftRows.map Grid.ofRows
private theorem box11439_0_gram85_left_eq : splitChild? row11439Orientation.signs box11439_0_gram85_run0 0 0 0 5 (132702028681120) false = box11439_0_gram85_left := by decide +kernel

private def box11439_0_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram85_run0 0 0 0 5 (132702028681120) true).map Grid.toRows)
private def box11439_0_gram85_right : Option (Grid 12) := box11439_0_gram85_rightRows.map Grid.ofRows
private theorem box11439_0_gram85_right_eq : splitChild? row11439Orientation.signs box11439_0_gram85_run0 0 0 0 5 (132702028681120) true = box11439_0_gram85_right := by decide +kernel

private def box11439_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram85_left.bind (run row11439Orientation.signs 10 0xa432432143504250325021303210405121505130))).map Grid.toRows)
private def box11439_0_gram86_run0 : Option (Grid 12) := box11439_0_gram86_run0Rows.map Grid.ofRows
private theorem box11439_0_gram86_run0_eq : (box11439_0_gram85_left.bind (run row11439Orientation.signs 10 0xa432432143504250325021303210405121505130)) = box11439_0_gram86_run0 := by decide +kernel

private theorem box11439_0_gram86_run : box11439_0_gram85_left.bind (run row11439Orientation.signs 10 0xa432432143504250325021303210405121505130) = box11439_0_gram86_run0 :=
  box11439_0_gram86_run0_eq

def box11439_0_gram86 : Tree 12 := .close 10 0xa432432143504250325021303210405121505130
private theorem box11439_0_gram86_checked : box11439_0_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram85_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram86_run (by decide +kernel)

private def box11439_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram85_right.bind (run row11439Orientation.signs 8 0xa253a2433241213032a5a24343504250))).map Grid.toRows)
private def box11439_0_gram87_run0 : Option (Grid 12) := box11439_0_gram87_run0Rows.map Grid.ofRows
private theorem box11439_0_gram87_run0_eq : (box11439_0_gram85_right.bind (run row11439Orientation.signs 8 0xa253a2433241213032a5a24343504250)) = box11439_0_gram87_run0 := by decide +kernel

private theorem box11439_0_gram87_run : box11439_0_gram85_right.bind (run row11439Orientation.signs 8 0xa253a2433241213032a5a24343504250) = box11439_0_gram87_run0 :=
  box11439_0_gram87_run0_eq

def box11439_0_gram87 : Tree 12 := .close 8 0xa253a2433241213032a5a24343504250
private theorem box11439_0_gram87_checked : box11439_0_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram85_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram87_run (by decide +kernel)

def box11439_0_gram85 : Tree 12 := .split 2 0x32707053 0 5 (132702028681120) box11439_0_gram86 box11439_0_gram87
private theorem box11439_0_gram85_checked : box11439_0_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram83_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram85_run box11439_0_gram85_left_eq box11439_0_gram85_right_eq box11439_0_gram86_checked box11439_0_gram87_checked

def box11439_0_gram83 : Tree 12 := .split 4 0x4250403143a5a183 3 5 (-45635627580518) box11439_0_gram84 box11439_0_gram85
private theorem box11439_0_gram83_checked : box11439_0_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram77_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram83_run box11439_0_gram83_left_eq box11439_0_gram83_right_eq box11439_0_gram84_checked box11439_0_gram85_checked

def box11439_0_gram77 : Tree 12 := .split 0 0x0 3 10 (-61246738316794) box11439_0_gram78 box11439_0_gram83
private theorem box11439_0_gram77_checked : box11439_0_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram76_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram77_run box11439_0_gram77_left_eq box11439_0_gram77_right_eq box11439_0_gram78_checked box11439_0_gram83_checked

private def box11439_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram76_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052))).map Grid.toRows)
private def box11439_0_gram88_run0 : Option (Grid 12) := box11439_0_gram88_run0Rows.map Grid.ofRows
private theorem box11439_0_gram88_run0_eq : (box11439_0_gram76_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052)) = box11439_0_gram88_run0 := by decide +kernel

private theorem box11439_0_gram88_run : box11439_0_gram76_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052) = box11439_0_gram88_run0 :=
  box11439_0_gram88_run0_eq

def box11439_0_gram88 : Tree 12 := .close 10 0x3241213032a5a243324121704250431040537052
private theorem box11439_0_gram88_checked : box11439_0_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram76_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram88_run (by decide +kernel)

def box11439_0_gram76 : Tree 12 := .split 0 0x0 0 5 (156520458802562) box11439_0_gram77 box11439_0_gram88
private theorem box11439_0_gram76_checked : box11439_0_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram74_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram76_run box11439_0_gram76_left_eq box11439_0_gram76_right_eq box11439_0_gram77_checked box11439_0_gram88_checked

def box11439_0_gram74 : Tree 12 := .split 0 0x0 3 5 (-77661377087125) box11439_0_gram75 box11439_0_gram76
private theorem box11439_0_gram74_checked : box11439_0_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram54_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram74_run box11439_0_gram74_left_eq box11439_0_gram74_right_eq box11439_0_gram75_checked box11439_0_gram76_checked

def box11439_0_gram54 : Tree 12 := .split 1 0x6052 3 10 (-108883598559678) box11439_0_gram55 box11439_0_gram74
theorem box11439_0_gram54_checked : box11439_0_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram54_run box11439_0_gram54_left_eq box11439_0_gram54_right_eq box11439_0_gram55_checked box11439_0_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
