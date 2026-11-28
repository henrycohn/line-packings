module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.Bounds

/-! # Gram checks for row 11439 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram0_right.bind (run row11439Orientation.signs 3 0x327070526052))).map Grid.toRows)
private def box11439_4_gram58_run0 : Option (Grid 12) := box11439_4_gram58_run0Rows.map Grid.ofRows
private theorem box11439_4_gram58_run0_eq : (box11439_4_gram0_right.bind (run row11439Orientation.signs 3 0x327070526052)) = box11439_4_gram58_run0 := by decide +kernel

private theorem box11439_4_gram58_run : box11439_4_gram0_right.bind (run row11439Orientation.signs 3 0x327070526052) = box11439_4_gram58_run0 :=
  box11439_4_gram58_run0_eq

private def box11439_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram58_run0 0 0 3 10 (-111770001300544) false).map Grid.toRows)
private def box11439_4_gram58_left : Option (Grid 12) := box11439_4_gram58_leftRows.map Grid.ofRows
private theorem box11439_4_gram58_left_eq : splitChild? row11439Orientation.signs box11439_4_gram58_run0 0 0 3 10 (-111770001300544) false = box11439_4_gram58_left := by decide +kernel

private def box11439_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram58_run0 0 0 3 10 (-111770001300544) true).map Grid.toRows)
private def box11439_4_gram58_right : Option (Grid 12) := box11439_4_gram58_rightRows.map Grid.ofRows
private theorem box11439_4_gram58_right_eq : splitChild? row11439Orientation.signs box11439_4_gram58_run0 0 0 3 10 (-111770001300544) true = box11439_4_gram58_right := by decide +kernel

private theorem box11439_4_gram59_run : box11439_4_gram58_left.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram58_left :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram58_left

private def box11439_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram58_left 0 0 3 5 (-77036139078541) false).map Grid.toRows)
private def box11439_4_gram59_left : Option (Grid 12) := box11439_4_gram59_leftRows.map Grid.ofRows
private theorem box11439_4_gram59_left_eq : splitChild? row11439Orientation.signs box11439_4_gram58_left 0 0 3 5 (-77036139078541) false = box11439_4_gram59_left := by decide +kernel

private def box11439_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram58_left 0 0 3 5 (-77036139078541) true).map Grid.toRows)
private def box11439_4_gram59_right : Option (Grid 12) := box11439_4_gram59_rightRows.map Grid.ofRows
private theorem box11439_4_gram59_right_eq : splitChild? row11439Orientation.signs box11439_4_gram58_left 0 0 3 5 (-77036139078541) true = box11439_4_gram59_right := by decide +kernel

private def box11439_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram59_left.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_4_gram60_run0 : Option (Grid 12) := box11439_4_gram60_run0Rows.map Grid.ofRows
private theorem box11439_4_gram60_run0_eq : (box11439_4_gram59_left.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_4_gram60_run0 := by decide +kernel

private theorem box11439_4_gram60_run : box11439_4_gram59_left.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_4_gram60_run0 :=
  box11439_4_gram60_run0_eq

def box11439_4_gram60 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_4_gram60_checked : box11439_4_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram59_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram60_run (by decide +kernel)

private theorem box11439_4_gram61_run : box11439_4_gram59_right.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram59_right :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram59_right

private def box11439_4_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram59_right 0 0 0 5 (158702531986860) false).map Grid.toRows)
private def box11439_4_gram61_left : Option (Grid 12) := box11439_4_gram61_leftRows.map Grid.ofRows
private theorem box11439_4_gram61_left_eq : splitChild? row11439Orientation.signs box11439_4_gram59_right 0 0 0 5 (158702531986860) false = box11439_4_gram61_left := by decide +kernel

private def box11439_4_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram59_right 0 0 0 5 (158702531986860) true).map Grid.toRows)
private def box11439_4_gram61_right : Option (Grid 12) := box11439_4_gram61_rightRows.map Grid.ofRows
private theorem box11439_4_gram61_right_eq : splitChild? row11439Orientation.signs box11439_4_gram59_right 0 0 0 5 (158702531986860) true = box11439_4_gram61_right := by decide +kernel

private theorem box11439_4_gram62_run : box11439_4_gram61_left.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram61_left :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram61_left

private def box11439_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram61_left 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box11439_4_gram62_left : Option (Grid 12) := box11439_4_gram62_leftRows.map Grid.ofRows
private theorem box11439_4_gram62_left_eq : splitChild? row11439Orientation.signs box11439_4_gram61_left 0 0 3 10 (-158702531986861) false = box11439_4_gram62_left := by decide +kernel

private def box11439_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram61_left 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box11439_4_gram62_right : Option (Grid 12) := box11439_4_gram62_rightRows.map Grid.ofRows
private theorem box11439_4_gram62_right_eq : splitChild? row11439Orientation.signs box11439_4_gram61_left 0 0 3 10 (-158702531986861) true = box11439_4_gram62_right := by decide +kernel

private def box11439_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram62_left.bind (run row11439Orientation.signs 3 0x708387a3a753))).map Grid.toRows)
private def box11439_4_gram63_run0 : Option (Grid 12) := box11439_4_gram63_run0Rows.map Grid.ofRows
private theorem box11439_4_gram63_run0_eq : (box11439_4_gram62_left.bind (run row11439Orientation.signs 3 0x708387a3a753)) = box11439_4_gram63_run0 := by decide +kernel

private theorem box11439_4_gram63_run : box11439_4_gram62_left.bind (run row11439Orientation.signs 3 0x708387a3a753) = box11439_4_gram63_run0 :=
  box11439_4_gram63_run0_eq

private def box11439_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram63_run0 0 0 3 5 (-47865678491628) false).map Grid.toRows)
private def box11439_4_gram63_left : Option (Grid 12) := box11439_4_gram63_leftRows.map Grid.ofRows
private theorem box11439_4_gram63_left_eq : splitChild? row11439Orientation.signs box11439_4_gram63_run0 0 0 3 5 (-47865678491628) false = box11439_4_gram63_left := by decide +kernel

private def box11439_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram63_run0 0 0 3 5 (-47865678491628) true).map Grid.toRows)
private def box11439_4_gram63_right : Option (Grid 12) := box11439_4_gram63_rightRows.map Grid.ofRows
private theorem box11439_4_gram63_right_eq : splitChild? row11439Orientation.signs box11439_4_gram63_run0 0 0 3 5 (-47865678491628) true = box11439_4_gram63_right := by decide +kernel

private def box11439_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram63_left.bind (run row11439Orientation.signs 6 0xa38585a3853053a885a38530))).map Grid.toRows)
private def box11439_4_gram64_run0 : Option (Grid 12) := box11439_4_gram64_run0Rows.map Grid.ofRows
private theorem box11439_4_gram64_run0_eq : (box11439_4_gram63_left.bind (run row11439Orientation.signs 6 0xa38585a3853053a885a38530)) = box11439_4_gram64_run0 := by decide +kernel

private theorem box11439_4_gram64_run : box11439_4_gram63_left.bind (run row11439Orientation.signs 6 0xa38585a3853053a885a38530) = box11439_4_gram64_run0 :=
  box11439_4_gram64_run0_eq

def box11439_4_gram64 : Tree 12 := .close 6 0xa38585a3853053a885a38530
private theorem box11439_4_gram64_checked : box11439_4_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram63_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram64_run (by decide +kernel)

private def box11439_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram63_right.bind (run row11439Orientation.signs 32 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a860a8ba76a38587a3a183708385738073a7537053a0718670813076ba53a860a8ba76a38587a3a183708385738073a753a0718670813076ba53a8ba76a38587a3a183708385738073a7537053607276ba53a8ba76a38587a38573a753a0528271213076ba53a8ba76a276a38587a385738273a75387533270813076ba53a8ba76a38587a3708385738073a75376ba53a8ba76a38587a38573a753705376a1612053a8a38587a3a18385732130a37587a3a7533270817053a8a3758573a7537053))).map Grid.toRows)
private def box11439_4_gram65_run0 : Option (Grid 12) := box11439_4_gram65_run0Rows.map Grid.ofRows
private theorem box11439_4_gram65_run0_eq : (box11439_4_gram63_right.bind (run row11439Orientation.signs 32 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a860a8ba76a38587a3a183708385738073a7537053a0718670813076ba53a860a8ba76a38587a3a183708385738073a753a0718670813076ba53a8ba76a38587a3a183708385738073a7537053607276ba53a8ba76a38587a38573a753a0528271213076ba53a8ba76a276a38587a385738273a75387533270813076ba53a8ba76a38587a3708385738073a75376ba53a8ba76a38587a38573a753705376a1612053a8a38587a3a18385732130a37587a3a7533270817053a8a3758573a7537053)) = box11439_4_gram65_run0 := by decide +kernel

private def box11439_4_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram65_run0.bind (run row11439Orientation.signs 32 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a860a8ba76a38587a3a183708385738073a7537053a0718670813076ba53a860a8ba76a38587a3a183708385738073a753a0718670813076ba53a8ba76a38587a3a183708385738073a7537053607276ba53a8ba76a38587a38573a753a0528271213076ba53a8ba76a276a38587a385738273a75387533270813076ba53a8ba76))).map Grid.toRows)
private def box11439_4_gram65_run32 : Option (Grid 12) := box11439_4_gram65_run32Rows.map Grid.ofRows
private theorem box11439_4_gram65_run32_eq : (box11439_4_gram65_run0.bind (run row11439Orientation.signs 32 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a860a8ba76a38587a3a183708385738073a7537053a0718670813076ba53a860a8ba76a38587a3a183708385738073a753a0718670813076ba53a8ba76a38587a3a183708385738073a7537053607276ba53a8ba76a38587a38573a753a0528271213076ba53a8ba76a276a38587a385738273a75387533270813076ba53a8ba76)) = box11439_4_gram65_run32 := by decide +kernel

private def box11439_4_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram65_run32.bind (run row11439Orientation.signs 32 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a860a8ba76a38587a3a183708385738073a7537053a0718670813076ba53a860a8ba76a38587a3a183708385738073a753a0718670813076ba53a8ba76a38587a3))).map Grid.toRows)
private def box11439_4_gram65_run64 : Option (Grid 12) := box11439_4_gram65_run64Rows.map Grid.ofRows
private theorem box11439_4_gram65_run64_eq : (box11439_4_gram65_run32.bind (run row11439Orientation.signs 32 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a860a8ba76a38587a3a183708385738073a7537053a0718670813076ba53a860a8ba76a38587a3a183708385738073a753a0718670813076ba53a8ba76a38587a3)) = box11439_4_gram65_run64 := by decide +kernel

private def box11439_4_gram65_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram65_run64.bind (run row11439Orientation.signs 24 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a8))).map Grid.toRows)
private def box11439_4_gram65_run96 : Option (Grid 12) := box11439_4_gram65_run96Rows.map Grid.ofRows
private theorem box11439_4_gram65_run96_eq : (box11439_4_gram65_run64.bind (run row11439Orientation.signs 24 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a8)) = box11439_4_gram65_run96 := by decide +kernel

private theorem box11439_4_gram65_run : box11439_4_gram63_right.bind (run row11439Orientation.signs 120 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a860a8ba76a38587a3a183708385738073a7537053a0718670813076ba53a860a8ba76a38587a3a183708385738073a753a0718670813076ba53a8ba76a38587a3a183708385738073a7537053607276ba53a8ba76a38587a38573a753a0528271213076ba53a8ba76a276a38587a385738273a75387533270813076ba53a8ba76a38587a3708385738073a75376ba53a8ba76a38587a38573a753705376a1612053a8a38587a3a18385732130a37587a3a7533270817053a8a3758573a7537053) = box11439_4_gram65_run96 :=
  run_from_eq row11439Orientation.signs 32 88 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a860a8ba76a38587a3a183708385738073a7537053a0718670813076ba53a860a8ba76a38587a3a183708385738073a753a0718670813076ba53a8ba76a38587a3a183708385738073a7537053607276ba53a8ba76a38587a38573a753a0528271213076ba53a8ba76a276a38587a385738273a75387533270813076ba53a8ba76a38587a3708385738073a75376ba53a8ba76a38587a38573a753705376a1612053a8a38587a3a18385732130a37587a3a7533270817053a8a3758573a7537053 box11439_4_gram65_run0_eq (run_from_eq row11439Orientation.signs 32 56 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a860a8ba76a38587a3a183708385738073a7537053a0718670813076ba53a860a8ba76a38587a3a183708385738073a753a0718670813076ba53a8ba76a38587a3a183708385738073a7537053607276ba53a8ba76a38587a38573a753a0528271213076ba53a8ba76a276a38587a385738273a75387533270813076ba53a8ba76 box11439_4_gram65_run32_eq (run_from_eq row11439Orientation.signs 32 24 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a860a8ba76a38587a3a183708385738073a7537053a0718670813076ba53a860a8ba76a38587a3a183708385738073a753a0718670813076ba53a8ba76a38587a3 box11439_4_gram65_run64_eq (box11439_4_gram65_run96_eq)))

private def box11439_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram65_run96 0 0 0 5 (135236266643701) false).map Grid.toRows)
private def box11439_4_gram65_left : Option (Grid 12) := box11439_4_gram65_leftRows.map Grid.ofRows
private theorem box11439_4_gram65_left_eq : splitChild? row11439Orientation.signs box11439_4_gram65_run96 0 0 0 5 (135236266643701) false = box11439_4_gram65_left := by decide +kernel

private def box11439_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram65_run96 0 0 0 5 (135236266643701) true).map Grid.toRows)
private def box11439_4_gram65_right : Option (Grid 12) := box11439_4_gram65_rightRows.map Grid.ofRows
private theorem box11439_4_gram65_right_eq : splitChild? row11439Orientation.signs box11439_4_gram65_run96 0 0 0 5 (135236266643701) true = box11439_4_gram65_right := by decide +kernel

private def box11439_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram65_left.bind (run row11439Orientation.signs 20 0x60a880a66085a08365825082865280526052653265a03250852063a860a882a68672a05282506520))).map Grid.toRows)
private def box11439_4_gram66_run0 : Option (Grid 12) := box11439_4_gram66_run0Rows.map Grid.ofRows
private theorem box11439_4_gram66_run0_eq : (box11439_4_gram65_left.bind (run row11439Orientation.signs 20 0x60a880a66085a08365825082865280526052653265a03250852063a860a882a68672a05282506520)) = box11439_4_gram66_run0 := by decide +kernel

private theorem box11439_4_gram66_run : box11439_4_gram65_left.bind (run row11439Orientation.signs 20 0x60a880a66085a08365825082865280526052653265a03250852063a860a882a68672a05282506520) = box11439_4_gram66_run0 :=
  box11439_4_gram66_run0_eq

def box11439_4_gram66 : Tree 12 := .close 20 0x60a880a66085a08365825082865280526052653265a03250852063a860a882a68672a05282506520
private theorem box11439_4_gram66_checked : box11439_4_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram65_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram66_run (by decide +kernel)

private def box11439_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram65_right.bind (run row11439Orientation.signs 5 0x852082a6867280528250))).map Grid.toRows)
private def box11439_4_gram67_run0 : Option (Grid 12) := box11439_4_gram67_run0Rows.map Grid.ofRows
private theorem box11439_4_gram67_run0_eq : (box11439_4_gram65_right.bind (run row11439Orientation.signs 5 0x852082a6867280528250)) = box11439_4_gram67_run0 := by decide +kernel

private theorem box11439_4_gram67_run : box11439_4_gram65_right.bind (run row11439Orientation.signs 5 0x852082a6867280528250) = box11439_4_gram67_run0 :=
  box11439_4_gram67_run0_eq

def box11439_4_gram67 : Tree 12 := .close 5 0x852082a6867280528250
private theorem box11439_4_gram67_checked : box11439_4_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram65_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram67_run (by decide +kernel)

def box11439_4_gram65 : Tree 12 := .split 120 0x76ba82a6ba7687a385738073a753867076ba53a860a8ba76a38587a3708385738073a75387537053a071867076ba53a860a8ba76a38587a3a183708385738073a7537053a0718670813076ba53a860a8ba76a38587a3a183708385738073a753a0718670813076ba53a8ba76a38587a3a183708385738073a7537053607276ba53a8ba76a38587a38573a753a0528271213076ba53a8ba76a276a38587a385738273a75387533270813076ba53a8ba76a38587a3708385738073a75376ba53a8ba76a38587a38573a753705376a1612053a8a38587a3a18385732130a37587a3a7533270817053a8a3758573a7537053 0 5 (135236266643701) box11439_4_gram66 box11439_4_gram67
private theorem box11439_4_gram65_checked : box11439_4_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram63_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram65_run box11439_4_gram65_left_eq box11439_4_gram65_right_eq box11439_4_gram66_checked box11439_4_gram67_checked

def box11439_4_gram63 : Tree 12 := .split 3 0x708387a3a753 3 5 (-47865678491628) box11439_4_gram64 box11439_4_gram65
private theorem box11439_4_gram63_checked : box11439_4_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram62_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram63_run box11439_4_gram63_left_eq box11439_4_gram63_right_eq box11439_4_gram64_checked box11439_4_gram65_checked

private def box11439_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram62_right.bind (run row11439Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box11439_4_gram68_run0 : Option (Grid 12) := box11439_4_gram68_run0Rows.map Grid.ofRows
private theorem box11439_4_gram68_run0_eq : (box11439_4_gram62_right.bind (run row11439Orientation.signs 1 0x87a3)) = box11439_4_gram68_run0 := by decide +kernel

private theorem box11439_4_gram68_run : box11439_4_gram62_right.bind (run row11439Orientation.signs 1 0x87a3) = box11439_4_gram68_run0 :=
  box11439_4_gram68_run0_eq

private def box11439_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram68_run0 0 0 3 5 (-47470539503226) false).map Grid.toRows)
private def box11439_4_gram68_left : Option (Grid 12) := box11439_4_gram68_leftRows.map Grid.ofRows
private theorem box11439_4_gram68_left_eq : splitChild? row11439Orientation.signs box11439_4_gram68_run0 0 0 3 5 (-47470539503226) false = box11439_4_gram68_left := by decide +kernel

private def box11439_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram68_run0 0 0 3 5 (-47470539503226) true).map Grid.toRows)
private def box11439_4_gram68_right : Option (Grid 12) := box11439_4_gram68_rightRows.map Grid.ofRows
private theorem box11439_4_gram68_right_eq : splitChild? row11439Orientation.signs box11439_4_gram68_run0 0 0 3 5 (-47470539503226) true = box11439_4_gram68_right := by decide +kernel

private def box11439_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram68_left.bind (run row11439Orientation.signs 32 0x8530852082a55082805285a082a5a083a052805285a08250a083a253a043a052805240a18271823132402130431082a572a532a5a2438172a05240a14250324082302130a710431082a5a243a043a05240a14250a24032404310a043a05240a1a2712130a043a052a271a24140314250324021304310a183403132708170425043107083a073807387534031431085a3a753425370534053403143508530))).map Grid.toRows)
private def box11439_4_gram69_run0 : Option (Grid 12) := box11439_4_gram69_run0Rows.map Grid.ofRows
private theorem box11439_4_gram69_run0_eq : (box11439_4_gram68_left.bind (run row11439Orientation.signs 32 0x8530852082a55082805285a082a5a083a052805285a08250a083a253a043a052805240a18271823132402130431082a572a532a5a2438172a05240a14250324082302130a710431082a5a243a043a05240a14250a24032404310a043a05240a1a2712130a043a052a271a24140314250324021304310a183403132708170425043107083a073807387534031431085a3a753425370534053403143508530)) = box11439_4_gram69_run0 := by decide +kernel

private def box11439_4_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram69_run0.bind (run row11439Orientation.signs 32 0x8530852082a55082805285a082a5a083a052805285a08250a083a253a043a052805240a18271823132402130431082a572a532a5a2438172a05240a14250324082302130a710431082a5a243a043a05240a14250a24032404310a043a052))).map Grid.toRows)
private def box11439_4_gram69_run32 : Option (Grid 12) := box11439_4_gram69_run32Rows.map Grid.ofRows
private theorem box11439_4_gram69_run32_eq : (box11439_4_gram69_run0.bind (run row11439Orientation.signs 32 0x8530852082a55082805285a082a5a083a052805285a08250a083a253a043a052805240a18271823132402130431082a572a532a5a2438172a05240a14250324082302130a710431082a5a243a043a05240a14250a24032404310a043a052)) = box11439_4_gram69_run32 := by decide +kernel

private def box11439_4_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram69_run32.bind (run row11439Orientation.signs 15 0x8530852082a55082805285a082a5a083a052805285a08250a083a253a043))).map Grid.toRows)
private def box11439_4_gram69_run64 : Option (Grid 12) := box11439_4_gram69_run64Rows.map Grid.ofRows
private theorem box11439_4_gram69_run64_eq : (box11439_4_gram69_run32.bind (run row11439Orientation.signs 15 0x8530852082a55082805285a082a5a083a052805285a08250a083a253a043)) = box11439_4_gram69_run64 := by decide +kernel

private theorem box11439_4_gram69_run : box11439_4_gram68_left.bind (run row11439Orientation.signs 79 0x8530852082a55082805285a082a5a083a052805285a08250a083a253a043a052805240a18271823132402130431082a572a532a5a2438172a05240a14250324082302130a710431082a5a243a043a05240a14250a24032404310a043a05240a1a2712130a043a052a271a24140314250324021304310a183403132708170425043107083a073807387534031431085a3a753425370534053403143508530) = box11439_4_gram69_run64 :=
  run_from_eq row11439Orientation.signs 32 47 0x8530852082a55082805285a082a5a083a052805285a08250a083a253a043a052805240a18271823132402130431082a572a532a5a2438172a05240a14250324082302130a710431082a5a243a043a05240a14250a24032404310a043a05240a1a2712130a043a052a271a24140314250324021304310a183403132708170425043107083a073807387534031431085a3a753425370534053403143508530 box11439_4_gram69_run0_eq (run_from_eq row11439Orientation.signs 32 15 0x8530852082a55082805285a082a5a083a052805285a08250a083a253a043a052805240a18271823132402130431082a572a532a5a2438172a05240a14250324082302130a710431082a5a243a043a05240a14250a24032404310a043a052 box11439_4_gram69_run32_eq (box11439_4_gram69_run64_eq))

def box11439_4_gram69 : Tree 12 := .close 79 0x8530852082a55082805285a082a5a083a052805285a08250a083a253a043a052805240a18271823132402130431082a572a532a5a2438172a05240a14250324082302130a710431082a5a243a043a05240a14250a24032404310a043a05240a1a2712130a043a052a271a24140314250324021304310a183403132708170425043107083a073807387534031431085a3a753425370534053403143508530
private theorem box11439_4_gram69_checked : box11439_4_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram68_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram69_run (by decide +kernel)

private def box11439_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram68_right.bind (run row11439Orientation.signs 4 0x85a3a75387537053))).map Grid.toRows)
private def box11439_4_gram70_run0 : Option (Grid 12) := box11439_4_gram70_run0Rows.map Grid.ofRows
private theorem box11439_4_gram70_run0_eq : (box11439_4_gram68_right.bind (run row11439Orientation.signs 4 0x85a3a75387537053)) = box11439_4_gram70_run0 := by decide +kernel

private theorem box11439_4_gram70_run : box11439_4_gram68_right.bind (run row11439Orientation.signs 4 0x85a3a75387537053) = box11439_4_gram70_run0 :=
  box11439_4_gram70_run0_eq

private def box11439_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram70_run0 0 0 0 5 (135236266643701) false).map Grid.toRows)
private def box11439_4_gram70_left : Option (Grid 12) := box11439_4_gram70_leftRows.map Grid.ofRows
private theorem box11439_4_gram70_left_eq : splitChild? row11439Orientation.signs box11439_4_gram70_run0 0 0 0 5 (135236266643701) false = box11439_4_gram70_left := by decide +kernel

private def box11439_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram70_run0 0 0 0 5 (135236266643701) true).map Grid.toRows)
private def box11439_4_gram70_right : Option (Grid 12) := box11439_4_gram70_rightRows.map Grid.ofRows
private theorem box11439_4_gram70_right_eq : splitChild? row11439Orientation.signs box11439_4_gram70_run0 0 0 0 5 (135236266643701) true = box11439_4_gram70_right := by decide +kernel

private def box11439_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram70_left.bind (run row11439Orientation.signs 32 0x60a880a68653a0436352605240a185a065a043a060a886a463a4a043643240a1432184a0a13063a44253a04364a2645240a14321a130a1834253a04365a2a152a052403143218170a253425351724321435042502130a27340314350325032104031435021505130))).map Grid.toRows)
private def box11439_4_gram71_run0 : Option (Grid 12) := box11439_4_gram71_run0Rows.map Grid.ofRows
private theorem box11439_4_gram71_run0_eq : (box11439_4_gram70_left.bind (run row11439Orientation.signs 32 0x60a880a68653a0436352605240a185a065a043a060a886a463a4a043643240a1432184a0a13063a44253a04364a2645240a14321a130a1834253a04365a2a152a052403143218170a253425351724321435042502130a27340314350325032104031435021505130)) = box11439_4_gram71_run0 := by decide +kernel

private def box11439_4_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram71_run0.bind (run row11439Orientation.signs 20 0x60a880a68653a0436352605240a185a065a043a060a886a463a4a043643240a1432184a0a13063a4))).map Grid.toRows)
private def box11439_4_gram71_run32 : Option (Grid 12) := box11439_4_gram71_run32Rows.map Grid.ofRows
private theorem box11439_4_gram71_run32_eq : (box11439_4_gram71_run0.bind (run row11439Orientation.signs 20 0x60a880a68653a0436352605240a185a065a043a060a886a463a4a043643240a1432184a0a13063a4)) = box11439_4_gram71_run32 := by decide +kernel

private theorem box11439_4_gram71_run : box11439_4_gram70_left.bind (run row11439Orientation.signs 52 0x60a880a68653a0436352605240a185a065a043a060a886a463a4a043643240a1432184a0a13063a44253a04364a2645240a14321a130a1834253a04365a2a152a052403143218170a253425351724321435042502130a27340314350325032104031435021505130) = box11439_4_gram71_run32 :=
  run_from_eq row11439Orientation.signs 32 20 0x60a880a68653a0436352605240a185a065a043a060a886a463a4a043643240a1432184a0a13063a44253a04364a2645240a14321a130a1834253a04365a2a152a052403143218170a253425351724321435042502130a27340314350325032104031435021505130 box11439_4_gram71_run0_eq (box11439_4_gram71_run32_eq)

def box11439_4_gram71 : Tree 12 := .close 52 0x60a880a68653a0436352605240a185a065a043a060a886a463a4a043643240a1432184a0a13063a44253a04364a2645240a14321a130a1834253a04365a2a152a052403143218170a253425351724321435042502130a27340314350325032104031435021505130
private theorem box11439_4_gram71_checked : box11439_4_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram70_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram71_run (by decide +kernel)

private def box11439_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram70_right.bind (run row11439Orientation.signs 32 0x1075708387a0a71070a8a183a043a05240a14321817042503240431070a8a253a04340a14321425032404310a052a241403142504310a18340318170217043107053405340314350))).map Grid.toRows)
private def box11439_4_gram72_run0 : Option (Grid 12) := box11439_4_gram72_run0Rows.map Grid.ofRows
private theorem box11439_4_gram72_run0_eq : (box11439_4_gram70_right.bind (run row11439Orientation.signs 32 0x1075708387a0a71070a8a183a043a05240a14321817042503240431070a8a253a04340a14321425032404310a052a241403142504310a18340318170217043107053405340314350)) = box11439_4_gram72_run0 := by decide +kernel

private def box11439_4_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram72_run0.bind (run row11439Orientation.signs 4 0x1075708387a0a710))).map Grid.toRows)
private def box11439_4_gram72_run32 : Option (Grid 12) := box11439_4_gram72_run32Rows.map Grid.ofRows
private theorem box11439_4_gram72_run32_eq : (box11439_4_gram72_run0.bind (run row11439Orientation.signs 4 0x1075708387a0a710)) = box11439_4_gram72_run32 := by decide +kernel

private theorem box11439_4_gram72_run : box11439_4_gram70_right.bind (run row11439Orientation.signs 36 0x1075708387a0a71070a8a183a043a05240a14321817042503240431070a8a253a04340a14321425032404310a052a241403142504310a18340318170217043107053405340314350) = box11439_4_gram72_run32 :=
  run_from_eq row11439Orientation.signs 32 4 0x1075708387a0a71070a8a183a043a05240a14321817042503240431070a8a253a04340a14321425032404310a052a241403142504310a18340318170217043107053405340314350 box11439_4_gram72_run0_eq (box11439_4_gram72_run32_eq)

def box11439_4_gram72 : Tree 12 := .close 36 0x1075708387a0a71070a8a183a043a05240a14321817042503240431070a8a253a04340a14321425032404310a052a241403142504310a18340318170217043107053405340314350
private theorem box11439_4_gram72_checked : box11439_4_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram70_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram72_run (by decide +kernel)

def box11439_4_gram70 : Tree 12 := .split 4 0x85a3a75387537053 0 5 (135236266643701) box11439_4_gram71 box11439_4_gram72
private theorem box11439_4_gram70_checked : box11439_4_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram68_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram70_run box11439_4_gram70_left_eq box11439_4_gram70_right_eq box11439_4_gram71_checked box11439_4_gram72_checked

def box11439_4_gram68 : Tree 12 := .split 1 0x87a3 3 5 (-47470539503226) box11439_4_gram69 box11439_4_gram70
private theorem box11439_4_gram68_checked : box11439_4_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram62_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram68_run box11439_4_gram68_left_eq box11439_4_gram68_right_eq box11439_4_gram69_checked box11439_4_gram70_checked

def box11439_4_gram62 : Tree 12 := .split 0 0x0 3 10 (-158702531986861) box11439_4_gram63 box11439_4_gram68
private theorem box11439_4_gram62_checked : box11439_4_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram61_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram62_run box11439_4_gram62_left_eq box11439_4_gram62_right_eq box11439_4_gram63_checked box11439_4_gram68_checked

private def box11439_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram61_right.bind (run row11439Orientation.signs 3 0x513053a88530))).map Grid.toRows)
private def box11439_4_gram73_run0 : Option (Grid 12) := box11439_4_gram73_run0Rows.map Grid.ofRows
private theorem box11439_4_gram73_run0_eq : (box11439_4_gram61_right.bind (run row11439Orientation.signs 3 0x513053a88530)) = box11439_4_gram73_run0 := by decide +kernel

private theorem box11439_4_gram73_run : box11439_4_gram61_right.bind (run row11439Orientation.signs 3 0x513053a88530) = box11439_4_gram73_run0 :=
  box11439_4_gram73_run0_eq

def box11439_4_gram73 : Tree 12 := .close 3 0x513053a88530
private theorem box11439_4_gram73_checked : box11439_4_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram61_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram73_run (by decide +kernel)

def box11439_4_gram61 : Tree 12 := .split 0 0x0 0 5 (158702531986860) box11439_4_gram62 box11439_4_gram73
private theorem box11439_4_gram61_checked : box11439_4_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram59_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram61_run box11439_4_gram61_left_eq box11439_4_gram61_right_eq box11439_4_gram62_checked box11439_4_gram73_checked

def box11439_4_gram59 : Tree 12 := .split 0 0x0 3 5 (-77036139078541) box11439_4_gram60 box11439_4_gram61
private theorem box11439_4_gram59_checked : box11439_4_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram59_run box11439_4_gram59_left_eq box11439_4_gram59_right_eq box11439_4_gram60_checked box11439_4_gram61_checked

private theorem box11439_4_gram74_run : box11439_4_gram58_right.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram58_right :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram58_right

private def box11439_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram58_right 0 0 3 5 (-77036139078541) false).map Grid.toRows)
private def box11439_4_gram74_left : Option (Grid 12) := box11439_4_gram74_leftRows.map Grid.ofRows
private theorem box11439_4_gram74_left_eq : splitChild? row11439Orientation.signs box11439_4_gram58_right 0 0 3 5 (-77036139078541) false = box11439_4_gram74_left := by decide +kernel

private def box11439_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram58_right 0 0 3 5 (-77036139078541) true).map Grid.toRows)
private def box11439_4_gram74_right : Option (Grid 12) := box11439_4_gram74_rightRows.map Grid.ofRows
private theorem box11439_4_gram74_right_eq : splitChild? row11439Orientation.signs box11439_4_gram58_right 0 0 3 5 (-77036139078541) true = box11439_4_gram74_right := by decide +kernel

private def box11439_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram74_left.bind (run row11439Orientation.signs 2 0x30414053))).map Grid.toRows)
private def box11439_4_gram75_run0 : Option (Grid 12) := box11439_4_gram75_run0Rows.map Grid.ofRows
private theorem box11439_4_gram75_run0_eq : (box11439_4_gram74_left.bind (run row11439Orientation.signs 2 0x30414053)) = box11439_4_gram75_run0 := by decide +kernel

private theorem box11439_4_gram75_run : box11439_4_gram74_left.bind (run row11439Orientation.signs 2 0x30414053) = box11439_4_gram75_run0 :=
  box11439_4_gram75_run0_eq

def box11439_4_gram75 : Tree 12 := .close 2 0x30414053
private theorem box11439_4_gram75_checked : box11439_4_gram75.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram74_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram75_run (by decide +kernel)

private theorem box11439_4_gram76_run : box11439_4_gram74_right.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram74_right :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram74_right

private def box11439_4_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram74_right 0 0 0 5 (158702531986860) false).map Grid.toRows)
private def box11439_4_gram76_left : Option (Grid 12) := box11439_4_gram76_leftRows.map Grid.ofRows
private theorem box11439_4_gram76_left_eq : splitChild? row11439Orientation.signs box11439_4_gram74_right 0 0 0 5 (158702531986860) false = box11439_4_gram76_left := by decide +kernel

private def box11439_4_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram74_right 0 0 0 5 (158702531986860) true).map Grid.toRows)
private def box11439_4_gram76_right : Option (Grid 12) := box11439_4_gram76_rightRows.map Grid.ofRows
private theorem box11439_4_gram76_right_eq : splitChild? row11439Orientation.signs box11439_4_gram74_right 0 0 0 5 (158702531986860) true = box11439_4_gram76_right := by decide +kernel

private theorem box11439_4_gram77_run : box11439_4_gram76_left.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram76_left :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram76_left

private def box11439_4_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram76_left 0 0 3 10 (-64837470614227) false).map Grid.toRows)
private def box11439_4_gram77_left : Option (Grid 12) := box11439_4_gram77_leftRows.map Grid.ofRows
private theorem box11439_4_gram77_left_eq : splitChild? row11439Orientation.signs box11439_4_gram76_left 0 0 3 10 (-64837470614227) false = box11439_4_gram77_left := by decide +kernel

private def box11439_4_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram76_left 0 0 3 10 (-64837470614227) true).map Grid.toRows)
private def box11439_4_gram77_right : Option (Grid 12) := box11439_4_gram77_rightRows.map Grid.ofRows
private theorem box11439_4_gram77_right_eq : splitChild? row11439Orientation.signs box11439_4_gram76_left 0 0 3 10 (-64837470614227) true = box11439_4_gram77_right := by decide +kernel

private theorem box11439_4_gram78_run : box11439_4_gram77_left.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram77_left :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram77_left

private def box11439_4_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram77_left 0 0 3 5 (-47470539503226) false).map Grid.toRows)
private def box11439_4_gram78_left : Option (Grid 12) := box11439_4_gram78_leftRows.map Grid.ofRows
private theorem box11439_4_gram78_left_eq : splitChild? row11439Orientation.signs box11439_4_gram77_left 0 0 3 5 (-47470539503226) false = box11439_4_gram78_left := by decide +kernel

private def box11439_4_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram77_left 0 0 3 5 (-47470539503226) true).map Grid.toRows)
private def box11439_4_gram78_right : Option (Grid 12) := box11439_4_gram78_rightRows.map Grid.ofRows
private theorem box11439_4_gram78_right_eq : splitChild? row11439Orientation.signs box11439_4_gram77_left 0 0 3 5 (-47470539503226) true = box11439_4_gram78_right := by decide +kernel

private def box11439_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram78_left.bind (run row11439Orientation.signs 22 0x214042302130432032a5a2433241403142502130431032a5a243403132704250431042537053405340314350))).map Grid.toRows)
private def box11439_4_gram79_run0 : Option (Grid 12) := box11439_4_gram79_run0Rows.map Grid.ofRows
private theorem box11439_4_gram79_run0_eq : (box11439_4_gram78_left.bind (run row11439Orientation.signs 22 0x214042302130432032a5a2433241403142502130431032a5a243403132704250431042537053405340314350)) = box11439_4_gram79_run0 := by decide +kernel

private theorem box11439_4_gram79_run : box11439_4_gram78_left.bind (run row11439Orientation.signs 22 0x214042302130432032a5a2433241403142502130431032a5a243403132704250431042537053405340314350) = box11439_4_gram79_run0 :=
  box11439_4_gram79_run0_eq

def box11439_4_gram79 : Tree 12 := .close 22 0x214042302130432032a5a2433241403142502130431032a5a243403132704250431042537053405340314350
private theorem box11439_4_gram79_checked : box11439_4_gram79.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram78_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram79_run (by decide +kernel)

private def box11439_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram78_right.bind (run row11439Orientation.signs 1 0xa753))).map Grid.toRows)
private def box11439_4_gram80_run0 : Option (Grid 12) := box11439_4_gram80_run0Rows.map Grid.ofRows
private theorem box11439_4_gram80_run0_eq : (box11439_4_gram78_right.bind (run row11439Orientation.signs 1 0xa753)) = box11439_4_gram80_run0 := by decide +kernel

private theorem box11439_4_gram80_run : box11439_4_gram78_right.bind (run row11439Orientation.signs 1 0xa753) = box11439_4_gram80_run0 :=
  box11439_4_gram80_run0_eq

private def box11439_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram80_run0 0 0 0 5 (135236266643701) false).map Grid.toRows)
private def box11439_4_gram80_left : Option (Grid 12) := box11439_4_gram80_leftRows.map Grid.ofRows
private theorem box11439_4_gram80_left_eq : splitChild? row11439Orientation.signs box11439_4_gram80_run0 0 0 0 5 (135236266643701) false = box11439_4_gram80_left := by decide +kernel

private def box11439_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram80_run0 0 0 0 5 (135236266643701) true).map Grid.toRows)
private def box11439_4_gram80_right : Option (Grid 12) := box11439_4_gram80_rightRows.map Grid.ofRows
private theorem box11439_4_gram80_right_eq : splitChild? row11439Orientation.signs box11439_4_gram80_run0 0 0 0 5 (135236266643701) true = box11439_4_gram80_right := by decide +kernel

private def box11439_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram80_left.bind (run row11439Orientation.signs 6 0x32a5a2733250321021505130))).map Grid.toRows)
private def box11439_4_gram81_run0 : Option (Grid 12) := box11439_4_gram81_run0Rows.map Grid.ofRows
private theorem box11439_4_gram81_run0_eq : (box11439_4_gram80_left.bind (run row11439Orientation.signs 6 0x32a5a2733250321021505130)) = box11439_4_gram81_run0 := by decide +kernel

private theorem box11439_4_gram81_run : box11439_4_gram80_left.bind (run row11439Orientation.signs 6 0x32a5a2733250321021505130) = box11439_4_gram81_run0 :=
  box11439_4_gram81_run0_eq

def box11439_4_gram81 : Tree 12 := .close 6 0x32a5a2733250321021505130
private theorem box11439_4_gram81_checked : box11439_4_gram81.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram80_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram81_run (by decide +kernel)

private def box11439_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram80_right.bind (run row11439Orientation.signs 18 0x432032a54253a24340314250432032a5a243324140312170425043107053405340314350))).map Grid.toRows)
private def box11439_4_gram82_run0 : Option (Grid 12) := box11439_4_gram82_run0Rows.map Grid.ofRows
private theorem box11439_4_gram82_run0_eq : (box11439_4_gram80_right.bind (run row11439Orientation.signs 18 0x432032a54253a24340314250432032a5a243324140312170425043107053405340314350)) = box11439_4_gram82_run0 := by decide +kernel

private theorem box11439_4_gram82_run : box11439_4_gram80_right.bind (run row11439Orientation.signs 18 0x432032a54253a24340314250432032a5a243324140312170425043107053405340314350) = box11439_4_gram82_run0 :=
  box11439_4_gram82_run0_eq

def box11439_4_gram82 : Tree 12 := .close 18 0x432032a54253a24340314250432032a5a243324140312170425043107053405340314350
private theorem box11439_4_gram82_checked : box11439_4_gram82.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram80_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram82_run (by decide +kernel)

def box11439_4_gram80 : Tree 12 := .split 1 0xa753 0 5 (135236266643701) box11439_4_gram81 box11439_4_gram82
private theorem box11439_4_gram80_checked : box11439_4_gram80.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram78_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram80_run box11439_4_gram80_left_eq box11439_4_gram80_right_eq box11439_4_gram81_checked box11439_4_gram82_checked

def box11439_4_gram78 : Tree 12 := .split 0 0x0 3 5 (-47470539503226) box11439_4_gram79 box11439_4_gram80
private theorem box11439_4_gram78_checked : box11439_4_gram78.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram77_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram78_run box11439_4_gram78_left_eq box11439_4_gram78_right_eq box11439_4_gram79_checked box11439_4_gram80_checked

private def box11439_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram77_right.bind (run row11439Orientation.signs 3 0x403143a5a183))).map Grid.toRows)
private def box11439_4_gram83_run0 : Option (Grid 12) := box11439_4_gram83_run0Rows.map Grid.ofRows
private theorem box11439_4_gram83_run0_eq : (box11439_4_gram77_right.bind (run row11439Orientation.signs 3 0x403143a5a183)) = box11439_4_gram83_run0 := by decide +kernel

private theorem box11439_4_gram83_run : box11439_4_gram77_right.bind (run row11439Orientation.signs 3 0x403143a5a183) = box11439_4_gram83_run0 :=
  box11439_4_gram83_run0_eq

private def box11439_4_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram83_run0 0 0 3 5 (-47470539503226) false).map Grid.toRows)
private def box11439_4_gram83_left : Option (Grid 12) := box11439_4_gram83_leftRows.map Grid.ofRows
private theorem box11439_4_gram83_left_eq : splitChild? row11439Orientation.signs box11439_4_gram83_run0 0 0 3 5 (-47470539503226) false = box11439_4_gram83_left := by decide +kernel

private def box11439_4_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram83_run0 0 0 3 5 (-47470539503226) true).map Grid.toRows)
private def box11439_4_gram83_right : Option (Grid 12) := box11439_4_gram83_rightRows.map Grid.ofRows
private theorem box11439_4_gram83_right_eq : splitChild? row11439Orientation.signs box11439_4_gram83_run0 0 0 3 5 (-47470539503226) true = box11439_4_gram83_right := by decide +kernel

private def box11439_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram83_left.bind (run row11439Orientation.signs 17 0xa352a342a432a271324142502130431032a5a275a154a75342534053403143505130))).map Grid.toRows)
private def box11439_4_gram84_run0 : Option (Grid 12) := box11439_4_gram84_run0Rows.map Grid.ofRows
private theorem box11439_4_gram84_run0_eq : (box11439_4_gram83_left.bind (run row11439Orientation.signs 17 0xa352a342a432a271324142502130431032a5a275a154a75342534053403143505130)) = box11439_4_gram84_run0 := by decide +kernel

private theorem box11439_4_gram84_run : box11439_4_gram83_left.bind (run row11439Orientation.signs 17 0xa352a342a432a271324142502130431032a5a275a154a75342534053403143505130) = box11439_4_gram84_run0 :=
  box11439_4_gram84_run0_eq

def box11439_4_gram84 : Tree 12 := .close 17 0xa352a342a432a271324142502130431032a5a275a154a75342534053403143505130
private theorem box11439_4_gram84_checked : box11439_4_gram84.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram83_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram84_run (by decide +kernel)

private theorem box11439_4_gram85_run : box11439_4_gram83_right.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram83_right :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram83_right

private def box11439_4_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram83_right 0 0 0 5 (135236266643701) false).map Grid.toRows)
private def box11439_4_gram85_left : Option (Grid 12) := box11439_4_gram85_leftRows.map Grid.ofRows
private theorem box11439_4_gram85_left_eq : splitChild? row11439Orientation.signs box11439_4_gram83_right 0 0 0 5 (135236266643701) false = box11439_4_gram85_left := by decide +kernel

private def box11439_4_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram83_right 0 0 0 5 (135236266643701) true).map Grid.toRows)
private def box11439_4_gram85_right : Option (Grid 12) := box11439_4_gram85_rightRows.map Grid.ofRows
private theorem box11439_4_gram85_right_eq : splitChild? row11439Orientation.signs box11439_4_gram83_right 0 0 0 5 (135236266643701) true = box11439_4_gram85_right := by decide +kernel

private def box11439_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram85_left.bind (run row11439Orientation.signs 7 0xa253a24342503250321021505130))).map Grid.toRows)
private def box11439_4_gram86_run0 : Option (Grid 12) := box11439_4_gram86_run0Rows.map Grid.ofRows
private theorem box11439_4_gram86_run0_eq : (box11439_4_gram85_left.bind (run row11439Orientation.signs 7 0xa253a24342503250321021505130)) = box11439_4_gram86_run0 := by decide +kernel

private theorem box11439_4_gram86_run : box11439_4_gram85_left.bind (run row11439Orientation.signs 7 0xa253a24342503250321021505130) = box11439_4_gram86_run0 :=
  box11439_4_gram86_run0_eq

def box11439_4_gram86 : Tree 12 := .close 7 0xa253a24342503250321021505130
private theorem box11439_4_gram86_checked : box11439_4_gram86.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram85_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram86_run (by decide +kernel)

private def box11439_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram85_right.bind (run row11439Orientation.signs 11 0xa432324142502130432032a54053a243403143504250))).map Grid.toRows)
private def box11439_4_gram87_run0 : Option (Grid 12) := box11439_4_gram87_run0Rows.map Grid.ofRows
private theorem box11439_4_gram87_run0_eq : (box11439_4_gram85_right.bind (run row11439Orientation.signs 11 0xa432324142502130432032a54053a243403143504250)) = box11439_4_gram87_run0 := by decide +kernel

private theorem box11439_4_gram87_run : box11439_4_gram85_right.bind (run row11439Orientation.signs 11 0xa432324142502130432032a54053a243403143504250) = box11439_4_gram87_run0 :=
  box11439_4_gram87_run0_eq

def box11439_4_gram87 : Tree 12 := .close 11 0xa432324142502130432032a54053a243403143504250
private theorem box11439_4_gram87_checked : box11439_4_gram87.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram85_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram87_run (by decide +kernel)

def box11439_4_gram85 : Tree 12 := .split 0 0x0 0 5 (135236266643701) box11439_4_gram86 box11439_4_gram87
private theorem box11439_4_gram85_checked : box11439_4_gram85.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram83_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram85_run box11439_4_gram85_left_eq box11439_4_gram85_right_eq box11439_4_gram86_checked box11439_4_gram87_checked

def box11439_4_gram83 : Tree 12 := .split 3 0x403143a5a183 3 5 (-47470539503226) box11439_4_gram84 box11439_4_gram85
private theorem box11439_4_gram83_checked : box11439_4_gram83.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram77_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram83_run box11439_4_gram83_left_eq box11439_4_gram83_right_eq box11439_4_gram84_checked box11439_4_gram85_checked

def box11439_4_gram77 : Tree 12 := .split 0 0x0 3 10 (-64837470614227) box11439_4_gram78 box11439_4_gram83
private theorem box11439_4_gram77_checked : box11439_4_gram77.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram76_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram77_run box11439_4_gram77_left_eq box11439_4_gram77_right_eq box11439_4_gram78_checked box11439_4_gram83_checked

private def box11439_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram76_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052))).map Grid.toRows)
private def box11439_4_gram88_run0 : Option (Grid 12) := box11439_4_gram88_run0Rows.map Grid.ofRows
private theorem box11439_4_gram88_run0_eq : (box11439_4_gram76_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052)) = box11439_4_gram88_run0 := by decide +kernel

private theorem box11439_4_gram88_run : box11439_4_gram76_right.bind (run row11439Orientation.signs 10 0x3241213032a5a243324121704250431040537052) = box11439_4_gram88_run0 :=
  box11439_4_gram88_run0_eq

def box11439_4_gram88 : Tree 12 := .close 10 0x3241213032a5a243324121704250431040537052
private theorem box11439_4_gram88_checked : box11439_4_gram88.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram76_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram88_run (by decide +kernel)

def box11439_4_gram76 : Tree 12 := .split 0 0x0 0 5 (158702531986860) box11439_4_gram77 box11439_4_gram88
private theorem box11439_4_gram76_checked : box11439_4_gram76.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram74_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram76_run box11439_4_gram76_left_eq box11439_4_gram76_right_eq box11439_4_gram77_checked box11439_4_gram88_checked

def box11439_4_gram74 : Tree 12 := .split 0 0x0 3 5 (-77036139078541) box11439_4_gram75 box11439_4_gram76
private theorem box11439_4_gram74_checked : box11439_4_gram74.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram58_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram74_run box11439_4_gram74_left_eq box11439_4_gram74_right_eq box11439_4_gram75_checked box11439_4_gram76_checked

def box11439_4_gram58 : Tree 12 := .split 3 0x327070526052 3 10 (-111770001300544) box11439_4_gram59 box11439_4_gram74
theorem box11439_4_gram58_checked : box11439_4_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram58_run box11439_4_gram58_left_eq box11439_4_gram58_right_eq box11439_4_gram59_checked box11439_4_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
