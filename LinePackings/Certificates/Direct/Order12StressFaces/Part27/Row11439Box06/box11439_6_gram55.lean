module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.Bounds

/-! # Gram checks for row 11439 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram17_right.bind (run row11439Orientation.signs 1 0x6052))).map Grid.toRows)
private def box11439_6_gram55_run0 : Option (Grid 12) := box11439_6_gram55_run0Rows.map Grid.ofRows
private theorem box11439_6_gram55_run0_eq : (box11439_6_gram17_right.bind (run row11439Orientation.signs 1 0x6052)) = box11439_6_gram55_run0 := by decide +kernel

private theorem box11439_6_gram55_run : box11439_6_gram17_right.bind (run row11439Orientation.signs 1 0x6052) = box11439_6_gram55_run0 :=
  box11439_6_gram55_run0_eq

private def box11439_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram55_run0 0 0 3 5 (-66641564686245) false).map Grid.toRows)
private def box11439_6_gram55_left : Option (Grid 12) := box11439_6_gram55_leftRows.map Grid.ofRows
private theorem box11439_6_gram55_left_eq : splitChild? row11439Orientation.signs box11439_6_gram55_run0 0 0 3 5 (-66641564686245) false = box11439_6_gram55_left := by decide +kernel

private def box11439_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram55_run0 0 0 3 5 (-66641564686245) true).map Grid.toRows)
private def box11439_6_gram55_right : Option (Grid 12) := box11439_6_gram55_rightRows.map Grid.ofRows
private theorem box11439_6_gram55_right_eq : splitChild? row11439Orientation.signs box11439_6_gram55_run0 0 0 3 5 (-66641564686245) true = box11439_6_gram55_right := by decide +kernel

private def box11439_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram55_left.bind (run row11439Orientation.signs 4 0x53a8853053a88530))).map Grid.toRows)
private def box11439_6_gram56_run0 : Option (Grid 12) := box11439_6_gram56_run0Rows.map Grid.ofRows
private theorem box11439_6_gram56_run0_eq : (box11439_6_gram55_left.bind (run row11439Orientation.signs 4 0x53a8853053a88530)) = box11439_6_gram56_run0 := by decide +kernel

private theorem box11439_6_gram56_run : box11439_6_gram55_left.bind (run row11439Orientation.signs 4 0x53a8853053a88530) = box11439_6_gram56_run0 :=
  box11439_6_gram56_run0_eq

def box11439_6_gram56 : Tree 12 := .close 4 0x53a8853053a88530
private theorem box11439_6_gram56_checked : box11439_6_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram55_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram56_run (by decide +kernel)

private theorem box11439_6_gram57_run : box11439_6_gram55_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram55_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram55_right

private def box11439_6_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram55_right 0 0 3 10 (-159796477886777) false).map Grid.toRows)
private def box11439_6_gram57_left : Option (Grid 12) := box11439_6_gram57_leftRows.map Grid.ofRows
private theorem box11439_6_gram57_left_eq : splitChild? row11439Orientation.signs box11439_6_gram55_right 0 0 3 10 (-159796477886777) false = box11439_6_gram57_left := by decide +kernel

private def box11439_6_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram55_right 0 0 3 10 (-159796477886777) true).map Grid.toRows)
private def box11439_6_gram57_right : Option (Grid 12) := box11439_6_gram57_rightRows.map Grid.ofRows
private theorem box11439_6_gram57_right_eq : splitChild? row11439Orientation.signs box11439_6_gram55_right 0 0 3 10 (-159796477886777) true = box11439_6_gram57_right := by decide +kernel

private def box11439_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram57_left.bind (run row11439Orientation.signs 2 0x87537053))).map Grid.toRows)
private def box11439_6_gram58_run0 : Option (Grid 12) := box11439_6_gram58_run0Rows.map Grid.ofRows
private theorem box11439_6_gram58_run0_eq : (box11439_6_gram57_left.bind (run row11439Orientation.signs 2 0x87537053)) = box11439_6_gram58_run0 := by decide +kernel

private theorem box11439_6_gram58_run : box11439_6_gram57_left.bind (run row11439Orientation.signs 2 0x87537053) = box11439_6_gram58_run0 :=
  box11439_6_gram58_run0_eq

private def box11439_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram58_run0 0 0 0 5 (149704311581682) false).map Grid.toRows)
private def box11439_6_gram58_left : Option (Grid 12) := box11439_6_gram58_leftRows.map Grid.ofRows
private theorem box11439_6_gram58_left_eq : splitChild? row11439Orientation.signs box11439_6_gram58_run0 0 0 0 5 (149704311581682) false = box11439_6_gram58_left := by decide +kernel

private def box11439_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram58_run0 0 0 0 5 (149704311581682) true).map Grid.toRows)
private def box11439_6_gram58_right : Option (Grid 12) := box11439_6_gram58_rightRows.map Grid.ofRows
private theorem box11439_6_gram58_right_eq : splitChild? row11439Orientation.signs box11439_6_gram58_run0 0 0 0 5 (149704311581682) true = box11439_6_gram58_right := by decide +kernel

private theorem box11439_6_gram59_run : box11439_6_gram58_left.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram58_left :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram58_left

private def box11439_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram58_left 0 0 3 10 (-183085206186910) false).map Grid.toRows)
private def box11439_6_gram59_left : Option (Grid 12) := box11439_6_gram59_leftRows.map Grid.ofRows
private theorem box11439_6_gram59_left_eq : splitChild? row11439Orientation.signs box11439_6_gram58_left 0 0 3 10 (-183085206186910) false = box11439_6_gram59_left := by decide +kernel

private def box11439_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram58_left 0 0 3 10 (-183085206186910) true).map Grid.toRows)
private def box11439_6_gram59_right : Option (Grid 12) := box11439_6_gram59_rightRows.map Grid.ofRows
private theorem box11439_6_gram59_right_eq : splitChild? row11439Orientation.signs box11439_6_gram58_left 0 0 3 10 (-183085206186910) true = box11439_6_gram59_right := by decide +kernel

private def box11439_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram59_left.bind (run row11439Orientation.signs 10 0xa38585a3853053a8a38585a353a885a787a3a753))).map Grid.toRows)
private def box11439_6_gram60_run0 : Option (Grid 12) := box11439_6_gram60_run0Rows.map Grid.ofRows
private theorem box11439_6_gram60_run0_eq : (box11439_6_gram59_left.bind (run row11439Orientation.signs 10 0xa38585a3853053a8a38585a353a885a787a3a753)) = box11439_6_gram60_run0 := by decide +kernel

private theorem box11439_6_gram60_run : box11439_6_gram59_left.bind (run row11439Orientation.signs 10 0xa38585a3853053a8a38585a353a885a787a3a753) = box11439_6_gram60_run0 :=
  box11439_6_gram60_run0_eq

def box11439_6_gram60 : Tree 12 := .close 10 0xa38585a3853053a8a38585a353a885a787a3a753
private theorem box11439_6_gram60_checked : box11439_6_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram59_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram60_run (by decide +kernel)

private def box11439_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram59_right.bind (run row11439Orientation.signs 17 0x84a04250823040a13270a183a07370837053a052817053a8a27676a587a385a3a753))).map Grid.toRows)
private def box11439_6_gram61_run0 : Option (Grid 12) := box11439_6_gram61_run0Rows.map Grid.ofRows
private theorem box11439_6_gram61_run0_eq : (box11439_6_gram59_right.bind (run row11439Orientation.signs 17 0x84a04250823040a13270a183a07370837053a052817053a8a27676a587a385a3a753)) = box11439_6_gram61_run0 := by decide +kernel

private theorem box11439_6_gram61_run : box11439_6_gram59_right.bind (run row11439Orientation.signs 17 0x84a04250823040a13270a183a07370837053a052817053a8a27676a587a385a3a753) = box11439_6_gram61_run0 :=
  box11439_6_gram61_run0_eq

private def box11439_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram61_run0 0 0 3 5 (-45249760707997) false).map Grid.toRows)
private def box11439_6_gram61_left : Option (Grid 12) := box11439_6_gram61_leftRows.map Grid.ofRows
private theorem box11439_6_gram61_left_eq : splitChild? row11439Orientation.signs box11439_6_gram61_run0 0 0 3 5 (-45249760707997) false = box11439_6_gram61_left := by decide +kernel

private def box11439_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram61_run0 0 0 3 5 (-45249760707997) true).map Grid.toRows)
private def box11439_6_gram61_right : Option (Grid 12) := box11439_6_gram61_rightRows.map Grid.ofRows
private theorem box11439_6_gram61_right_eq : splitChild? row11439Orientation.signs box11439_6_gram61_run0 0 0 3 5 (-45249760707997) true = box11439_6_gram61_right := by decide +kernel

private def box11439_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram61_left.bind (run row11439Orientation.signs 14 0x80528250824082303210218782a585a3807387534253705340538530))).map Grid.toRows)
private def box11439_6_gram62_run0 : Option (Grid 12) := box11439_6_gram62_run0Rows.map Grid.ofRows
private theorem box11439_6_gram62_run0_eq : (box11439_6_gram61_left.bind (run row11439Orientation.signs 14 0x80528250824082303210218782a585a3807387534253705340538530)) = box11439_6_gram62_run0 := by decide +kernel

private theorem box11439_6_gram62_run : box11439_6_gram61_left.bind (run row11439Orientation.signs 14 0x80528250824082303210218782a585a3807387534253705340538530) = box11439_6_gram62_run0 :=
  box11439_6_gram62_run0_eq

def box11439_6_gram62 : Tree 12 := .close 14 0x80528250824082303210218782a585a3807387534253705340538530
private theorem box11439_6_gram62_checked : box11439_6_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram61_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram62_run (by decide +kernel)

private def box11439_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram61_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_6_gram63_run0 : Option (Grid 12) := box11439_6_gram63_run0Rows.map Grid.ofRows
private theorem box11439_6_gram63_run0_eq : (box11439_6_gram61_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_6_gram63_run0 := by decide +kernel

private theorem box11439_6_gram63_run : box11439_6_gram61_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_6_gram63_run0 :=
  box11439_6_gram63_run0_eq

def box11439_6_gram63 : Tree 12 := .close 2 0xa076a753
private theorem box11439_6_gram63_checked : box11439_6_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram63_run (by decide +kernel)

def box11439_6_gram61 : Tree 12 := .split 17 0x84a04250823040a13270a183a07370837053a052817053a8a27676a587a385a3a753 3 5 (-45249760707997) box11439_6_gram62 box11439_6_gram63
private theorem box11439_6_gram61_checked : box11439_6_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram59_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram61_run box11439_6_gram61_left_eq box11439_6_gram61_right_eq box11439_6_gram62_checked box11439_6_gram63_checked

def box11439_6_gram59 : Tree 12 := .split 0 0x0 3 10 (-183085206186910) box11439_6_gram60 box11439_6_gram61
private theorem box11439_6_gram59_checked : box11439_6_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram59_run box11439_6_gram59_left_eq box11439_6_gram59_right_eq box11439_6_gram60_checked box11439_6_gram61_checked

private def box11439_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram58_right.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_6_gram64_run0 : Option (Grid 12) := box11439_6_gram64_run0Rows.map Grid.ofRows
private theorem box11439_6_gram64_run0_eq : (box11439_6_gram58_right.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_6_gram64_run0 := by decide +kernel

private theorem box11439_6_gram64_run : box11439_6_gram58_right.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_6_gram64_run0 :=
  box11439_6_gram64_run0_eq

def box11439_6_gram64 : Tree 12 := .close 2 0x53a88530
private theorem box11439_6_gram64_checked : box11439_6_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram58_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram64_run (by decide +kernel)

def box11439_6_gram58 : Tree 12 := .split 2 0x87537053 0 5 (149704311581682) box11439_6_gram59 box11439_6_gram64
private theorem box11439_6_gram58_checked : box11439_6_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram57_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram58_run box11439_6_gram58_left_eq box11439_6_gram58_right_eq box11439_6_gram59_checked box11439_6_gram64_checked

private theorem box11439_6_gram65_run : box11439_6_gram57_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram57_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram57_right

private def box11439_6_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram57_right 0 0 0 5 (159566839092247) false).map Grid.toRows)
private def box11439_6_gram65_left : Option (Grid 12) := box11439_6_gram65_leftRows.map Grid.ofRows
private theorem box11439_6_gram65_left_eq : splitChild? row11439Orientation.signs box11439_6_gram57_right 0 0 0 5 (159566839092247) false = box11439_6_gram65_left := by decide +kernel

private def box11439_6_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram57_right 0 0 0 5 (159566839092247) true).map Grid.toRows)
private def box11439_6_gram65_right : Option (Grid 12) := box11439_6_gram65_rightRows.map Grid.ofRows
private theorem box11439_6_gram65_right_eq : splitChild? row11439Orientation.signs box11439_6_gram57_right 0 0 0 5 (159566839092247) true = box11439_6_gram65_right := by decide +kernel

private theorem box11439_6_gram66_run : box11439_6_gram65_left.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram65_left :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram65_left

private def box11439_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram65_left 0 0 3 5 (-43352836386112) false).map Grid.toRows)
private def box11439_6_gram66_left : Option (Grid 12) := box11439_6_gram66_leftRows.map Grid.ofRows
private theorem box11439_6_gram66_left_eq : splitChild? row11439Orientation.signs box11439_6_gram65_left 0 0 3 5 (-43352836386112) false = box11439_6_gram66_left := by decide +kernel

private def box11439_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram65_left 0 0 3 5 (-43352836386112) true).map Grid.toRows)
private def box11439_6_gram66_right : Option (Grid 12) := box11439_6_gram66_rightRows.map Grid.ofRows
private theorem box11439_6_gram66_right_eq : splitChild? row11439Orientation.signs box11439_6_gram65_left 0 0 3 5 (-43352836386112) true = box11439_6_gram66_right := by decide +kernel

private def box11439_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram66_left.bind (run row11439Orientation.signs 32 0x32a5a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a24032404310a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a04340a1425032404310a04340a14310a183a043a052a271a24140318170217042504310a18380734031817043107083a073807387534031431085a3a75342537053405340314350))).map Grid.toRows)
private def box11439_6_gram67_run0 : Option (Grid 12) := box11439_6_gram67_run0Rows.map Grid.ofRows
private theorem box11439_6_gram67_run0_eq : (box11439_6_gram66_left.bind (run row11439Orientation.signs 32 0x32a5a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a24032404310a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a04340a1425032404310a04340a14310a183a043a052a271a24140318170217042504310a18380734031817043107083a073807387534031431085a3a75342537053405340314350)) = box11439_6_gram67_run0 := by decide +kernel

private def box11439_6_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram67_run0.bind (run row11439Orientation.signs 32 0x32a5a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a24032404310a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a04340a142503240))).map Grid.toRows)
private def box11439_6_gram67_run32 : Option (Grid 12) := box11439_6_gram67_run32Rows.map Grid.ofRows
private theorem box11439_6_gram67_run32_eq : (box11439_6_gram67_run0.bind (run row11439Orientation.signs 32 0x32a5a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a24032404310a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a04340a142503240)) = box11439_6_gram67_run32 := by decide +kernel

private def box11439_6_gram67_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram67_run32.bind (run row11439Orientation.signs 23 0x32a5a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a24032404310a043a05240a1))).map Grid.toRows)
private def box11439_6_gram67_run64 : Option (Grid 12) := box11439_6_gram67_run64Rows.map Grid.ofRows
private theorem box11439_6_gram67_run64_eq : (box11439_6_gram67_run32.bind (run row11439Orientation.signs 23 0x32a5a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a24032404310a043a05240a1)) = box11439_6_gram67_run64 := by decide +kernel

private theorem box11439_6_gram67_run : box11439_6_gram66_left.bind (run row11439Orientation.signs 87 0x32a5a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a24032404310a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a04340a1425032404310a04340a14310a183a043a052a271a24140318170217042504310a18380734031817043107083a073807387534031431085a3a75342537053405340314350) = box11439_6_gram67_run64 :=
  run_from_eq row11439Orientation.signs 32 55 0x32a5a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a24032404310a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a04340a1425032404310a04340a14310a183a043a052a271a24140318170217042504310a18380734031817043107083a073807387534031431085a3a75342537053405340314350 box11439_6_gram67_run0_eq (run_from_eq row11439Orientation.signs 32 23 0x32a5a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a24032404310a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a04340a142503240 box11439_6_gram67_run32_eq (box11439_6_gram67_run64_eq))

private def box11439_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram67_run64 0 0 3 10 (-136507749586644) false).map Grid.toRows)
private def box11439_6_gram67_left : Option (Grid 12) := box11439_6_gram67_leftRows.map Grid.ofRows
private theorem box11439_6_gram67_left_eq : splitChild? row11439Orientation.signs box11439_6_gram67_run64 0 0 3 10 (-136507749586644) false = box11439_6_gram67_left := by decide +kernel

private def box11439_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram67_run64 0 0 3 10 (-136507749586644) true).map Grid.toRows)
private def box11439_6_gram67_right : Option (Grid 12) := box11439_6_gram67_rightRows.map Grid.ofRows
private theorem box11439_6_gram67_right_eq : splitChild? row11439Orientation.signs box11439_6_gram67_run64 0 0 3 10 (-136507749586644) true = box11439_6_gram67_right := by decide +kernel

private def box11439_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram67_left.bind (run row11439Orientation.signs 32 0x312032a882a686a2867276a1a241823187a071a061a03240813021304320a710321060a882a521a4a2538053a04386726172a05276a142a140a1a2414321a17082504250a150324021408530213043206120a710a1835183a08370835083875380538172a05240a187a032402130a710431082a585a361a3a183a2534253a043a05240a1425032404310))).map Grid.toRows)
private def box11439_6_gram68_run0 : Option (Grid 12) := box11439_6_gram68_run0Rows.map Grid.ofRows
private theorem box11439_6_gram68_run0_eq : (box11439_6_gram67_left.bind (run row11439Orientation.signs 32 0x312032a882a686a2867276a1a241823187a071a061a03240813021304320a710321060a882a521a4a2538053a04386726172a05276a142a140a1a2414321a17082504250a150324021408530213043206120a710a1835183a08370835083875380538172a05240a187a032402130a710431082a585a361a3a183a2534253a043a05240a1425032404310)) = box11439_6_gram68_run0 := by decide +kernel

private def box11439_6_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram68_run0.bind (run row11439Orientation.signs 32 0x312032a882a686a2867276a1a241823187a071a061a03240813021304320a710321060a882a521a4a2538053a04386726172a05276a142a140a1a2414321a17082504250a15032402140))).map Grid.toRows)
private def box11439_6_gram68_run32 : Option (Grid 12) := box11439_6_gram68_run32Rows.map Grid.ofRows
private theorem box11439_6_gram68_run32_eq : (box11439_6_gram68_run0.bind (run row11439Orientation.signs 32 0x312032a882a686a2867276a1a241823187a071a061a03240813021304320a710321060a882a521a4a2538053a04386726172a05276a142a140a1a2414321a17082504250a15032402140)) = box11439_6_gram68_run32 := by decide +kernel

private def box11439_6_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram68_run32.bind (run row11439Orientation.signs 5 0x312032a882a686a28672))).map Grid.toRows)
private def box11439_6_gram68_run64 : Option (Grid 12) := box11439_6_gram68_run64Rows.map Grid.ofRows
private theorem box11439_6_gram68_run64_eq : (box11439_6_gram68_run32.bind (run row11439Orientation.signs 5 0x312032a882a686a28672)) = box11439_6_gram68_run64 := by decide +kernel

private theorem box11439_6_gram68_run : box11439_6_gram67_left.bind (run row11439Orientation.signs 69 0x312032a882a686a2867276a1a241823187a071a061a03240813021304320a710321060a882a521a4a2538053a04386726172a05276a142a140a1a2414321a17082504250a150324021408530213043206120a710a1835183a08370835083875380538172a05240a187a032402130a710431082a585a361a3a183a2534253a043a05240a1425032404310) = box11439_6_gram68_run64 :=
  run_from_eq row11439Orientation.signs 32 37 0x312032a882a686a2867276a1a241823187a071a061a03240813021304320a710321060a882a521a4a2538053a04386726172a05276a142a140a1a2414321a17082504250a150324021408530213043206120a710a1835183a08370835083875380538172a05240a187a032402130a710431082a585a361a3a183a2534253a043a05240a1425032404310 box11439_6_gram68_run0_eq (run_from_eq row11439Orientation.signs 32 5 0x312032a882a686a2867276a1a241823187a071a061a03240813021304320a710321060a882a521a4a2538053a04386726172a05276a142a140a1a2414321a17082504250a15032402140 box11439_6_gram68_run32_eq (box11439_6_gram68_run64_eq))

def box11439_6_gram68 : Tree 12 := .close 69 0x312032a882a686a2867276a1a241823187a071a061a03240813021304320a710321060a882a521a4a2538053a04386726172a05276a142a140a1a2414321a17082504250a150324021408530213043206120a710a1835183a08370835083875380538172a05240a187a032402130a710431082a585a361a3a183a2534253a043a05240a1425032404310
private theorem box11439_6_gram68_checked : box11439_6_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram67_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram68_run (by decide +kernel)

private def box11439_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram67_right.bind (run row11439Orientation.signs 4 0x432032a540a1a130))).map Grid.toRows)
private def box11439_6_gram69_run0 : Option (Grid 12) := box11439_6_gram69_run0Rows.map Grid.ofRows
private theorem box11439_6_gram69_run0_eq : (box11439_6_gram67_right.bind (run row11439Orientation.signs 4 0x432032a540a1a130)) = box11439_6_gram69_run0 := by decide +kernel

private theorem box11439_6_gram69_run : box11439_6_gram67_right.bind (run row11439Orientation.signs 4 0x432032a540a1a130) = box11439_6_gram69_run0 :=
  box11439_6_gram69_run0_eq

def box11439_6_gram69 : Tree 12 := .close 4 0x432032a540a1a130
private theorem box11439_6_gram69_checked : box11439_6_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram67_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram69_run (by decide +kernel)

def box11439_6_gram67 : Tree 12 := .split 87 0x32a5a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a24032404310a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a04340a1425032404310a04340a14310a183a043a052a271a24140318170217042504310a18380734031817043107083a073807387534031431085a3a75342537053405340314350 3 10 (-136507749586644) box11439_6_gram68 box11439_6_gram69
private theorem box11439_6_gram67_checked : box11439_6_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram66_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram67_run box11439_6_gram67_left_eq box11439_6_gram67_right_eq box11439_6_gram68_checked box11439_6_gram69_checked

private def box11439_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram66_right.bind (run row11439Orientation.signs 8 0xa27676a53275a7538753705343504250))).map Grid.toRows)
private def box11439_6_gram70_run0 : Option (Grid 12) := box11439_6_gram70_run0Rows.map Grid.ofRows
private theorem box11439_6_gram70_run0_eq : (box11439_6_gram66_right.bind (run row11439Orientation.signs 8 0xa27676a53275a7538753705343504250)) = box11439_6_gram70_run0 := by decide +kernel

private theorem box11439_6_gram70_run : box11439_6_gram66_right.bind (run row11439Orientation.signs 8 0xa27676a53275a7538753705343504250) = box11439_6_gram70_run0 :=
  box11439_6_gram70_run0_eq

private def box11439_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram70_run0 0 0 3 10 (-136507749586644) false).map Grid.toRows)
private def box11439_6_gram70_left : Option (Grid 12) := box11439_6_gram70_leftRows.map Grid.ofRows
private theorem box11439_6_gram70_left_eq : splitChild? row11439Orientation.signs box11439_6_gram70_run0 0 0 3 10 (-136507749586644) false = box11439_6_gram70_left := by decide +kernel

private def box11439_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram70_run0 0 0 3 10 (-136507749586644) true).map Grid.toRows)
private def box11439_6_gram70_right : Option (Grid 12) := box11439_6_gram70_rightRows.map Grid.ofRows
private theorem box11439_6_gram70_right_eq : splitChild? row11439Orientation.signs box11439_6_gram70_run0 0 0 3 10 (-136507749586644) true = box11439_6_gram70_right := by decide +kernel

private def box11439_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram70_left.bind (run row11439Orientation.signs 32 0x80a6a0838653a0628052605263a165a060a882a6a176a0838073867261726072a05276a1657187a08250a1837183a2536172a05276a1827182308130213061203210a087a276217561a3a18351837083a073807360728170217082a587a385a3a753))).map Grid.toRows)
private def box11439_6_gram71_run0 : Option (Grid 12) := box11439_6_gram71_run0Rows.map Grid.ofRows
private theorem box11439_6_gram71_run0_eq : (box11439_6_gram70_left.bind (run row11439Orientation.signs 32 0x80a6a0838653a0628052605263a165a060a882a6a176a0838073867261726072a05276a1657187a08250a1837183a2536172a05276a1827182308130213061203210a087a276217561a3a18351837083a073807360728170217082a587a385a3a753)) = box11439_6_gram71_run0 := by decide +kernel

private def box11439_6_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram71_run0.bind (run row11439Orientation.signs 17 0x80a6a0838653a0628052605263a165a060a882a6a176a0838073867261726072a052))).map Grid.toRows)
private def box11439_6_gram71_run32 : Option (Grid 12) := box11439_6_gram71_run32Rows.map Grid.ofRows
private theorem box11439_6_gram71_run32_eq : (box11439_6_gram71_run0.bind (run row11439Orientation.signs 17 0x80a6a0838653a0628052605263a165a060a882a6a176a0838073867261726072a052)) = box11439_6_gram71_run32 := by decide +kernel

private theorem box11439_6_gram71_run : box11439_6_gram70_left.bind (run row11439Orientation.signs 49 0x80a6a0838653a0628052605263a165a060a882a6a176a0838073867261726072a05276a1657187a08250a1837183a2536172a05276a1827182308130213061203210a087a276217561a3a18351837083a073807360728170217082a587a385a3a753) = box11439_6_gram71_run32 :=
  run_from_eq row11439Orientation.signs 32 17 0x80a6a0838653a0628052605263a165a060a882a6a176a0838073867261726072a05276a1657187a08250a1837183a2536172a05276a1827182308130213061203210a087a276217561a3a18351837083a073807360728170217082a587a385a3a753 box11439_6_gram71_run0_eq (box11439_6_gram71_run32_eq)

def box11439_6_gram71 : Tree 12 := .close 49 0x80a6a0838653a0628052605263a165a060a882a6a176a0838073867261726072a05276a1657187a08250a1837183a2536172a05276a1827182308130213061203210a087a276217561a3a18351837083a073807360728170217082a587a385a3a753
private theorem box11439_6_gram71_checked : box11439_6_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram70_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram71_run (by decide +kernel)

private def box11439_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram70_right.bind (run row11439Orientation.signs 19 0xa041a02140212130321032a52175a1835183a253a052324181702130a27632a587a385a3a753))).map Grid.toRows)
private def box11439_6_gram72_run0 : Option (Grid 12) := box11439_6_gram72_run0Rows.map Grid.ofRows
private theorem box11439_6_gram72_run0_eq : (box11439_6_gram70_right.bind (run row11439Orientation.signs 19 0xa041a02140212130321032a52175a1835183a253a052324181702130a27632a587a385a3a753)) = box11439_6_gram72_run0 := by decide +kernel

private theorem box11439_6_gram72_run : box11439_6_gram70_right.bind (run row11439Orientation.signs 19 0xa041a02140212130321032a52175a1835183a253a052324181702130a27632a587a385a3a753) = box11439_6_gram72_run0 :=
  box11439_6_gram72_run0_eq

def box11439_6_gram72 : Tree 12 := .close 19 0xa041a02140212130321032a52175a1835183a253a052324181702130a27632a587a385a3a753
private theorem box11439_6_gram72_checked : box11439_6_gram72.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram70_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram72_run (by decide +kernel)

def box11439_6_gram70 : Tree 12 := .split 8 0xa27676a53275a7538753705343504250 3 10 (-136507749586644) box11439_6_gram71 box11439_6_gram72
private theorem box11439_6_gram70_checked : box11439_6_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram66_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram70_run box11439_6_gram70_left_eq box11439_6_gram70_right_eq box11439_6_gram71_checked box11439_6_gram72_checked

def box11439_6_gram66 : Tree 12 := .split 0 0x0 3 5 (-43352836386112) box11439_6_gram67 box11439_6_gram70
private theorem box11439_6_gram66_checked : box11439_6_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram65_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram66_run box11439_6_gram66_left_eq box11439_6_gram66_right_eq box11439_6_gram67_checked box11439_6_gram70_checked

private def box11439_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram65_right.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_6_gram73_run0 : Option (Grid 12) := box11439_6_gram73_run0Rows.map Grid.ofRows
private theorem box11439_6_gram73_run0_eq : (box11439_6_gram65_right.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_6_gram73_run0 := by decide +kernel

private theorem box11439_6_gram73_run : box11439_6_gram65_right.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_6_gram73_run0 :=
  box11439_6_gram73_run0_eq

def box11439_6_gram73 : Tree 12 := .close 2 0x53a88530
private theorem box11439_6_gram73_checked : box11439_6_gram73.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram65_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram73_run (by decide +kernel)

def box11439_6_gram65 : Tree 12 := .split 0 0x0 0 5 (159566839092247) box11439_6_gram66 box11439_6_gram73
private theorem box11439_6_gram65_checked : box11439_6_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram57_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram65_run box11439_6_gram65_left_eq box11439_6_gram65_right_eq box11439_6_gram66_checked box11439_6_gram73_checked

def box11439_6_gram57 : Tree 12 := .split 0 0x0 3 10 (-159796477886777) box11439_6_gram58 box11439_6_gram65
private theorem box11439_6_gram57_checked : box11439_6_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram55_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram57_run box11439_6_gram57_left_eq box11439_6_gram57_right_eq box11439_6_gram58_checked box11439_6_gram65_checked

def box11439_6_gram55 : Tree 12 := .split 1 0x6052 3 5 (-66641564686245) box11439_6_gram56 box11439_6_gram57
theorem box11439_6_gram55_checked : box11439_6_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram55_run box11439_6_gram55_left_eq box11439_6_gram55_right_eq box11439_6_gram56_checked box11439_6_gram57_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
