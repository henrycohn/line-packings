module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box07.Bounds

/-! # Gram checks for row 11439 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram13_right.bind (run row11439Orientation.signs 1 0x6052))).map Grid.toRows)
private def box11439_7_gram53_run0 : Option (Grid 12) := box11439_7_gram53_run0Rows.map Grid.ofRows
private theorem box11439_7_gram53_run0_eq : (box11439_7_gram13_right.bind (run row11439Orientation.signs 1 0x6052)) = box11439_7_gram53_run0 := by decide +kernel

private theorem box11439_7_gram53_run : box11439_7_gram13_right.bind (run row11439Orientation.signs 1 0x6052) = box11439_7_gram53_run0 :=
  box11439_7_gram53_run0_eq

private def box11439_7_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram53_run0 0 0 3 5 (-67545793703079) false).map Grid.toRows)
private def box11439_7_gram53_left : Option (Grid 12) := box11439_7_gram53_leftRows.map Grid.ofRows
private theorem box11439_7_gram53_left_eq : splitChild? row11439Orientation.signs box11439_7_gram53_run0 0 0 3 5 (-67545793703079) false = box11439_7_gram53_left := by decide +kernel

private def box11439_7_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram53_run0 0 0 3 5 (-67545793703079) true).map Grid.toRows)
private def box11439_7_gram53_right : Option (Grid 12) := box11439_7_gram53_rightRows.map Grid.ofRows
private theorem box11439_7_gram53_right_eq : splitChild? row11439Orientation.signs box11439_7_gram53_run0 0 0 3 5 (-67545793703079) true = box11439_7_gram53_right := by decide +kernel

private def box11439_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram53_left.bind (run row11439Orientation.signs 4 0x53a8853053a88530))).map Grid.toRows)
private def box11439_7_gram54_run0 : Option (Grid 12) := box11439_7_gram54_run0Rows.map Grid.ofRows
private theorem box11439_7_gram54_run0_eq : (box11439_7_gram53_left.bind (run row11439Orientation.signs 4 0x53a8853053a88530)) = box11439_7_gram54_run0 := by decide +kernel

private theorem box11439_7_gram54_run : box11439_7_gram53_left.bind (run row11439Orientation.signs 4 0x53a8853053a88530) = box11439_7_gram54_run0 :=
  box11439_7_gram54_run0_eq

def box11439_7_gram54 : Tree 12 := .close 4 0x53a8853053a88530
private theorem box11439_7_gram54_checked : box11439_7_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram53_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram54_run (by decide +kernel)

private theorem box11439_7_gram55_run : box11439_7_gram53_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram53_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram53_right

private def box11439_7_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram53_right 0 0 3 10 (-160344178163677) false).map Grid.toRows)
private def box11439_7_gram55_left : Option (Grid 12) := box11439_7_gram55_leftRows.map Grid.ofRows
private theorem box11439_7_gram55_left_eq : splitChild? row11439Orientation.signs box11439_7_gram53_right 0 0 3 10 (-160344178163677) false = box11439_7_gram55_left := by decide +kernel

private def box11439_7_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram53_right 0 0 3 10 (-160344178163677) true).map Grid.toRows)
private def box11439_7_gram55_right : Option (Grid 12) := box11439_7_gram55_rightRows.map Grid.ofRows
private theorem box11439_7_gram55_right_eq : splitChild? row11439Orientation.signs box11439_7_gram53_right 0 0 3 10 (-160344178163677) true = box11439_7_gram55_right := by decide +kernel

private def box11439_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram55_left.bind (run row11439Orientation.signs 5 0x87537053708387a3a753))).map Grid.toRows)
private def box11439_7_gram56_run0 : Option (Grid 12) := box11439_7_gram56_run0Rows.map Grid.ofRows
private theorem box11439_7_gram56_run0_eq : (box11439_7_gram55_left.bind (run row11439Orientation.signs 5 0x87537053708387a3a753)) = box11439_7_gram56_run0 := by decide +kernel

private theorem box11439_7_gram56_run : box11439_7_gram55_left.bind (run row11439Orientation.signs 5 0x87537053708387a3a753) = box11439_7_gram56_run0 :=
  box11439_7_gram56_run0_eq

private def box11439_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram56_run0 0 0 0 5 (149407913792832) false).map Grid.toRows)
private def box11439_7_gram56_left : Option (Grid 12) := box11439_7_gram56_leftRows.map Grid.ofRows
private theorem box11439_7_gram56_left_eq : splitChild? row11439Orientation.signs box11439_7_gram56_run0 0 0 0 5 (149407913792832) false = box11439_7_gram56_left := by decide +kernel

private def box11439_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram56_run0 0 0 0 5 (149407913792832) true).map Grid.toRows)
private def box11439_7_gram56_right : Option (Grid 12) := box11439_7_gram56_rightRows.map Grid.ofRows
private theorem box11439_7_gram56_right_eq : splitChild? row11439Orientation.signs box11439_7_gram56_run0 0 0 0 5 (149407913792832) true = box11439_7_gram56_right := by decide +kernel

private theorem box11439_7_gram57_run : box11439_7_gram56_left.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram56_left :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram56_left

private def box11439_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram56_left 0 0 3 10 (-183543774278827) false).map Grid.toRows)
private def box11439_7_gram57_left : Option (Grid 12) := box11439_7_gram57_leftRows.map Grid.ofRows
private theorem box11439_7_gram57_left_eq : splitChild? row11439Orientation.signs box11439_7_gram56_left 0 0 3 10 (-183543774278827) false = box11439_7_gram57_left := by decide +kernel

private def box11439_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram56_left 0 0 3 10 (-183543774278827) true).map Grid.toRows)
private def box11439_7_gram57_right : Option (Grid 12) := box11439_7_gram57_rightRows.map Grid.ofRows
private theorem box11439_7_gram57_right_eq : splitChild? row11439Orientation.signs box11439_7_gram56_left 0 0 3 10 (-183543774278827) true = box11439_7_gram57_right := by decide +kernel

private def box11439_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram57_left.bind (run row11439Orientation.signs 9 0xa38585a3853053a885a353a885a787a3a753))).map Grid.toRows)
private def box11439_7_gram58_run0 : Option (Grid 12) := box11439_7_gram58_run0Rows.map Grid.ofRows
private theorem box11439_7_gram58_run0_eq : (box11439_7_gram57_left.bind (run row11439Orientation.signs 9 0xa38585a3853053a885a353a885a787a3a753)) = box11439_7_gram58_run0 := by decide +kernel

private theorem box11439_7_gram58_run : box11439_7_gram57_left.bind (run row11439Orientation.signs 9 0xa38585a3853053a885a353a885a787a3a753) = box11439_7_gram58_run0 :=
  box11439_7_gram58_run0_eq

def box11439_7_gram58 : Tree 12 := .close 9 0xa38585a3853053a885a353a885a787a3a753
private theorem box11439_7_gram58_checked : box11439_7_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram58_run (by decide +kernel)

private def box11439_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram57_right.bind (run row11439Orientation.signs 15 0x4250823040a13270a18370837053a052817053a8a27676a587a385a3a073))).map Grid.toRows)
private def box11439_7_gram59_run0 : Option (Grid 12) := box11439_7_gram59_run0Rows.map Grid.ofRows
private theorem box11439_7_gram59_run0_eq : (box11439_7_gram57_right.bind (run row11439Orientation.signs 15 0x4250823040a13270a18370837053a052817053a8a27676a587a385a3a073)) = box11439_7_gram59_run0 := by decide +kernel

private theorem box11439_7_gram59_run : box11439_7_gram57_right.bind (run row11439Orientation.signs 15 0x4250823040a13270a18370837053a052817053a8a27676a587a385a3a073) = box11439_7_gram59_run0 :=
  box11439_7_gram59_run0_eq

private def box11439_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram59_run0 0 0 3 5 (-46112011649091) false).map Grid.toRows)
private def box11439_7_gram59_left : Option (Grid 12) := box11439_7_gram59_leftRows.map Grid.ofRows
private theorem box11439_7_gram59_left_eq : splitChild? row11439Orientation.signs box11439_7_gram59_run0 0 0 3 5 (-46112011649091) false = box11439_7_gram59_left := by decide +kernel

private def box11439_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram59_run0 0 0 3 5 (-46112011649091) true).map Grid.toRows)
private def box11439_7_gram59_right : Option (Grid 12) := box11439_7_gram59_rightRows.map Grid.ofRows
private theorem box11439_7_gram59_right_eq : splitChild? row11439Orientation.signs box11439_7_gram59_run0 0 0 3 5 (-46112011649091) true = box11439_7_gram59_right := by decide +kernel

private def box11439_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram59_left.bind (run row11439Orientation.signs 14 0x8052824082303210218782a585a38073425370534053215085305130))).map Grid.toRows)
private def box11439_7_gram60_run0 : Option (Grid 12) := box11439_7_gram60_run0Rows.map Grid.ofRows
private theorem box11439_7_gram60_run0_eq : (box11439_7_gram59_left.bind (run row11439Orientation.signs 14 0x8052824082303210218782a585a38073425370534053215085305130)) = box11439_7_gram60_run0 := by decide +kernel

private theorem box11439_7_gram60_run : box11439_7_gram59_left.bind (run row11439Orientation.signs 14 0x8052824082303210218782a585a38073425370534053215085305130) = box11439_7_gram60_run0 :=
  box11439_7_gram60_run0_eq

def box11439_7_gram60 : Tree 12 := .close 14 0x8052824082303210218782a585a38073425370534053215085305130
private theorem box11439_7_gram60_checked : box11439_7_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram59_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram60_run (by decide +kernel)

private def box11439_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram59_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_7_gram61_run0 : Option (Grid 12) := box11439_7_gram61_run0Rows.map Grid.ofRows
private theorem box11439_7_gram61_run0_eq : (box11439_7_gram59_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_7_gram61_run0 := by decide +kernel

private theorem box11439_7_gram61_run : box11439_7_gram59_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_7_gram61_run0 :=
  box11439_7_gram61_run0_eq

def box11439_7_gram61 : Tree 12 := .close 2 0xa076a753
private theorem box11439_7_gram61_checked : box11439_7_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram61_run (by decide +kernel)

def box11439_7_gram59 : Tree 12 := .split 15 0x4250823040a13270a18370837053a052817053a8a27676a587a385a3a073 3 5 (-46112011649091) box11439_7_gram60 box11439_7_gram61
private theorem box11439_7_gram59_checked : box11439_7_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram57_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram59_run box11439_7_gram59_left_eq box11439_7_gram59_right_eq box11439_7_gram60_checked box11439_7_gram61_checked

def box11439_7_gram57 : Tree 12 := .split 0 0x0 3 10 (-183543774278827) box11439_7_gram58 box11439_7_gram59
private theorem box11439_7_gram57_checked : box11439_7_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram57_run box11439_7_gram57_left_eq box11439_7_gram57_right_eq box11439_7_gram58_checked box11439_7_gram59_checked

private def box11439_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram56_right.bind (run row11439Orientation.signs 1 0x7150))).map Grid.toRows)
private def box11439_7_gram62_run0 : Option (Grid 12) := box11439_7_gram62_run0Rows.map Grid.ofRows
private theorem box11439_7_gram62_run0_eq : (box11439_7_gram56_right.bind (run row11439Orientation.signs 1 0x7150)) = box11439_7_gram62_run0 := by decide +kernel

private theorem box11439_7_gram62_run : box11439_7_gram56_right.bind (run row11439Orientation.signs 1 0x7150) = box11439_7_gram62_run0 :=
  box11439_7_gram62_run0_eq

def box11439_7_gram62 : Tree 12 := .close 1 0x7150
private theorem box11439_7_gram62_checked : box11439_7_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram62_run (by decide +kernel)

def box11439_7_gram56 : Tree 12 := .split 5 0x87537053708387a3a753 0 5 (149407913792832) box11439_7_gram57 box11439_7_gram62
private theorem box11439_7_gram56_checked : box11439_7_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram55_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram56_run box11439_7_gram56_left_eq box11439_7_gram56_right_eq box11439_7_gram57_checked box11439_7_gram62_checked

private theorem box11439_7_gram63_run : box11439_7_gram55_right.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram55_right :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram55_right

private def box11439_7_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram55_right 0 0 0 5 (159209126137253) false).map Grid.toRows)
private def box11439_7_gram63_left : Option (Grid 12) := box11439_7_gram63_leftRows.map Grid.ofRows
private theorem box11439_7_gram63_left_eq : splitChild? row11439Orientation.signs box11439_7_gram55_right 0 0 0 5 (159209126137253) false = box11439_7_gram63_left := by decide +kernel

private def box11439_7_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram55_right 0 0 0 5 (159209126137253) true).map Grid.toRows)
private def box11439_7_gram63_right : Option (Grid 12) := box11439_7_gram63_rightRows.map Grid.ofRows
private theorem box11439_7_gram63_right_eq : splitChild? row11439Orientation.signs box11439_7_gram55_right 0 0 0 5 (159209126137253) true = box11439_7_gram63_right := by decide +kernel

private theorem box11439_7_gram64_run : box11439_7_gram63_left.bind (run row11439Orientation.signs 0 0x0) = box11439_7_gram63_left :=
  run_from_zero row11439Orientation.signs 0 box11439_7_gram63_left

private def box11439_7_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram63_left 0 0 3 5 (-44346197587930) false).map Grid.toRows)
private def box11439_7_gram64_left : Option (Grid 12) := box11439_7_gram64_leftRows.map Grid.ofRows
private theorem box11439_7_gram64_left_eq : splitChild? row11439Orientation.signs box11439_7_gram63_left 0 0 3 5 (-44346197587930) false = box11439_7_gram64_left := by decide +kernel

private def box11439_7_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram63_left 0 0 3 5 (-44346197587930) true).map Grid.toRows)
private def box11439_7_gram64_right : Option (Grid 12) := box11439_7_gram64_rightRows.map Grid.ofRows
private theorem box11439_7_gram64_right_eq : splitChild? row11439Orientation.signs box11439_7_gram63_left 0 0 3 5 (-44346197587930) true = box11439_7_gram64_right := by decide +kernel

private def box11439_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram64_left.bind (run row11439Orientation.signs 32 0xa043a05240a14310a253a043a05240a132404310a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a2403240a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a271425032404310a183a043a052a271a24140318170217042504310a18380734031817043107083a073807387534031431085a3a75342537053405340314350))).map Grid.toRows)
private def box11439_7_gram65_run0 : Option (Grid 12) := box11439_7_gram65_run0Rows.map Grid.ofRows
private theorem box11439_7_gram65_run0_eq : (box11439_7_gram64_left.bind (run row11439Orientation.signs 32 0xa043a05240a14310a253a043a05240a132404310a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a2403240a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a271425032404310a183a043a052a271a24140318170217042504310a18380734031817043107083a073807387534031431085a3a75342537053405340314350)) = box11439_7_gram65_run0 := by decide +kernel

private def box11439_7_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram65_run0.bind (run row11439Orientation.signs 32 0xa043a05240a14310a253a043a05240a132404310a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a2403240a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1))).map Grid.toRows)
private def box11439_7_gram65_run32 : Option (Grid 12) := box11439_7_gram65_run32Rows.map Grid.ofRows
private theorem box11439_7_gram65_run32_eq : (box11439_7_gram65_run0.bind (run row11439Orientation.signs 32 0xa043a05240a14310a253a043a05240a132404310a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a2403240a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1)) = box11439_7_gram65_run32 := by decide +kernel

private def box11439_7_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram65_run32.bind (run row11439Orientation.signs 22 0xa043a05240a14310a253a043a05240a132404310a253a243a043a05240a182314250a2403240823021304310))).map Grid.toRows)
private def box11439_7_gram65_run64 : Option (Grid 12) := box11439_7_gram65_run64Rows.map Grid.ofRows
private theorem box11439_7_gram65_run64_eq : (box11439_7_gram65_run32.bind (run row11439Orientation.signs 22 0xa043a05240a14310a253a043a05240a132404310a253a243a043a05240a182314250a2403240823021304310)) = box11439_7_gram65_run64 := by decide +kernel

private theorem box11439_7_gram65_run : box11439_7_gram64_left.bind (run row11439Orientation.signs 86 0xa043a05240a14310a253a043a05240a132404310a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a2403240a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a271425032404310a183a043a052a271a24140318170217042504310a18380734031817043107083a073807387534031431085a3a75342537053405340314350) = box11439_7_gram65_run64 :=
  run_from_eq row11439Orientation.signs 32 54 0xa043a05240a14310a253a043a05240a132404310a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a2403240a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a271425032404310a183a043a052a271a24140318170217042504310a18380734031817043107083a073807387534031431085a3a75342537053405340314350 box11439_7_gram65_run0_eq (run_from_eq row11439Orientation.signs 32 22 0xa043a05240a14310a253a043a05240a132404310a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a2403240a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1 box11439_7_gram65_run32_eq (box11439_7_gram65_run64_eq))

private def box11439_7_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram65_run64 0 0 3 10 (-137144582048528) false).map Grid.toRows)
private def box11439_7_gram65_left : Option (Grid 12) := box11439_7_gram65_leftRows.map Grid.ofRows
private theorem box11439_7_gram65_left_eq : splitChild? row11439Orientation.signs box11439_7_gram65_run64 0 0 3 10 (-137144582048528) false = box11439_7_gram65_left := by decide +kernel

private def box11439_7_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram65_run64 0 0 3 10 (-137144582048528) true).map Grid.toRows)
private def box11439_7_gram65_right : Option (Grid 12) := box11439_7_gram65_rightRows.map Grid.ofRows
private theorem box11439_7_gram65_right_eq : splitChild? row11439Orientation.signs box11439_7_gram65_run64 0 0 3 10 (-137144582048528) true = box11439_7_gram65_right := by decide +kernel

private def box11439_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram65_left.bind (run row11439Orientation.signs 32 0x852082a6865363728052653276a161a0617032408520a710431063a860a882a586726152a05276a140a182504250a150214085307130513021306120a710a1835183a083708350838753805365a2a05240a1817082a587a385a361a3a183a25332402130))).map Grid.toRows)
private def box11439_7_gram66_run0 : Option (Grid 12) := box11439_7_gram66_run0Rows.map Grid.ofRows
private theorem box11439_7_gram66_run0_eq : (box11439_7_gram65_left.bind (run row11439Orientation.signs 32 0x852082a6865363728052653276a161a0617032408520a710431063a860a882a586726152a05276a140a182504250a150214085307130513021306120a710a1835183a083708350838753805365a2a05240a1817082a587a385a361a3a183a25332402130)) = box11439_7_gram66_run0 := by decide +kernel

private def box11439_7_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram66_run0.bind (run row11439Orientation.signs 18 0x852082a6865363728052653276a161a0617032408520a710431063a860a882a586726152))).map Grid.toRows)
private def box11439_7_gram66_run32 : Option (Grid 12) := box11439_7_gram66_run32Rows.map Grid.ofRows
private theorem box11439_7_gram66_run32_eq : (box11439_7_gram66_run0.bind (run row11439Orientation.signs 18 0x852082a6865363728052653276a161a0617032408520a710431063a860a882a586726152)) = box11439_7_gram66_run32 := by decide +kernel

private theorem box11439_7_gram66_run : box11439_7_gram65_left.bind (run row11439Orientation.signs 50 0x852082a6865363728052653276a161a0617032408520a710431063a860a882a586726152a05276a140a182504250a150214085307130513021306120a710a1835183a083708350838753805365a2a05240a1817082a587a385a361a3a183a25332402130) = box11439_7_gram66_run32 :=
  run_from_eq row11439Orientation.signs 32 18 0x852082a6865363728052653276a161a0617032408520a710431063a860a882a586726152a05276a140a182504250a150214085307130513021306120a710a1835183a083708350838753805365a2a05240a1817082a587a385a361a3a183a25332402130 box11439_7_gram66_run0_eq (box11439_7_gram66_run32_eq)

def box11439_7_gram66 : Tree 12 := .close 50 0x852082a6865363728052653276a161a0617032408520a710431063a860a882a586726152a05276a140a182504250a150214085307130513021306120a710a1835183a083708350838753805365a2a05240a1817082a587a385a361a3a183a25332402130
private theorem box11439_7_gram66_checked : box11439_7_gram66.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram65_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram66_run (by decide +kernel)

private def box11439_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram65_right.bind (run row11439Orientation.signs 3 0x403143a04310))).map Grid.toRows)
private def box11439_7_gram67_run0 : Option (Grid 12) := box11439_7_gram67_run0Rows.map Grid.ofRows
private theorem box11439_7_gram67_run0_eq : (box11439_7_gram65_right.bind (run row11439Orientation.signs 3 0x403143a04310)) = box11439_7_gram67_run0 := by decide +kernel

private theorem box11439_7_gram67_run : box11439_7_gram65_right.bind (run row11439Orientation.signs 3 0x403143a04310) = box11439_7_gram67_run0 :=
  box11439_7_gram67_run0_eq

def box11439_7_gram67 : Tree 12 := .close 3 0x403143a04310
private theorem box11439_7_gram67_checked : box11439_7_gram67.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram65_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram67_run (by decide +kernel)

def box11439_7_gram65 : Tree 12 := .split 86 0xa043a05240a14310a253a043a05240a132404310a253a243a043a05240a182314250a2403240823021304310a043a05240a14250a2403240a043a05240a1a241425021304310a043a05240a1a2414250324021304310a043a05240a1a2414250324021304310a043a05240a1a271425032404310a183a043a052a271a24140318170217042504310a18380734031817043107083a073807387534031431085a3a75342537053405340314350 3 10 (-137144582048528) box11439_7_gram66 box11439_7_gram67
private theorem box11439_7_gram65_checked : box11439_7_gram65.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram64_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram65_run box11439_7_gram65_left_eq box11439_7_gram65_right_eq box11439_7_gram66_checked box11439_7_gram67_checked

private def box11439_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram64_right.bind (run row11439Orientation.signs 6 0x43504250a27676a5a7537053))).map Grid.toRows)
private def box11439_7_gram68_run0 : Option (Grid 12) := box11439_7_gram68_run0Rows.map Grid.ofRows
private theorem box11439_7_gram68_run0_eq : (box11439_7_gram64_right.bind (run row11439Orientation.signs 6 0x43504250a27676a5a7537053)) = box11439_7_gram68_run0 := by decide +kernel

private theorem box11439_7_gram68_run : box11439_7_gram64_right.bind (run row11439Orientation.signs 6 0x43504250a27676a5a7537053) = box11439_7_gram68_run0 :=
  box11439_7_gram68_run0_eq

private def box11439_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram68_run0 0 0 3 10 (-137144582048528) false).map Grid.toRows)
private def box11439_7_gram68_left : Option (Grid 12) := box11439_7_gram68_leftRows.map Grid.ofRows
private theorem box11439_7_gram68_left_eq : splitChild? row11439Orientation.signs box11439_7_gram68_run0 0 0 3 10 (-137144582048528) false = box11439_7_gram68_left := by decide +kernel

private def box11439_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_7_gram68_run0 0 0 3 10 (-137144582048528) true).map Grid.toRows)
private def box11439_7_gram68_right : Option (Grid 12) := box11439_7_gram68_rightRows.map Grid.ofRows
private theorem box11439_7_gram68_right_eq : splitChild? row11439Orientation.signs box11439_7_gram68_run0 0 0 3 10 (-137144582048528) true = box11439_7_gram68_right := by decide +kernel

private def box11439_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram68_left.bind (run row11439Orientation.signs 32 0x605265a060a8a0838653a052805263a1652063a860a861a782a686726172607276a187a0825021303210a0738073a2536172a05276a182318230213061203210a276217561a3a1835183708360728170217082a587a385a3a753))).map Grid.toRows)
private def box11439_7_gram69_run0 : Option (Grid 12) := box11439_7_gram69_run0Rows.map Grid.ofRows
private theorem box11439_7_gram69_run0_eq : (box11439_7_gram68_left.bind (run row11439Orientation.signs 32 0x605265a060a8a0838653a052805263a1652063a860a861a782a686726172607276a187a0825021303210a0738073a2536172a05276a182318230213061203210a276217561a3a1835183708360728170217082a587a385a3a753)) = box11439_7_gram69_run0 := by decide +kernel

private def box11439_7_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram69_run0.bind (run row11439Orientation.signs 13 0x605265a060a8a0838653a052805263a1652063a860a861a782a6))).map Grid.toRows)
private def box11439_7_gram69_run32 : Option (Grid 12) := box11439_7_gram69_run32Rows.map Grid.ofRows
private theorem box11439_7_gram69_run32_eq : (box11439_7_gram69_run0.bind (run row11439Orientation.signs 13 0x605265a060a8a0838653a052805263a1652063a860a861a782a6)) = box11439_7_gram69_run32 := by decide +kernel

private theorem box11439_7_gram69_run : box11439_7_gram68_left.bind (run row11439Orientation.signs 45 0x605265a060a8a0838653a052805263a1652063a860a861a782a686726172607276a187a0825021303210a0738073a2536172a05276a182318230213061203210a276217561a3a1835183708360728170217082a587a385a3a753) = box11439_7_gram69_run32 :=
  run_from_eq row11439Orientation.signs 32 13 0x605265a060a8a0838653a052805263a1652063a860a861a782a686726172607276a187a0825021303210a0738073a2536172a05276a182318230213061203210a276217561a3a1835183708360728170217082a587a385a3a753 box11439_7_gram69_run0_eq (box11439_7_gram69_run32_eq)

def box11439_7_gram69 : Tree 12 := .close 45 0x605265a060a8a0838653a052805263a1652063a860a861a782a686726172607276a187a0825021303210a0738073a2536172a05276a182318230213061203210a276217561a3a1835183708360728170217082a587a385a3a753
private theorem box11439_7_gram69_checked : box11439_7_gram69.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box11439_7_gram69_run (by decide +kernel)

private def box11439_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram68_right.bind (run row11439Orientation.signs 17 0xa041a0214021213032102175a1835183a2534253a05232418170213032a587a385a3))).map Grid.toRows)
private def box11439_7_gram70_run0 : Option (Grid 12) := box11439_7_gram70_run0Rows.map Grid.ofRows
private theorem box11439_7_gram70_run0_eq : (box11439_7_gram68_right.bind (run row11439Orientation.signs 17 0xa041a0214021213032102175a1835183a2534253a05232418170213032a587a385a3)) = box11439_7_gram70_run0 := by decide +kernel

private theorem box11439_7_gram70_run : box11439_7_gram68_right.bind (run row11439Orientation.signs 17 0xa041a0214021213032102175a1835183a2534253a05232418170213032a587a385a3) = box11439_7_gram70_run0 :=
  box11439_7_gram70_run0_eq

def box11439_7_gram70 : Tree 12 := .close 17 0xa041a0214021213032102175a1835183a2534253a05232418170213032a587a385a3
private theorem box11439_7_gram70_checked : box11439_7_gram70.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram70_run (by decide +kernel)

def box11439_7_gram68 : Tree 12 := .split 6 0x43504250a27676a5a7537053 3 10 (-137144582048528) box11439_7_gram69 box11439_7_gram70
private theorem box11439_7_gram68_checked : box11439_7_gram68.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram64_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram68_run box11439_7_gram68_left_eq box11439_7_gram68_right_eq box11439_7_gram69_checked box11439_7_gram70_checked

def box11439_7_gram64 : Tree 12 := .split 0 0x0 3 5 (-44346197587930) box11439_7_gram65 box11439_7_gram68
private theorem box11439_7_gram64_checked : box11439_7_gram64.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram63_left = true :=
  Tree.checkToFrom_split_eq box11439_7_gram64_run box11439_7_gram64_left_eq box11439_7_gram64_right_eq box11439_7_gram65_checked box11439_7_gram68_checked

private def box11439_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_7_gram63_right.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_7_gram71_run0 : Option (Grid 12) := box11439_7_gram71_run0Rows.map Grid.ofRows
private theorem box11439_7_gram71_run0_eq : (box11439_7_gram63_right.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_7_gram71_run0 := by decide +kernel

private theorem box11439_7_gram71_run : box11439_7_gram63_right.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_7_gram71_run0 :=
  box11439_7_gram71_run0_eq

def box11439_7_gram71 : Tree 12 := .close 2 0x53a88530
private theorem box11439_7_gram71_checked : box11439_7_gram71.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram63_right = true :=
  Tree.checkToFrom_close_eq box11439_7_gram71_run (by decide +kernel)

def box11439_7_gram63 : Tree 12 := .split 0 0x0 0 5 (159209126137253) box11439_7_gram64 box11439_7_gram71
private theorem box11439_7_gram63_checked : box11439_7_gram63.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram55_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram63_run box11439_7_gram63_left_eq box11439_7_gram63_right_eq box11439_7_gram64_checked box11439_7_gram71_checked

def box11439_7_gram55 : Tree 12 := .split 0 0x0 3 10 (-160344178163677) box11439_7_gram56 box11439_7_gram63
private theorem box11439_7_gram55_checked : box11439_7_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram53_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram55_run box11439_7_gram55_left_eq box11439_7_gram55_right_eq box11439_7_gram56_checked box11439_7_gram63_checked

def box11439_7_gram53 : Tree 12 := .split 1 0x6052 3 5 (-67545793703079) box11439_7_gram54 box11439_7_gram55
theorem box11439_7_gram53_checked : box11439_7_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box11439_7_gram53_run box11439_7_gram53_left_eq box11439_7_gram53_right_eq box11439_7_gram54_checked box11439_7_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
