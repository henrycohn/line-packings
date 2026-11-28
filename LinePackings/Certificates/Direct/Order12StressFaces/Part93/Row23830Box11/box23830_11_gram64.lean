module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box11.Bounds

/-! # Gram checks for row 23830 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram0_right.bind (run row23830Orientation.signs 13 0x50212130321021532130321021532130321021533210215398b1))).map Grid.toRows)
private def box23830_11_gram64_run0 : Option (Grid 12) := box23830_11_gram64_run0Rows.map Grid.ofRows
private theorem box23830_11_gram64_run0_eq : (box23830_11_gram0_right.bind (run row23830Orientation.signs 13 0x50212130321021532130321021532130321021533210215398b1)) = box23830_11_gram64_run0 := by decide +kernel

private theorem box23830_11_gram64_run : box23830_11_gram0_right.bind (run row23830Orientation.signs 13 0x50212130321021532130321021532130321021533210215398b1) = box23830_11_gram64_run0 :=
  box23830_11_gram64_run0_eq

private def box23830_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram64_run0 0 0 1 11 (157688169436294) false).map Grid.toRows)
private def box23830_11_gram64_left : Option (Grid 12) := box23830_11_gram64_leftRows.map Grid.ofRows
private theorem box23830_11_gram64_left_eq : splitChild? row23830Orientation.signs box23830_11_gram64_run0 0 0 1 11 (157688169436294) false = box23830_11_gram64_left := by decide +kernel

private def box23830_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram64_run0 0 0 1 11 (157688169436294) true).map Grid.toRows)
private def box23830_11_gram64_right : Option (Grid 12) := box23830_11_gram64_rightRows.map Grid.ofRows
private theorem box23830_11_gram64_right_eq : splitChild? row23830Orientation.signs box23830_11_gram64_run0 0 0 1 11 (157688169436294) true = box23830_11_gram64_right := by decide +kernel

private theorem box23830_11_gram65_run : box23830_11_gram64_left.bind (run row23830Orientation.signs 0 0x0) = box23830_11_gram64_left :=
  run_from_zero row23830Orientation.signs 0 box23830_11_gram64_left

private def box23830_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram64_left 0 0 0 5 (165254104200589) false).map Grid.toRows)
private def box23830_11_gram65_left : Option (Grid 12) := box23830_11_gram65_leftRows.map Grid.ofRows
private theorem box23830_11_gram65_left_eq : splitChild? row23830Orientation.signs box23830_11_gram64_left 0 0 0 5 (165254104200589) false = box23830_11_gram65_left := by decide +kernel

private def box23830_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram64_left 0 0 0 5 (165254104200589) true).map Grid.toRows)
private def box23830_11_gram65_right : Option (Grid 12) := box23830_11_gram65_rightRows.map Grid.ofRows
private theorem box23830_11_gram65_right_eq : splitChild? row23830Orientation.signs box23830_11_gram64_left 0 0 0 5 (165254104200589) true = box23830_11_gram65_right := by decide +kernel

private def box23830_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram65_left.bind (run row23830Orientation.signs 15 0x325121305320321021502130321021535021215021305320321050212150))).map Grid.toRows)
private def box23830_11_gram66_run0 : Option (Grid 12) := box23830_11_gram66_run0Rows.map Grid.ofRows
private theorem box23830_11_gram66_run0_eq : (box23830_11_gram65_left.bind (run row23830Orientation.signs 15 0x325121305320321021502130321021535021215021305320321050212150)) = box23830_11_gram66_run0 := by decide +kernel

private theorem box23830_11_gram66_run : box23830_11_gram65_left.bind (run row23830Orientation.signs 15 0x325121305320321021502130321021535021215021305320321050212150) = box23830_11_gram66_run0 :=
  box23830_11_gram66_run0_eq

def box23830_11_gram66 : Tree 12 := .close 15 0x325121305320321021502130321021535021215021305320321050212150
private theorem box23830_11_gram66_checked : box23830_11_gram66.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram66_run (by decide +kernel)

private theorem box23830_11_gram67_run : box23830_11_gram65_right.bind (run row23830Orientation.signs 0 0x0) = box23830_11_gram65_right :=
  run_from_zero row23830Orientation.signs 0 box23830_11_gram65_right

private def box23830_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram65_right 0 0 1 11 (135656136264428) false).map Grid.toRows)
private def box23830_11_gram67_left : Option (Grid 12) := box23830_11_gram67_leftRows.map Grid.ofRows
private theorem box23830_11_gram67_left_eq : splitChild? row23830Orientation.signs box23830_11_gram65_right 0 0 1 11 (135656136264428) false = box23830_11_gram67_left := by decide +kernel

private def box23830_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram65_right 0 0 1 11 (135656136264428) true).map Grid.toRows)
private def box23830_11_gram67_right : Option (Grid 12) := box23830_11_gram67_rightRows.map Grid.ofRows
private theorem box23830_11_gram67_right_eq : splitChild? row23830Orientation.signs box23830_11_gram65_right 0 0 1 11 (135656136264428) true = box23830_11_gram67_right := by decide +kernel

private theorem box23830_11_gram68_run : box23830_11_gram67_left.bind (run row23830Orientation.signs 0 0x0) = box23830_11_gram67_left :=
  run_from_zero row23830Orientation.signs 0 box23830_11_gram67_left

private def box23830_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram67_left 0 0 0 5 (186737609111148) false).map Grid.toRows)
private def box23830_11_gram68_left : Option (Grid 12) := box23830_11_gram68_leftRows.map Grid.ofRows
private theorem box23830_11_gram68_left_eq : splitChild? row23830Orientation.signs box23830_11_gram67_left 0 0 0 5 (186737609111148) false = box23830_11_gram68_left := by decide +kernel

private def box23830_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram67_left 0 0 0 5 (186737609111148) true).map Grid.toRows)
private def box23830_11_gram68_right : Option (Grid 12) := box23830_11_gram68_rightRows.map Grid.ofRows
private theorem box23830_11_gram68_right_eq : splitChild? row23830Orientation.signs box23830_11_gram67_left 0 0 0 5 (186737609111148) true = box23830_11_gram68_right := by decide +kernel

private def box23830_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram68_left.bind (run row23830Orientation.signs 9 0x213032102130321073857032325021505310))).map Grid.toRows)
private def box23830_11_gram69_run0 : Option (Grid 12) := box23830_11_gram69_run0Rows.map Grid.ofRows
private theorem box23830_11_gram69_run0_eq : (box23830_11_gram68_left.bind (run row23830Orientation.signs 9 0x213032102130321073857032325021505310)) = box23830_11_gram69_run0 := by decide +kernel

private theorem box23830_11_gram69_run : box23830_11_gram68_left.bind (run row23830Orientation.signs 9 0x213032102130321073857032325021505310) = box23830_11_gram69_run0 :=
  box23830_11_gram69_run0_eq

private def box23830_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram69_run0 0 0 1 11 (124640119678495) false).map Grid.toRows)
private def box23830_11_gram69_left : Option (Grid 12) := box23830_11_gram69_leftRows.map Grid.ofRows
private theorem box23830_11_gram69_left_eq : splitChild? row23830Orientation.signs box23830_11_gram69_run0 0 0 1 11 (124640119678495) false = box23830_11_gram69_left := by decide +kernel

private def box23830_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram69_run0 0 0 1 11 (124640119678495) true).map Grid.toRows)
private def box23830_11_gram69_right : Option (Grid 12) := box23830_11_gram69_rightRows.map Grid.ofRows
private theorem box23830_11_gram69_right_eq : splitChild? row23830Orientation.signs box23830_11_gram69_run0 0 0 1 11 (124640119678495) true = box23830_11_gram69_right := by decide +kernel

private def box23830_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram69_left.bind (run row23830Orientation.signs 6 0xa39494b04051b69054b1b051))).map Grid.toRows)
private def box23830_11_gram70_run0 : Option (Grid 12) := box23830_11_gram70_run0Rows.map Grid.ofRows
private theorem box23830_11_gram70_run0_eq : (box23830_11_gram69_left.bind (run row23830Orientation.signs 6 0xa39494b04051b69054b1b051)) = box23830_11_gram70_run0 := by decide +kernel

private theorem box23830_11_gram70_run : box23830_11_gram69_left.bind (run row23830Orientation.signs 6 0xa39494b04051b69054b1b051) = box23830_11_gram70_run0 :=
  box23830_11_gram70_run0_eq

private def box23830_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram70_run0 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box23830_11_gram70_left : Option (Grid 12) := box23830_11_gram70_leftRows.map Grid.ofRows
private theorem box23830_11_gram70_left_eq : splitChild? row23830Orientation.signs box23830_11_gram70_run0 0 0 0 5 (175995856655868) false = box23830_11_gram70_left := by decide +kernel

private def box23830_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram70_run0 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box23830_11_gram70_right : Option (Grid 12) := box23830_11_gram70_rightRows.map Grid.ofRows
private theorem box23830_11_gram70_right_eq : splitChild? row23830Orientation.signs box23830_11_gram70_run0 0 0 0 5 (175995856655868) true = box23830_11_gram70_right := by decide +kernel

private def box23830_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram70_left.bind (run row23830Orientation.signs 20 0x94a664b0b690a940a0727053a243a37294b03210a394a243a37243514251b0514051325021505310))).map Grid.toRows)
private def box23830_11_gram71_run0 : Option (Grid 12) := box23830_11_gram71_run0Rows.map Grid.ofRows
private theorem box23830_11_gram71_run0_eq : (box23830_11_gram70_left.bind (run row23830Orientation.signs 20 0x94a664b0b690a940a0727053a243a37294b03210a394a243a37243514251b0514051325021505310)) = box23830_11_gram71_run0 := by decide +kernel

private theorem box23830_11_gram71_run : box23830_11_gram70_left.bind (run row23830Orientation.signs 20 0x94a664b0b690a940a0727053a243a37294b03210a394a243a37243514251b0514051325021505310) = box23830_11_gram71_run0 :=
  box23830_11_gram71_run0_eq

def box23830_11_gram71 : Tree 12 := .close 20 0x94a664b0b690a940a0727053a243a37294b03210a394a243a37243514251b0514051325021505310
private theorem box23830_11_gram71_checked : box23830_11_gram71.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram70_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram71_run (by decide +kernel)

private def box23830_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram70_right.bind (run row23830Orientation.signs 27 0x94a6a940a072a296a243a372a94092404253a0727053a243a37294b064b032107385a3944253a243a37243514251b051325021505310))).map Grid.toRows)
private def box23830_11_gram72_run0 : Option (Grid 12) := box23830_11_gram72_run0Rows.map Grid.ofRows
private theorem box23830_11_gram72_run0_eq : (box23830_11_gram70_right.bind (run row23830Orientation.signs 27 0x94a6a940a072a296a243a372a94092404253a0727053a243a37294b064b032107385a3944253a243a37243514251b051325021505310)) = box23830_11_gram72_run0 := by decide +kernel

private theorem box23830_11_gram72_run : box23830_11_gram70_right.bind (run row23830Orientation.signs 27 0x94a6a940a072a296a243a372a94092404253a0727053a243a37294b064b032107385a3944253a243a37243514251b051325021505310) = box23830_11_gram72_run0 :=
  box23830_11_gram72_run0_eq

def box23830_11_gram72 : Tree 12 := .close 27 0x94a6a940a072a296a243a372a94092404253a0727053a243a37294b064b032107385a3944253a243a37243514251b051325021505310
private theorem box23830_11_gram72_checked : box23830_11_gram72.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram70_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram72_run (by decide +kernel)

def box23830_11_gram70 : Tree 12 := .split 6 0xa39494b04051b69054b1b051 0 5 (175995856655868) box23830_11_gram71 box23830_11_gram72
private theorem box23830_11_gram70_checked : box23830_11_gram70.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram69_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram70_run box23830_11_gram70_left_eq box23830_11_gram70_right_eq box23830_11_gram71_checked box23830_11_gram72_checked

private def box23830_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram69_right.bind (run row23830Orientation.signs 7 0xa394435142514051b69054b1b051))).map Grid.toRows)
private def box23830_11_gram73_run0 : Option (Grid 12) := box23830_11_gram73_run0Rows.map Grid.ofRows
private theorem box23830_11_gram73_run0_eq : (box23830_11_gram69_right.bind (run row23830Orientation.signs 7 0xa394435142514051b69054b1b051)) = box23830_11_gram73_run0 := by decide +kernel

private theorem box23830_11_gram73_run : box23830_11_gram69_right.bind (run row23830Orientation.signs 7 0xa394435142514051b69054b1b051) = box23830_11_gram73_run0 :=
  box23830_11_gram73_run0_eq

private def box23830_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram73_run0 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box23830_11_gram73_left : Option (Grid 12) := box23830_11_gram73_leftRows.map Grid.ofRows
private theorem box23830_11_gram73_left_eq : splitChild? row23830Orientation.signs box23830_11_gram73_run0 0 0 0 5 (175995856655868) false = box23830_11_gram73_left := by decide +kernel

private def box23830_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram73_run0 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box23830_11_gram73_right : Option (Grid 12) := box23830_11_gram73_rightRows.map Grid.ofRows
private theorem box23830_11_gram73_right_eq : splitChild? row23830Orientation.signs box23830_11_gram73_run0 0 0 0 5 (175995856655868) true = box23830_11_gram73_right := by decide +kernel

private def box23830_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram73_left.bind (run row23830Orientation.signs 32 0x60a4a09460b2a072a091a961a04164b0b690a1647053a24361b260b2a372b251425194b064b091b061b0b69064904390213032107385a394a24360b2a37290b14351b2514251b051405121505310))).map Grid.toRows)
private def box23830_11_gram74_run0 : Option (Grid 12) := box23830_11_gram74_run0Rows.map Grid.ofRows
private theorem box23830_11_gram74_run0_eq : (box23830_11_gram73_left.bind (run row23830Orientation.signs 32 0x60a4a09460b2a072a091a961a04164b0b690a1647053a24361b260b2a372b251425194b064b091b061b0b69064904390213032107385a394a24360b2a37290b14351b2514251b051405121505310)) = box23830_11_gram74_run0 := by decide +kernel

private def box23830_11_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram74_run0.bind (run row23830Orientation.signs 7 0x60a4a09460b2a072a091a961a041))).map Grid.toRows)
private def box23830_11_gram74_run32 : Option (Grid 12) := box23830_11_gram74_run32Rows.map Grid.ofRows
private theorem box23830_11_gram74_run32_eq : (box23830_11_gram74_run0.bind (run row23830Orientation.signs 7 0x60a4a09460b2a072a091a961a041)) = box23830_11_gram74_run32 := by decide +kernel

private theorem box23830_11_gram74_run : box23830_11_gram73_left.bind (run row23830Orientation.signs 39 0x60a4a09460b2a072a091a961a04164b0b690a1647053a24361b260b2a372b251425194b064b091b061b0b69064904390213032107385a394a24360b2a37290b14351b2514251b051405121505310) = box23830_11_gram74_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0x60a4a09460b2a072a091a961a04164b0b690a1647053a24361b260b2a372b251425194b064b091b061b0b69064904390213032107385a394a24360b2a37290b14351b2514251b051405121505310 box23830_11_gram74_run0_eq (box23830_11_gram74_run32_eq)

def box23830_11_gram74 : Tree 12 := .close 39 0x60a4a09460b2a072a091a961a04164b0b690a1647053a24361b260b2a372b251425194b064b091b061b0b69064904390213032107385a394a24360b2a37290b14351b2514251b051405121505310
private theorem box23830_11_gram74_checked : box23830_11_gram74.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram74_run (by decide +kernel)

private def box23830_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram73_right.bind (run row23830Orientation.signs 17 0x94a6a940a0727053a243a37294b064b032107385a243a3724351b051425021505310))).map Grid.toRows)
private def box23830_11_gram75_run0 : Option (Grid 12) := box23830_11_gram75_run0Rows.map Grid.ofRows
private theorem box23830_11_gram75_run0_eq : (box23830_11_gram73_right.bind (run row23830Orientation.signs 17 0x94a6a940a0727053a243a37294b064b032107385a243a3724351b051425021505310)) = box23830_11_gram75_run0 := by decide +kernel

private theorem box23830_11_gram75_run : box23830_11_gram73_right.bind (run row23830Orientation.signs 17 0x94a6a940a0727053a243a37294b064b032107385a243a3724351b051425021505310) = box23830_11_gram75_run0 :=
  box23830_11_gram75_run0_eq

def box23830_11_gram75 : Tree 12 := .close 17 0x94a6a940a0727053a243a37294b064b032107385a243a3724351b051425021505310
private theorem box23830_11_gram75_checked : box23830_11_gram75.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram75_run (by decide +kernel)

def box23830_11_gram73 : Tree 12 := .split 7 0xa394435142514051b69054b1b051 0 5 (175995856655868) box23830_11_gram74 box23830_11_gram75
private theorem box23830_11_gram73_checked : box23830_11_gram73.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram69_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram73_run box23830_11_gram73_left_eq box23830_11_gram73_right_eq box23830_11_gram74_checked box23830_11_gram75_checked

def box23830_11_gram69 : Tree 12 := .split 9 0x213032102130321073857032325021505310 1 11 (124640119678495) box23830_11_gram70 box23830_11_gram73
private theorem box23830_11_gram69_checked : box23830_11_gram69.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram68_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram69_run box23830_11_gram69_left_eq box23830_11_gram69_right_eq box23830_11_gram70_checked box23830_11_gram73_checked

private def box23830_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram68_right.bind (run row23830Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box23830_11_gram76_run0 : Option (Grid 12) := box23830_11_gram76_run0Rows.map Grid.ofRows
private theorem box23830_11_gram76_run0_eq : (box23830_11_gram68_right.bind (run row23830Orientation.signs 2 0x73855310)) = box23830_11_gram76_run0 := by decide +kernel

private theorem box23830_11_gram76_run : box23830_11_gram68_right.bind (run row23830Orientation.signs 2 0x73855310) = box23830_11_gram76_run0 :=
  box23830_11_gram76_run0_eq

private def box23830_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram76_run0 0 0 1 11 (124640119678495) false).map Grid.toRows)
private def box23830_11_gram76_left : Option (Grid 12) := box23830_11_gram76_leftRows.map Grid.ofRows
private theorem box23830_11_gram76_left_eq : splitChild? row23830Orientation.signs box23830_11_gram76_run0 0 0 1 11 (124640119678495) false = box23830_11_gram76_left := by decide +kernel

private def box23830_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram76_run0 0 0 1 11 (124640119678495) true).map Grid.toRows)
private def box23830_11_gram76_right : Option (Grid 12) := box23830_11_gram76_rightRows.map Grid.ofRows
private theorem box23830_11_gram76_right_eq : splitChild? row23830Orientation.signs box23830_11_gram76_run0 0 0 1 11 (124640119678495) true = box23830_11_gram76_right := by decide +kernel

private def box23830_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram76_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_11_gram77_run0 : Option (Grid 12) := box23830_11_gram77_run0Rows.map Grid.ofRows
private theorem box23830_11_gram77_run0_eq : (box23830_11_gram76_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_11_gram77_run0 := by decide +kernel

private theorem box23830_11_gram77_run : box23830_11_gram76_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_11_gram77_run0 :=
  box23830_11_gram77_run0_eq

private def box23830_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram77_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box23830_11_gram77_left : Option (Grid 12) := box23830_11_gram77_leftRows.map Grid.ofRows
private theorem box23830_11_gram77_left_eq : splitChild? row23830Orientation.signs box23830_11_gram77_run0 0 0 0 5 (197479361566427) false = box23830_11_gram77_left := by decide +kernel

private def box23830_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram77_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box23830_11_gram77_right : Option (Grid 12) := box23830_11_gram77_rightRows.map Grid.ofRows
private theorem box23830_11_gram77_right_eq : splitChild? row23830Orientation.signs box23830_11_gram77_run0 0 0 0 5 (197479361566427) true = box23830_11_gram77_right := by decide +kernel

private def box23830_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram77_left.bind (run row23830Orientation.signs 16 0xa372a243a372a243a37232107385a39490834253805370324351325021505310))).map Grid.toRows)
private def box23830_11_gram78_run0 : Option (Grid 12) := box23830_11_gram78_run0Rows.map Grid.ofRows
private theorem box23830_11_gram78_run0_eq : (box23830_11_gram77_left.bind (run row23830Orientation.signs 16 0xa372a243a372a243a37232107385a39490834253805370324351325021505310)) = box23830_11_gram78_run0 := by decide +kernel

private theorem box23830_11_gram78_run : box23830_11_gram77_left.bind (run row23830Orientation.signs 16 0xa372a243a372a243a37232107385a39490834253805370324351325021505310) = box23830_11_gram78_run0 :=
  box23830_11_gram78_run0_eq

private def box23830_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram78_run0 0 0 1 11 (119132111385528) false).map Grid.toRows)
private def box23830_11_gram78_left : Option (Grid 12) := box23830_11_gram78_leftRows.map Grid.ofRows
private theorem box23830_11_gram78_left_eq : splitChild? row23830Orientation.signs box23830_11_gram78_run0 0 0 1 11 (119132111385528) false = box23830_11_gram78_left := by decide +kernel

private def box23830_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram78_run0 0 0 1 11 (119132111385528) true).map Grid.toRows)
private def box23830_11_gram78_right : Option (Grid 12) := box23830_11_gram78_rightRows.map Grid.ofRows
private theorem box23830_11_gram78_right_eq : splitChild? row23830Orientation.signs box23830_11_gram78_run0 0 0 1 11 (119132111385528) true = box23830_11_gram78_right := by decide +kernel

private def box23830_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram78_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a943a043a372a072a962a342a3b0ba40324094a642a6a296a9409240a3754253a543a243a372a0727032a54194b064b0b6903240a1b44253a243904343514051425354b1b351b051))).map Grid.toRows)
private def box23830_11_gram79_run0 : Option (Grid 12) := box23830_11_gram79_run0Rows.map Grid.ofRows
private theorem box23830_11_gram79_run0_eq : (box23830_11_gram78_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a943a043a372a072a962a342a3b0ba40324094a642a6a296a9409240a3754253a543a243a372a0727032a54194b064b0b6903240a1b44253a243904343514051425354b1b351b051)) = box23830_11_gram79_run0 := by decide +kernel

private def box23830_11_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram79_run0.bind (run row23830Orientation.signs 7 0x40a6a09660a4a943a043a372a072))).map Grid.toRows)
private def box23830_11_gram79_run32 : Option (Grid 12) := box23830_11_gram79_run32Rows.map Grid.ofRows
private theorem box23830_11_gram79_run32_eq : (box23830_11_gram79_run0.bind (run row23830Orientation.signs 7 0x40a6a09660a4a943a043a372a072)) = box23830_11_gram79_run32 := by decide +kernel

private theorem box23830_11_gram79_run : box23830_11_gram78_left.bind (run row23830Orientation.signs 39 0x40a6a09660a4a943a043a372a072a962a342a3b0ba40324094a642a6a296a9409240a3754253a543a243a372a0727032a54194b064b0b6903240a1b44253a243904343514051425354b1b351b051) = box23830_11_gram79_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0x40a6a09660a4a943a043a372a072a962a342a3b0ba40324094a642a6a296a9409240a3754253a543a243a372a0727032a54194b064b0b6903240a1b44253a243904343514051425354b1b351b051 box23830_11_gram79_run0_eq (box23830_11_gram79_run32_eq)

def box23830_11_gram79 : Tree 12 := .close 39 0x40a6a09660a4a943a043a372a072a962a342a3b0ba40324094a642a6a296a9409240a3754253a543a243a372a0727032a54194b064b0b6903240a1b44253a243904343514051425354b1b351b051
private theorem box23830_11_gram79_checked : box23830_11_gram79.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram78_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram79_run (by decide +kernel)

private def box23830_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram78_right.bind (run row23830Orientation.signs 12 0x94a6a940a07294b064b0b690a24343514051425354b1b051))).map Grid.toRows)
private def box23830_11_gram80_run0 : Option (Grid 12) := box23830_11_gram80_run0Rows.map Grid.ofRows
private theorem box23830_11_gram80_run0_eq : (box23830_11_gram78_right.bind (run row23830Orientation.signs 12 0x94a6a940a07294b064b0b690a24343514051425354b1b051)) = box23830_11_gram80_run0 := by decide +kernel

private theorem box23830_11_gram80_run : box23830_11_gram78_right.bind (run row23830Orientation.signs 12 0x94a6a940a07294b064b0b690a24343514051425354b1b051) = box23830_11_gram80_run0 :=
  box23830_11_gram80_run0_eq

def box23830_11_gram80 : Tree 12 := .close 12 0x94a6a940a07294b064b0b690a24343514051425354b1b051
private theorem box23830_11_gram80_checked : box23830_11_gram80.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram80_run (by decide +kernel)

def box23830_11_gram78 : Tree 12 := .split 16 0xa372a243a372a243a37232107385a39490834253805370324351325021505310 1 11 (119132111385528) box23830_11_gram79 box23830_11_gram80
private theorem box23830_11_gram78_checked : box23830_11_gram78.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram77_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram78_run box23830_11_gram78_left_eq box23830_11_gram78_right_eq box23830_11_gram79_checked box23830_11_gram80_checked

private def box23830_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram77_right.bind (run row23830Orientation.signs 17 0xa243a3724253a24332107385a3949083425321538053a37243514051325021505310))).map Grid.toRows)
private def box23830_11_gram81_run0 : Option (Grid 12) := box23830_11_gram81_run0Rows.map Grid.ofRows
private theorem box23830_11_gram81_run0_eq : (box23830_11_gram77_right.bind (run row23830Orientation.signs 17 0xa243a3724253a24332107385a3949083425321538053a37243514051325021505310)) = box23830_11_gram81_run0 := by decide +kernel

private theorem box23830_11_gram81_run : box23830_11_gram77_right.bind (run row23830Orientation.signs 17 0xa243a3724253a24332107385a3949083425321538053a37243514051325021505310) = box23830_11_gram81_run0 :=
  box23830_11_gram81_run0_eq

private def box23830_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram81_run0 0 0 1 11 (119132111385528) false).map Grid.toRows)
private def box23830_11_gram81_left : Option (Grid 12) := box23830_11_gram81_leftRows.map Grid.ofRows
private theorem box23830_11_gram81_left_eq : splitChild? row23830Orientation.signs box23830_11_gram81_run0 0 0 1 11 (119132111385528) false = box23830_11_gram81_left := by decide +kernel

private def box23830_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram81_run0 0 0 1 11 (119132111385528) true).map Grid.toRows)
private def box23830_11_gram81_right : Option (Grid 12) := box23830_11_gram81_rightRows.map Grid.ofRows
private theorem box23830_11_gram81_right_eq : splitChild? row23830Orientation.signs box23830_11_gram81_run0 0 0 1 11 (119132111385528) true = box23830_11_gram81_right := by decide +kernel

private def box23830_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram81_left.bind (run row23830Orientation.signs 32 0xa394a962a3429240324094a692a642a6a396a2964253a243a372a9406340924032404253a243a372a072703294b064b0649032404253a243a37243514051b6903240425354b1b051))).map Grid.toRows)
private def box23830_11_gram82_run0 : Option (Grid 12) := box23830_11_gram82_run0Rows.map Grid.ofRows
private theorem box23830_11_gram82_run0_eq : (box23830_11_gram81_left.bind (run row23830Orientation.signs 32 0xa394a962a3429240324094a692a642a6a396a2964253a243a372a9406340924032404253a243a372a072703294b064b0649032404253a243a37243514051b6903240425354b1b051)) = box23830_11_gram82_run0 := by decide +kernel

private def box23830_11_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram82_run0.bind (run row23830Orientation.signs 4 0xa394a962a3429240))).map Grid.toRows)
private def box23830_11_gram82_run32 : Option (Grid 12) := box23830_11_gram82_run32Rows.map Grid.ofRows
private theorem box23830_11_gram82_run32_eq : (box23830_11_gram82_run0.bind (run row23830Orientation.signs 4 0xa394a962a3429240)) = box23830_11_gram82_run32 := by decide +kernel

private theorem box23830_11_gram82_run : box23830_11_gram81_left.bind (run row23830Orientation.signs 36 0xa394a962a3429240324094a692a642a6a396a2964253a243a372a9406340924032404253a243a372a072703294b064b0649032404253a243a37243514051b6903240425354b1b051) = box23830_11_gram82_run32 :=
  run_from_eq row23830Orientation.signs 32 4 0xa394a962a3429240324094a692a642a6a396a2964253a243a372a9406340924032404253a243a372a072703294b064b0649032404253a243a37243514051b6903240425354b1b051 box23830_11_gram82_run0_eq (box23830_11_gram82_run32_eq)

def box23830_11_gram82 : Tree 12 := .close 36 0xa394a962a3429240324094a692a642a6a396a2964253a243a372a9406340924032404253a243a372a072703294b064b0649032404253a243a37243514051b6903240425354b1b051
private theorem box23830_11_gram82_checked : box23830_11_gram82.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram81_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram82_run (by decide +kernel)

private def box23830_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram81_right.bind (run row23830Orientation.signs 13 0x94a6a940a0727032a2434351405194b064b0b690425354b1b051))).map Grid.toRows)
private def box23830_11_gram83_run0 : Option (Grid 12) := box23830_11_gram83_run0Rows.map Grid.ofRows
private theorem box23830_11_gram83_run0_eq : (box23830_11_gram81_right.bind (run row23830Orientation.signs 13 0x94a6a940a0727032a2434351405194b064b0b690425354b1b051)) = box23830_11_gram83_run0 := by decide +kernel

private theorem box23830_11_gram83_run : box23830_11_gram81_right.bind (run row23830Orientation.signs 13 0x94a6a940a0727032a2434351405194b064b0b690425354b1b051) = box23830_11_gram83_run0 :=
  box23830_11_gram83_run0_eq

def box23830_11_gram83 : Tree 12 := .close 13 0x94a6a940a0727032a2434351405194b064b0b690425354b1b051
private theorem box23830_11_gram83_checked : box23830_11_gram83.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram83_run (by decide +kernel)

def box23830_11_gram81 : Tree 12 := .split 17 0xa243a3724253a24332107385a3949083425321538053a37243514051325021505310 1 11 (119132111385528) box23830_11_gram82 box23830_11_gram83
private theorem box23830_11_gram81_checked : box23830_11_gram81.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram77_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram81_run box23830_11_gram81_left_eq box23830_11_gram81_right_eq box23830_11_gram82_checked box23830_11_gram83_checked

def box23830_11_gram77 : Tree 12 := .split 1 0x54b1 0 5 (197479361566427) box23830_11_gram78 box23830_11_gram81
private theorem box23830_11_gram77_checked : box23830_11_gram77.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram76_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram77_run box23830_11_gram77_left_eq box23830_11_gram77_right_eq box23830_11_gram78_checked box23830_11_gram81_checked

private def box23830_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram76_right.bind (run row23830Orientation.signs 4 0xa3944253435154b1))).map Grid.toRows)
private def box23830_11_gram84_run0 : Option (Grid 12) := box23830_11_gram84_run0Rows.map Grid.ofRows
private theorem box23830_11_gram84_run0_eq : (box23830_11_gram76_right.bind (run row23830Orientation.signs 4 0xa3944253435154b1)) = box23830_11_gram84_run0 := by decide +kernel

private theorem box23830_11_gram84_run : box23830_11_gram76_right.bind (run row23830Orientation.signs 4 0xa3944253435154b1) = box23830_11_gram84_run0 :=
  box23830_11_gram84_run0_eq

private def box23830_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram84_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box23830_11_gram84_left : Option (Grid 12) := box23830_11_gram84_leftRows.map Grid.ofRows
private theorem box23830_11_gram84_left_eq : splitChild? row23830Orientation.signs box23830_11_gram84_run0 0 0 0 5 (197479361566427) false = box23830_11_gram84_left := by decide +kernel

private def box23830_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram84_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box23830_11_gram84_right : Option (Grid 12) := box23830_11_gram84_rightRows.map Grid.ofRows
private theorem box23830_11_gram84_right_eq : splitChild? row23830Orientation.signs box23830_11_gram84_run0 0 0 0 5 (197479361566427) true = box23830_11_gram84_right := by decide +kernel

private def box23830_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram84_left.bind (run row23830Orientation.signs 24 0xa072ba40a243a372a072a243a372a243a372ba944253a243a3727032425032107385908380534351b051405121505310))).map Grid.toRows)
private def box23830_11_gram85_run0 : Option (Grid 12) := box23830_11_gram85_run0Rows.map Grid.ofRows
private theorem box23830_11_gram85_run0_eq : (box23830_11_gram84_left.bind (run row23830Orientation.signs 24 0xa072ba40a243a372a072a243a372a243a372ba944253a243a3727032425032107385908380534351b051405121505310)) = box23830_11_gram85_run0 := by decide +kernel

private theorem box23830_11_gram85_run : box23830_11_gram84_left.bind (run row23830Orientation.signs 24 0xa072ba40a243a372a072a243a372a243a372ba944253a243a3727032425032107385908380534351b051405121505310) = box23830_11_gram85_run0 :=
  box23830_11_gram85_run0_eq

private def box23830_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram85_run0 0 0 1 11 (130148127971461) false).map Grid.toRows)
private def box23830_11_gram85_left : Option (Grid 12) := box23830_11_gram85_leftRows.map Grid.ofRows
private theorem box23830_11_gram85_left_eq : splitChild? row23830Orientation.signs box23830_11_gram85_run0 0 0 1 11 (130148127971461) false = box23830_11_gram85_left := by decide +kernel

private def box23830_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram85_run0 0 0 1 11 (130148127971461) true).map Grid.toRows)
private def box23830_11_gram85_right : Option (Grid 12) := box23830_11_gram85_rightRows.map Grid.ofRows
private theorem box23830_11_gram85_right_eq : splitChild? row23830Orientation.signs box23830_11_gram85_run0 0 0 1 11 (130148127971461) true = box23830_11_gram85_right := by decide +kernel

private def box23830_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram85_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a964a072a0b164b0b690ba40a94094a6a296a1b4a24360b2a372a07264b0b690ba40a9409240b2534253a24390434351405194b0b310425354b1b251b051))).map Grid.toRows)
private def box23830_11_gram86_run0 : Option (Grid 12) := box23830_11_gram86_run0Rows.map Grid.ofRows
private theorem box23830_11_gram86_run0_eq : (box23830_11_gram85_left.bind (run row23830Orientation.signs 32 0x40a6a09660a4a964a072a0b164b0b690ba40a94094a6a296a1b4a24360b2a372a07264b0b690ba40a9409240b2534253a24390434351405194b0b310425354b1b251b051)) = box23830_11_gram86_run0 := by decide +kernel

private def box23830_11_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram86_run0.bind (run row23830Orientation.signs 2 0x40a6a096))).map Grid.toRows)
private def box23830_11_gram86_run32 : Option (Grid 12) := box23830_11_gram86_run32Rows.map Grid.ofRows
private theorem box23830_11_gram86_run32_eq : (box23830_11_gram86_run0.bind (run row23830Orientation.signs 2 0x40a6a096)) = box23830_11_gram86_run32 := by decide +kernel

private theorem box23830_11_gram86_run : box23830_11_gram85_left.bind (run row23830Orientation.signs 34 0x40a6a09660a4a964a072a0b164b0b690ba40a94094a6a296a1b4a24360b2a372a07264b0b690ba40a9409240b2534253a24390434351405194b0b310425354b1b251b051) = box23830_11_gram86_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x40a6a09660a4a964a072a0b164b0b690ba40a94094a6a296a1b4a24360b2a372a07264b0b690ba40a9409240b2534253a24390434351405194b0b310425354b1b251b051 box23830_11_gram86_run0_eq (box23830_11_gram86_run32_eq)

def box23830_11_gram86 : Tree 12 := .close 34 0x40a6a09660a4a964a072a0b164b0b690ba40a94094a6a296a1b4a24360b2a372a07264b0b690ba40a9409240b2534253a24390434351405194b0b310425354b1b251b051
private theorem box23830_11_gram86_checked : box23830_11_gram86.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram85_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram86_run (by decide +kernel)

private def box23830_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram85_right.bind (run row23830Orientation.signs 16 0x94a664b0b690a94060b2a072a2b1405194b0b690ba40a1b4b25354b1b351b051))).map Grid.toRows)
private def box23830_11_gram87_run0 : Option (Grid 12) := box23830_11_gram87_run0Rows.map Grid.ofRows
private theorem box23830_11_gram87_run0_eq : (box23830_11_gram85_right.bind (run row23830Orientation.signs 16 0x94a664b0b690a94060b2a072a2b1405194b0b690ba40a1b4b25354b1b351b051)) = box23830_11_gram87_run0 := by decide +kernel

private theorem box23830_11_gram87_run : box23830_11_gram85_right.bind (run row23830Orientation.signs 16 0x94a664b0b690a94060b2a072a2b1405194b0b690ba40a1b4b25354b1b351b051) = box23830_11_gram87_run0 :=
  box23830_11_gram87_run0_eq

def box23830_11_gram87 : Tree 12 := .close 16 0x94a664b0b690a94060b2a072a2b1405194b0b690ba40a1b4b25354b1b351b051
private theorem box23830_11_gram87_checked : box23830_11_gram87.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram85_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram87_run (by decide +kernel)

def box23830_11_gram85 : Tree 12 := .split 24 0xa072ba40a243a372a072a243a372a243a372ba944253a243a3727032425032107385908380534351b051405121505310 1 11 (130148127971461) box23830_11_gram86 box23830_11_gram87
private theorem box23830_11_gram85_checked : box23830_11_gram85.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram84_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram85_run box23830_11_gram85_left_eq box23830_11_gram85_right_eq box23830_11_gram86_checked box23830_11_gram87_checked

private def box23830_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram84_right.bind (run row23830Orientation.signs 32 0x42a6a296a243a3726490a940924094a642a6a296a0726490a94094a6a296a07264b0b690a940a29692838253a24360b2a372a072b690a94032102153a24360b2a372a0727032b251321042532153a243a372321042532153a243a37294b0b690321073859083b253425321538053a243a372b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_11_gram88_run0 : Option (Grid 12) := box23830_11_gram88_run0Rows.map Grid.ofRows
private theorem box23830_11_gram88_run0_eq : (box23830_11_gram84_right.bind (run row23830Orientation.signs 32 0x42a6a296a243a3726490a940924094a642a6a296a0726490a94094a6a296a07264b0b690a940a29692838253a24360b2a372a072b690a94032102153a24360b2a372a0727032b251321042532153a243a372321042532153a243a37294b0b690321073859083b253425321538053a243a372b3514351b0514051325021505310)) = box23830_11_gram88_run0 := by decide +kernel

private def box23830_11_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram88_run0.bind (run row23830Orientation.signs 32 0x42a6a296a243a3726490a940924094a642a6a296a0726490a94094a6a296a07264b0b690a940a29692838253a24360b2a372a072b690a94032102153a24360b2))).map Grid.toRows)
private def box23830_11_gram88_run32 : Option (Grid 12) := box23830_11_gram88_run32Rows.map Grid.ofRows
private theorem box23830_11_gram88_run32_eq : (box23830_11_gram88_run0.bind (run row23830Orientation.signs 32 0x42a6a296a243a3726490a940924094a642a6a296a0726490a94094a6a296a07264b0b690a940a29692838253a24360b2a372a072b690a94032102153a24360b2)) = box23830_11_gram88_run32 := by decide +kernel

private theorem box23830_11_gram88_run : box23830_11_gram84_right.bind (run row23830Orientation.signs 64 0x42a6a296a243a3726490a940924094a642a6a296a0726490a94094a6a296a07264b0b690a940a29692838253a24360b2a372a072b690a94032102153a24360b2a372a0727032b251321042532153a243a372321042532153a243a37294b0b690321073859083b253425321538053a243a372b3514351b0514051325021505310) = box23830_11_gram88_run32 :=
  run_from_eq row23830Orientation.signs 32 32 0x42a6a296a243a3726490a940924094a642a6a296a0726490a94094a6a296a07264b0b690a940a29692838253a24360b2a372a072b690a94032102153a24360b2a372a0727032b251321042532153a243a372321042532153a243a37294b0b690321073859083b253425321538053a243a372b3514351b0514051325021505310 box23830_11_gram88_run0_eq (box23830_11_gram88_run32_eq)

def box23830_11_gram88 : Tree 12 := .close 64 0x42a6a296a243a3726490a940924094a642a6a296a0726490a94094a6a296a07264b0b690a940a29692838253a24360b2a372a072b690a94032102153a24360b2a372a0727032b251321042532153a243a372321042532153a243a37294b0b690321073859083b253425321538053a243a372b3514351b0514051325021505310
private theorem box23830_11_gram88_checked : box23830_11_gram88.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram84_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram88_run (by decide +kernel)

def box23830_11_gram84 : Tree 12 := .split 4 0xa3944253435154b1 0 5 (197479361566427) box23830_11_gram85 box23830_11_gram88
private theorem box23830_11_gram84_checked : box23830_11_gram84.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram76_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram84_run box23830_11_gram84_left_eq box23830_11_gram84_right_eq box23830_11_gram85_checked box23830_11_gram88_checked

def box23830_11_gram76 : Tree 12 := .split 2 0x73855310 1 11 (124640119678495) box23830_11_gram77 box23830_11_gram84
private theorem box23830_11_gram76_checked : box23830_11_gram76.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram68_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram76_run box23830_11_gram76_left_eq box23830_11_gram76_right_eq box23830_11_gram77_checked box23830_11_gram84_checked

def box23830_11_gram68 : Tree 12 := .split 0 0x0 0 5 (186737609111148) box23830_11_gram69 box23830_11_gram76
private theorem box23830_11_gram68_checked : box23830_11_gram68.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram68_run box23830_11_gram68_left_eq box23830_11_gram68_right_eq box23830_11_gram69_checked box23830_11_gram76_checked

private def box23830_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram67_right.bind (run row23830Orientation.signs 4 0x61b9b690a1b4b051))).map Grid.toRows)
private def box23830_11_gram89_run0 : Option (Grid 12) := box23830_11_gram89_run0Rows.map Grid.ofRows
private theorem box23830_11_gram89_run0_eq : (box23830_11_gram67_right.bind (run row23830Orientation.signs 4 0x61b9b690a1b4b051)) = box23830_11_gram89_run0 := by decide +kernel

private theorem box23830_11_gram89_run : box23830_11_gram67_right.bind (run row23830Orientation.signs 4 0x61b9b690a1b4b051) = box23830_11_gram89_run0 :=
  box23830_11_gram89_run0_eq

private def box23830_11_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram89_run0 0 0 0 5 (186737609111148) false).map Grid.toRows)
private def box23830_11_gram89_left : Option (Grid 12) := box23830_11_gram89_leftRows.map Grid.ofRows
private theorem box23830_11_gram89_left_eq : splitChild? row23830Orientation.signs box23830_11_gram89_run0 0 0 0 5 (186737609111148) false = box23830_11_gram89_left := by decide +kernel

private def box23830_11_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram89_run0 0 0 0 5 (186737609111148) true).map Grid.toRows)
private def box23830_11_gram89_right : Option (Grid 12) := box23830_11_gram89_rightRows.map Grid.ofRows
private theorem box23830_11_gram89_right_eq : splitChild? row23830Orientation.signs box23830_11_gram89_run0 0 0 0 5 (186737609111148) true = box23830_11_gram89_right := by decide +kernel

private def box23830_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram89_left.bind (run row23830Orientation.signs 4 0x7032738580515310))).map Grid.toRows)
private def box23830_11_gram90_run0 : Option (Grid 12) := box23830_11_gram90_run0Rows.map Grid.ofRows
private theorem box23830_11_gram90_run0_eq : (box23830_11_gram89_left.bind (run row23830Orientation.signs 4 0x7032738580515310)) = box23830_11_gram90_run0 := by decide +kernel

private theorem box23830_11_gram90_run : box23830_11_gram89_left.bind (run row23830Orientation.signs 4 0x7032738580515310) = box23830_11_gram90_run0 :=
  box23830_11_gram90_run0_eq

private def box23830_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram90_run0 0 0 1 11 (146672152850361) false).map Grid.toRows)
private def box23830_11_gram90_left : Option (Grid 12) := box23830_11_gram90_leftRows.map Grid.ofRows
private theorem box23830_11_gram90_left_eq : splitChild? row23830Orientation.signs box23830_11_gram90_run0 0 0 1 11 (146672152850361) false = box23830_11_gram90_left := by decide +kernel

private def box23830_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram90_run0 0 0 1 11 (146672152850361) true).map Grid.toRows)
private def box23830_11_gram90_right : Option (Grid 12) := box23830_11_gram90_rightRows.map Grid.ofRows
private theorem box23830_11_gram90_right_eq : splitChild? row23830Orientation.signs box23830_11_gram90_run0 0 0 1 11 (146672152850361) true = box23830_11_gram90_right := by decide +kernel

private def box23830_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram90_left.bind (run row23830Orientation.signs 13 0xb3904390a394b09143514251405142b091b0b69054b190b1b051))).map Grid.toRows)
private def box23830_11_gram91_run0 : Option (Grid 12) := box23830_11_gram91_run0Rows.map Grid.ofRows
private theorem box23830_11_gram91_run0_eq : (box23830_11_gram90_left.bind (run row23830Orientation.signs 13 0xb3904390a394b09143514251405142b091b0b69054b190b1b051)) = box23830_11_gram91_run0 := by decide +kernel

private theorem box23830_11_gram91_run : box23830_11_gram90_left.bind (run row23830Orientation.signs 13 0xb3904390a394b09143514251405142b091b0b69054b190b1b051) = box23830_11_gram91_run0 :=
  box23830_11_gram91_run0_eq

private def box23830_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram91_run0 0 0 0 5 (175995856655868) false).map Grid.toRows)
private def box23830_11_gram91_left : Option (Grid 12) := box23830_11_gram91_leftRows.map Grid.ofRows
private theorem box23830_11_gram91_left_eq : splitChild? row23830Orientation.signs box23830_11_gram91_run0 0 0 0 5 (175995856655868) false = box23830_11_gram91_left := by decide +kernel

private def box23830_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram91_run0 0 0 0 5 (175995856655868) true).map Grid.toRows)
private def box23830_11_gram91_right : Option (Grid 12) := box23830_11_gram91_rightRows.map Grid.ofRows
private theorem box23830_11_gram91_right_eq : splitChild? row23830Orientation.signs box23830_11_gram91_run0 0 0 0 5 (175995856655868) true = box23830_11_gram91_right := by decide +kernel

private def box23830_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram91_left.bind (run row23830Orientation.signs 32 0x428774a676a4769184919781425194b064b061b0b69064906190843082308130213074207120321081b991b598b380937153705360b290b1b3514351b251b05140514250215095405310))).map Grid.toRows)
private def box23830_11_gram92_run0 : Option (Grid 12) := box23830_11_gram92_run0Rows.map Grid.ofRows
private theorem box23830_11_gram92_run0_eq : (box23830_11_gram91_left.bind (run row23830Orientation.signs 32 0x428774a676a4769184919781425194b064b061b0b69064906190843082308130213074207120321081b991b598b380937153705360b290b1b3514351b251b05140514250215095405310)) = box23830_11_gram92_run0 := by decide +kernel

private def box23830_11_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram92_run0.bind (run row23830Orientation.signs 5 0x428774a676a476918491))).map Grid.toRows)
private def box23830_11_gram92_run32 : Option (Grid 12) := box23830_11_gram92_run32Rows.map Grid.ofRows
private theorem box23830_11_gram92_run32_eq : (box23830_11_gram92_run0.bind (run row23830Orientation.signs 5 0x428774a676a476918491)) = box23830_11_gram92_run32 := by decide +kernel

private theorem box23830_11_gram92_run : box23830_11_gram91_left.bind (run row23830Orientation.signs 37 0x428774a676a4769184919781425194b064b061b0b69064906190843082308130213074207120321081b991b598b380937153705360b290b1b3514351b251b05140514250215095405310) = box23830_11_gram92_run32 :=
  run_from_eq row23830Orientation.signs 32 5 0x428774a676a4769184919781425194b064b061b0b69064906190843082308130213074207120321081b991b598b380937153705360b290b1b3514351b251b05140514250215095405310 box23830_11_gram92_run0_eq (box23830_11_gram92_run32_eq)

def box23830_11_gram92 : Tree 12 := .close 37 0x428774a676a4769184919781425194b064b061b0b69064906190843082308130213074207120321081b991b598b380937153705360b290b1b3514351b251b05140514250215095405310
private theorem box23830_11_gram92_checked : box23830_11_gram92.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram91_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram92_run (by decide +kernel)

private def box23830_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram91_right.bind (run row23830Orientation.signs 32 0x60a460b2a072a2b1a09164b0b690ba40a194a164b25360b2a072a96194b064b061b0b69064906190ba6021303210b39898b3b2537053a24360b2a372b3514351b251b05140514250325021505310))).map Grid.toRows)
private def box23830_11_gram93_run0 : Option (Grid 12) := box23830_11_gram93_run0Rows.map Grid.ofRows
private theorem box23830_11_gram93_run0_eq : (box23830_11_gram91_right.bind (run row23830Orientation.signs 32 0x60a460b2a072a2b1a09164b0b690ba40a194a164b25360b2a072a96194b064b061b0b69064906190ba6021303210b39898b3b2537053a24360b2a372b3514351b251b05140514250325021505310)) = box23830_11_gram93_run0 := by decide +kernel

private def box23830_11_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram93_run0.bind (run row23830Orientation.signs 7 0x60a460b2a072a2b1a09164b0b690))).map Grid.toRows)
private def box23830_11_gram93_run32 : Option (Grid 12) := box23830_11_gram93_run32Rows.map Grid.ofRows
private theorem box23830_11_gram93_run32_eq : (box23830_11_gram93_run0.bind (run row23830Orientation.signs 7 0x60a460b2a072a2b1a09164b0b690)) = box23830_11_gram93_run32 := by decide +kernel

private theorem box23830_11_gram93_run : box23830_11_gram91_right.bind (run row23830Orientation.signs 39 0x60a460b2a072a2b1a09164b0b690ba40a194a164b25360b2a072a96194b064b061b0b69064906190ba6021303210b39898b3b2537053a24360b2a372b3514351b251b05140514250325021505310) = box23830_11_gram93_run32 :=
  run_from_eq row23830Orientation.signs 32 7 0x60a460b2a072a2b1a09164b0b690ba40a194a164b25360b2a072a96194b064b061b0b69064906190ba6021303210b39898b3b2537053a24360b2a372b3514351b251b05140514250325021505310 box23830_11_gram93_run0_eq (box23830_11_gram93_run32_eq)

def box23830_11_gram93 : Tree 12 := .close 39 0x60a460b2a072a2b1a09164b0b690ba40a194a164b25360b2a072a96194b064b061b0b69064906190ba6021303210b39898b3b2537053a24360b2a372b3514351b251b05140514250325021505310
private theorem box23830_11_gram93_checked : box23830_11_gram93.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram91_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram93_run (by decide +kernel)

def box23830_11_gram91 : Tree 12 := .split 13 0xb3904390a394b09143514251405142b091b0b69054b190b1b051 0 5 (175995856655868) box23830_11_gram92 box23830_11_gram93
private theorem box23830_11_gram91_checked : box23830_11_gram91.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram90_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram91_run box23830_11_gram91_left_eq box23830_11_gram91_right_eq box23830_11_gram92_checked box23830_11_gram93_checked

private def box23830_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram90_right.bind (run row23830Orientation.signs 6 0x10b8809390b1b091b05191b0))).map Grid.toRows)
private def box23830_11_gram94_run0 : Option (Grid 12) := box23830_11_gram94_run0Rows.map Grid.ofRows
private theorem box23830_11_gram94_run0_eq : (box23830_11_gram90_right.bind (run row23830Orientation.signs 6 0x10b8809390b1b091b05191b0)) = box23830_11_gram94_run0 := by decide +kernel

private theorem box23830_11_gram94_run : box23830_11_gram90_right.bind (run row23830Orientation.signs 6 0x10b8809390b1b091b05191b0) = box23830_11_gram94_run0 :=
  box23830_11_gram94_run0_eq

def box23830_11_gram94 : Tree 12 := .close 6 0x10b8809390b1b091b05191b0
private theorem box23830_11_gram94_checked : box23830_11_gram94.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram90_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram94_run (by decide +kernel)

def box23830_11_gram90 : Tree 12 := .split 4 0x7032738580515310 1 11 (146672152850361) box23830_11_gram91 box23830_11_gram94
private theorem box23830_11_gram90_checked : box23830_11_gram90.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram89_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram90_run box23830_11_gram90_left_eq box23830_11_gram90_right_eq box23830_11_gram91_checked box23830_11_gram94_checked

private theorem box23830_11_gram95_run : box23830_11_gram89_right.bind (run row23830Orientation.signs 0 0x0) = box23830_11_gram89_right :=
  run_from_zero row23830Orientation.signs 0 box23830_11_gram89_right

private def box23830_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram89_right 0 0 1 11 (146672152850361) false).map Grid.toRows)
private def box23830_11_gram95_left : Option (Grid 12) := box23830_11_gram95_leftRows.map Grid.ofRows
private theorem box23830_11_gram95_left_eq : splitChild? row23830Orientation.signs box23830_11_gram89_right 0 0 1 11 (146672152850361) false = box23830_11_gram95_left := by decide +kernel

private def box23830_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram89_right 0 0 1 11 (146672152850361) true).map Grid.toRows)
private def box23830_11_gram95_right : Option (Grid 12) := box23830_11_gram95_rightRows.map Grid.ofRows
private theorem box23830_11_gram95_right_eq : splitChild? row23830Orientation.signs box23830_11_gram89_right 0 0 1 11 (146672152850361) true = box23830_11_gram95_right := by decide +kernel

private def box23830_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram95_left.bind (run row23830Orientation.signs 3 0xa394435154b1))).map Grid.toRows)
private def box23830_11_gram96_run0 : Option (Grid 12) := box23830_11_gram96_run0Rows.map Grid.ofRows
private theorem box23830_11_gram96_run0_eq : (box23830_11_gram95_left.bind (run row23830Orientation.signs 3 0xa394435154b1)) = box23830_11_gram96_run0 := by decide +kernel

private theorem box23830_11_gram96_run : box23830_11_gram95_left.bind (run row23830Orientation.signs 3 0xa394435154b1) = box23830_11_gram96_run0 :=
  box23830_11_gram96_run0_eq

private def box23830_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram96_run0 0 0 0 5 (197479361566427) false).map Grid.toRows)
private def box23830_11_gram96_left : Option (Grid 12) := box23830_11_gram96_leftRows.map Grid.ofRows
private theorem box23830_11_gram96_left_eq : splitChild? row23830Orientation.signs box23830_11_gram96_run0 0 0 0 5 (197479361566427) false = box23830_11_gram96_left := by decide +kernel

private def box23830_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram96_run0 0 0 0 5 (197479361566427) true).map Grid.toRows)
private def box23830_11_gram96_right : Option (Grid 12) := box23830_11_gram96_rightRows.map Grid.ofRows
private theorem box23830_11_gram96_right_eq : splitChild? row23830Orientation.signs box23830_11_gram96_run0 0 0 0 5 (197479361566427) true = box23830_11_gram96_right := by decide +kernel

private def box23830_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram96_left.bind (run row23830Orientation.signs 32 0x94a66490a94094a6a94060b2a07264b0b690a24360b2a372b69042a6a24360b2a37264b0b690a24360b2a372703294b042b0b6904250321073859083b25342538053b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_11_gram97_run0 : Option (Grid 12) := box23830_11_gram97_run0Rows.map Grid.ofRows
private theorem box23830_11_gram97_run0_eq : (box23830_11_gram96_left.bind (run row23830Orientation.signs 32 0x94a66490a94094a6a94060b2a07264b0b690a24360b2a372b69042a6a24360b2a37264b0b690a24360b2a372703294b042b0b6904250321073859083b25342538053b3514351b0514051325021505310)) = box23830_11_gram97_run0 := by decide +kernel

private def box23830_11_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram97_run0.bind (run row23830Orientation.signs 8 0x94a66490a94094a6a94060b2a07264b0))).map Grid.toRows)
private def box23830_11_gram97_run32 : Option (Grid 12) := box23830_11_gram97_run32Rows.map Grid.ofRows
private theorem box23830_11_gram97_run32_eq : (box23830_11_gram97_run0.bind (run row23830Orientation.signs 8 0x94a66490a94094a6a94060b2a07264b0)) = box23830_11_gram97_run32 := by decide +kernel

private theorem box23830_11_gram97_run : box23830_11_gram96_left.bind (run row23830Orientation.signs 40 0x94a66490a94094a6a94060b2a07264b0b690a24360b2a372b69042a6a24360b2a37264b0b690a24360b2a372703294b042b0b6904250321073859083b25342538053b3514351b0514051325021505310) = box23830_11_gram97_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x94a66490a94094a6a94060b2a07264b0b690a24360b2a372b69042a6a24360b2a37264b0b690a24360b2a372703294b042b0b6904250321073859083b25342538053b3514351b0514051325021505310 box23830_11_gram97_run0_eq (box23830_11_gram97_run32_eq)

def box23830_11_gram97 : Tree 12 := .close 40 0x94a66490a94094a6a94060b2a07264b0b690a24360b2a372b69042a6a24360b2a37264b0b690a24360b2a372703294b042b0b6904250321073859083b25342538053b3514351b0514051325021505310
private theorem box23830_11_gram97_checked : box23830_11_gram97.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram96_left = true :=
  Tree.checkToFrom_close_eq box23830_11_gram97_run (by decide +kernel)

private def box23830_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram96_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a072a041649094a6a296a164928364b061b0b6906190a94060b2a072b690a24360b2a372b69064903210825342532153a24360b2a372703294b091b0b690321073859083b253425321538053b3514351b0514051325021505310))).map Grid.toRows)
private def box23830_11_gram98_run0 : Option (Grid 12) := box23830_11_gram98_run0Rows.map Grid.ofRows
private theorem box23830_11_gram98_run0_eq : (box23830_11_gram96_right.bind (run row23830Orientation.signs 32 0x60a4a094a964a072a041649094a6a296a164928364b061b0b6906190a94060b2a072b690a24360b2a372b69064903210825342532153a24360b2a372703294b091b0b690321073859083b253425321538053b3514351b0514051325021505310)) = box23830_11_gram98_run0 := by decide +kernel

private def box23830_11_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram98_run0.bind (run row23830Orientation.signs 16 0x60a4a094a964a072a041649094a6a296a164928364b061b0b6906190a94060b2))).map Grid.toRows)
private def box23830_11_gram98_run32 : Option (Grid 12) := box23830_11_gram98_run32Rows.map Grid.ofRows
private theorem box23830_11_gram98_run32_eq : (box23830_11_gram98_run0.bind (run row23830Orientation.signs 16 0x60a4a094a964a072a041649094a6a296a164928364b061b0b6906190a94060b2)) = box23830_11_gram98_run32 := by decide +kernel

private theorem box23830_11_gram98_run : box23830_11_gram96_right.bind (run row23830Orientation.signs 48 0x60a4a094a964a072a041649094a6a296a164928364b061b0b6906190a94060b2a072b690a24360b2a372b69064903210825342532153a24360b2a372703294b091b0b690321073859083b253425321538053b3514351b0514051325021505310) = box23830_11_gram98_run32 :=
  run_from_eq row23830Orientation.signs 32 16 0x60a4a094a964a072a041649094a6a296a164928364b061b0b6906190a94060b2a072b690a24360b2a372b69064903210825342532153a24360b2a372703294b091b0b690321073859083b253425321538053b3514351b0514051325021505310 box23830_11_gram98_run0_eq (box23830_11_gram98_run32_eq)

def box23830_11_gram98 : Tree 12 := .close 48 0x60a4a094a964a072a041649094a6a296a164928364b061b0b6906190a94060b2a072b690a24360b2a372b69064903210825342532153a24360b2a372703294b091b0b690321073859083b253425321538053b3514351b0514051325021505310
private theorem box23830_11_gram98_checked : box23830_11_gram98.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram96_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram98_run (by decide +kernel)

def box23830_11_gram96 : Tree 12 := .split 3 0xa394435154b1 0 5 (197479361566427) box23830_11_gram97 box23830_11_gram98
private theorem box23830_11_gram96_checked : box23830_11_gram96.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram95_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram96_run box23830_11_gram96_left_eq box23830_11_gram96_right_eq box23830_11_gram97_checked box23830_11_gram98_checked

private def box23830_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram95_right.bind (run row23830Orientation.signs 3 0xb031b39898b1))).map Grid.toRows)
private def box23830_11_gram99_run0 : Option (Grid 12) := box23830_11_gram99_run0Rows.map Grid.ofRows
private theorem box23830_11_gram99_run0_eq : (box23830_11_gram95_right.bind (run row23830Orientation.signs 3 0xb031b39898b1)) = box23830_11_gram99_run0 := by decide +kernel

private theorem box23830_11_gram99_run : box23830_11_gram95_right.bind (run row23830Orientation.signs 3 0xb031b39898b1) = box23830_11_gram99_run0 :=
  box23830_11_gram99_run0_eq

def box23830_11_gram99 : Tree 12 := .close 3 0xb031b39898b1
private theorem box23830_11_gram99_checked : box23830_11_gram99.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram95_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram99_run (by decide +kernel)

def box23830_11_gram95 : Tree 12 := .split 0 0x0 1 11 (146672152850361) box23830_11_gram96 box23830_11_gram99
private theorem box23830_11_gram95_checked : box23830_11_gram95.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram89_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram95_run box23830_11_gram95_left_eq box23830_11_gram95_right_eq box23830_11_gram96_checked box23830_11_gram99_checked

def box23830_11_gram89 : Tree 12 := .split 4 0x61b9b690a1b4b051 0 5 (186737609111148) box23830_11_gram90 box23830_11_gram95
private theorem box23830_11_gram89_checked : box23830_11_gram89.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram67_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram89_run box23830_11_gram89_left_eq box23830_11_gram89_right_eq box23830_11_gram90_checked box23830_11_gram95_checked

def box23830_11_gram67 : Tree 12 := .split 0 0x0 1 11 (135656136264428) box23830_11_gram68 box23830_11_gram89
private theorem box23830_11_gram67_checked : box23830_11_gram67.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram65_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram67_run box23830_11_gram67_left_eq box23830_11_gram67_right_eq box23830_11_gram68_checked box23830_11_gram89_checked

def box23830_11_gram65 : Tree 12 := .split 0 0x0 0 5 (165254104200589) box23830_11_gram66 box23830_11_gram67
private theorem box23830_11_gram65_checked : box23830_11_gram65.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box23830_11_gram65_run box23830_11_gram65_left_eq box23830_11_gram65_right_eq box23830_11_gram66_checked box23830_11_gram67_checked

private def box23830_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram64_right.bind (run row23830Orientation.signs 1 0x98b1))).map Grid.toRows)
private def box23830_11_gram100_run0 : Option (Grid 12) := box23830_11_gram100_run0Rows.map Grid.ofRows
private theorem box23830_11_gram100_run0_eq : (box23830_11_gram64_right.bind (run row23830Orientation.signs 1 0x98b1)) = box23830_11_gram100_run0 := by decide +kernel

private theorem box23830_11_gram100_run : box23830_11_gram64_right.bind (run row23830Orientation.signs 1 0x98b1) = box23830_11_gram100_run0 :=
  box23830_11_gram100_run0_eq

def box23830_11_gram100 : Tree 12 := .close 1 0x98b1
private theorem box23830_11_gram100_checked : box23830_11_gram100.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box23830_11_gram100_run (by decide +kernel)

def box23830_11_gram64 : Tree 12 := .split 13 0x50212130321021532130321021532130321021533210215398b1 1 11 (157688169436294) box23830_11_gram65 box23830_11_gram100
theorem box23830_11_gram64_checked : box23830_11_gram64.checkToFrom row23830Orientation.signs (fun _ => false) box23830_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box23830_11_gram64_run box23830_11_gram64_left_eq box23830_11_gram64_right_eq box23830_11_gram65_checked box23830_11_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
