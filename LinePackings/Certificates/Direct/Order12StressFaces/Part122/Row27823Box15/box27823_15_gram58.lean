module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box15.Bounds

/-! # Gram checks for row 27823 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram22_right.bind (run row27823Orientation.signs 8 0xa1b861b8a2b771b584b1ba81b781b041))).map Grid.toRows)
private def box27823_15_gram58_run0 : Option (Grid 12) := box27823_15_gram58_run0Rows.map Grid.ofRows
private theorem box27823_15_gram58_run0_eq : (box27823_15_gram22_right.bind (run row27823Orientation.signs 8 0xa1b861b8a2b771b584b1ba81b781b041)) = box27823_15_gram58_run0 := by decide +kernel

private theorem box27823_15_gram58_run : box27823_15_gram22_right.bind (run row27823Orientation.signs 8 0xa1b861b8a2b771b584b1ba81b781b041) = box27823_15_gram58_run0 :=
  box27823_15_gram58_run0_eq

private def box27823_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram58_run0 0 0 3 11 (-62516761348956) false).map Grid.toRows)
private def box27823_15_gram58_left : Option (Grid 12) := box27823_15_gram58_leftRows.map Grid.ofRows
private theorem box27823_15_gram58_left_eq : splitChild? row27823Orientation.signs box27823_15_gram58_run0 0 0 3 11 (-62516761348956) false = box27823_15_gram58_left := by decide +kernel

private def box27823_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram58_run0 0 0 3 11 (-62516761348956) true).map Grid.toRows)
private def box27823_15_gram58_right : Option (Grid 12) := box27823_15_gram58_rightRows.map Grid.ofRows
private theorem box27823_15_gram58_right_eq : splitChild? row27823Orientation.signs box27823_15_gram58_run0 0 0 3 11 (-62516761348956) true = box27823_15_gram58_right := by decide +kernel

private def box27823_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram58_left.bind (run row27823Orientation.signs 6 0xa0414031a1848493b25343b1))).map Grid.toRows)
private def box27823_15_gram59_run0 : Option (Grid 12) := box27823_15_gram59_run0Rows.map Grid.ofRows
private theorem box27823_15_gram59_run0_eq : (box27823_15_gram58_left.bind (run row27823Orientation.signs 6 0xa0414031a1848493b25343b1)) = box27823_15_gram59_run0 := by decide +kernel

private theorem box27823_15_gram59_run : box27823_15_gram58_left.bind (run row27823Orientation.signs 6 0xa0414031a1848493b25343b1) = box27823_15_gram59_run0 :=
  box27823_15_gram59_run0_eq

private def box27823_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram59_run0 0 0 1 11 (126899170827844) false).map Grid.toRows)
private def box27823_15_gram59_left : Option (Grid 12) := box27823_15_gram59_leftRows.map Grid.ofRows
private theorem box27823_15_gram59_left_eq : splitChild? row27823Orientation.signs box27823_15_gram59_run0 0 0 1 11 (126899170827844) false = box27823_15_gram59_left := by decide +kernel

private def box27823_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram59_run0 0 0 1 11 (126899170827844) true).map Grid.toRows)
private def box27823_15_gram59_right : Option (Grid 12) := box27823_15_gram59_rightRows.map Grid.ofRows
private theorem box27823_15_gram59_right_eq : splitChild? row27823Orientation.signs box27823_15_gram59_run0 0 0 1 11 (126899170827844) true = box27823_15_gram59_right := by decide +kernel

private def box27823_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram59_left.bind (run row27823Orientation.signs 13 0x42102150321050412150a3b4a0b4a06254b160b150b1b481b031))).map Grid.toRows)
private def box27823_15_gram60_run0 : Option (Grid 12) := box27823_15_gram60_run0Rows.map Grid.ofRows
private theorem box27823_15_gram60_run0_eq : (box27823_15_gram59_left.bind (run row27823Orientation.signs 13 0x42102150321050412150a3b4a0b4a06254b160b150b1b481b031)) = box27823_15_gram60_run0 := by decide +kernel

private theorem box27823_15_gram60_run : box27823_15_gram59_left.bind (run row27823Orientation.signs 13 0x42102150321050412150a3b4a0b4a06254b160b150b1b481b031) = box27823_15_gram60_run0 :=
  box27823_15_gram60_run0_eq

private def box27823_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram60_run0 0 0 3 11 (-78836956046633) false).map Grid.toRows)
private def box27823_15_gram60_left : Option (Grid 12) := box27823_15_gram60_leftRows.map Grid.ofRows
private theorem box27823_15_gram60_left_eq : splitChild? row27823Orientation.signs box27823_15_gram60_run0 0 0 3 11 (-78836956046633) false = box27823_15_gram60_left := by decide +kernel

private def box27823_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram60_run0 0 0 3 11 (-78836956046633) true).map Grid.toRows)
private def box27823_15_gram60_right : Option (Grid 12) := box27823_15_gram60_rightRows.map Grid.ofRows
private theorem box27823_15_gram60_right_eq : splitChild? row27823Orientation.signs box27823_15_gram60_run0 0 0 3 11 (-78836956046633) true = box27823_15_gram60_right := by decide +kernel

private def box27823_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram60_left.bind (run row27823Orientation.signs 26 0xb240b420b21042ba42a721a7b0a4a184a0b2a062ba8142314031a2b021b0325074b881b4a0b4a2b3b4938493b25343b150b1b031))).map Grid.toRows)
private def box27823_15_gram61_run0 : Option (Grid 12) := box27823_15_gram61_run0Rows.map Grid.ofRows
private theorem box27823_15_gram61_run0_eq : (box27823_15_gram60_left.bind (run row27823Orientation.signs 26 0xb240b420b21042ba42a721a7b0a4a184a0b2a062ba8142314031a2b021b0325074b881b4a0b4a2b3b4938493b25343b150b1b031)) = box27823_15_gram61_run0 := by decide +kernel

private theorem box27823_15_gram61_run : box27823_15_gram60_left.bind (run row27823Orientation.signs 26 0xb240b420b21042ba42a721a7b0a4a184a0b2a062ba8142314031a2b021b0325074b881b4a0b4a2b3b4938493b25343b150b1b031) = box27823_15_gram61_run0 :=
  box27823_15_gram61_run0_eq

def box27823_15_gram61 : Tree 12 := .close 26 0xb240b420b21042ba42a721a7b0a4a184a0b2a062ba8142314031a2b021b0325074b881b4a0b4a2b3b4938493b25343b150b1b031
private theorem box27823_15_gram61_checked : box27823_15_gram61.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram60_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram61_run (by decide +kernel)

private def box27823_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram60_right.bind (run row27823Orientation.signs 32 0x63a852a792b6b2a39283a3b22190321092b6a2b382b3b2a39283a3b2a5322190321092b6a2b382b3b2a39283a3b2219092b6a2b382b3b2a39283a3b23210219092b6a5b3a2b3b2a39283a3b2a3b4a2b382b3b2a3a3b2ba81a9819681a2b3b481321061b821a7a184a2b381939140321021a790838091a2b091409083a062809163b8a3b498b3a2b391b380b3))).map Grid.toRows)
private def box27823_15_gram62_run0 : Option (Grid 12) := box27823_15_gram62_run0Rows.map Grid.ofRows
private theorem box27823_15_gram62_run0_eq : (box27823_15_gram60_right.bind (run row27823Orientation.signs 32 0x63a852a792b6b2a39283a3b22190321092b6a2b382b3b2a39283a3b2a5322190321092b6a2b382b3b2a39283a3b2219092b6a2b382b3b2a39283a3b23210219092b6a5b3a2b3b2a39283a3b2a3b4a2b382b3b2a3a3b2ba81a9819681a2b3b481321061b821a7a184a2b381939140321021a790838091a2b091409083a062809163b8a3b498b3a2b391b380b3)) = box27823_15_gram62_run0 := by decide +kernel

private def box27823_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram62_run0.bind (run row27823Orientation.signs 32 0x63a852a792b6b2a39283a3b22190321092b6a2b382b3b2a39283a3b2a5322190321092b6a2b382b3b2a39283a3b2219092b6a2b382b3b2a39283a3b23210219092b6a5b3a2b3b2a39283a3b2))).map Grid.toRows)
private def box27823_15_gram62_run32 : Option (Grid 12) := box27823_15_gram62_run32Rows.map Grid.ofRows
private theorem box27823_15_gram62_run32_eq : (box27823_15_gram62_run0.bind (run row27823Orientation.signs 32 0x63a852a792b6b2a39283a3b22190321092b6a2b382b3b2a39283a3b2a5322190321092b6a2b382b3b2a39283a3b2219092b6a2b382b3b2a39283a3b23210219092b6a5b3a2b3b2a39283a3b2)) = box27823_15_gram62_run32 := by decide +kernel

private def box27823_15_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram62_run32.bind (run row27823Orientation.signs 6 0x63a852a792b6b2a39283a3b2))).map Grid.toRows)
private def box27823_15_gram62_run64 : Option (Grid 12) := box27823_15_gram62_run64Rows.map Grid.ofRows
private theorem box27823_15_gram62_run64_eq : (box27823_15_gram62_run32.bind (run row27823Orientation.signs 6 0x63a852a792b6b2a39283a3b2)) = box27823_15_gram62_run64 := by decide +kernel

private theorem box27823_15_gram62_run : box27823_15_gram60_right.bind (run row27823Orientation.signs 70 0x63a852a792b6b2a39283a3b22190321092b6a2b382b3b2a39283a3b2a5322190321092b6a2b382b3b2a39283a3b2219092b6a2b382b3b2a39283a3b23210219092b6a5b3a2b3b2a39283a3b2a3b4a2b382b3b2a3a3b2ba81a9819681a2b3b481321061b821a7a184a2b381939140321021a790838091a2b091409083a062809163b8a3b498b3a2b391b380b3) = box27823_15_gram62_run64 :=
  run_from_eq row27823Orientation.signs 32 38 0x63a852a792b6b2a39283a3b22190321092b6a2b382b3b2a39283a3b2a5322190321092b6a2b382b3b2a39283a3b2219092b6a2b382b3b2a39283a3b23210219092b6a5b3a2b3b2a39283a3b2a3b4a2b382b3b2a3a3b2ba81a9819681a2b3b481321061b821a7a184a2b381939140321021a790838091a2b091409083a062809163b8a3b498b3a2b391b380b3 box27823_15_gram62_run0_eq (run_from_eq row27823Orientation.signs 32 6 0x63a852a792b6b2a39283a3b22190321092b6a2b382b3b2a39283a3b2a5322190321092b6a2b382b3b2a39283a3b2219092b6a2b382b3b2a39283a3b23210219092b6a5b3a2b3b2a39283a3b2 box27823_15_gram62_run32_eq (box27823_15_gram62_run64_eq))

private def box27823_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram62_run64 0 0 1 11 (116227241893959) false).map Grid.toRows)
private def box27823_15_gram62_left : Option (Grid 12) := box27823_15_gram62_leftRows.map Grid.ofRows
private theorem box27823_15_gram62_left_eq : splitChild? row27823Orientation.signs box27823_15_gram62_run64 0 0 1 11 (116227241893959) false = box27823_15_gram62_left := by decide +kernel

private def box27823_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_15_gram62_run64 0 0 1 11 (116227241893959) true).map Grid.toRows)
private def box27823_15_gram62_right : Option (Grid 12) := box27823_15_gram62_rightRows.map Grid.ofRows
private theorem box27823_15_gram62_right_eq : splitChild? row27823Orientation.signs box27823_15_gram62_run64 0 0 1 11 (116227241893959) true = box27823_15_gram62_right := by decide +kernel

private def box27823_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram62_left.bind (run row27823Orientation.signs 27 0xa094a9b39083a0b2a362ba32b25121909210321063a892b621b6a3b4a2b380b3b2a3b253a253a362a53253b1b481b031219092103210))).map Grid.toRows)
private def box27823_15_gram63_run0 : Option (Grid 12) := box27823_15_gram63_run0Rows.map Grid.ofRows
private theorem box27823_15_gram63_run0_eq : (box27823_15_gram62_left.bind (run row27823Orientation.signs 27 0xa094a9b39083a0b2a362ba32b25121909210321063a892b621b6a3b4a2b380b3b2a3b253a253a362a53253b1b481b031219092103210)) = box27823_15_gram63_run0 := by decide +kernel

private theorem box27823_15_gram63_run : box27823_15_gram62_left.bind (run row27823Orientation.signs 27 0xa094a9b39083a0b2a362ba32b25121909210321063a892b621b6a3b4a2b380b3b2a3b253a253a362a53253b1b481b031219092103210) = box27823_15_gram63_run0 :=
  box27823_15_gram63_run0_eq

def box27823_15_gram63 : Tree 12 := .close 27 0xa094a9b39083a0b2a362ba32b25121909210321063a892b621b6a3b4a2b380b3b2a3b253a253a362a53253b1b481b031219092103210
private theorem box27823_15_gram63_checked : box27823_15_gram63.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box27823_15_gram63_run (by decide +kernel)

private def box27823_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram62_right.bind (run row27823Orientation.signs 17 0x821021a771b581b480a4a094a9b380b38493a0b2a36284b143b1ba81b041b0313210))).map Grid.toRows)
private def box27823_15_gram64_run0 : Option (Grid 12) := box27823_15_gram64_run0Rows.map Grid.ofRows
private theorem box27823_15_gram64_run0_eq : (box27823_15_gram62_right.bind (run row27823Orientation.signs 17 0x821021a771b581b480a4a094a9b380b38493a0b2a36284b143b1ba81b041b0313210)) = box27823_15_gram64_run0 := by decide +kernel

private theorem box27823_15_gram64_run : box27823_15_gram62_right.bind (run row27823Orientation.signs 17 0x821021a771b581b480a4a094a9b380b38493a0b2a36284b143b1ba81b041b0313210) = box27823_15_gram64_run0 :=
  box27823_15_gram64_run0_eq

def box27823_15_gram64 : Tree 12 := .close 17 0x821021a771b581b480a4a094a9b380b38493a0b2a36284b143b1ba81b041b0313210
private theorem box27823_15_gram64_checked : box27823_15_gram64.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram64_run (by decide +kernel)

def box27823_15_gram62 : Tree 12 := .split 70 0x63a852a792b6b2a39283a3b22190321092b6a2b382b3b2a39283a3b2a5322190321092b6a2b382b3b2a39283a3b2219092b6a2b382b3b2a39283a3b23210219092b6a5b3a2b3b2a39283a3b2a3b4a2b382b3b2a3a3b2ba81a9819681a2b3b481321061b821a7a184a2b381939140321021a790838091a2b091409083a062809163b8a3b498b3a2b391b380b3 1 11 (116227241893959) box27823_15_gram63 box27823_15_gram64
private theorem box27823_15_gram62_checked : box27823_15_gram62.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram62_run box27823_15_gram62_left_eq box27823_15_gram62_right_eq box27823_15_gram63_checked box27823_15_gram64_checked

def box27823_15_gram60 : Tree 12 := .split 13 0x42102150321050412150a3b4a0b4a06254b160b150b1b481b031 3 11 (-78836956046633) box27823_15_gram61 box27823_15_gram62
private theorem box27823_15_gram60_checked : box27823_15_gram60.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram59_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram60_run box27823_15_gram60_left_eq box27823_15_gram60_right_eq box27823_15_gram61_checked box27823_15_gram62_checked

private def box27823_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram59_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_15_gram65_run0 : Option (Grid 12) := box27823_15_gram65_run0Rows.map Grid.ofRows
private theorem box27823_15_gram65_run0_eq : (box27823_15_gram59_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_15_gram65_run0 := by decide +kernel

private theorem box27823_15_gram65_run : box27823_15_gram59_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_15_gram65_run0 :=
  box27823_15_gram65_run0_eq

def box27823_15_gram65 : Tree 12 := .close 1 0x43b1
private theorem box27823_15_gram65_checked : box27823_15_gram65.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram65_run (by decide +kernel)

def box27823_15_gram59 : Tree 12 := .split 6 0xa0414031a1848493b25343b1 1 11 (126899170827844) box27823_15_gram60 box27823_15_gram65
private theorem box27823_15_gram59_checked : box27823_15_gram59.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box27823_15_gram59_run box27823_15_gram59_left_eq box27823_15_gram59_right_eq box27823_15_gram60_checked box27823_15_gram65_checked

private def box27823_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_15_gram58_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_15_gram66_run0 : Option (Grid 12) := box27823_15_gram66_run0Rows.map Grid.ofRows
private theorem box27823_15_gram66_run0_eq : (box27823_15_gram58_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_15_gram66_run0 := by decide +kernel

private theorem box27823_15_gram66_run : box27823_15_gram58_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_15_gram66_run0 :=
  box27823_15_gram66_run0_eq

def box27823_15_gram66 : Tree 12 := .close 1 0x98b3
private theorem box27823_15_gram66_checked : box27823_15_gram66.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram58_right = true :=
  Tree.checkToFrom_close_eq box27823_15_gram66_run (by decide +kernel)

def box27823_15_gram58 : Tree 12 := .split 8 0xa1b861b8a2b771b584b1ba81b781b041 3 11 (-62516761348956) box27823_15_gram59 box27823_15_gram66
theorem box27823_15_gram58_checked : box27823_15_gram58.checkToFrom row27823Orientation.signs (fun _ => false) box27823_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box27823_15_gram58_run box27823_15_gram58_left_eq box27823_15_gram58_right_eq box27823_15_gram59_checked box27823_15_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
