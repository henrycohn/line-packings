module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box14.Bounds

/-! # Gram checks for row 27823 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram22_right.bind (run row27823Orientation.signs 6 0xa1b871b584b1ba81b781b041))).map Grid.toRows)
private def box27823_14_gram56_run0 : Option (Grid 12) := box27823_14_gram56_run0Rows.map Grid.ofRows
private theorem box27823_14_gram56_run0_eq : (box27823_14_gram22_right.bind (run row27823Orientation.signs 6 0xa1b871b584b1ba81b781b041)) = box27823_14_gram56_run0 := by decide +kernel

private theorem box27823_14_gram56_run : box27823_14_gram22_right.bind (run row27823Orientation.signs 6 0xa1b871b584b1ba81b781b041) = box27823_14_gram56_run0 :=
  box27823_14_gram56_run0_eq

private def box27823_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram56_run0 0 0 3 11 (-62301049663311) false).map Grid.toRows)
private def box27823_14_gram56_left : Option (Grid 12) := box27823_14_gram56_leftRows.map Grid.ofRows
private theorem box27823_14_gram56_left_eq : splitChild? row27823Orientation.signs box27823_14_gram56_run0 0 0 3 11 (-62301049663311) false = box27823_14_gram56_left := by decide +kernel

private def box27823_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram56_run0 0 0 3 11 (-62301049663311) true).map Grid.toRows)
private def box27823_14_gram56_right : Option (Grid 12) := box27823_14_gram56_rightRows.map Grid.ofRows
private theorem box27823_14_gram56_right_eq : splitChild? row27823Orientation.signs box27823_14_gram56_run0 0 0 3 11 (-62301049663311) true = box27823_14_gram56_right := by decide +kernel

private def box27823_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram56_left.bind (run row27823Orientation.signs 7 0xa041403173b8a1848493b25343b1))).map Grid.toRows)
private def box27823_14_gram57_run0 : Option (Grid 12) := box27823_14_gram57_run0Rows.map Grid.ofRows
private theorem box27823_14_gram57_run0_eq : (box27823_14_gram56_left.bind (run row27823Orientation.signs 7 0xa041403173b8a1848493b25343b1)) = box27823_14_gram57_run0 := by decide +kernel

private theorem box27823_14_gram57_run : box27823_14_gram56_left.bind (run row27823Orientation.signs 7 0xa041403173b8a1848493b25343b1) = box27823_14_gram57_run0 :=
  box27823_14_gram57_run0_eq

private def box27823_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram57_run0 0 0 1 11 (128180133294851) false).map Grid.toRows)
private def box27823_14_gram57_left : Option (Grid 12) := box27823_14_gram57_leftRows.map Grid.ofRows
private theorem box27823_14_gram57_left_eq : splitChild? row27823Orientation.signs box27823_14_gram57_run0 0 0 1 11 (128180133294851) false = box27823_14_gram57_left := by decide +kernel

private def box27823_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram57_run0 0 0 1 11 (128180133294851) true).map Grid.toRows)
private def box27823_14_gram57_right : Option (Grid 12) := box27823_14_gram57_rightRows.map Grid.ofRows
private theorem box27823_14_gram57_right_eq : splitChild? row27823Orientation.signs box27823_14_gram57_run0 0 0 1 11 (128180133294851) true = box27823_14_gram57_right := by decide +kernel

private def box27823_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram57_left.bind (run row27823Orientation.signs 4 0x3210215050b1b031))).map Grid.toRows)
private def box27823_14_gram58_run0 : Option (Grid 12) := box27823_14_gram58_run0Rows.map Grid.ofRows
private theorem box27823_14_gram58_run0_eq : (box27823_14_gram57_left.bind (run row27823Orientation.signs 4 0x3210215050b1b031)) = box27823_14_gram58_run0 := by decide +kernel

private theorem box27823_14_gram58_run : box27823_14_gram57_left.bind (run row27823Orientation.signs 4 0x3210215050b1b031) = box27823_14_gram58_run0 :=
  box27823_14_gram58_run0_eq

private def box27823_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram58_run0 0 0 3 11 (-79062393365612) false).map Grid.toRows)
private def box27823_14_gram58_left : Option (Grid 12) := box27823_14_gram58_leftRows.map Grid.ofRows
private theorem box27823_14_gram58_left_eq : splitChild? row27823Orientation.signs box27823_14_gram58_run0 0 0 3 11 (-79062393365612) false = box27823_14_gram58_left := by decide +kernel

private def box27823_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram58_run0 0 0 3 11 (-79062393365612) true).map Grid.toRows)
private def box27823_14_gram58_right : Option (Grid 12) := box27823_14_gram58_rightRows.map Grid.ofRows
private theorem box27823_14_gram58_right_eq : splitChild? row27823Orientation.signs box27823_14_gram58_run0 0 0 3 11 (-79062393365612) true = box27823_14_gram58_right := by decide +kernel

private def box27823_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram58_left.bind (run row27823Orientation.signs 32 0xb240b42042bab0a4a2b3b2a3a0b2a062a2b042b04230321021a742a6a3b4a0b4a184a2b3a06260b1ba81403121b0325061b864a8a3b481b4b4938493b25343b150b1b031))).map Grid.toRows)
private def box27823_14_gram59_run0 : Option (Grid 12) := box27823_14_gram59_run0Rows.map Grid.ofRows
private theorem box27823_14_gram59_run0_eq : (box27823_14_gram58_left.bind (run row27823Orientation.signs 32 0xb240b42042bab0a4a2b3b2a3a0b2a062a2b042b04230321021a742a6a3b4a0b4a184a2b3a06260b1ba81403121b0325061b864a8a3b481b4b4938493b25343b150b1b031)) = box27823_14_gram59_run0 := by decide +kernel

private def box27823_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram59_run0.bind (run row27823Orientation.signs 2 0xb240b420))).map Grid.toRows)
private def box27823_14_gram59_run32 : Option (Grid 12) := box27823_14_gram59_run32Rows.map Grid.ofRows
private theorem box27823_14_gram59_run32_eq : (box27823_14_gram59_run0.bind (run row27823Orientation.signs 2 0xb240b420)) = box27823_14_gram59_run32 := by decide +kernel

private theorem box27823_14_gram59_run : box27823_14_gram58_left.bind (run row27823Orientation.signs 34 0xb240b42042bab0a4a2b3b2a3a0b2a062a2b042b04230321021a742a6a3b4a0b4a184a2b3a06260b1ba81403121b0325061b864a8a3b481b4b4938493b25343b150b1b031) = box27823_14_gram59_run32 :=
  run_from_eq row27823Orientation.signs 32 2 0xb240b42042bab0a4a2b3b2a3a0b2a062a2b042b04230321021a742a6a3b4a0b4a184a2b3a06260b1ba81403121b0325061b864a8a3b481b4b4938493b25343b150b1b031 box27823_14_gram59_run0_eq (box27823_14_gram59_run32_eq)

def box27823_14_gram59 : Tree 12 := .close 34 0xb240b42042bab0a4a2b3b2a3a0b2a062a2b042b04230321021a742a6a3b4a0b4a184a2b3a06260b1ba81403121b0325061b864a8a3b481b4b4938493b25343b150b1b031
private theorem box27823_14_gram59_checked : box27823_14_gram59.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram59_run (by decide +kernel)

private def box27823_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram58_right.bind (run row27823Orientation.signs 10 0xa2b3a3b49681b48161b88091914063b898b391b3))).map Grid.toRows)
private def box27823_14_gram60_run0 : Option (Grid 12) := box27823_14_gram60_run0Rows.map Grid.ofRows
private theorem box27823_14_gram60_run0_eq : (box27823_14_gram58_right.bind (run row27823Orientation.signs 10 0xa2b3a3b49681b48161b88091914063b898b391b3)) = box27823_14_gram60_run0 := by decide +kernel

private theorem box27823_14_gram60_run : box27823_14_gram58_right.bind (run row27823Orientation.signs 10 0xa2b3a3b49681b48161b88091914063b898b391b3) = box27823_14_gram60_run0 :=
  box27823_14_gram60_run0_eq

private def box27823_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram60_run0 0 0 1 11 (116822005843980) false).map Grid.toRows)
private def box27823_14_gram60_left : Option (Grid 12) := box27823_14_gram60_leftRows.map Grid.ofRows
private theorem box27823_14_gram60_left_eq : splitChild? row27823Orientation.signs box27823_14_gram60_run0 0 0 1 11 (116822005843980) false = box27823_14_gram60_left := by decide +kernel

private def box27823_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_14_gram60_run0 0 0 1 11 (116822005843980) true).map Grid.toRows)
private def box27823_14_gram60_right : Option (Grid 12) := box27823_14_gram60_rightRows.map Grid.ofRows
private theorem box27823_14_gram60_right_eq : splitChild? row27823Orientation.signs box27823_14_gram60_run0 0 0 1 11 (116822005843980) true = box27823_14_gram60_right := by decide +kernel

private def box27823_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram60_left.bind (run row27823Orientation.signs 32 0x21b661b521b5b2a3a253a362ba32a5326532321063a852a721b6a2b3b2a3a253a3b2a5322190321061b852a792b6a3b4a2b3b2a3a3b2a532ba819681b48121909210321021a792b6a184a2b3b2a381939083a2539253a3b2a372a5328091a2b09140321021a7a5b39083a062a2b021b0a3b4a0b480b3b253a06253b160b1b481b031))).map Grid.toRows)
private def box27823_14_gram61_run0 : Option (Grid 12) := box27823_14_gram61_run0Rows.map Grid.ofRows
private theorem box27823_14_gram61_run0_eq : (box27823_14_gram60_left.bind (run row27823Orientation.signs 32 0x21b661b521b5b2a3a253a362ba32a5326532321063a852a721b6a2b3b2a3a253a3b2a5322190321061b852a792b6a3b4a2b3b2a3a3b2a532ba819681b48121909210321021a792b6a184a2b3b2a381939083a2539253a3b2a372a5328091a2b09140321021a7a5b39083a062a2b021b0a3b4a0b480b3b253a06253b160b1b481b031)) = box27823_14_gram61_run0 := by decide +kernel

private def box27823_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram61_run0.bind (run row27823Orientation.signs 32 0x21b661b521b5b2a3a253a362ba32a5326532321063a852a721b6a2b3b2a3a253a3b2a5322190321061b852a792b6a3b4a2b3b2a3a3b2a532ba819681b48121909210))).map Grid.toRows)
private def box27823_14_gram61_run32 : Option (Grid 12) := box27823_14_gram61_run32Rows.map Grid.ofRows
private theorem box27823_14_gram61_run32_eq : (box27823_14_gram61_run0.bind (run row27823Orientation.signs 32 0x21b661b521b5b2a3a253a362ba32a5326532321063a852a721b6a2b3b2a3a253a3b2a5322190321061b852a792b6a3b4a2b3b2a3a3b2a532ba819681b48121909210)) = box27823_14_gram61_run32 := by decide +kernel

private def box27823_14_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram61_run32.bind (run row27823Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box27823_14_gram61_run64 : Option (Grid 12) := box27823_14_gram61_run64Rows.map Grid.ofRows
private theorem box27823_14_gram61_run64_eq : (box27823_14_gram61_run32.bind (run row27823Orientation.signs 1 0x21b6)) = box27823_14_gram61_run64 := by decide +kernel

private theorem box27823_14_gram61_run : box27823_14_gram60_left.bind (run row27823Orientation.signs 65 0x21b661b521b5b2a3a253a362ba32a5326532321063a852a721b6a2b3b2a3a253a3b2a5322190321061b852a792b6a3b4a2b3b2a3a3b2a532ba819681b48121909210321021a792b6a184a2b3b2a381939083a2539253a3b2a372a5328091a2b09140321021a7a5b39083a062a2b021b0a3b4a0b480b3b253a06253b160b1b481b031) = box27823_14_gram61_run64 :=
  run_from_eq row27823Orientation.signs 32 33 0x21b661b521b5b2a3a253a362ba32a5326532321063a852a721b6a2b3b2a3a253a3b2a5322190321061b852a792b6a3b4a2b3b2a3a3b2a532ba819681b48121909210321021a792b6a184a2b3b2a381939083a2539253a3b2a372a5328091a2b09140321021a7a5b39083a062a2b021b0a3b4a0b480b3b253a06253b160b1b481b031 box27823_14_gram61_run0_eq (run_from_eq row27823Orientation.signs 32 1 0x21b661b521b5b2a3a253a362ba32a5326532321063a852a721b6a2b3b2a3a253a3b2a5322190321061b852a792b6a3b4a2b3b2a3a3b2a532ba819681b48121909210 box27823_14_gram61_run32_eq (box27823_14_gram61_run64_eq))

def box27823_14_gram61 : Tree 12 := .close 65 0x21b661b521b5b2a3a253a362ba32a5326532321063a852a721b6a2b3b2a3a253a3b2a5322190321061b852a792b6a3b4a2b3b2a3a3b2a532ba819681b48121909210321021a792b6a184a2b3b2a381939083a2539253a3b2a372a5328091a2b09140321021a7a5b39083a062a2b021b0a3b4a0b480b3b253a06253b160b1b481b031
private theorem box27823_14_gram61_checked : box27823_14_gram61.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram60_left = true :=
  Tree.checkToFrom_close_eq box27823_14_gram61_run (by decide +kernel)

private def box27823_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram60_right.bind (run row27823Orientation.signs 24 0x10b3b0a2b06260b1a2b0ba20b21061b821a771b5a0b4a184a2b38493a06284b1a3b143b160b1ba81b781b481b041b031))).map Grid.toRows)
private def box27823_14_gram62_run0 : Option (Grid 12) := box27823_14_gram62_run0Rows.map Grid.ofRows
private theorem box27823_14_gram62_run0_eq : (box27823_14_gram60_right.bind (run row27823Orientation.signs 24 0x10b3b0a2b06260b1a2b0ba20b21061b821a771b5a0b4a184a2b38493a06284b1a3b143b160b1ba81b781b481b041b031)) = box27823_14_gram62_run0 := by decide +kernel

private theorem box27823_14_gram62_run : box27823_14_gram60_right.bind (run row27823Orientation.signs 24 0x10b3b0a2b06260b1a2b0ba20b21061b821a771b5a0b4a184a2b38493a06284b1a3b143b160b1ba81b781b481b041b031) = box27823_14_gram62_run0 :=
  box27823_14_gram62_run0_eq

def box27823_14_gram62 : Tree 12 := .close 24 0x10b3b0a2b06260b1a2b0ba20b21061b821a771b5a0b4a184a2b38493a06284b1a3b143b160b1ba81b781b481b041b031
private theorem box27823_14_gram62_checked : box27823_14_gram62.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram60_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram62_run (by decide +kernel)

def box27823_14_gram60 : Tree 12 := .split 10 0xa2b3a3b49681b48161b88091914063b898b391b3 1 11 (116822005843980) box27823_14_gram61 box27823_14_gram62
private theorem box27823_14_gram60_checked : box27823_14_gram60.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram58_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram60_run box27823_14_gram60_left_eq box27823_14_gram60_right_eq box27823_14_gram61_checked box27823_14_gram62_checked

def box27823_14_gram58 : Tree 12 := .split 4 0x3210215050b1b031 3 11 (-79062393365612) box27823_14_gram59 box27823_14_gram60
private theorem box27823_14_gram58_checked : box27823_14_gram58.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram58_run box27823_14_gram58_left_eq box27823_14_gram58_right_eq box27823_14_gram59_checked box27823_14_gram60_checked

private def box27823_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram57_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_14_gram63_run0 : Option (Grid 12) := box27823_14_gram63_run0Rows.map Grid.ofRows
private theorem box27823_14_gram63_run0_eq : (box27823_14_gram57_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_14_gram63_run0 := by decide +kernel

private theorem box27823_14_gram63_run : box27823_14_gram57_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_14_gram63_run0 :=
  box27823_14_gram63_run0_eq

def box27823_14_gram63 : Tree 12 := .close 1 0x43b1
private theorem box27823_14_gram63_checked : box27823_14_gram63.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram63_run (by decide +kernel)

def box27823_14_gram57 : Tree 12 := .split 7 0xa041403173b8a1848493b25343b1 1 11 (128180133294851) box27823_14_gram58 box27823_14_gram63
private theorem box27823_14_gram57_checked : box27823_14_gram57.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box27823_14_gram57_run box27823_14_gram57_left_eq box27823_14_gram57_right_eq box27823_14_gram58_checked box27823_14_gram63_checked

private def box27823_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_14_gram56_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_14_gram64_run0 : Option (Grid 12) := box27823_14_gram64_run0Rows.map Grid.ofRows
private theorem box27823_14_gram64_run0_eq : (box27823_14_gram56_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_14_gram64_run0 := by decide +kernel

private theorem box27823_14_gram64_run : box27823_14_gram56_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_14_gram64_run0 :=
  box27823_14_gram64_run0_eq

def box27823_14_gram64 : Tree 12 := .close 1 0x98b3
private theorem box27823_14_gram64_checked : box27823_14_gram64.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box27823_14_gram64_run (by decide +kernel)

def box27823_14_gram56 : Tree 12 := .split 6 0xa1b871b584b1ba81b781b041 3 11 (-62301049663311) box27823_14_gram57 box27823_14_gram64
theorem box27823_14_gram56_checked : box27823_14_gram56.checkToFrom row27823Orientation.signs (fun _ => false) box27823_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box27823_14_gram56_run box27823_14_gram56_left_eq box27823_14_gram56_right_eq box27823_14_gram57_checked box27823_14_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
