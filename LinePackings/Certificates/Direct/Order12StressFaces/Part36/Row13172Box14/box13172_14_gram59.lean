module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box14.Bounds

/-! # Gram checks for row 13172 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram58_left.bind (run row13172Orientation.signs 3 0x704390414031))).map Grid.toRows)
private def box13172_14_gram59_run0 : Option (Grid 12) := box13172_14_gram59_run0Rows.map Grid.ofRows
private theorem box13172_14_gram59_run0_eq : (box13172_14_gram58_left.bind (run row13172Orientation.signs 3 0x704390414031)) = box13172_14_gram59_run0 := by decide +kernel

private theorem box13172_14_gram59_run : box13172_14_gram58_left.bind (run row13172Orientation.signs 3 0x704390414031) = box13172_14_gram59_run0 :=
  box13172_14_gram59_run0_eq

private def box13172_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram59_run0 0 0 3 10 (-97612575437205) false).map Grid.toRows)
private def box13172_14_gram59_left : Option (Grid 12) := box13172_14_gram59_leftRows.map Grid.ofRows
private theorem box13172_14_gram59_left_eq : splitChild? row13172Orientation.signs box13172_14_gram59_run0 0 0 3 10 (-97612575437205) false = box13172_14_gram59_left := by decide +kernel

private def box13172_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram59_run0 0 0 3 10 (-97612575437205) true).map Grid.toRows)
private def box13172_14_gram59_right : Option (Grid 12) := box13172_14_gram59_rightRows.map Grid.ofRows
private theorem box13172_14_gram59_right_eq : splitChild? row13172Orientation.signs box13172_14_gram59_run0 0 0 3 10 (-97612575437205) true = box13172_14_gram59_right := by decide +kernel

private def box13172_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram59_left.bind (run row13172Orientation.signs 10 0x87a3a8b3b3a8b3a7a873b7408740b0a470a3a031))).map Grid.toRows)
private def box13172_14_gram60_run0 : Option (Grid 12) := box13172_14_gram60_run0Rows.map Grid.ofRows
private theorem box13172_14_gram60_run0_eq : (box13172_14_gram59_left.bind (run row13172Orientation.signs 10 0x87a3a8b3b3a8b3a7a873b7408740b0a470a3a031)) = box13172_14_gram60_run0 := by decide +kernel

private theorem box13172_14_gram60_run : box13172_14_gram59_left.bind (run row13172Orientation.signs 10 0x87a3a8b3b3a8b3a7a873b7408740b0a470a3a031) = box13172_14_gram60_run0 :=
  box13172_14_gram60_run0_eq

private def box13172_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram60_run0 0 0 3 4 (78759410013041) false).map Grid.toRows)
private def box13172_14_gram60_left : Option (Grid 12) := box13172_14_gram60_leftRows.map Grid.ofRows
private theorem box13172_14_gram60_left_eq : splitChild? row13172Orientation.signs box13172_14_gram60_run0 0 0 3 4 (78759410013041) false = box13172_14_gram60_left := by decide +kernel

private def box13172_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_14_gram60_run0 0 0 3 4 (78759410013041) true).map Grid.toRows)
private def box13172_14_gram60_right : Option (Grid 12) := box13172_14_gram60_rightRows.map Grid.ofRows
private theorem box13172_14_gram60_right_eq : splitChild? row13172Orientation.signs box13172_14_gram60_run0 0 0 3 4 (78759410013041) true = box13172_14_gram60_right := by decide +kernel

private def box13172_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram60_left.bind (run row13172Orientation.signs 3 0xa073a0437043))).map Grid.toRows)
private def box13172_14_gram61_run0 : Option (Grid 12) := box13172_14_gram61_run0Rows.map Grid.ofRows
private theorem box13172_14_gram61_run0_eq : (box13172_14_gram60_left.bind (run row13172Orientation.signs 3 0xa073a0437043)) = box13172_14_gram61_run0 := by decide +kernel

private theorem box13172_14_gram61_run : box13172_14_gram60_left.bind (run row13172Orientation.signs 3 0xa073a0437043) = box13172_14_gram61_run0 :=
  box13172_14_gram61_run0_eq

def box13172_14_gram61 : Tree 12 := .close 3 0xa073a0437043
private theorem box13172_14_gram61_checked : box13172_14_gram61.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram60_left = true :=
  Tree.checkToFrom_close_eq box13172_14_gram61_run (by decide +kernel)

private def box13172_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram60_right.bind (run row13172Orientation.signs 32 0x809480a390529532a03184a092a032a09580a940a13090a6a29650b4b0a454b392b380a3a0439043a031a9b895b893b853a853a7b875a1b4a0b4a8b3a5b3b7a3b2a3a873b943b143b04393b853a8a3b4b3a4a574a8b354b3b3a75374b743b3a732a05480b74053405074b043b3415480b140b0a48473a073704350434031))).map Grid.toRows)
private def box13172_14_gram62_run0 : Option (Grid 12) := box13172_14_gram62_run0Rows.map Grid.ofRows
private theorem box13172_14_gram62_run0_eq : (box13172_14_gram60_right.bind (run row13172Orientation.signs 32 0x809480a390529532a03184a092a032a09580a940a13090a6a29650b4b0a454b392b380a3a0439043a031a9b895b893b853a853a7b875a1b4a0b4a8b3a5b3b7a3b2a3a873b943b143b04393b853a8a3b4b3a4a574a8b354b3b3a75374b743b3a732a05480b74053405074b043b3415480b140b0a48473a073704350434031)) = box13172_14_gram62_run0 := by decide +kernel

private def box13172_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram62_run0.bind (run row13172Orientation.signs 31 0x809480a390529532a03184a092a032a09580a940a13090a6a29650b4b0a454b392b380a3a0439043a031a9b895b893b853a853a7b875a1b4a0b4a8b3a5b3))).map Grid.toRows)
private def box13172_14_gram62_run32 : Option (Grid 12) := box13172_14_gram62_run32Rows.map Grid.ofRows
private theorem box13172_14_gram62_run32_eq : (box13172_14_gram62_run0.bind (run row13172Orientation.signs 31 0x809480a390529532a03184a092a032a09580a940a13090a6a29650b4b0a454b392b380a3a0439043a031a9b895b893b853a853a7b875a1b4a0b4a8b3a5b3)) = box13172_14_gram62_run32 := by decide +kernel

private theorem box13172_14_gram62_run : box13172_14_gram60_right.bind (run row13172Orientation.signs 63 0x809480a390529532a03184a092a032a09580a940a13090a6a29650b4b0a454b392b380a3a0439043a031a9b895b893b853a853a7b875a1b4a0b4a8b3a5b3b7a3b2a3a873b943b143b04393b853a8a3b4b3a4a574a8b354b3b3a75374b743b3a732a05480b74053405074b043b3415480b140b0a48473a073704350434031) = box13172_14_gram62_run32 :=
  run_from_eq row13172Orientation.signs 32 31 0x809480a390529532a03184a092a032a09580a940a13090a6a29650b4b0a454b392b380a3a0439043a031a9b895b893b853a853a7b875a1b4a0b4a8b3a5b3b7a3b2a3a873b943b143b04393b853a8a3b4b3a4a574a8b354b3b3a75374b743b3a732a05480b74053405074b043b3415480b140b0a48473a073704350434031 box13172_14_gram62_run0_eq (box13172_14_gram62_run32_eq)

def box13172_14_gram62 : Tree 12 := .close 63 0x809480a390529532a03184a092a032a09580a940a13090a6a29650b4b0a454b392b380a3a0439043a031a9b895b893b853a853a7b875a1b4a0b4a8b3a5b3b7a3b2a3a873b943b143b04393b853a8a3b4b3a4a574a8b354b3b3a75374b743b3a732a05480b74053405074b043b3415480b140b0a48473a073704350434031
private theorem box13172_14_gram62_checked : box13172_14_gram62.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram60_right = true :=
  Tree.checkToFrom_close_eq box13172_14_gram62_run (by decide +kernel)

def box13172_14_gram60 : Tree 12 := .split 10 0x87a3a8b3b3a8b3a7a873b7408740b0a470a3a031 3 4 (78759410013041) box13172_14_gram61 box13172_14_gram62
private theorem box13172_14_gram60_checked : box13172_14_gram60.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram59_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram60_run box13172_14_gram60_left_eq box13172_14_gram60_right_eq box13172_14_gram61_checked box13172_14_gram62_checked

private def box13172_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_14_gram59_right.bind (run row13172Orientation.signs 4 0x30a4a073a043a031))).map Grid.toRows)
private def box13172_14_gram63_run0 : Option (Grid 12) := box13172_14_gram63_run0Rows.map Grid.ofRows
private theorem box13172_14_gram63_run0_eq : (box13172_14_gram59_right.bind (run row13172Orientation.signs 4 0x30a4a073a043a031)) = box13172_14_gram63_run0 := by decide +kernel

private theorem box13172_14_gram63_run : box13172_14_gram59_right.bind (run row13172Orientation.signs 4 0x30a4a073a043a031) = box13172_14_gram63_run0 :=
  box13172_14_gram63_run0_eq

def box13172_14_gram63 : Tree 12 := .close 4 0x30a4a073a043a031
private theorem box13172_14_gram63_checked : box13172_14_gram63.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box13172_14_gram63_run (by decide +kernel)

def box13172_14_gram59 : Tree 12 := .split 3 0x704390414031 3 10 (-97612575437205) box13172_14_gram60 box13172_14_gram63
theorem box13172_14_gram59_checked : box13172_14_gram59.checkToFrom row13172Orientation.signs (fun _ => false) box13172_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box13172_14_gram59_run box13172_14_gram59_left_eq box13172_14_gram59_right_eq box13172_14_gram60_checked box13172_14_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
