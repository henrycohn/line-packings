module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box11.Bounds

/-! # Gram checks for row 27785 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram10_right.bind (run row27785Orientation.signs 2 0x54a3a743))).map Grid.toRows)
private def box27785_11_gram60_run0 : Option (Grid 12) := box27785_11_gram60_run0Rows.map Grid.ofRows
private theorem box27785_11_gram60_run0_eq : (box27785_11_gram10_right.bind (run row27785Orientation.signs 2 0x54a3a743)) = box27785_11_gram60_run0 := by decide +kernel

private theorem box27785_11_gram60_run : box27785_11_gram10_right.bind (run row27785Orientation.signs 2 0x54a3a743) = box27785_11_gram60_run0 :=
  box27785_11_gram60_run0_eq

private def box27785_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram60_run0 0 0 4 8 (-67089312298545) false).map Grid.toRows)
private def box27785_11_gram60_left : Option (Grid 12) := box27785_11_gram60_leftRows.map Grid.ofRows
private theorem box27785_11_gram60_left_eq : splitChild? row27785Orientation.signs box27785_11_gram60_run0 0 0 4 8 (-67089312298545) false = box27785_11_gram60_left := by decide +kernel

private def box27785_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram60_run0 0 0 4 8 (-67089312298545) true).map Grid.toRows)
private def box27785_11_gram60_right : Option (Grid 12) := box27785_11_gram60_rightRows.map Grid.ofRows
private theorem box27785_11_gram60_right_eq : splitChild? row27785Orientation.signs box27785_11_gram60_run0 0 0 4 8 (-67089312298545) true = box27785_11_gram60_right := by decide +kernel

private def box27785_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram60_left.bind (run row27785Orientation.signs 13 0xba74b490a19797b4b483b083914380435341403143b9b384b483))).map Grid.toRows)
private def box27785_11_gram61_run0 : Option (Grid 12) := box27785_11_gram61_run0Rows.map Grid.ofRows
private theorem box27785_11_gram61_run0_eq : (box27785_11_gram60_left.bind (run row27785Orientation.signs 13 0xba74b490a19797b4b483b083914380435341403143b9b384b483)) = box27785_11_gram61_run0 := by decide +kernel

private theorem box27785_11_gram61_run : box27785_11_gram60_left.bind (run row27785Orientation.signs 13 0xba74b490a19797b4b483b083914380435341403143b9b384b483) = box27785_11_gram61_run0 :=
  box27785_11_gram61_run0_eq

private def box27785_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram61_run0 0 0 4 8 (-87158632537369) false).map Grid.toRows)
private def box27785_11_gram61_left : Option (Grid 12) := box27785_11_gram61_leftRows.map Grid.ofRows
private theorem box27785_11_gram61_left_eq : splitChild? row27785Orientation.signs box27785_11_gram61_run0 0 0 4 8 (-87158632537369) false = box27785_11_gram61_left := by decide +kernel

private def box27785_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram61_run0 0 0 4 8 (-87158632537369) true).map Grid.toRows)
private def box27785_11_gram61_right : Option (Grid 12) := box27785_11_gram61_rightRows.map Grid.ofRows
private theorem box27785_11_gram61_right_eq : splitChild? row27785Orientation.signs box27785_11_gram61_run0 0 0 4 8 (-87158632537369) true = box27785_11_gram61_right := by decide +kernel

private def box27785_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram61_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_11_gram62_run0 : Option (Grid 12) := box27785_11_gram62_run0Rows.map Grid.ofRows
private theorem box27785_11_gram62_run0_eq : (box27785_11_gram61_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_11_gram62_run0 := by decide +kernel

private theorem box27785_11_gram62_run : box27785_11_gram61_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_11_gram62_run0 :=
  box27785_11_gram62_run0_eq

def box27785_11_gram62 : Tree 12 := .close 1 0x8043
private theorem box27785_11_gram62_checked : box27785_11_gram62.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram62_run (by decide +kernel)

private def box27785_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram61_right.bind (run row27785Orientation.signs 32 0xa2739143a0439043a041403132a043b9a3b897b4b394ba84b083a27332a0b490b3947384b083a273a04390438043a041403132a043b9a3b8b394ba84a27332a0b490b083a273a04390438043a041403143b9a3b8a287b394ba84a7847384a184))).map Grid.toRows)
private def box27785_11_gram63_run0 : Option (Grid 12) := box27785_11_gram63_run0Rows.map Grid.ofRows
private theorem box27785_11_gram63_run0_eq : (box27785_11_gram61_right.bind (run row27785Orientation.signs 32 0xa2739143a0439043a041403132a043b9a3b897b4b394ba84b083a27332a0b490b3947384b083a273a04390438043a041403132a043b9a3b8b394ba84a27332a0b490b083a273a04390438043a041403143b9a3b8a287b394ba84a7847384a184)) = box27785_11_gram63_run0 := by decide +kernel

private def box27785_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram63_run0.bind (run row27785Orientation.signs 16 0xa2739143a0439043a041403132a043b9a3b897b4b394ba84b083a27332a0b490))).map Grid.toRows)
private def box27785_11_gram63_run32 : Option (Grid 12) := box27785_11_gram63_run32Rows.map Grid.ofRows
private theorem box27785_11_gram63_run32_eq : (box27785_11_gram63_run0.bind (run row27785Orientation.signs 16 0xa2739143a0439043a041403132a043b9a3b897b4b394ba84b083a27332a0b490)) = box27785_11_gram63_run32 := by decide +kernel

private theorem box27785_11_gram63_run : box27785_11_gram61_right.bind (run row27785Orientation.signs 48 0xa2739143a0439043a041403132a043b9a3b897b4b394ba84b083a27332a0b490b3947384b083a273a04390438043a041403132a043b9a3b8b394ba84a27332a0b490b083a273a04390438043a041403143b9a3b8a287b394ba84a7847384a184) = box27785_11_gram63_run32 :=
  run_from_eq row27785Orientation.signs 32 16 0xa2739143a0439043a041403132a043b9a3b897b4b394ba84b083a27332a0b490b3947384b083a273a04390438043a041403132a043b9a3b8b394ba84a27332a0b490b083a273a04390438043a041403143b9a3b8a287b394ba84a7847384a184 box27785_11_gram63_run0_eq (box27785_11_gram63_run32_eq)

private def box27785_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram63_run32 0 0 4 8 (-77123972417957) false).map Grid.toRows)
private def box27785_11_gram63_left : Option (Grid 12) := box27785_11_gram63_leftRows.map Grid.ofRows
private theorem box27785_11_gram63_left_eq : splitChild? row27785Orientation.signs box27785_11_gram63_run32 0 0 4 8 (-77123972417957) false = box27785_11_gram63_left := by decide +kernel

private def box27785_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_11_gram63_run32 0 0 4 8 (-77123972417957) true).map Grid.toRows)
private def box27785_11_gram63_right : Option (Grid 12) := box27785_11_gram63_rightRows.map Grid.ofRows
private theorem box27785_11_gram63_right_eq : splitChild? row27785Orientation.signs box27785_11_gram63_run32 0 0 4 8 (-77123972417957) true = box27785_11_gram63_right := by decide +kernel

private def box27785_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram63_left.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_11_gram64_run0 : Option (Grid 12) := box27785_11_gram64_run0Rows.map Grid.ofRows
private theorem box27785_11_gram64_run0_eq : (box27785_11_gram63_left.bind (run row27785Orientation.signs 1 0xb384)) = box27785_11_gram64_run0 := by decide +kernel

private theorem box27785_11_gram64_run : box27785_11_gram63_left.bind (run row27785Orientation.signs 1 0xb384) = box27785_11_gram64_run0 :=
  box27785_11_gram64_run0_eq

def box27785_11_gram64 : Tree 12 := .close 1 0xb384
private theorem box27785_11_gram64_checked : box27785_11_gram64.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram63_left = true :=
  Tree.checkToFrom_close_eq box27785_11_gram64_run (by decide +kernel)

private def box27785_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram63_right.bind (run row27785Orientation.signs 25 0x52b652a3b273a273b57132a071a4719497a375a3a193a27332a0a940a3b8b7a8ba84a7847384a184a084b193a27332a0b490))).map Grid.toRows)
private def box27785_11_gram65_run0 : Option (Grid 12) := box27785_11_gram65_run0Rows.map Grid.ofRows
private theorem box27785_11_gram65_run0_eq : (box27785_11_gram63_right.bind (run row27785Orientation.signs 25 0x52b652a3b273a273b57132a071a4719497a375a3a193a27332a0a940a3b8b7a8ba84a7847384a184a084b193a27332a0b490)) = box27785_11_gram65_run0 := by decide +kernel

private theorem box27785_11_gram65_run : box27785_11_gram63_right.bind (run row27785Orientation.signs 25 0x52b652a3b273a273b57132a071a4719497a375a3a193a27332a0a940a3b8b7a8ba84a7847384a184a084b193a27332a0b490) = box27785_11_gram65_run0 :=
  box27785_11_gram65_run0_eq

def box27785_11_gram65 : Tree 12 := .close 25 0x52b652a3b273a273b57132a071a4719497a375a3a193a27332a0a940a3b8b7a8ba84a7847384a184a084b193a27332a0b490
private theorem box27785_11_gram65_checked : box27785_11_gram65.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram65_run (by decide +kernel)

def box27785_11_gram63 : Tree 12 := .split 48 0xa2739143a0439043a041403132a043b9a3b897b4b394ba84b083a27332a0b490b3947384b083a273a04390438043a041403132a043b9a3b8b394ba84a27332a0b490b083a273a04390438043a041403143b9a3b8a287b394ba84a7847384a184 4 8 (-77123972417957) box27785_11_gram64 box27785_11_gram65
private theorem box27785_11_gram63_checked : box27785_11_gram63.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram63_run box27785_11_gram63_left_eq box27785_11_gram63_right_eq box27785_11_gram64_checked box27785_11_gram65_checked

def box27785_11_gram61 : Tree 12 := .split 13 0xba74b490a19797b4b483b083914380435341403143b9b384b483 4 8 (-87158632537369) box27785_11_gram62 box27785_11_gram63
private theorem box27785_11_gram61_checked : box27785_11_gram61.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box27785_11_gram61_run box27785_11_gram61_left_eq box27785_11_gram61_right_eq box27785_11_gram62_checked box27785_11_gram63_checked

private def box27785_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_11_gram60_right.bind (run row27785Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27785_11_gram66_run0 : Option (Grid 12) := box27785_11_gram66_run0Rows.map Grid.ofRows
private theorem box27785_11_gram66_run0_eq : (box27785_11_gram60_right.bind (run row27785Orientation.signs 2 0xa487a784)) = box27785_11_gram66_run0 := by decide +kernel

private theorem box27785_11_gram66_run : box27785_11_gram60_right.bind (run row27785Orientation.signs 2 0xa487a784) = box27785_11_gram66_run0 :=
  box27785_11_gram66_run0_eq

def box27785_11_gram66 : Tree 12 := .close 2 0xa487a784
private theorem box27785_11_gram66_checked : box27785_11_gram66.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box27785_11_gram66_run (by decide +kernel)

def box27785_11_gram60 : Tree 12 := .split 2 0x54a3a743 4 8 (-67089312298545) box27785_11_gram61 box27785_11_gram66
theorem box27785_11_gram60_checked : box27785_11_gram60.checkToFrom row27785Orientation.signs (fun _ => false) box27785_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27785_11_gram60_run box27785_11_gram60_left_eq box27785_11_gram60_right_eq box27785_11_gram61_checked box27785_11_gram66_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
