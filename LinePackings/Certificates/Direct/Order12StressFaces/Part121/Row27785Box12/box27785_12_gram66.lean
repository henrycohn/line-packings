module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box12.Bounds

/-! # Gram checks for row 27785 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_12_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram10_right.bind (run row27785Orientation.signs 1 0x54a3))).map Grid.toRows)
private def box27785_12_gram66_run0 : Option (Grid 12) := box27785_12_gram66_run0Rows.map Grid.ofRows
private theorem box27785_12_gram66_run0_eq : (box27785_12_gram10_right.bind (run row27785Orientation.signs 1 0x54a3)) = box27785_12_gram66_run0 := by decide +kernel

private theorem box27785_12_gram66_run : box27785_12_gram10_right.bind (run row27785Orientation.signs 1 0x54a3) = box27785_12_gram66_run0 :=
  box27785_12_gram66_run0_eq

private def box27785_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram66_run0 0 0 4 8 (-67757890848815) false).map Grid.toRows)
private def box27785_12_gram66_left : Option (Grid 12) := box27785_12_gram66_leftRows.map Grid.ofRows
private theorem box27785_12_gram66_left_eq : splitChild? row27785Orientation.signs box27785_12_gram66_run0 0 0 4 8 (-67757890848815) false = box27785_12_gram66_left := by decide +kernel

private def box27785_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram66_run0 0 0 4 8 (-67757890848815) true).map Grid.toRows)
private def box27785_12_gram66_right : Option (Grid 12) := box27785_12_gram66_rightRows.map Grid.ofRows
private theorem box27785_12_gram66_right_eq : splitChild? row27785Orientation.signs box27785_12_gram66_run0 0 0 4 8 (-67757890848815) true = box27785_12_gram66_right := by decide +kernel

private def box27785_12_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram66_left.bind (run row27785Orientation.signs 32 0x43b9b083b043904380434031b49043b9b394b083b49043b9a197b394b083b490b394904380434031b49043b9b083ba739143904380434031b49043b997b473a4b493b083904380435341403143b9b384b4834381))).map Grid.toRows)
private def box27785_12_gram67_run0 : Option (Grid 12) := box27785_12_gram67_run0Rows.map Grid.ofRows
private theorem box27785_12_gram67_run0_eq : (box27785_12_gram66_left.bind (run row27785Orientation.signs 32 0x43b9b083b043904380434031b49043b9b394b083b49043b9a197b394b083b490b394904380434031b49043b9b083ba739143904380434031b49043b997b473a4b493b083904380435341403143b9b384b4834381)) = box27785_12_gram67_run0 := by decide +kernel

private def box27785_12_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram67_run0.bind (run row27785Orientation.signs 10 0x43b9b083b043904380434031b49043b9b394b083))).map Grid.toRows)
private def box27785_12_gram67_run32 : Option (Grid 12) := box27785_12_gram67_run32Rows.map Grid.ofRows
private theorem box27785_12_gram67_run32_eq : (box27785_12_gram67_run0.bind (run row27785Orientation.signs 10 0x43b9b083b043904380434031b49043b9b394b083)) = box27785_12_gram67_run32 := by decide +kernel

private theorem box27785_12_gram67_run : box27785_12_gram66_left.bind (run row27785Orientation.signs 42 0x43b9b083b043904380434031b49043b9b394b083b49043b9a197b394b083b490b394904380434031b49043b9b083ba739143904380434031b49043b997b473a4b493b083904380435341403143b9b384b4834381) = box27785_12_gram67_run32 :=
  run_from_eq row27785Orientation.signs 32 10 0x43b9b083b043904380434031b49043b9b394b083b49043b9a197b394b083b490b394904380434031b49043b9b083ba739143904380434031b49043b997b473a4b493b083904380435341403143b9b384b4834381 box27785_12_gram67_run0_eq (box27785_12_gram67_run32_eq)

private def box27785_12_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram67_run32 0 0 4 8 (-85719265721314) false).map Grid.toRows)
private def box27785_12_gram67_left : Option (Grid 12) := box27785_12_gram67_leftRows.map Grid.ofRows
private theorem box27785_12_gram67_left_eq : splitChild? row27785Orientation.signs box27785_12_gram67_run32 0 0 4 8 (-85719265721314) false = box27785_12_gram67_left := by decide +kernel

private def box27785_12_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_12_gram67_run32 0 0 4 8 (-85719265721314) true).map Grid.toRows)
private def box27785_12_gram67_right : Option (Grid 12) := box27785_12_gram67_rightRows.map Grid.ofRows
private theorem box27785_12_gram67_right_eq : splitChild? row27785Orientation.signs box27785_12_gram67_run32 0 0 4 8 (-85719265721314) true = box27785_12_gram67_right := by decide +kernel

private def box27785_12_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram67_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_12_gram68_run0 : Option (Grid 12) := box27785_12_gram68_run0Rows.map Grid.ofRows
private theorem box27785_12_gram68_run0_eq : (box27785_12_gram67_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_12_gram68_run0 := by decide +kernel

private theorem box27785_12_gram68_run : box27785_12_gram67_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_12_gram68_run0 :=
  box27785_12_gram68_run0_eq

def box27785_12_gram68 : Tree 12 := .close 1 0x8043
private theorem box27785_12_gram68_checked : box27785_12_gram68.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram67_left = true :=
  Tree.checkToFrom_close_eq box27785_12_gram68_run (by decide +kernel)

private def box27785_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram67_right.bind (run row27785Orientation.signs 32 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3b193a193b273a273a2539143a0437532b571403132a0b490a94043b9a3b8b7a852b697b471a4b3947194ba847384a08475a352a3b193a193b083b273a2739143b043a04390438043b571403132a0b49043b9a3b8b7a897b471a4b3947194ba847384a08497a375a3b193a193a273b043a0439043403132a0b490a94043b9a3b8b394ba847384a084b083a2739143b043a04390438043a0414031b490327043b9a3b8a28797b470b475a4b394ba84a7847384a184819398439143b0439043b490))).map Grid.toRows)
private def box27785_12_gram69_run0 : Option (Grid 12) := box27785_12_gram69_run0Rows.map Grid.ofRows
private theorem box27785_12_gram69_run0_eq : (box27785_12_gram67_right.bind (run row27785Orientation.signs 32 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3b193a193b273a273a2539143a0437532b571403132a0b490a94043b9a3b8b7a852b697b471a4b3947194ba847384a08475a352a3b193a193b083b273a2739143b043a04390438043b571403132a0b49043b9a3b8b7a897b471a4b3947194ba847384a08497a375a3b193a193a273b043a0439043403132a0b490a94043b9a3b8b394ba847384a084b083a2739143b043a04390438043a0414031b490327043b9a3b8a28797b470b475a4b394ba84a7847384a184819398439143b0439043b490)) = box27785_12_gram69_run0 := by decide +kernel

private def box27785_12_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram69_run0.bind (run row27785Orientation.signs 32 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3b193a193b273a273a2539143a0437532b571403132a0b490a94043b9a3b8b7a852b697b471a4b3947194ba847384a08475a352a3b193a193b083b273a2739143b043a04390438043b571403132a0b49043b9a3b8b7a897b471a4b3947194ba847384a08497a375a3b193a193a273b043a0439043403132a0b490a94043b9a3b8))).map Grid.toRows)
private def box27785_12_gram69_run32 : Option (Grid 12) := box27785_12_gram69_run32Rows.map Grid.ofRows
private theorem box27785_12_gram69_run32_eq : (box27785_12_gram69_run0.bind (run row27785Orientation.signs 32 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3b193a193b273a273a2539143a0437532b571403132a0b490a94043b9a3b8b7a852b697b471a4b3947194ba847384a08475a352a3b193a193b083b273a2739143b043a04390438043b571403132a0b49043b9a3b8b7a897b471a4b3947194ba847384a08497a375a3b193a193a273b043a0439043403132a0b490a94043b9a3b8)) = box27785_12_gram69_run32 := by decide +kernel

private def box27785_12_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram69_run32.bind (run row27785Orientation.signs 32 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3b193a193b273a273a2539143a0437532b571403132a0b490a94043b9a3b8b7a852b697b471a4b3947194ba847384a08475a352a3b193a193b083b273a2739143))).map Grid.toRows)
private def box27785_12_gram69_run64 : Option (Grid 12) := box27785_12_gram69_run64Rows.map Grid.ofRows
private theorem box27785_12_gram69_run64_eq : (box27785_12_gram69_run32.bind (run row27785Orientation.signs 32 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3b193a193b273a273a2539143a0437532b571403132a0b490a94043b9a3b8b7a852b697b471a4b3947194ba847384a08475a352a3b193a193b083b273a2739143)) = box27785_12_gram69_run64 := by decide +kernel

private def box27785_12_gram69_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram69_run64.bind (run row27785Orientation.signs 32 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3))).map Grid.toRows)
private def box27785_12_gram69_run96 : Option (Grid 12) := box27785_12_gram69_run96Rows.map Grid.ofRows
private theorem box27785_12_gram69_run96_eq : (box27785_12_gram69_run64.bind (run row27785Orientation.signs 32 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3)) = box27785_12_gram69_run96 := by decide +kernel

private def box27785_12_gram69_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram69_run96.bind (run row27785Orientation.signs 3 0x52b652a3b273))).map Grid.toRows)
private def box27785_12_gram69_run128 : Option (Grid 12) := box27785_12_gram69_run128Rows.map Grid.ofRows
private theorem box27785_12_gram69_run128_eq : (box27785_12_gram69_run96.bind (run row27785Orientation.signs 3 0x52b652a3b273)) = box27785_12_gram69_run128 := by decide +kernel

private theorem box27785_12_gram69_run : box27785_12_gram67_right.bind (run row27785Orientation.signs 131 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3b193a193b273a273a2539143a0437532b571403132a0b490a94043b9a3b8b7a852b697b471a4b3947194ba847384a08475a352a3b193a193b083b273a2739143b043a04390438043b571403132a0b49043b9a3b8b7a897b471a4b3947194ba847384a08497a375a3b193a193a273b043a0439043403132a0b490a94043b9a3b8b394ba847384a084b083a2739143b043a04390438043a0414031b490327043b9a3b8a28797b470b475a4b394ba84a7847384a184819398439143b0439043b490) = box27785_12_gram69_run128 :=
  run_from_eq row27785Orientation.signs 32 99 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3b193a193b273a273a2539143a0437532b571403132a0b490a94043b9a3b8b7a852b697b471a4b3947194ba847384a08475a352a3b193a193b083b273a2739143b043a04390438043b571403132a0b49043b9a3b8b7a897b471a4b3947194ba847384a08497a375a3b193a193a273b043a0439043403132a0b490a94043b9a3b8b394ba847384a084b083a2739143b043a04390438043a0414031b490327043b9a3b8a28797b470b475a4b394ba84a7847384a184819398439143b0439043b490 box27785_12_gram69_run0_eq (run_from_eq row27785Orientation.signs 32 67 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3b193a193b273a273a2539143a0437532b571403132a0b490a94043b9a3b8b7a852b697b471a4b3947194ba847384a08475a352a3b193a193b083b273a2739143b043a04390438043b571403132a0b49043b9a3b8b7a897b471a4b3947194ba847384a08497a375a3b193a193a273b043a0439043403132a0b490a94043b9a3b8 box27785_12_gram69_run32_eq (run_from_eq row27785Orientation.signs 32 35 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3b193a193b273a273a2539143a0437532b571403132a0b490a94043b9a3b8b7a852b697b471a4b3947194ba847384a08475a352a3b193a193b083b273a2739143 box27785_12_gram69_run64_eq (run_from_eq row27785Orientation.signs 32 3 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3 box27785_12_gram69_run96_eq (box27785_12_gram69_run128_eq))))

def box27785_12_gram69 : Tree 12 := .close 131 0x52b652a3b273a273a253b5627352b57132a052b6b26575a352a3b193b273a2739143a0437532b571403132a043b9a3b8b7a852b671a4b3947194ba847384a08497a375a352a3b193a193b273a273a2539143a0437532b571403132a0b490a94043b9a3b8b7a852b697b471a4b3947194ba847384a08475a352a3b193a193b083b273a2739143b043a04390438043b571403132a0b49043b9a3b8b7a897b471a4b3947194ba847384a08497a375a3b193a193a273b043a0439043403132a0b490a94043b9a3b8b394ba847384a084b083a2739143b043a04390438043a0414031b490327043b9a3b8a28797b470b475a4b394ba84a7847384a184819398439143b0439043b490
private theorem box27785_12_gram69_checked : box27785_12_gram69.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram67_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram69_run (by decide +kernel)

def box27785_12_gram67 : Tree 12 := .split 42 0x43b9b083b043904380434031b49043b9b394b083b49043b9a197b394b083b490b394904380434031b49043b9b083ba739143904380434031b49043b997b473a4b493b083904380435341403143b9b384b4834381 4 8 (-85719265721314) box27785_12_gram68 box27785_12_gram69
private theorem box27785_12_gram67_checked : box27785_12_gram67.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram66_left = true :=
  Tree.checkToFrom_split_eq box27785_12_gram67_run box27785_12_gram67_left_eq box27785_12_gram67_right_eq box27785_12_gram68_checked box27785_12_gram69_checked

private def box27785_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_12_gram66_right.bind (run row27785Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27785_12_gram70_run0 : Option (Grid 12) := box27785_12_gram70_run0Rows.map Grid.ofRows
private theorem box27785_12_gram70_run0_eq : (box27785_12_gram66_right.bind (run row27785Orientation.signs 2 0xa487a784)) = box27785_12_gram70_run0 := by decide +kernel

private theorem box27785_12_gram70_run : box27785_12_gram66_right.bind (run row27785Orientation.signs 2 0xa487a784) = box27785_12_gram70_run0 :=
  box27785_12_gram70_run0_eq

def box27785_12_gram70 : Tree 12 := .close 2 0xa487a784
private theorem box27785_12_gram70_checked : box27785_12_gram70.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram66_right = true :=
  Tree.checkToFrom_close_eq box27785_12_gram70_run (by decide +kernel)

def box27785_12_gram66 : Tree 12 := .split 1 0x54a3 4 8 (-67757890848815) box27785_12_gram67 box27785_12_gram70
theorem box27785_12_gram66_checked : box27785_12_gram66.checkToFrom row27785Orientation.signs (fun _ => false) box27785_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27785_12_gram66_run box27785_12_gram66_left_eq box27785_12_gram66_right_eq box27785_12_gram67_checked box27785_12_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
