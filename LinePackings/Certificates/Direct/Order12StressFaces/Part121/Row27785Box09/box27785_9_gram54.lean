module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box09.Bounds

/-! # Gram checks for row 27785 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram10_right.bind (run row27785Orientation.signs 2 0x54a3a743))).map Grid.toRows)
private def box27785_9_gram54_run0 : Option (Grid 12) := box27785_9_gram54_run0Rows.map Grid.ofRows
private theorem box27785_9_gram54_run0_eq : (box27785_9_gram10_right.bind (run row27785Orientation.signs 2 0x54a3a743)) = box27785_9_gram54_run0 := by decide +kernel

private theorem box27785_9_gram54_run : box27785_9_gram10_right.bind (run row27785Orientation.signs 2 0x54a3a743) = box27785_9_gram54_run0 :=
  box27785_9_gram54_run0_eq

private def box27785_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram54_run0 0 0 4 8 (-65748758391876) false).map Grid.toRows)
private def box27785_9_gram54_left : Option (Grid 12) := box27785_9_gram54_leftRows.map Grid.ofRows
private theorem box27785_9_gram54_left_eq : splitChild? row27785Orientation.signs box27785_9_gram54_run0 0 0 4 8 (-65748758391876) false = box27785_9_gram54_left := by decide +kernel

private def box27785_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram54_run0 0 0 4 8 (-65748758391876) true).map Grid.toRows)
private def box27785_9_gram54_right : Option (Grid 12) := box27785_9_gram54_rightRows.map Grid.ofRows
private theorem box27785_9_gram54_right_eq : splitChild? row27785Orientation.signs box27785_9_gram54_run0 0 0 4 8 (-65748758391876) true = box27785_9_gram54_right := by decide +kernel

private def box27785_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram54_left.bind (run row27785Orientation.signs 11 0xa19797b4b493b083914380435341403143b9b384b483))).map Grid.toRows)
private def box27785_9_gram55_run0 : Option (Grid 12) := box27785_9_gram55_run0Rows.map Grid.ofRows
private theorem box27785_9_gram55_run0_eq : (box27785_9_gram54_left.bind (run row27785Orientation.signs 11 0xa19797b4b493b083914380435341403143b9b384b483)) = box27785_9_gram55_run0 := by decide +kernel

private theorem box27785_9_gram55_run : box27785_9_gram54_left.bind (run row27785Orientation.signs 11 0xa19797b4b493b083914380435341403143b9b384b483) = box27785_9_gram55_run0 :=
  box27785_9_gram55_run0_eq

private def box27785_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram55_run0 0 0 4 8 (-86964434156857) false).map Grid.toRows)
private def box27785_9_gram55_left : Option (Grid 12) := box27785_9_gram55_leftRows.map Grid.ofRows
private theorem box27785_9_gram55_left_eq : splitChild? row27785Orientation.signs box27785_9_gram55_run0 0 0 4 8 (-86964434156857) false = box27785_9_gram55_left := by decide +kernel

private def box27785_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram55_run0 0 0 4 8 (-86964434156857) true).map Grid.toRows)
private def box27785_9_gram55_right : Option (Grid 12) := box27785_9_gram55_rightRows.map Grid.ofRows
private theorem box27785_9_gram55_right_eq : splitChild? row27785Orientation.signs box27785_9_gram55_run0 0 0 4 8 (-86964434156857) true = box27785_9_gram55_right := by decide +kernel

private def box27785_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram55_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_9_gram56_run0 : Option (Grid 12) := box27785_9_gram56_run0Rows.map Grid.ofRows
private theorem box27785_9_gram56_run0_eq : (box27785_9_gram55_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_9_gram56_run0 := by decide +kernel

private theorem box27785_9_gram56_run : box27785_9_gram55_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_9_gram56_run0 :=
  box27785_9_gram56_run0_eq

def box27785_9_gram56 : Tree 12 := .close 1 0x8043
private theorem box27785_9_gram56_checked : box27785_9_gram56.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram56_run (by decide +kernel)

private def box27785_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram55_right.bind (run row27785Orientation.signs 31 0xa273b39432a0b49075a3b083a273904332a043b9a3b8b7a8b394ba84b490b083a273a04390438043a041403143b9a28775a4b394a7847384a184ba74b490))).map Grid.toRows)
private def box27785_9_gram57_run0 : Option (Grid 12) := box27785_9_gram57_run0Rows.map Grid.ofRows
private theorem box27785_9_gram57_run0_eq : (box27785_9_gram55_right.bind (run row27785Orientation.signs 31 0xa273b39432a0b49075a3b083a273904332a043b9a3b8b7a8b394ba84b490b083a273a04390438043a041403143b9a28775a4b394a7847384a184ba74b490)) = box27785_9_gram57_run0 := by decide +kernel

private theorem box27785_9_gram57_run : box27785_9_gram55_right.bind (run row27785Orientation.signs 31 0xa273b39432a0b49075a3b083a273904332a043b9a3b8b7a8b394ba84b490b083a273a04390438043a041403143b9a28775a4b394a7847384a184ba74b490) = box27785_9_gram57_run0 :=
  box27785_9_gram57_run0_eq

private def box27785_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram57_run0 0 0 3 4 (137262320103174) false).map Grid.toRows)
private def box27785_9_gram57_left : Option (Grid 12) := box27785_9_gram57_leftRows.map Grid.ofRows
private theorem box27785_9_gram57_left_eq : splitChild? row27785Orientation.signs box27785_9_gram57_run0 0 0 3 4 (137262320103174) false = box27785_9_gram57_left := by decide +kernel

private def box27785_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_9_gram57_run0 0 0 3 4 (137262320103174) true).map Grid.toRows)
private def box27785_9_gram57_right : Option (Grid 12) := box27785_9_gram57_rightRows.map Grid.ofRows
private theorem box27785_9_gram57_right_eq : splitChild? row27785Orientation.signs box27785_9_gram57_run0 0 0 3 4 (137262320103174) true = box27785_9_gram57_right := by decide +kernel

private def box27785_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram57_left.bind (run row27785Orientation.signs 32 0xb275b26575a3b273b56273527532b781b571b27132a02130a3b8b7a852b6b265b39475a352a3b193b273a273a2537532b57132a0b490ba40a3b8b7a852b6b3947194b193b273a273a253b0437532b57132a0ba90b490a3b8b7a852b697b4b39475a352a3a273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0))).map Grid.toRows)
private def box27785_9_gram58_run0 : Option (Grid 12) := box27785_9_gram58_run0Rows.map Grid.ofRows
private theorem box27785_9_gram58_run0_eq : (box27785_9_gram57_left.bind (run row27785Orientation.signs 32 0xb275b26575a3b273b56273527532b781b571b27132a02130a3b8b7a852b6b265b39475a352a3b193b273a273a2537532b57132a0b490ba40a3b8b7a852b6b3947194b193b273a273a253b0437532b57132a0ba90b490a3b8b7a852b697b4b39475a352a3a273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0)) = box27785_9_gram58_run0 := by decide +kernel

private def box27785_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram58_run0.bind (run row27785Orientation.signs 32 0xb275b26575a3b273b56273527532b781b571b27132a02130a3b8b7a852b6b265b39475a352a3b193b273a273a2537532b57132a0b490ba40a3b8b7a852b6b3947194b193b273a273a253b0437532b57132a0ba90b490a3b8b7a8))).map Grid.toRows)
private def box27785_9_gram58_run32 : Option (Grid 12) := box27785_9_gram58_run32Rows.map Grid.ofRows
private theorem box27785_9_gram58_run32_eq : (box27785_9_gram58_run0.bind (run row27785Orientation.signs 32 0xb275b26575a3b273b56273527532b781b571b27132a02130a3b8b7a852b6b265b39475a352a3b193b273a273a2537532b57132a0b490ba40a3b8b7a852b6b3947194b193b273a273a253b0437532b57132a0ba90b490a3b8b7a8)) = box27785_9_gram58_run32 := by decide +kernel

private def box27785_9_gram58_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram58_run32.bind (run row27785Orientation.signs 13 0xb275b26575a3b273b56273527532b781b571b27132a02130a3b8))).map Grid.toRows)
private def box27785_9_gram58_run64 : Option (Grid 12) := box27785_9_gram58_run64Rows.map Grid.ofRows
private theorem box27785_9_gram58_run64_eq : (box27785_9_gram58_run32.bind (run row27785Orientation.signs 13 0xb275b26575a3b273b56273527532b781b571b27132a02130a3b8)) = box27785_9_gram58_run64 := by decide +kernel

private theorem box27785_9_gram58_run : box27785_9_gram57_left.bind (run row27785Orientation.signs 77 0xb275b26575a3b273b56273527532b781b571b27132a02130a3b8b7a852b6b265b39475a352a3b193b273a273a2537532b57132a0b490ba40a3b8b7a852b6b3947194b193b273a273a253b0437532b57132a0ba90b490a3b8b7a852b697b4b39475a352a3a273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0) = box27785_9_gram58_run64 :=
  run_from_eq row27785Orientation.signs 32 45 0xb275b26575a3b273b56273527532b781b571b27132a02130a3b8b7a852b6b265b39475a352a3b193b273a273a2537532b57132a0b490ba40a3b8b7a852b6b3947194b193b273a273a253b0437532b57132a0ba90b490a3b8b7a852b697b4b39475a352a3a273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0 box27785_9_gram58_run0_eq (run_from_eq row27785Orientation.signs 32 13 0xb275b26575a3b273b56273527532b781b571b27132a02130a3b8b7a852b6b265b39475a352a3b193b273a273a2537532b57132a0b490ba40a3b8b7a852b6b3947194b193b273a273a253b0437532b57132a0ba90b490a3b8b7a8 box27785_9_gram58_run32_eq (box27785_9_gram58_run64_eq))

def box27785_9_gram58 : Tree 12 := .close 77 0xb275b26575a3b273b56273527532b781b571b27132a02130a3b8b7a852b6b265b39475a352a3b193b273a273a2537532b57132a0b490ba40a3b8b7a852b6b3947194b193b273a273a253b0437532b57132a0ba90b490a3b8b7a852b697b4b39475a352a3a273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0
private theorem box27785_9_gram58_checked : box27785_9_gram58.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box27785_9_gram58_run (by decide +kernel)

private def box27785_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram57_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_9_gram59_run0 : Option (Grid 12) := box27785_9_gram59_run0Rows.map Grid.ofRows
private theorem box27785_9_gram59_run0_eq : (box27785_9_gram57_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_9_gram59_run0 := by decide +kernel

private theorem box27785_9_gram59_run : box27785_9_gram57_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_9_gram59_run0 :=
  box27785_9_gram59_run0_eq

def box27785_9_gram59 : Tree 12 := .close 1 0x8043
private theorem box27785_9_gram59_checked : box27785_9_gram59.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram59_run (by decide +kernel)

def box27785_9_gram57 : Tree 12 := .split 31 0xa273b39432a0b49075a3b083a273904332a043b9a3b8b7a8b394ba84b490b083a273a04390438043a041403143b9a28775a4b394a7847384a184ba74b490 3 4 (137262320103174) box27785_9_gram58 box27785_9_gram59
private theorem box27785_9_gram57_checked : box27785_9_gram57.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram57_run box27785_9_gram57_left_eq box27785_9_gram57_right_eq box27785_9_gram58_checked box27785_9_gram59_checked

def box27785_9_gram55 : Tree 12 := .split 11 0xa19797b4b493b083914380435341403143b9b384b483 4 8 (-86964434156857) box27785_9_gram56 box27785_9_gram57
private theorem box27785_9_gram55_checked : box27785_9_gram55.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box27785_9_gram55_run box27785_9_gram55_left_eq box27785_9_gram55_right_eq box27785_9_gram56_checked box27785_9_gram57_checked

private def box27785_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_9_gram54_right.bind (run row27785Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27785_9_gram60_run0 : Option (Grid 12) := box27785_9_gram60_run0Rows.map Grid.ofRows
private theorem box27785_9_gram60_run0_eq : (box27785_9_gram54_right.bind (run row27785Orientation.signs 2 0xa487a784)) = box27785_9_gram60_run0 := by decide +kernel

private theorem box27785_9_gram60_run : box27785_9_gram54_right.bind (run row27785Orientation.signs 2 0xa487a784) = box27785_9_gram60_run0 :=
  box27785_9_gram60_run0_eq

def box27785_9_gram60 : Tree 12 := .close 2 0xa487a784
private theorem box27785_9_gram60_checked : box27785_9_gram60.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box27785_9_gram60_run (by decide +kernel)

def box27785_9_gram54 : Tree 12 := .split 2 0x54a3a743 4 8 (-65748758391876) box27785_9_gram55 box27785_9_gram60
theorem box27785_9_gram54_checked : box27785_9_gram54.checkToFrom row27785Orientation.signs (fun _ => false) box27785_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27785_9_gram54_run box27785_9_gram54_left_eq box27785_9_gram54_right_eq box27785_9_gram55_checked box27785_9_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
