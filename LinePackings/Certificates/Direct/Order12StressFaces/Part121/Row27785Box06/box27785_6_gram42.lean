module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box06.Bounds

/-! # Gram checks for row 27785 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram10_right.bind (run row27785Orientation.signs 1 0x54a3))).map Grid.toRows)
private def box27785_6_gram42_run0 : Option (Grid 12) := box27785_6_gram42_run0Rows.map Grid.ofRows
private theorem box27785_6_gram42_run0_eq : (box27785_6_gram10_right.bind (run row27785Orientation.signs 1 0x54a3)) = box27785_6_gram42_run0 := by decide +kernel

private theorem box27785_6_gram42_run : box27785_6_gram10_right.bind (run row27785Orientation.signs 1 0x54a3) = box27785_6_gram42_run0 :=
  box27785_6_gram42_run0_eq

private def box27785_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram42_run0 0 0 4 8 (-63729772483864) false).map Grid.toRows)
private def box27785_6_gram42_left : Option (Grid 12) := box27785_6_gram42_leftRows.map Grid.ofRows
private theorem box27785_6_gram42_left_eq : splitChild? row27785Orientation.signs box27785_6_gram42_run0 0 0 4 8 (-63729772483864) false = box27785_6_gram42_left := by decide +kernel

private def box27785_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram42_run0 0 0 4 8 (-63729772483864) true).map Grid.toRows)
private def box27785_6_gram42_right : Option (Grid 12) := box27785_6_gram42_rightRows.map Grid.ofRows
private theorem box27785_6_gram42_right_eq : splitChild? row27785Orientation.signs box27785_6_gram42_run0 0 0 4 8 (-63729772483864) true = box27785_6_gram42_right := by decide +kernel

private def box27785_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram42_left.bind (run row27785Orientation.signs 15 0xb083a19797b4b394b490b0839143904380435341403143b9a784b384b483))).map Grid.toRows)
private def box27785_6_gram43_run0 : Option (Grid 12) := box27785_6_gram43_run0Rows.map Grid.ofRows
private theorem box27785_6_gram43_run0_eq : (box27785_6_gram42_left.bind (run row27785Orientation.signs 15 0xb083a19797b4b394b490b0839143904380435341403143b9a784b384b483)) = box27785_6_gram43_run0 := by decide +kernel

private theorem box27785_6_gram43_run : box27785_6_gram42_left.bind (run row27785Orientation.signs 15 0xb083a19797b4b394b490b0839143904380435341403143b9a784b384b483) = box27785_6_gram43_run0 :=
  box27785_6_gram43_run0_eq

private def box27785_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram43_run0 0 0 4 8 (-85562604682807) false).map Grid.toRows)
private def box27785_6_gram43_left : Option (Grid 12) := box27785_6_gram43_leftRows.map Grid.ofRows
private theorem box27785_6_gram43_left_eq : splitChild? row27785Orientation.signs box27785_6_gram43_run0 0 0 4 8 (-85562604682807) false = box27785_6_gram43_left := by decide +kernel

private def box27785_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram43_run0 0 0 4 8 (-85562604682807) true).map Grid.toRows)
private def box27785_6_gram43_right : Option (Grid 12) := box27785_6_gram43_rightRows.map Grid.ofRows
private theorem box27785_6_gram43_right_eq : splitChild? row27785Orientation.signs box27785_6_gram43_run0 0 0 4 8 (-85562604682807) true = box27785_6_gram43_right := by decide +kernel

private def box27785_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram43_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_6_gram44_run0 : Option (Grid 12) := box27785_6_gram44_run0Rows.map Grid.ofRows
private theorem box27785_6_gram44_run0_eq : (box27785_6_gram43_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_6_gram44_run0 := by decide +kernel

private theorem box27785_6_gram44_run : box27785_6_gram43_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_6_gram44_run0 :=
  box27785_6_gram44_run0_eq

def box27785_6_gram44 : Tree 12 := .close 1 0x8043
private theorem box27785_6_gram44_checked : box27785_6_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box27785_6_gram44_run (by decide +kernel)

private def box27785_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram43_right.bind (run row27785Orientation.signs 12 0x75a3a273a3b875a4ba84ba74a287b394a7847384a184b490))).map Grid.toRows)
private def box27785_6_gram45_run0 : Option (Grid 12) := box27785_6_gram45_run0Rows.map Grid.ofRows
private theorem box27785_6_gram45_run0_eq : (box27785_6_gram43_right.bind (run row27785Orientation.signs 12 0x75a3a273a3b875a4ba84ba74a287b394a7847384a184b490)) = box27785_6_gram45_run0 := by decide +kernel

private theorem box27785_6_gram45_run : box27785_6_gram43_right.bind (run row27785Orientation.signs 12 0x75a3a273a3b875a4ba84ba74a287b394a7847384a184b490) = box27785_6_gram45_run0 :=
  box27785_6_gram45_run0_eq

private def box27785_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram45_run0 0 0 3 4 (140853350540835) false).map Grid.toRows)
private def box27785_6_gram45_left : Option (Grid 12) := box27785_6_gram45_leftRows.map Grid.ofRows
private theorem box27785_6_gram45_left_eq : splitChild? row27785Orientation.signs box27785_6_gram45_run0 0 0 3 4 (140853350540835) false = box27785_6_gram45_left := by decide +kernel

private def box27785_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_6_gram45_run0 0 0 3 4 (140853350540835) true).map Grid.toRows)
private def box27785_6_gram45_right : Option (Grid 12) := box27785_6_gram45_rightRows.map Grid.ofRows
private theorem box27785_6_gram45_right_eq : splitChild? row27785Orientation.signs box27785_6_gram45_run0 0 0 3 4 (140853350540835) true = box27785_6_gram45_right := by decide +kernel

private def box27785_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram45_left.bind (run row27785Orientation.signs 32 0xb26552a3b273a273a25353a2b562a3527352b571b27132a02130a3b8b7a852b6b265b39475a352a3b193a273a2537532b571b27132a0b490ba402130a3b8b7a852b6b394719452a3b193a273a253b0437532b571b27132a0b490ba402130a3b8b7a852b697b4b39475a352a3b193a273a253b043b57132a0ba90b490a3b8b7a852b6b394b19475a3a2735273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b08398439143a04390438043a0414031))).map Grid.toRows)
private def box27785_6_gram46_run0 : Option (Grid 12) := box27785_6_gram46_run0Rows.map Grid.ofRows
private theorem box27785_6_gram46_run0_eq : (box27785_6_gram45_left.bind (run row27785Orientation.signs 32 0xb26552a3b273a273a25353a2b562a3527352b571b27132a02130a3b8b7a852b6b265b39475a352a3b193a273a2537532b571b27132a0b490ba402130a3b8b7a852b6b394719452a3b193a273a253b0437532b571b27132a0b490ba402130a3b8b7a852b697b4b39475a352a3b193a273a253b043b57132a0ba90b490a3b8b7a852b6b394b19475a3a2735273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b08398439143a04390438043a0414031)) = box27785_6_gram46_run0 := by decide +kernel

private def box27785_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram46_run0.bind (run row27785Orientation.signs 32 0xb26552a3b273a273a25353a2b562a3527352b571b27132a02130a3b8b7a852b6b265b39475a352a3b193a273a2537532b571b27132a0b490ba402130a3b8b7a852b6b394719452a3b193a273a253b0437532b571b27132a0b490ba402130a3b8b7a852b697b4b39475a352a3b193a273a253b043b57132a0ba90))).map Grid.toRows)
private def box27785_6_gram46_run32 : Option (Grid 12) := box27785_6_gram46_run32Rows.map Grid.ofRows
private theorem box27785_6_gram46_run32_eq : (box27785_6_gram46_run0.bind (run row27785Orientation.signs 32 0xb26552a3b273a273a25353a2b562a3527352b571b27132a02130a3b8b7a852b6b265b39475a352a3b193a273a2537532b571b27132a0b490ba402130a3b8b7a852b6b394719452a3b193a273a253b0437532b571b27132a0b490ba402130a3b8b7a852b697b4b39475a352a3b193a273a253b043b57132a0ba90)) = box27785_6_gram46_run32 := by decide +kernel

private def box27785_6_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram46_run32.bind (run row27785Orientation.signs 29 0xb26552a3b273a273a25353a2b562a3527352b571b27132a02130a3b8b7a852b6b265b39475a352a3b193a273a2537532b571b27132a0b490ba40))).map Grid.toRows)
private def box27785_6_gram46_run64 : Option (Grid 12) := box27785_6_gram46_run64Rows.map Grid.ofRows
private theorem box27785_6_gram46_run64_eq : (box27785_6_gram46_run32.bind (run row27785Orientation.signs 29 0xb26552a3b273a273a25353a2b562a3527352b571b27132a02130a3b8b7a852b6b265b39475a352a3b193a273a2537532b571b27132a0b490ba40)) = box27785_6_gram46_run64 := by decide +kernel

private theorem box27785_6_gram46_run : box27785_6_gram45_left.bind (run row27785Orientation.signs 93 0xb26552a3b273a273a25353a2b562a3527352b571b27132a02130a3b8b7a852b6b265b39475a352a3b193a273a2537532b571b27132a0b490ba402130a3b8b7a852b6b394719452a3b193a273a253b0437532b571b27132a0b490ba402130a3b8b7a852b697b4b39475a352a3b193a273a253b043b57132a0ba90b490a3b8b7a852b6b394b19475a3a2735273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b08398439143a04390438043a0414031) = box27785_6_gram46_run64 :=
  run_from_eq row27785Orientation.signs 32 61 0xb26552a3b273a273a25353a2b562a3527352b571b27132a02130a3b8b7a852b6b265b39475a352a3b193a273a2537532b571b27132a0b490ba402130a3b8b7a852b6b394719452a3b193a273a253b0437532b571b27132a0b490ba402130a3b8b7a852b697b4b39475a352a3b193a273a253b043b57132a0ba90b490a3b8b7a852b6b394b19475a3a2735273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b08398439143a04390438043a0414031 box27785_6_gram46_run0_eq (run_from_eq row27785Orientation.signs 32 29 0xb26552a3b273a273a25353a2b562a3527352b571b27132a02130a3b8b7a852b6b265b39475a352a3b193a273a2537532b571b27132a0b490ba402130a3b8b7a852b6b394719452a3b193a273a253b0437532b571b27132a0b490ba402130a3b8b7a852b697b4b39475a352a3b193a273a253b043b57132a0ba90 box27785_6_gram46_run32_eq (box27785_6_gram46_run64_eq))

def box27785_6_gram46 : Tree 12 := .close 93 0xb26552a3b273a273a25353a2b562a3527352b571b27132a02130a3b8b7a852b6b265b39475a352a3b193a273a2537532b571b27132a0b490ba402130a3b8b7a852b6b394719452a3b193a273a253b0437532b571b27132a0b490ba402130a3b8b7a852b697b4b39475a352a3b193a273a253b043b57132a0ba90b490a3b8b7a852b6b394b19475a3a2735273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b08398439143a04390438043a0414031
private theorem box27785_6_gram46_checked : box27785_6_gram46.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box27785_6_gram46_run (by decide +kernel)

private def box27785_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram45_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_6_gram47_run0 : Option (Grid 12) := box27785_6_gram47_run0Rows.map Grid.ofRows
private theorem box27785_6_gram47_run0_eq : (box27785_6_gram45_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_6_gram47_run0 := by decide +kernel

private theorem box27785_6_gram47_run : box27785_6_gram45_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_6_gram47_run0 :=
  box27785_6_gram47_run0_eq

def box27785_6_gram47 : Tree 12 := .close 1 0x8043
private theorem box27785_6_gram47_checked : box27785_6_gram47.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram47_run (by decide +kernel)

def box27785_6_gram45 : Tree 12 := .split 12 0x75a3a273a3b875a4ba84ba74a287b394a7847384a184b490 3 4 (140853350540835) box27785_6_gram46 box27785_6_gram47
private theorem box27785_6_gram45_checked : box27785_6_gram45.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box27785_6_gram45_run box27785_6_gram45_left_eq box27785_6_gram45_right_eq box27785_6_gram46_checked box27785_6_gram47_checked

def box27785_6_gram43 : Tree 12 := .split 15 0xb083a19797b4b394b490b0839143904380435341403143b9a784b384b483 4 8 (-85562604682807) box27785_6_gram44 box27785_6_gram45
private theorem box27785_6_gram43_checked : box27785_6_gram43.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box27785_6_gram43_run box27785_6_gram43_left_eq box27785_6_gram43_right_eq box27785_6_gram44_checked box27785_6_gram45_checked

private def box27785_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_6_gram42_right.bind (run row27785Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27785_6_gram48_run0 : Option (Grid 12) := box27785_6_gram48_run0Rows.map Grid.ofRows
private theorem box27785_6_gram48_run0_eq : (box27785_6_gram42_right.bind (run row27785Orientation.signs 2 0xa487a784)) = box27785_6_gram48_run0 := by decide +kernel

private theorem box27785_6_gram48_run : box27785_6_gram42_right.bind (run row27785Orientation.signs 2 0xa487a784) = box27785_6_gram48_run0 :=
  box27785_6_gram48_run0_eq

def box27785_6_gram48 : Tree 12 := .close 2 0xa487a784
private theorem box27785_6_gram48_checked : box27785_6_gram48.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box27785_6_gram48_run (by decide +kernel)

def box27785_6_gram42 : Tree 12 := .split 1 0x54a3 4 8 (-63729772483864) box27785_6_gram43 box27785_6_gram48
theorem box27785_6_gram42_checked : box27785_6_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27785_6_gram42_run box27785_6_gram42_left_eq box27785_6_gram42_right_eq box27785_6_gram43_checked box27785_6_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
