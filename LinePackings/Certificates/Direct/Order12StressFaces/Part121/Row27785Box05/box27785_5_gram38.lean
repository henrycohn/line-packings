module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box05.Bounds

/-! # Gram checks for row 27785 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram10_right.bind (run row27785Orientation.signs 1 0x54a3))).map Grid.toRows)
private def box27785_5_gram38_run0 : Option (Grid 12) := box27785_5_gram38_run0Rows.map Grid.ofRows
private theorem box27785_5_gram38_run0_eq : (box27785_5_gram10_right.bind (run row27785Orientation.signs 1 0x54a3)) = box27785_5_gram38_run0 := by decide +kernel

private theorem box27785_5_gram38_run : box27785_5_gram10_right.bind (run row27785Orientation.signs 1 0x54a3) = box27785_5_gram38_run0 :=
  box27785_5_gram38_run0_eq

private def box27785_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram38_run0 0 0 4 8 (-63054691827539) false).map Grid.toRows)
private def box27785_5_gram38_left : Option (Grid 12) := box27785_5_gram38_leftRows.map Grid.ofRows
private theorem box27785_5_gram38_left_eq : splitChild? row27785Orientation.signs box27785_5_gram38_run0 0 0 4 8 (-63054691827539) false = box27785_5_gram38_left := by decide +kernel

private def box27785_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram38_run0 0 0 4 8 (-63054691827539) true).map Grid.toRows)
private def box27785_5_gram38_right : Option (Grid 12) := box27785_5_gram38_rightRows.map Grid.ofRows
private theorem box27785_5_gram38_right_eq : splitChild? row27785Orientation.signs box27785_5_gram38_run0 0 0 4 8 (-63054691827539) true = box27785_5_gram38_right := by decide +kernel

private def box27785_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram38_left.bind (run row27785Orientation.signs 9 0x97b4b490b08380435341403143b9b384b483))).map Grid.toRows)
private def box27785_5_gram39_run0 : Option (Grid 12) := box27785_5_gram39_run0Rows.map Grid.ofRows
private theorem box27785_5_gram39_run0_eq : (box27785_5_gram38_left.bind (run row27785Orientation.signs 9 0x97b4b490b08380435341403143b9b384b483)) = box27785_5_gram39_run0 := by decide +kernel

private theorem box27785_5_gram39_run : box27785_5_gram38_left.bind (run row27785Orientation.signs 9 0x97b4b490b08380435341403143b9b384b483) = box27785_5_gram39_run0 :=
  box27785_5_gram39_run0_eq

private def box27785_5_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram39_run0 0 0 4 8 (-85090260622465) false).map Grid.toRows)
private def box27785_5_gram39_left : Option (Grid 12) := box27785_5_gram39_leftRows.map Grid.ofRows
private theorem box27785_5_gram39_left_eq : splitChild? row27785Orientation.signs box27785_5_gram39_run0 0 0 4 8 (-85090260622465) false = box27785_5_gram39_left := by decide +kernel

private def box27785_5_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram39_run0 0 0 4 8 (-85090260622465) true).map Grid.toRows)
private def box27785_5_gram39_right : Option (Grid 12) := box27785_5_gram39_rightRows.map Grid.ofRows
private theorem box27785_5_gram39_right_eq : splitChild? row27785Orientation.signs box27785_5_gram39_run0 0 0 4 8 (-85090260622465) true = box27785_5_gram39_right := by decide +kernel

private def box27785_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram39_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_5_gram40_run0 : Option (Grid 12) := box27785_5_gram40_run0Rows.map Grid.ofRows
private theorem box27785_5_gram40_run0_eq : (box27785_5_gram39_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_5_gram40_run0 := by decide +kernel

private theorem box27785_5_gram40_run : box27785_5_gram39_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_5_gram40_run0 :=
  box27785_5_gram40_run0_eq

def box27785_5_gram40 : Tree 12 := .close 1 0x8043
private theorem box27785_5_gram40_checked : box27785_5_gram40.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram39_left = true :=
  Tree.checkToFrom_close_eq box27785_5_gram40_run (by decide +kernel)

private def box27785_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram39_right.bind (run row27785Orientation.signs 9 0xba84a184ba74a273a287a18775a4a7847384))).map Grid.toRows)
private def box27785_5_gram41_run0 : Option (Grid 12) := box27785_5_gram41_run0Rows.map Grid.ofRows
private theorem box27785_5_gram41_run0_eq : (box27785_5_gram39_right.bind (run row27785Orientation.signs 9 0xba84a184ba74a273a287a18775a4a7847384)) = box27785_5_gram41_run0 := by decide +kernel

private theorem box27785_5_gram41_run : box27785_5_gram39_right.bind (run row27785Orientation.signs 9 0xba84a184ba74a273a287a18775a4a7847384) = box27785_5_gram41_run0 :=
  box27785_5_gram41_run0_eq

private def box27785_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram41_run0 0 0 3 4 (142361901719957) false).map Grid.toRows)
private def box27785_5_gram41_left : Option (Grid 12) := box27785_5_gram41_leftRows.map Grid.ofRows
private theorem box27785_5_gram41_left_eq : splitChild? row27785Orientation.signs box27785_5_gram41_run0 0 0 3 4 (142361901719957) false = box27785_5_gram41_left := by decide +kernel

private def box27785_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_5_gram41_run0 0 0 3 4 (142361901719957) true).map Grid.toRows)
private def box27785_5_gram41_right : Option (Grid 12) := box27785_5_gram41_rightRows.map Grid.ofRows
private theorem box27785_5_gram41_right_eq : splitChild? row27785Orientation.signs box27785_5_gram41_run0 0 0 3 4 (142361901719957) true = box27785_5_gram41_right := by decide +kernel

private def box27785_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram41_left.bind (run row27785Orientation.signs 32 0xa783a743a352735232a052b652a3a273a253b571b27132a02130a3b8b7a852b675a3b193a273a2537532b571b27132a0ba402130a3b8b7a852b6b39452a3a273a253b0437532b57132a0b490ba40a3b852b6b394719475a352a3b193a273b043b57132a0b490a3b897b4b394b19475a3b083a27332a0b490a3b871a4b39471947384b184a084a1938193b08398439143a04390438043a0414031))).map Grid.toRows)
private def box27785_5_gram42_run0 : Option (Grid 12) := box27785_5_gram42_run0Rows.map Grid.ofRows
private theorem box27785_5_gram42_run0_eq : (box27785_5_gram41_left.bind (run row27785Orientation.signs 32 0xa783a743a352735232a052b652a3a273a253b571b27132a02130a3b8b7a852b675a3b193a273a2537532b571b27132a0ba402130a3b8b7a852b6b39452a3a273a253b0437532b57132a0b490ba40a3b852b6b394719475a352a3b193a273b043b57132a0b490a3b897b4b394b19475a3b083a27332a0b490a3b871a4b39471947384b184a084a1938193b08398439143a04390438043a0414031)) = box27785_5_gram42_run0 := by decide +kernel

private def box27785_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram42_run0.bind (run row27785Orientation.signs 32 0xa783a743a352735232a052b652a3a273a253b571b27132a02130a3b8b7a852b675a3b193a273a2537532b571b27132a0ba402130a3b8b7a852b6b39452a3a273a253b0437532b57132a0b490ba40a3b852b6b394719475a352a3))).map Grid.toRows)
private def box27785_5_gram42_run32 : Option (Grid 12) := box27785_5_gram42_run32Rows.map Grid.ofRows
private theorem box27785_5_gram42_run32_eq : (box27785_5_gram42_run0.bind (run row27785Orientation.signs 32 0xa783a743a352735232a052b652a3a273a253b571b27132a02130a3b8b7a852b675a3b193a273a2537532b571b27132a0ba402130a3b8b7a852b6b39452a3a273a253b0437532b57132a0b490ba40a3b852b6b394719475a352a3)) = box27785_5_gram42_run32 := by decide +kernel

private def box27785_5_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram42_run32.bind (run row27785Orientation.signs 13 0xa783a743a352735232a052b652a3a273a253b571b27132a02130))).map Grid.toRows)
private def box27785_5_gram42_run64 : Option (Grid 12) := box27785_5_gram42_run64Rows.map Grid.ofRows
private theorem box27785_5_gram42_run64_eq : (box27785_5_gram42_run32.bind (run row27785Orientation.signs 13 0xa783a743a352735232a052b652a3a273a253b571b27132a02130)) = box27785_5_gram42_run64 := by decide +kernel

private theorem box27785_5_gram42_run : box27785_5_gram41_left.bind (run row27785Orientation.signs 77 0xa783a743a352735232a052b652a3a273a253b571b27132a02130a3b8b7a852b675a3b193a273a2537532b571b27132a0ba402130a3b8b7a852b6b39452a3a273a253b0437532b57132a0b490ba40a3b852b6b394719475a352a3b193a273b043b57132a0b490a3b897b4b394b19475a3b083a27332a0b490a3b871a4b39471947384b184a084a1938193b08398439143a04390438043a0414031) = box27785_5_gram42_run64 :=
  run_from_eq row27785Orientation.signs 32 45 0xa783a743a352735232a052b652a3a273a253b571b27132a02130a3b8b7a852b675a3b193a273a2537532b571b27132a0ba402130a3b8b7a852b6b39452a3a273a253b0437532b57132a0b490ba40a3b852b6b394719475a352a3b193a273b043b57132a0b490a3b897b4b394b19475a3b083a27332a0b490a3b871a4b39471947384b184a084a1938193b08398439143a04390438043a0414031 box27785_5_gram42_run0_eq (run_from_eq row27785Orientation.signs 32 13 0xa783a743a352735232a052b652a3a273a253b571b27132a02130a3b8b7a852b675a3b193a273a2537532b571b27132a0ba402130a3b8b7a852b6b39452a3a273a253b0437532b57132a0b490ba40a3b852b6b394719475a352a3 box27785_5_gram42_run32_eq (box27785_5_gram42_run64_eq))

def box27785_5_gram42 : Tree 12 := .close 77 0xa783a743a352735232a052b652a3a273a253b571b27132a02130a3b8b7a852b675a3b193a273a2537532b571b27132a0ba402130a3b8b7a852b6b39452a3a273a253b0437532b57132a0b490ba40a3b852b6b394719475a352a3b193a273b043b57132a0b490a3b897b4b394b19475a3b083a27332a0b490a3b871a4b39471947384b184a084a1938193b08398439143a04390438043a0414031
private theorem box27785_5_gram42_checked : box27785_5_gram42.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box27785_5_gram42_run (by decide +kernel)

private def box27785_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram41_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_5_gram43_run0 : Option (Grid 12) := box27785_5_gram43_run0Rows.map Grid.ofRows
private theorem box27785_5_gram43_run0_eq : (box27785_5_gram41_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_5_gram43_run0 := by decide +kernel

private theorem box27785_5_gram43_run : box27785_5_gram41_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_5_gram43_run0 :=
  box27785_5_gram43_run0_eq

def box27785_5_gram43 : Tree 12 := .close 1 0x8043
private theorem box27785_5_gram43_checked : box27785_5_gram43.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box27785_5_gram43_run (by decide +kernel)

def box27785_5_gram41 : Tree 12 := .split 9 0xba84a184ba74a273a287a18775a4a7847384 3 4 (142361901719957) box27785_5_gram42 box27785_5_gram43
private theorem box27785_5_gram41_checked : box27785_5_gram41.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram39_right = true :=
  Tree.checkToFrom_split_eq box27785_5_gram41_run box27785_5_gram41_left_eq box27785_5_gram41_right_eq box27785_5_gram42_checked box27785_5_gram43_checked

def box27785_5_gram39 : Tree 12 := .split 9 0x97b4b490b08380435341403143b9b384b483 4 8 (-85090260622465) box27785_5_gram40 box27785_5_gram41
private theorem box27785_5_gram39_checked : box27785_5_gram39.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram38_left = true :=
  Tree.checkToFrom_split_eq box27785_5_gram39_run box27785_5_gram39_left_eq box27785_5_gram39_right_eq box27785_5_gram40_checked box27785_5_gram41_checked

private def box27785_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_5_gram38_right.bind (run row27785Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27785_5_gram44_run0 : Option (Grid 12) := box27785_5_gram44_run0Rows.map Grid.ofRows
private theorem box27785_5_gram44_run0_eq : (box27785_5_gram38_right.bind (run row27785Orientation.signs 2 0xa487a784)) = box27785_5_gram44_run0 := by decide +kernel

private theorem box27785_5_gram44_run : box27785_5_gram38_right.bind (run row27785Orientation.signs 2 0xa487a784) = box27785_5_gram44_run0 :=
  box27785_5_gram44_run0_eq

def box27785_5_gram44 : Tree 12 := .close 2 0xa487a784
private theorem box27785_5_gram44_checked : box27785_5_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box27785_5_gram44_run (by decide +kernel)

def box27785_5_gram38 : Tree 12 := .split 1 0x54a3 4 8 (-63054691827539) box27785_5_gram39 box27785_5_gram44
theorem box27785_5_gram38_checked : box27785_5_gram38.checkToFrom row27785Orientation.signs (fun _ => false) box27785_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box27785_5_gram38_run box27785_5_gram38_left_eq box27785_5_gram38_right_eq box27785_5_gram39_checked box27785_5_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
