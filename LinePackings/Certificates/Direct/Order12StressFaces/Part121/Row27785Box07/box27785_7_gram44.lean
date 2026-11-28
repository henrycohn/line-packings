module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box07.Bounds

/-! # Gram checks for row 27785 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram10_right.bind (run row27785Orientation.signs 1 0x54a3))).map Grid.toRows)
private def box27785_7_gram44_run0 : Option (Grid 12) := box27785_7_gram44_run0Rows.map Grid.ofRows
private theorem box27785_7_gram44_run0_eq : (box27785_7_gram10_right.bind (run row27785Orientation.signs 1 0x54a3)) = box27785_7_gram44_run0 := by decide +kernel

private theorem box27785_7_gram44_run : box27785_7_gram10_right.bind (run row27785Orientation.signs 1 0x54a3) = box27785_7_gram44_run0 :=
  box27785_7_gram44_run0_eq

private def box27785_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram44_run0 0 0 4 8 (-64403825300158) false).map Grid.toRows)
private def box27785_7_gram44_left : Option (Grid 12) := box27785_7_gram44_leftRows.map Grid.ofRows
private theorem box27785_7_gram44_left_eq : splitChild? row27785Orientation.signs box27785_7_gram44_run0 0 0 4 8 (-64403825300158) false = box27785_7_gram44_left := by decide +kernel

private def box27785_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram44_run0 0 0 4 8 (-64403825300158) true).map Grid.toRows)
private def box27785_7_gram44_right : Option (Grid 12) := box27785_7_gram44_rightRows.map Grid.ofRows
private theorem box27785_7_gram44_right_eq : splitChild? row27785Orientation.signs box27785_7_gram44_run0 0 0 4 8 (-64403825300158) true = box27785_7_gram44_right := by decide +kernel

private def box27785_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram44_left.bind (run row27785Orientation.signs 19 0xa197b08397b4b394b490b083b394b490b0839143904380435341403143b9a784b384b4834381))).map Grid.toRows)
private def box27785_7_gram45_run0 : Option (Grid 12) := box27785_7_gram45_run0Rows.map Grid.ofRows
private theorem box27785_7_gram45_run0_eq : (box27785_7_gram44_left.bind (run row27785Orientation.signs 19 0xa197b08397b4b394b490b083b394b490b0839143904380435341403143b9a784b384b4834381)) = box27785_7_gram45_run0 := by decide +kernel

private theorem box27785_7_gram45_run : box27785_7_gram44_left.bind (run row27785Orientation.signs 19 0xa197b08397b4b394b490b083b394b490b0839143904380435341403143b9a784b384b4834381) = box27785_7_gram45_run0 :=
  box27785_7_gram45_run0_eq

private def box27785_7_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram45_run0 0 0 4 8 (-86032437213847) false).map Grid.toRows)
private def box27785_7_gram45_left : Option (Grid 12) := box27785_7_gram45_leftRows.map Grid.ofRows
private theorem box27785_7_gram45_left_eq : splitChild? row27785Orientation.signs box27785_7_gram45_run0 0 0 4 8 (-86032437213847) false = box27785_7_gram45_left := by decide +kernel

private def box27785_7_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram45_run0 0 0 4 8 (-86032437213847) true).map Grid.toRows)
private def box27785_7_gram45_right : Option (Grid 12) := box27785_7_gram45_rightRows.map Grid.ofRows
private theorem box27785_7_gram45_right_eq : splitChild? row27785Orientation.signs box27785_7_gram45_run0 0 0 4 8 (-86032437213847) true = box27785_7_gram45_right := by decide +kernel

private def box27785_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram45_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_7_gram46_run0 : Option (Grid 12) := box27785_7_gram46_run0Rows.map Grid.ofRows
private theorem box27785_7_gram46_run0_eq : (box27785_7_gram45_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_7_gram46_run0 := by decide +kernel

private theorem box27785_7_gram46_run : box27785_7_gram45_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_7_gram46_run0 :=
  box27785_7_gram46_run0_eq

def box27785_7_gram46 : Tree 12 := .close 1 0x8043
private theorem box27785_7_gram46_checked : box27785_7_gram46.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram45_left = true :=
  Tree.checkToFrom_close_eq box27785_7_gram46_run (by decide +kernel)

private def box27785_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram45_right.bind (run row27785Orientation.signs 12 0x75a3a273a3b8a28775a4b394ba84a7847384a184ba74b490))).map Grid.toRows)
private def box27785_7_gram47_run0 : Option (Grid 12) := box27785_7_gram47_run0Rows.map Grid.ofRows
private theorem box27785_7_gram47_run0_eq : (box27785_7_gram45_right.bind (run row27785Orientation.signs 12 0x75a3a273a3b8a28775a4b394ba84a7847384a184ba74b490)) = box27785_7_gram47_run0 := by decide +kernel

private theorem box27785_7_gram47_run : box27785_7_gram45_right.bind (run row27785Orientation.signs 12 0x75a3a273a3b8a28775a4b394ba84a7847384a184ba74b490) = box27785_7_gram47_run0 :=
  box27785_7_gram47_run0_eq

private def box27785_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram47_run0 0 0 3 4 (139481846117955) false).map Grid.toRows)
private def box27785_7_gram47_left : Option (Grid 12) := box27785_7_gram47_leftRows.map Grid.ofRows
private theorem box27785_7_gram47_left_eq : splitChild? row27785Orientation.signs box27785_7_gram47_run0 0 0 3 4 (139481846117955) false = box27785_7_gram47_left := by decide +kernel

private def box27785_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_7_gram47_run0 0 0 3 4 (139481846117955) true).map Grid.toRows)
private def box27785_7_gram47_right : Option (Grid 12) := box27785_7_gram47_rightRows.map Grid.ofRows
private theorem box27785_7_gram47_right_eq : splitChild? row27785Orientation.signs box27785_7_gram47_run0 0 0 3 4 (139481846117955) true = box27785_7_gram47_right := by decide +kernel

private def box27785_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram47_left.bind (run row27785Orientation.signs 32 0x7152753221b752b6b265719475a352a3b193a273b562b571b27132a02130a3b8b7a852b6b27697b4b39452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b6b394719475a352a3b193a273a253b043b57132a0ba90b490a3b8b7a852b697b4b394b19475a3a2735273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b08398439143b043a04390438043a0414031))).map Grid.toRows)
private def box27785_7_gram48_run0 : Option (Grid 12) := box27785_7_gram48_run0Rows.map Grid.ofRows
private theorem box27785_7_gram48_run0_eq : (box27785_7_gram47_left.bind (run row27785Orientation.signs 32 0x7152753221b752b6b265719475a352a3b193a273b562b571b27132a02130a3b8b7a852b6b27697b4b39452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b6b394719475a352a3b193a273a253b043b57132a0ba90b490a3b8b7a852b697b4b394b19475a3a2735273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b08398439143b043a04390438043a0414031)) = box27785_7_gram48_run0 := by decide +kernel

private def box27785_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram48_run0.bind (run row27785Orientation.signs 32 0x7152753221b752b6b265719475a352a3b193a273b562b571b27132a02130a3b8b7a852b6b27697b4b39452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b6b394719475a352a3b193a273a253b043b57132a0ba90b490a3b8))).map Grid.toRows)
private def box27785_7_gram48_run32 : Option (Grid 12) := box27785_7_gram48_run32Rows.map Grid.ofRows
private theorem box27785_7_gram48_run32_eq : (box27785_7_gram48_run0.bind (run row27785Orientation.signs 32 0x7152753221b752b6b265719475a352a3b193a273b562b571b27132a02130a3b8b7a852b6b27697b4b39452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b6b394719475a352a3b193a273a253b043b57132a0ba90b490a3b8)) = box27785_7_gram48_run32 := by decide +kernel

private def box27785_7_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram48_run32.bind (run row27785Orientation.signs 17 0x7152753221b752b6b265719475a352a3b193a273b562b571b27132a02130a3b8b7a8))).map Grid.toRows)
private def box27785_7_gram48_run64 : Option (Grid 12) := box27785_7_gram48_run64Rows.map Grid.ofRows
private theorem box27785_7_gram48_run64_eq : (box27785_7_gram48_run32.bind (run row27785Orientation.signs 17 0x7152753221b752b6b265719475a352a3b193a273b562b571b27132a02130a3b8b7a8)) = box27785_7_gram48_run64 := by decide +kernel

private theorem box27785_7_gram48_run : box27785_7_gram47_left.bind (run row27785Orientation.signs 81 0x7152753221b752b6b265719475a352a3b193a273b562b571b27132a02130a3b8b7a852b6b27697b4b39452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b6b394719475a352a3b193a273a253b043b57132a0ba90b490a3b8b7a852b697b4b394b19475a3a2735273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b08398439143b043a04390438043a0414031) = box27785_7_gram48_run64 :=
  run_from_eq row27785Orientation.signs 32 49 0x7152753221b752b6b265719475a352a3b193a273b562b571b27132a02130a3b8b7a852b6b27697b4b39452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b6b394719475a352a3b193a273a253b043b57132a0ba90b490a3b8b7a852b697b4b394b19475a3a2735273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b08398439143b043a04390438043a0414031 box27785_7_gram48_run0_eq (run_from_eq row27785Orientation.signs 32 17 0x7152753221b752b6b265719475a352a3b193a273b562b571b27132a02130a3b8b7a852b6b27697b4b39452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b6b394719475a352a3b193a273a253b043b57132a0ba90b490a3b8 box27785_7_gram48_run32_eq (box27785_7_gram48_run64_eq))

def box27785_7_gram48 : Tree 12 := .close 81 0x7152753221b752b6b265719475a352a3b193a273b562b571b27132a02130a3b8b7a852b6b27697b4b39452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b6b394719475a352a3b193a273a253b043b57132a0ba90b490a3b8b7a852b697b4b394b19475a3a2735273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b08398439143b043a04390438043a0414031
private theorem box27785_7_gram48_checked : box27785_7_gram48.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram47_left = true :=
  Tree.checkToFrom_close_eq box27785_7_gram48_run (by decide +kernel)

private def box27785_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram47_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_7_gram49_run0 : Option (Grid 12) := box27785_7_gram49_run0Rows.map Grid.ofRows
private theorem box27785_7_gram49_run0_eq : (box27785_7_gram47_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_7_gram49_run0 := by decide +kernel

private theorem box27785_7_gram49_run : box27785_7_gram47_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_7_gram49_run0 :=
  box27785_7_gram49_run0_eq

def box27785_7_gram49 : Tree 12 := .close 1 0x8043
private theorem box27785_7_gram49_checked : box27785_7_gram49.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram49_run (by decide +kernel)

def box27785_7_gram47 : Tree 12 := .split 12 0x75a3a273a3b8a28775a4b394ba84a7847384a184ba74b490 3 4 (139481846117955) box27785_7_gram48 box27785_7_gram49
private theorem box27785_7_gram47_checked : box27785_7_gram47.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram45_right = true :=
  Tree.checkToFrom_split_eq box27785_7_gram47_run box27785_7_gram47_left_eq box27785_7_gram47_right_eq box27785_7_gram48_checked box27785_7_gram49_checked

def box27785_7_gram45 : Tree 12 := .split 19 0xa197b08397b4b394b490b083b394b490b0839143904380435341403143b9a784b384b4834381 4 8 (-86032437213847) box27785_7_gram46 box27785_7_gram47
private theorem box27785_7_gram45_checked : box27785_7_gram45.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram44_left = true :=
  Tree.checkToFrom_split_eq box27785_7_gram45_run box27785_7_gram45_left_eq box27785_7_gram45_right_eq box27785_7_gram46_checked box27785_7_gram47_checked

private def box27785_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_7_gram44_right.bind (run row27785Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27785_7_gram50_run0 : Option (Grid 12) := box27785_7_gram50_run0Rows.map Grid.ofRows
private theorem box27785_7_gram50_run0_eq : (box27785_7_gram44_right.bind (run row27785Orientation.signs 2 0xa487a784)) = box27785_7_gram50_run0 := by decide +kernel

private theorem box27785_7_gram50_run : box27785_7_gram44_right.bind (run row27785Orientation.signs 2 0xa487a784) = box27785_7_gram50_run0 :=
  box27785_7_gram50_run0_eq

def box27785_7_gram50 : Tree 12 := .close 2 0xa487a784
private theorem box27785_7_gram50_checked : box27785_7_gram50.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box27785_7_gram50_run (by decide +kernel)

def box27785_7_gram44 : Tree 12 := .split 1 0x54a3 4 8 (-64403825300158) box27785_7_gram45 box27785_7_gram50
theorem box27785_7_gram44_checked : box27785_7_gram44.checkToFrom row27785Orientation.signs (fun _ => false) box27785_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box27785_7_gram44_run box27785_7_gram44_left_eq box27785_7_gram44_right_eq box27785_7_gram45_checked box27785_7_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
