module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box08.Bounds

/-! # Gram checks for row 27785 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram10_right.bind (run row27785Orientation.signs 1 0x54a3))).map Grid.toRows)
private def box27785_8_gram50_run0 : Option (Grid 12) := box27785_8_gram50_run0Rows.map Grid.ofRows
private theorem box27785_8_gram50_run0_eq : (box27785_8_gram10_right.bind (run row27785Orientation.signs 1 0x54a3)) = box27785_8_gram50_run0 := by decide +kernel

private theorem box27785_8_gram50_run : box27785_8_gram10_right.bind (run row27785Orientation.signs 1 0x54a3) = box27785_8_gram50_run0 :=
  box27785_8_gram50_run0_eq

private def box27785_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram50_run0 0 0 4 8 (-65076828040325) false).map Grid.toRows)
private def box27785_8_gram50_left : Option (Grid 12) := box27785_8_gram50_leftRows.map Grid.ofRows
private theorem box27785_8_gram50_left_eq : splitChild? row27785Orientation.signs box27785_8_gram50_run0 0 0 4 8 (-65076828040325) false = box27785_8_gram50_left := by decide +kernel

private def box27785_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram50_run0 0 0 4 8 (-65076828040325) true).map Grid.toRows)
private def box27785_8_gram50_right : Option (Grid 12) := box27785_8_gram50_rightRows.map Grid.ofRows
private theorem box27785_8_gram50_right_eq : splitChild? row27785Orientation.signs box27785_8_gram50_run0 0 0 4 8 (-65076828040325) true = box27785_8_gram50_right := by decide +kernel

private def box27785_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram50_left.bind (run row27785Orientation.signs 14 0xa197b0839143a04390438043403143b997b4b493534143b9a784b384))).map Grid.toRows)
private def box27785_8_gram51_run0 : Option (Grid 12) := box27785_8_gram51_run0Rows.map Grid.ofRows
private theorem box27785_8_gram51_run0_eq : (box27785_8_gram50_left.bind (run row27785Orientation.signs 14 0xa197b0839143a04390438043403143b997b4b493534143b9a784b384)) = box27785_8_gram51_run0 := by decide +kernel

private theorem box27785_8_gram51_run : box27785_8_gram50_left.bind (run row27785Orientation.signs 14 0xa197b0839143a04390438043403143b997b4b493534143b9a784b384) = box27785_8_gram51_run0 :=
  box27785_8_gram51_run0_eq

private def box27785_8_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram51_run0 0 0 4 8 (-86499724861442) false).map Grid.toRows)
private def box27785_8_gram51_left : Option (Grid 12) := box27785_8_gram51_leftRows.map Grid.ofRows
private theorem box27785_8_gram51_left_eq : splitChild? row27785Orientation.signs box27785_8_gram51_run0 0 0 4 8 (-86499724861442) false = box27785_8_gram51_left := by decide +kernel

private def box27785_8_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram51_run0 0 0 4 8 (-86499724861442) true).map Grid.toRows)
private def box27785_8_gram51_right : Option (Grid 12) := box27785_8_gram51_rightRows.map Grid.ofRows
private theorem box27785_8_gram51_right_eq : splitChild? row27785Orientation.signs box27785_8_gram51_run0 0 0 4 8 (-86499724861442) true = box27785_8_gram51_right := by decide +kernel

private def box27785_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram51_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_8_gram52_run0 : Option (Grid 12) := box27785_8_gram52_run0Rows.map Grid.ofRows
private theorem box27785_8_gram52_run0_eq : (box27785_8_gram51_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_8_gram52_run0 := by decide +kernel

private theorem box27785_8_gram52_run : box27785_8_gram51_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_8_gram52_run0 :=
  box27785_8_gram52_run0_eq

def box27785_8_gram52 : Tree 12 := .close 1 0x8043
private theorem box27785_8_gram52_checked : box27785_8_gram52.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram51_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram52_run (by decide +kernel)

private def box27785_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram51_right.bind (run row27785Orientation.signs 26 0xa27332a075a3a27332a0a3b8b7a8b394ba84b490b083a2739043a04143b9a3b8a28797b475a4b394ba84a7847384a184ba74b490))).map Grid.toRows)
private def box27785_8_gram53_run0 : Option (Grid 12) := box27785_8_gram53_run0Rows.map Grid.ofRows
private theorem box27785_8_gram53_run0_eq : (box27785_8_gram51_right.bind (run row27785Orientation.signs 26 0xa27332a075a3a27332a0a3b8b7a8b394ba84b490b083a2739043a04143b9a3b8a28797b475a4b394ba84a7847384a184ba74b490)) = box27785_8_gram53_run0 := by decide +kernel

private theorem box27785_8_gram53_run : box27785_8_gram51_right.bind (run row27785Orientation.signs 26 0xa27332a075a3a27332a0a3b8b7a8b394ba84b490b083a2739043a04143b9a3b8a28797b475a4b394ba84a7847384a184ba74b490) = box27785_8_gram53_run0 :=
  box27785_8_gram53_run0_eq

private def box27785_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram53_run0 0 0 3 4 (138321614458729) false).map Grid.toRows)
private def box27785_8_gram53_left : Option (Grid 12) := box27785_8_gram53_leftRows.map Grid.ofRows
private theorem box27785_8_gram53_left_eq : splitChild? row27785Orientation.signs box27785_8_gram53_run0 0 0 3 4 (138321614458729) false = box27785_8_gram53_left := by decide +kernel

private def box27785_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_8_gram53_run0 0 0 3 4 (138321614458729) true).map Grid.toRows)
private def box27785_8_gram53_right : Option (Grid 12) := box27785_8_gram53_rightRows.map Grid.ofRows
private theorem box27785_8_gram53_right_eq : splitChild? row27785Orientation.signs box27785_8_gram53_run0 0 0 3 4 (138321614458729) true = box27785_8_gram53_right := by decide +kernel

private def box27785_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram53_left.bind (run row27785Orientation.signs 32 0x7251752121b021b752b6b175b265719475a352a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b27697b4b394719452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b697b4b394719452a3b193a273a253b0437532b57132a0ba90b490a3b8b7a852b697b4b394b19475a352a3a273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0))).map Grid.toRows)
private def box27785_8_gram54_run0 : Option (Grid 12) := box27785_8_gram54_run0Rows.map Grid.ofRows
private theorem box27785_8_gram54_run0_eq : (box27785_8_gram53_left.bind (run row27785Orientation.signs 32 0x7251752121b021b752b6b175b265719475a352a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b27697b4b394719452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b697b4b394719452a3b193a273a253b0437532b57132a0ba90b490a3b8b7a852b697b4b394b19475a352a3a273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0)) = box27785_8_gram54_run0 := by decide +kernel

private def box27785_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram54_run0.bind (run row27785Orientation.signs 32 0x7251752121b021b752b6b175b265719475a352a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b27697b4b394719452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b697b4b394719452a3b193a273a253b0437532b57132a0ba90b490a3b8b7a852b6))).map Grid.toRows)
private def box27785_8_gram54_run32 : Option (Grid 12) := box27785_8_gram54_run32Rows.map Grid.ofRows
private theorem box27785_8_gram54_run32_eq : (box27785_8_gram54_run0.bind (run row27785Orientation.signs 32 0x7251752121b021b752b6b175b265719475a352a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b27697b4b394719452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b697b4b394719452a3b193a273a253b0437532b57132a0ba90b490a3b8b7a852b6)) = box27785_8_gram54_run32 := by decide +kernel

private def box27785_8_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram54_run32.bind (run row27785Orientation.signs 26 0x7251752121b021b752b6b175b265719475a352a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b27697b4b394))).map Grid.toRows)
private def box27785_8_gram54_run64 : Option (Grid 12) := box27785_8_gram54_run64Rows.map Grid.ofRows
private theorem box27785_8_gram54_run64_eq : (box27785_8_gram54_run32.bind (run row27785Orientation.signs 26 0x7251752121b021b752b6b175b265719475a352a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b27697b4b394)) = box27785_8_gram54_run64 := by decide +kernel

private theorem box27785_8_gram54_run : box27785_8_gram53_left.bind (run row27785Orientation.signs 90 0x7251752121b021b752b6b175b265719475a352a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b27697b4b394719452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b697b4b394719452a3b193a273a253b0437532b57132a0ba90b490a3b8b7a852b697b4b394b19475a352a3a273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0) = box27785_8_gram54_run64 :=
  run_from_eq row27785Orientation.signs 32 58 0x7251752121b021b752b6b175b265719475a352a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b27697b4b394719452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b697b4b394719452a3b193a273a253b0437532b57132a0ba90b490a3b8b7a852b697b4b394b19475a352a3a273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0 box27785_8_gram54_run0_eq (run_from_eq row27785Orientation.signs 32 26 0x7251752121b021b752b6b175b265719475a352a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b27697b4b394719452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b697b4b394719452a3b193a273a253b0437532b57132a0ba90b490a3b8b7a852b6 box27785_8_gram54_run32_eq (box27785_8_gram54_run64_eq))

def box27785_8_gram54 : Tree 12 := .close 90 0x7251752121b021b752b6b175b265719475a352a3b193a273a253b043b5627532b571b27132a02130a3b8b7a852b6b27697b4b394719452a3b193a273a25376b27532b571b27132a0b490ba402130a3b8b7a852b697b4b394719452a3b193a273a253b0437532b57132a0ba90b490a3b8b7a852b697b4b394b19475a352a3a273b043b57132a0ba90b490a3b871a4b39471947384b184a084b193a1938193b083a27398439143b043a04390438043a041403132a0
private theorem box27785_8_gram54_checked : box27785_8_gram54.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box27785_8_gram54_run (by decide +kernel)

private def box27785_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram53_right.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_8_gram55_run0 : Option (Grid 12) := box27785_8_gram55_run0Rows.map Grid.ofRows
private theorem box27785_8_gram55_run0_eq : (box27785_8_gram53_right.bind (run row27785Orientation.signs 1 0x8043)) = box27785_8_gram55_run0 := by decide +kernel

private theorem box27785_8_gram55_run : box27785_8_gram53_right.bind (run row27785Orientation.signs 1 0x8043) = box27785_8_gram55_run0 :=
  box27785_8_gram55_run0_eq

def box27785_8_gram55 : Tree 12 := .close 1 0x8043
private theorem box27785_8_gram55_checked : box27785_8_gram55.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram55_run (by decide +kernel)

def box27785_8_gram53 : Tree 12 := .split 26 0xa27332a075a3a27332a0a3b8b7a8b394ba84b490b083a2739043a04143b9a3b8a28797b475a4b394ba84a7847384a184ba74b490 3 4 (138321614458729) box27785_8_gram54 box27785_8_gram55
private theorem box27785_8_gram53_checked : box27785_8_gram53.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram51_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram53_run box27785_8_gram53_left_eq box27785_8_gram53_right_eq box27785_8_gram54_checked box27785_8_gram55_checked

def box27785_8_gram51 : Tree 12 := .split 14 0xa197b0839143a04390438043403143b997b4b493534143b9a784b384 4 8 (-86499724861442) box27785_8_gram52 box27785_8_gram53
private theorem box27785_8_gram51_checked : box27785_8_gram51.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram50_left = true :=
  Tree.checkToFrom_split_eq box27785_8_gram51_run box27785_8_gram51_left_eq box27785_8_gram51_right_eq box27785_8_gram52_checked box27785_8_gram53_checked

private def box27785_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_8_gram50_right.bind (run row27785Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27785_8_gram56_run0 : Option (Grid 12) := box27785_8_gram56_run0Rows.map Grid.ofRows
private theorem box27785_8_gram56_run0_eq : (box27785_8_gram50_right.bind (run row27785Orientation.signs 2 0xa487a784)) = box27785_8_gram56_run0 := by decide +kernel

private theorem box27785_8_gram56_run : box27785_8_gram50_right.bind (run row27785Orientation.signs 2 0xa487a784) = box27785_8_gram56_run0 :=
  box27785_8_gram56_run0_eq

def box27785_8_gram56 : Tree 12 := .close 2 0xa487a784
private theorem box27785_8_gram56_checked : box27785_8_gram56.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box27785_8_gram56_run (by decide +kernel)

def box27785_8_gram50 : Tree 12 := .split 1 0x54a3 4 8 (-65076828040325) box27785_8_gram51 box27785_8_gram56
theorem box27785_8_gram50_checked : box27785_8_gram50.checkToFrom row27785Orientation.signs (fun _ => false) box27785_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box27785_8_gram50_run box27785_8_gram50_left_eq box27785_8_gram50_right_eq box27785_8_gram51_checked box27785_8_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
