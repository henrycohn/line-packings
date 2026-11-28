module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box15.Bounds

/-! # Gram checks for row 27516 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27516_15_gram51_run : box27516_15_gram19_right.bind (run row27516Orientation.signs 0 0x0) = box27516_15_gram19_right :=
  run_from_zero row27516Orientation.signs 0 box27516_15_gram19_right

private def box27516_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram19_right 0 0 1 9 (93695463457501) false).map Grid.toRows)
private def box27516_15_gram51_left : Option (Grid 12) := box27516_15_gram51_leftRows.map Grid.ofRows
private theorem box27516_15_gram51_left_eq : splitChild? row27516Orientation.signs box27516_15_gram19_right 0 0 1 9 (93695463457501) false = box27516_15_gram51_left := by decide +kernel

private def box27516_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram19_right 0 0 1 9 (93695463457501) true).map Grid.toRows)
private def box27516_15_gram51_right : Option (Grid 12) := box27516_15_gram51_rightRows.map Grid.ofRows
private theorem box27516_15_gram51_right_eq : splitChild? row27516Orientation.signs box27516_15_gram19_right 0 0 1 9 (93695463457501) true = box27516_15_gram51_right := by decide +kernel

private def box27516_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram51_left.bind (run row27516Orientation.signs 18 0x651061956591659096506510609450616051403196506510609443915091409196419041))).map Grid.toRows)
private def box27516_15_gram52_run0 : Option (Grid 12) := box27516_15_gram52_run0Rows.map Grid.ofRows
private theorem box27516_15_gram52_run0_eq : (box27516_15_gram51_left.bind (run row27516Orientation.signs 18 0x651061956591659096506510609450616051403196506510609443915091409196419041)) = box27516_15_gram52_run0 := by decide +kernel

private theorem box27516_15_gram52_run : box27516_15_gram51_left.bind (run row27516Orientation.signs 18 0x651061956591659096506510609450616051403196506510609443915091409196419041) = box27516_15_gram52_run0 :=
  box27516_15_gram52_run0_eq

def box27516_15_gram52 : Tree 12 := .close 18 0x651061956591659096506510609450616051403196506510609443915091409196419041
private theorem box27516_15_gram52_checked : box27516_15_gram52.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box27516_15_gram52_run (by decide +kernel)

private def box27516_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram51_right.bind (run row27516Orientation.signs 7 0x403170946094819396b143919031))).map Grid.toRows)
private def box27516_15_gram53_run0 : Option (Grid 12) := box27516_15_gram53_run0Rows.map Grid.ofRows
private theorem box27516_15_gram53_run0_eq : (box27516_15_gram51_right.bind (run row27516Orientation.signs 7 0x403170946094819396b143919031)) = box27516_15_gram53_run0 := by decide +kernel

private theorem box27516_15_gram53_run : box27516_15_gram51_right.bind (run row27516Orientation.signs 7 0x403170946094819396b143919031) = box27516_15_gram53_run0 :=
  box27516_15_gram53_run0_eq

private def box27516_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram53_run0 0 0 5 9 (-48642777247030) false).map Grid.toRows)
private def box27516_15_gram53_left : Option (Grid 12) := box27516_15_gram53_leftRows.map Grid.ofRows
private theorem box27516_15_gram53_left_eq : splitChild? row27516Orientation.signs box27516_15_gram53_run0 0 0 5 9 (-48642777247030) false = box27516_15_gram53_left := by decide +kernel

private def box27516_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram53_run0 0 0 5 9 (-48642777247030) true).map Grid.toRows)
private def box27516_15_gram53_right : Option (Grid 12) := box27516_15_gram53_rightRows.map Grid.ofRows
private theorem box27516_15_gram53_right_eq : splitChild? row27516Orientation.signs box27516_15_gram53_run0 0 0 5 9 (-48642777247030) true = box27516_15_gram53_right := by decide +kernel

private theorem box27516_15_gram54_run : box27516_15_gram53_left.bind (run row27516Orientation.signs 0 0x0) = box27516_15_gram53_left :=
  run_from_zero row27516Orientation.signs 0 box27516_15_gram53_left

private def box27516_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram53_left 0 0 1 9 (111548204751174) false).map Grid.toRows)
private def box27516_15_gram54_left : Option (Grid 12) := box27516_15_gram54_leftRows.map Grid.ofRows
private theorem box27516_15_gram54_left_eq : splitChild? row27516Orientation.signs box27516_15_gram53_left 0 0 1 9 (111548204751174) false = box27516_15_gram54_left := by decide +kernel

private def box27516_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram53_left 0 0 1 9 (111548204751174) true).map Grid.toRows)
private def box27516_15_gram54_right : Option (Grid 12) := box27516_15_gram54_rightRows.map Grid.ofRows
private theorem box27516_15_gram54_right_eq : splitChild? row27516Orientation.signs box27516_15_gram53_left 0 0 1 9 (111548204751174) true = box27516_15_gram54_right := by decide +kernel

private def box27516_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram54_left.bind (run row27516Orientation.signs 32 0x90757062769175907190975075a887a585937062506187418541534175907190764075a861946094965485937062769185915491874185415341403154907190719460948193706276918491549143915091409190317190))).map Grid.toRows)
private def box27516_15_gram55_run0 : Option (Grid 12) := box27516_15_gram55_run0Rows.map Grid.ofRows
private theorem box27516_15_gram55_run0_eq : (box27516_15_gram54_left.bind (run row27516Orientation.signs 32 0x90757062769175907190975075a887a585937062506187418541534175907190764075a861946094965485937062769185915491874185415341403154907190719460948193706276918491549143915091409190317190)) = box27516_15_gram55_run0 := by decide +kernel

private def box27516_15_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram55_run0.bind (run row27516Orientation.signs 12 0x90757062769175907190975075a887a58593706250618741))).map Grid.toRows)
private def box27516_15_gram55_run32 : Option (Grid 12) := box27516_15_gram55_run32Rows.map Grid.ofRows
private theorem box27516_15_gram55_run32_eq : (box27516_15_gram55_run0.bind (run row27516Orientation.signs 12 0x90757062769175907190975075a887a58593706250618741)) = box27516_15_gram55_run32 := by decide +kernel

private theorem box27516_15_gram55_run : box27516_15_gram54_left.bind (run row27516Orientation.signs 44 0x90757062769175907190975075a887a585937062506187418541534175907190764075a861946094965485937062769185915491874185415341403154907190719460948193706276918491549143915091409190317190) = box27516_15_gram55_run32 :=
  run_from_eq row27516Orientation.signs 32 12 0x90757062769175907190975075a887a585937062506187418541534175907190764075a861946094965485937062769185915491874185415341403154907190719460948193706276918491549143915091409190317190 box27516_15_gram55_run0_eq (box27516_15_gram55_run32_eq)

def box27516_15_gram55 : Tree 12 := .close 44 0x90757062769175907190975075a887a585937062506187418541534175907190764075a861946094965485937062769185915491874185415341403154907190719460948193706276918491549143915091409190317190
private theorem box27516_15_gram55_checked : box27516_15_gram55.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box27516_15_gram55_run (by decide +kernel)

private def box27516_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram54_right.bind (run row27516Orientation.signs 32 0x6192913292619631923163212130321032616321213032103261216063106021219092b66394b2619641923121609230612032106094964160212160612060944031b19596b143919031))).map Grid.toRows)
private def box27516_15_gram56_run0 : Option (Grid 12) := box27516_15_gram56_run0Rows.map Grid.ofRows
private theorem box27516_15_gram56_run0_eq : (box27516_15_gram54_right.bind (run row27516Orientation.signs 32 0x6192913292619631923163212130321032616321213032103261216063106021219092b66394b2619641923121609230612032106094964160212160612060944031b19596b143919031)) = box27516_15_gram56_run0 := by decide +kernel

private def box27516_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram56_run0.bind (run row27516Orientation.signs 5 0x61929132926196319231))).map Grid.toRows)
private def box27516_15_gram56_run32 : Option (Grid 12) := box27516_15_gram56_run32Rows.map Grid.ofRows
private theorem box27516_15_gram56_run32_eq : (box27516_15_gram56_run0.bind (run row27516Orientation.signs 5 0x61929132926196319231)) = box27516_15_gram56_run32 := by decide +kernel

private theorem box27516_15_gram56_run : box27516_15_gram54_right.bind (run row27516Orientation.signs 37 0x6192913292619631923163212130321032616321213032103261216063106021219092b66394b2619641923121609230612032106094964160212160612060944031b19596b143919031) = box27516_15_gram56_run32 :=
  run_from_eq row27516Orientation.signs 32 5 0x6192913292619631923163212130321032616321213032103261216063106021219092b66394b2619641923121609230612032106094964160212160612060944031b19596b143919031 box27516_15_gram56_run0_eq (box27516_15_gram56_run32_eq)

def box27516_15_gram56 : Tree 12 := .close 37 0x6192913292619631923163212130321032616321213032103261216063106021219092b66394b2619641923121609230612032106094964160212160612060944031b19596b143919031
private theorem box27516_15_gram56_checked : box27516_15_gram56.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box27516_15_gram56_run (by decide +kernel)

def box27516_15_gram54 : Tree 12 := .split 0 0x0 1 9 (111548204751174) box27516_15_gram55 box27516_15_gram56
private theorem box27516_15_gram54_checked : box27516_15_gram54.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram53_left = true :=
  Tree.checkToFrom_split_eq box27516_15_gram54_run box27516_15_gram54_left_eq box27516_15_gram54_right_eq box27516_15_gram55_checked box27516_15_gram56_checked

private def box27516_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram53_right.bind (run row27516Orientation.signs 12 0x706276406094968186b18691549086b9b895b19585935091))).map Grid.toRows)
private def box27516_15_gram57_run0 : Option (Grid 12) := box27516_15_gram57_run0Rows.map Grid.ofRows
private theorem box27516_15_gram57_run0_eq : (box27516_15_gram53_right.bind (run row27516Orientation.signs 12 0x706276406094968186b18691549086b9b895b19585935091)) = box27516_15_gram57_run0 := by decide +kernel

private theorem box27516_15_gram57_run : box27516_15_gram53_right.bind (run row27516Orientation.signs 12 0x706276406094968186b18691549086b9b895b19585935091) = box27516_15_gram57_run0 :=
  box27516_15_gram57_run0_eq

private def box27516_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram57_run0 0 0 1 9 (111548204751174) false).map Grid.toRows)
private def box27516_15_gram57_left : Option (Grid 12) := box27516_15_gram57_leftRows.map Grid.ofRows
private theorem box27516_15_gram57_left_eq : splitChild? row27516Orientation.signs box27516_15_gram57_run0 0 0 1 9 (111548204751174) false = box27516_15_gram57_left := by decide +kernel

private def box27516_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram57_run0 0 0 1 9 (111548204751174) true).map Grid.toRows)
private def box27516_15_gram57_right : Option (Grid 12) := box27516_15_gram57_rightRows.map Grid.ofRows
private theorem box27516_15_gram57_right_eq : splitChild? row27516Orientation.signs box27516_15_gram57_run0 0 0 1 9 (111548204751174) true = box27516_15_gram57_right := by decide +kernel

private def box27516_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram57_left.bind (run row27516Orientation.signs 6 0x619565946194965465915491))).map Grid.toRows)
private def box27516_15_gram58_run0 : Option (Grid 12) := box27516_15_gram58_run0Rows.map Grid.ofRows
private theorem box27516_15_gram58_run0_eq : (box27516_15_gram57_left.bind (run row27516Orientation.signs 6 0x619565946194965465915491)) = box27516_15_gram58_run0 := by decide +kernel

private theorem box27516_15_gram58_run : box27516_15_gram57_left.bind (run row27516Orientation.signs 6 0x619565946194965465915491) = box27516_15_gram58_run0 :=
  box27516_15_gram58_run0_eq

def box27516_15_gram58 : Tree 12 := .close 6 0x619565946194965465915491
private theorem box27516_15_gram58_checked : box27516_15_gram58.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box27516_15_gram58_run (by decide +kernel)

private def box27516_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram57_right.bind (run row27516Orientation.signs 26 0x407550747062546175907640612075a975a887a5a985609485937062534140318790759076406094965454914391809140919031))).map Grid.toRows)
private def box27516_15_gram59_run0 : Option (Grid 12) := box27516_15_gram59_run0Rows.map Grid.ofRows
private theorem box27516_15_gram59_run0_eq : (box27516_15_gram57_right.bind (run row27516Orientation.signs 26 0x407550747062546175907640612075a975a887a5a985609485937062534140318790759076406094965454914391809140919031)) = box27516_15_gram59_run0 := by decide +kernel

private theorem box27516_15_gram59_run : box27516_15_gram57_right.bind (run row27516Orientation.signs 26 0x407550747062546175907640612075a975a887a5a985609485937062534140318790759076406094965454914391809140919031) = box27516_15_gram59_run0 :=
  box27516_15_gram59_run0_eq

def box27516_15_gram59 : Tree 12 := .close 26 0x407550747062546175907640612075a975a887a5a985609485937062534140318790759076406094965454914391809140919031
private theorem box27516_15_gram59_checked : box27516_15_gram59.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram57_right = true :=
  Tree.checkToFrom_close_eq box27516_15_gram59_run (by decide +kernel)

def box27516_15_gram57 : Tree 12 := .split 12 0x706276406094968186b18691549086b9b895b19585935091 1 9 (111548204751174) box27516_15_gram58 box27516_15_gram59
private theorem box27516_15_gram57_checked : box27516_15_gram57.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram53_right = true :=
  Tree.checkToFrom_split_eq box27516_15_gram57_run box27516_15_gram57_left_eq box27516_15_gram57_right_eq box27516_15_gram58_checked box27516_15_gram59_checked

def box27516_15_gram53 : Tree 12 := .split 7 0x403170946094819396b143919031 5 9 (-48642777247030) box27516_15_gram54 box27516_15_gram57
private theorem box27516_15_gram53_checked : box27516_15_gram53.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram51_right = true :=
  Tree.checkToFrom_split_eq box27516_15_gram53_run box27516_15_gram53_left_eq box27516_15_gram53_right_eq box27516_15_gram54_checked box27516_15_gram57_checked

def box27516_15_gram51 : Tree 12 := .split 0 0x0 1 9 (93695463457501) box27516_15_gram52 box27516_15_gram53
theorem box27516_15_gram51_checked : box27516_15_gram51.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box27516_15_gram51_run box27516_15_gram51_left_eq box27516_15_gram51_right_eq box27516_15_gram52_checked box27516_15_gram53_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
