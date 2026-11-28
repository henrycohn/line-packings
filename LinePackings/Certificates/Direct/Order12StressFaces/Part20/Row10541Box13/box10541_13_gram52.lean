module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Box13.Bounds

/-! # Gram checks for row 10541 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10541_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram0_right.bind (run row10541Orientation.signs 1 0x6073))).map Grid.toRows)
private def box10541_13_gram52_run0 : Option (Grid 12) := box10541_13_gram52_run0Rows.map Grid.ofRows
private theorem box10541_13_gram52_run0_eq : (box10541_13_gram0_right.bind (run row10541Orientation.signs 1 0x6073)) = box10541_13_gram52_run0 := by decide +kernel

private theorem box10541_13_gram52_run : box10541_13_gram0_right.bind (run row10541Orientation.signs 1 0x6073) = box10541_13_gram52_run0 :=
  box10541_13_gram52_run0_eq

private def box10541_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram52_run0 0 0 4 6 (-118321138968951) false).map Grid.toRows)
private def box10541_13_gram52_left : Option (Grid 12) := box10541_13_gram52_leftRows.map Grid.ofRows
private theorem box10541_13_gram52_left_eq : splitChild? row10541Orientation.signs box10541_13_gram52_run0 0 0 4 6 (-118321138968951) false = box10541_13_gram52_left := by decide +kernel

private def box10541_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram52_run0 0 0 4 6 (-118321138968951) true).map Grid.toRows)
private def box10541_13_gram52_right : Option (Grid 12) := box10541_13_gram52_rightRows.map Grid.ofRows
private theorem box10541_13_gram52_right_eq : splitChild? row10541Orientation.signs box10541_13_gram52_run0 0 0 4 6 (-118321138968951) true = box10541_13_gram52_right := by decide +kernel

private def box10541_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram52_left.bind (run row10541Orientation.signs 1 0x4380))).map Grid.toRows)
private def box10541_13_gram53_run0 : Option (Grid 12) := box10541_13_gram53_run0Rows.map Grid.ofRows
private theorem box10541_13_gram53_run0_eq : (box10541_13_gram52_left.bind (run row10541Orientation.signs 1 0x4380)) = box10541_13_gram53_run0 := by decide +kernel

private theorem box10541_13_gram53_run : box10541_13_gram52_left.bind (run row10541Orientation.signs 1 0x4380) = box10541_13_gram53_run0 :=
  box10541_13_gram53_run0_eq

private def box10541_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram53_run0 0 0 3 4 (99131384662645) false).map Grid.toRows)
private def box10541_13_gram53_left : Option (Grid 12) := box10541_13_gram53_leftRows.map Grid.ofRows
private theorem box10541_13_gram53_left_eq : splitChild? row10541Orientation.signs box10541_13_gram53_run0 0 0 3 4 (99131384662645) false = box10541_13_gram53_left := by decide +kernel

private def box10541_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram53_run0 0 0 3 4 (99131384662645) true).map Grid.toRows)
private def box10541_13_gram53_right : Option (Grid 12) := box10541_13_gram53_rightRows.map Grid.ofRows
private theorem box10541_13_gram53_right_eq : splitChild? row10541Orientation.signs box10541_13_gram53_run0 0 0 3 4 (99131384662645) true = box10541_13_gram53_right := by decide +kernel

private def box10541_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram53_left.bind (run row10541Orientation.signs 2 0x90414031))).map Grid.toRows)
private def box10541_13_gram54_run0 : Option (Grid 12) := box10541_13_gram54_run0Rows.map Grid.ofRows
private theorem box10541_13_gram54_run0_eq : (box10541_13_gram53_left.bind (run row10541Orientation.signs 2 0x90414031)) = box10541_13_gram54_run0 := by decide +kernel

private theorem box10541_13_gram54_run : box10541_13_gram53_left.bind (run row10541Orientation.signs 2 0x90414031) = box10541_13_gram54_run0 :=
  box10541_13_gram54_run0_eq

private def box10541_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram54_run0 0 0 3 6 (163640562402261) false).map Grid.toRows)
private def box10541_13_gram54_left : Option (Grid 12) := box10541_13_gram54_leftRows.map Grid.ofRows
private theorem box10541_13_gram54_left_eq : splitChild? row10541Orientation.signs box10541_13_gram54_run0 0 0 3 6 (163640562402261) false = box10541_13_gram54_left := by decide +kernel

private def box10541_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram54_run0 0 0 3 6 (163640562402261) true).map Grid.toRows)
private def box10541_13_gram54_right : Option (Grid 12) := box10541_13_gram54_rightRows.map Grid.ofRows
private theorem box10541_13_gram54_right_eq : splitChild? row10541Orientation.signs box10541_13_gram54_run0 0 0 3 6 (163640562402261) true = box10541_13_gram54_right := by decide +kernel

private def box10541_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram54_left.bind (run row10541Orientation.signs 2 0x60737063))).map Grid.toRows)
private def box10541_13_gram55_run0 : Option (Grid 12) := box10541_13_gram55_run0Rows.map Grid.ofRows
private theorem box10541_13_gram55_run0_eq : (box10541_13_gram54_left.bind (run row10541Orientation.signs 2 0x60737063)) = box10541_13_gram55_run0 := by decide +kernel

private theorem box10541_13_gram55_run : box10541_13_gram54_left.bind (run row10541Orientation.signs 2 0x60737063) = box10541_13_gram55_run0 :=
  box10541_13_gram55_run0_eq

private def box10541_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram55_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box10541_13_gram55_left : Option (Grid 12) := box10541_13_gram55_leftRows.map Grid.ofRows
private theorem box10541_13_gram55_left_eq : splitChild? row10541Orientation.signs box10541_13_gram55_run0 0 0 4 6 (-163640562402262) false = box10541_13_gram55_left := by decide +kernel

private def box10541_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram55_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box10541_13_gram55_right : Option (Grid 12) := box10541_13_gram55_rightRows.map Grid.ofRows
private theorem box10541_13_gram55_right_eq : splitChild? row10541Orientation.signs box10541_13_gram55_run0 0 0 4 6 (-163640562402262) true = box10541_13_gram55_right := by decide +kernel

private def box10541_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram55_left.bind (run row10541Orientation.signs 2 0x74966194))).map Grid.toRows)
private def box10541_13_gram56_run0 : Option (Grid 12) := box10541_13_gram56_run0Rows.map Grid.ofRows
private theorem box10541_13_gram56_run0_eq : (box10541_13_gram55_left.bind (run row10541Orientation.signs 2 0x74966194)) = box10541_13_gram56_run0 := by decide +kernel

private theorem box10541_13_gram56_run : box10541_13_gram55_left.bind (run row10541Orientation.signs 2 0x74966194) = box10541_13_gram56_run0 :=
  box10541_13_gram56_run0_eq

private def box10541_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram56_run0 0 0 3 4 (75475711318732) false).map Grid.toRows)
private def box10541_13_gram56_left : Option (Grid 12) := box10541_13_gram56_leftRows.map Grid.ofRows
private theorem box10541_13_gram56_left_eq : splitChild? row10541Orientation.signs box10541_13_gram56_run0 0 0 3 4 (75475711318732) false = box10541_13_gram56_left := by decide +kernel

private def box10541_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram56_run0 0 0 3 4 (75475711318732) true).map Grid.toRows)
private def box10541_13_gram56_right : Option (Grid 12) := box10541_13_gram56_rightRows.map Grid.ofRows
private theorem box10541_13_gram56_right_eq : splitChild? row10541Orientation.signs box10541_13_gram56_run0 0 0 3 4 (75475711318732) true = box10541_13_gram56_right := by decide +kernel

private def box10541_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram56_left.bind (run row10541Orientation.signs 7 0x8043438080434380408380439341))).map Grid.toRows)
private def box10541_13_gram57_run0 : Option (Grid 12) := box10541_13_gram57_run0Rows.map Grid.ofRows
private theorem box10541_13_gram57_run0_eq : (box10541_13_gram56_left.bind (run row10541Orientation.signs 7 0x8043438080434380408380439341)) = box10541_13_gram57_run0 := by decide +kernel

private theorem box10541_13_gram57_run : box10541_13_gram56_left.bind (run row10541Orientation.signs 7 0x8043438080434380408380439341) = box10541_13_gram57_run0 :=
  box10541_13_gram57_run0_eq

private def box10541_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram57_run0 0 0 3 6 (140980850685605) false).map Grid.toRows)
private def box10541_13_gram57_left : Option (Grid 12) := box10541_13_gram57_leftRows.map Grid.ofRows
private theorem box10541_13_gram57_left_eq : splitChild? row10541Orientation.signs box10541_13_gram57_run0 0 0 3 6 (140980850685605) false = box10541_13_gram57_left := by decide +kernel

private def box10541_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram57_run0 0 0 3 6 (140980850685605) true).map Grid.toRows)
private def box10541_13_gram57_right : Option (Grid 12) := box10541_13_gram57_rightRows.map Grid.ofRows
private theorem box10541_13_gram57_right_eq : splitChild? row10541Orientation.signs box10541_13_gram57_run0 0 0 3 6 (140980850685605) true = box10541_13_gram57_right := by decide +kernel

private def box10541_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram57_left.bind (run row10541Orientation.signs 6 0x217072637063814343807430))).map Grid.toRows)
private def box10541_13_gram58_run0 : Option (Grid 12) := box10541_13_gram58_run0Rows.map Grid.ofRows
private theorem box10541_13_gram58_run0_eq : (box10541_13_gram57_left.bind (run row10541Orientation.signs 6 0x217072637063814343807430)) = box10541_13_gram58_run0 := by decide +kernel

private theorem box10541_13_gram58_run : box10541_13_gram57_left.bind (run row10541Orientation.signs 6 0x217072637063814343807430) = box10541_13_gram58_run0 :=
  box10541_13_gram58_run0_eq

private def box10541_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram58_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box10541_13_gram58_left : Option (Grid 12) := box10541_13_gram58_leftRows.map Grid.ofRows
private theorem box10541_13_gram58_left_eq : splitChild? row10541Orientation.signs box10541_13_gram58_run0 0 0 4 6 (-186300274118918) false = box10541_13_gram58_left := by decide +kernel

private def box10541_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram58_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box10541_13_gram58_right : Option (Grid 12) := box10541_13_gram58_rightRows.map Grid.ofRows
private theorem box10541_13_gram58_right_eq : splitChild? row10541Orientation.signs box10541_13_gram58_run0 0 0 4 6 (-186300274118918) true = box10541_13_gram58_right := by decide +kernel

private def box10541_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram58_left.bind (run row10541Orientation.signs 18 0x3190934090626032927132404296908497649271749698a493a4a96497647263a6433210))).map Grid.toRows)
private def box10541_13_gram59_run0 : Option (Grid 12) := box10541_13_gram59_run0Rows.map Grid.ofRows
private theorem box10541_13_gram59_run0_eq : (box10541_13_gram58_left.bind (run row10541Orientation.signs 18 0x3190934090626032927132404296908497649271749698a493a4a96497647263a6433210)) = box10541_13_gram59_run0 := by decide +kernel

private theorem box10541_13_gram59_run : box10541_13_gram58_left.bind (run row10541Orientation.signs 18 0x3190934090626032927132404296908497649271749698a493a4a96497647263a6433210) = box10541_13_gram59_run0 :=
  box10541_13_gram59_run0_eq

def box10541_13_gram59 : Tree 12 := .close 18 0x3190934090626032927132404296908497649271749698a493a4a96497647263a6433210
private theorem box10541_13_gram59_checked : box10541_13_gram59.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram59_run (by decide +kernel)

private def box10541_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram58_right.bind (run row10541Orientation.signs 14 0x91309310937690849062987192719761217061309764726360433210))).map Grid.toRows)
private def box10541_13_gram60_run0 : Option (Grid 12) := box10541_13_gram60_run0Rows.map Grid.ofRows
private theorem box10541_13_gram60_run0_eq : (box10541_13_gram58_right.bind (run row10541Orientation.signs 14 0x91309310937690849062987192719761217061309764726360433210)) = box10541_13_gram60_run0 := by decide +kernel

private theorem box10541_13_gram60_run : box10541_13_gram58_right.bind (run row10541Orientation.signs 14 0x91309310937690849062987192719761217061309764726360433210) = box10541_13_gram60_run0 :=
  box10541_13_gram60_run0_eq

def box10541_13_gram60 : Tree 12 := .close 14 0x91309310937690849062987192719761217061309764726360433210
private theorem box10541_13_gram60_checked : box10541_13_gram60.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram60_run (by decide +kernel)

def box10541_13_gram58 : Tree 12 := .split 6 0x217072637063814343807430 4 6 (-186300274118918) box10541_13_gram59 box10541_13_gram60
private theorem box10541_13_gram58_checked : box10541_13_gram58.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram58_run box10541_13_gram58_left_eq box10541_13_gram58_right_eq box10541_13_gram59_checked box10541_13_gram60_checked

private def box10541_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram57_right.bind (run row10541Orientation.signs 32 0x9043937293629062729192719761976472637432613221707240324074304296708372636143927132403210976487a342a0427021707430a376a073726342637063a643a0434380))).map Grid.toRows)
private def box10541_13_gram61_run0 : Option (Grid 12) := box10541_13_gram61_run0Rows.map Grid.ofRows
private theorem box10541_13_gram61_run0_eq : (box10541_13_gram57_right.bind (run row10541Orientation.signs 32 0x9043937293629062729192719761976472637432613221707240324074304296708372636143927132403210976487a342a0427021707430a376a073726342637063a643a0434380)) = box10541_13_gram61_run0 := by decide +kernel

private def box10541_13_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram61_run0.bind (run row10541Orientation.signs 4 0x9043937293629062))).map Grid.toRows)
private def box10541_13_gram61_run32 : Option (Grid 12) := box10541_13_gram61_run32Rows.map Grid.ofRows
private theorem box10541_13_gram61_run32_eq : (box10541_13_gram61_run0.bind (run row10541Orientation.signs 4 0x9043937293629062)) = box10541_13_gram61_run32 := by decide +kernel

private theorem box10541_13_gram61_run : box10541_13_gram57_right.bind (run row10541Orientation.signs 36 0x9043937293629062729192719761976472637432613221707240324074304296708372636143927132403210976487a342a0427021707430a376a073726342637063a643a0434380) = box10541_13_gram61_run32 :=
  run_from_eq row10541Orientation.signs 32 4 0x9043937293629062729192719761976472637432613221707240324074304296708372636143927132403210976487a342a0427021707430a376a073726342637063a643a0434380 box10541_13_gram61_run0_eq (box10541_13_gram61_run32_eq)

def box10541_13_gram61 : Tree 12 := .close 36 0x9043937293629062729192719761976472637432613221707240324074304296708372636143927132403210976487a342a0427021707430a376a073726342637063a643a0434380
private theorem box10541_13_gram61_checked : box10541_13_gram61.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram57_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram61_run (by decide +kernel)

def box10541_13_gram57 : Tree 12 := .split 7 0x8043438080434380408380439341 3 6 (140980850685605) box10541_13_gram58 box10541_13_gram61
private theorem box10541_13_gram57_checked : box10541_13_gram57.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram56_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram57_run box10541_13_gram57_left_eq box10541_13_gram57_right_eq box10541_13_gram58_checked box10541_13_gram61_checked

private def box10541_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram56_right.bind (run row10541Orientation.signs 4 0xa964a643a0434031))).map Grid.toRows)
private def box10541_13_gram62_run0 : Option (Grid 12) := box10541_13_gram62_run0Rows.map Grid.ofRows
private theorem box10541_13_gram62_run0_eq : (box10541_13_gram56_right.bind (run row10541Orientation.signs 4 0xa964a643a0434031)) = box10541_13_gram62_run0 := by decide +kernel

private theorem box10541_13_gram62_run : box10541_13_gram56_right.bind (run row10541Orientation.signs 4 0xa964a643a0434031) = box10541_13_gram62_run0 :=
  box10541_13_gram62_run0_eq

private def box10541_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram62_run0 0 0 3 6 (140980850685605) false).map Grid.toRows)
private def box10541_13_gram62_left : Option (Grid 12) := box10541_13_gram62_leftRows.map Grid.ofRows
private theorem box10541_13_gram62_left_eq : splitChild? row10541Orientation.signs box10541_13_gram62_run0 0 0 3 6 (140980850685605) false = box10541_13_gram62_left := by decide +kernel

private def box10541_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram62_run0 0 0 3 6 (140980850685605) true).map Grid.toRows)
private def box10541_13_gram62_right : Option (Grid 12) := box10541_13_gram62_rightRows.map Grid.ofRows
private theorem box10541_13_gram62_right_eq : splitChild? row10541Orientation.signs box10541_13_gram62_run0 0 0 3 6 (140980850685605) true = box10541_13_gram62_right := by decide +kernel

private def box10541_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram62_left.bind (run row10541Orientation.signs 7 0x2170726332102170743072637063))).map Grid.toRows)
private def box10541_13_gram63_run0 : Option (Grid 12) := box10541_13_gram63_run0Rows.map Grid.ofRows
private theorem box10541_13_gram63_run0_eq : (box10541_13_gram62_left.bind (run row10541Orientation.signs 7 0x2170726332102170743072637063)) = box10541_13_gram63_run0 := by decide +kernel

private theorem box10541_13_gram63_run : box10541_13_gram62_left.bind (run row10541Orientation.signs 7 0x2170726332102170743072637063) = box10541_13_gram63_run0 :=
  box10541_13_gram63_run0_eq

private def box10541_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram63_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box10541_13_gram63_left : Option (Grid 12) := box10541_13_gram63_leftRows.map Grid.ofRows
private theorem box10541_13_gram63_left_eq : splitChild? row10541Orientation.signs box10541_13_gram63_run0 0 0 4 6 (-186300274118918) false = box10541_13_gram63_left := by decide +kernel

private def box10541_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram63_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box10541_13_gram63_right : Option (Grid 12) := box10541_13_gram63_rightRows.map Grid.ofRows
private theorem box10541_13_gram63_right_eq : splitChild? row10541Orientation.signs box10541_13_gram63_run0 0 0 4 6 (-186300274118918) true = box10541_13_gram63_right := by decide +kernel

private def box10541_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram63_left.bind (run row10541Orientation.signs 24 0x319093809840809493849062603298a09270324042969084976490629271a04197a6749698a4a194a9647263a6433210))).map Grid.toRows)
private def box10541_13_gram64_run0 : Option (Grid 12) := box10541_13_gram64_run0Rows.map Grid.ofRows
private theorem box10541_13_gram64_run0_eq : (box10541_13_gram63_left.bind (run row10541Orientation.signs 24 0x319093809840809493849062603298a09270324042969084976490629271a04197a6749698a4a194a9647263a6433210)) = box10541_13_gram64_run0 := by decide +kernel

private theorem box10541_13_gram64_run : box10541_13_gram63_left.bind (run row10541Orientation.signs 24 0x319093809840809493849062603298a09270324042969084976490629271a04197a6749698a4a194a9647263a6433210) = box10541_13_gram64_run0 :=
  box10541_13_gram64_run0_eq

def box10541_13_gram64 : Tree 12 := .close 24 0x319093809840809493849062603298a09270324042969084976490629271a04197a6749698a4a194a9647263a6433210
private theorem box10541_13_gram64_checked : box10541_13_gram64.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram63_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram64_run (by decide +kernel)

private def box10541_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram63_right.bind (run row10541Orientation.signs 22 0x84909840809490629271976198a02140613042966094908490629271a041217098a4a194a964976472633210))).map Grid.toRows)
private def box10541_13_gram65_run0 : Option (Grid 12) := box10541_13_gram65_run0Rows.map Grid.ofRows
private theorem box10541_13_gram65_run0_eq : (box10541_13_gram63_right.bind (run row10541Orientation.signs 22 0x84909840809490629271976198a02140613042966094908490629271a041217098a4a194a964976472633210)) = box10541_13_gram65_run0 := by decide +kernel

private theorem box10541_13_gram65_run : box10541_13_gram63_right.bind (run row10541Orientation.signs 22 0x84909840809490629271976198a02140613042966094908490629271a041217098a4a194a964976472633210) = box10541_13_gram65_run0 :=
  box10541_13_gram65_run0_eq

def box10541_13_gram65 : Tree 12 := .close 22 0x84909840809490629271976198a02140613042966094908490629271a041217098a4a194a964976472633210
private theorem box10541_13_gram65_checked : box10541_13_gram65.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram65_run (by decide +kernel)

def box10541_13_gram63 : Tree 12 := .split 7 0x2170726332102170743072637063 4 6 (-186300274118918) box10541_13_gram64 box10541_13_gram65
private theorem box10541_13_gram63_checked : box10541_13_gram63.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram63_run box10541_13_gram63_left_eq box10541_13_gram63_right_eq box10541_13_gram64_checked box10541_13_gram65_checked

private def box10541_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram62_right.bind (run row10541Orientation.signs 29 0x908490629271976198a0976474a29062a04261326032927132409764726342633240429674a29271427021707430726332102170726342637063))).map Grid.toRows)
private def box10541_13_gram66_run0 : Option (Grid 12) := box10541_13_gram66_run0Rows.map Grid.ofRows
private theorem box10541_13_gram66_run0_eq : (box10541_13_gram62_right.bind (run row10541Orientation.signs 29 0x908490629271976198a0976474a29062a04261326032927132409764726342633240429674a29271427021707430726332102170726342637063)) = box10541_13_gram66_run0 := by decide +kernel

private theorem box10541_13_gram66_run : box10541_13_gram62_right.bind (run row10541Orientation.signs 29 0x908490629271976198a0976474a29062a04261326032927132409764726342633240429674a29271427021707430726332102170726342637063) = box10541_13_gram66_run0 :=
  box10541_13_gram66_run0_eq

def box10541_13_gram66 : Tree 12 := .close 29 0x908490629271976198a0976474a29062a04261326032927132409764726342633240429674a29271427021707430726332102170726342637063
private theorem box10541_13_gram66_checked : box10541_13_gram66.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram62_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram66_run (by decide +kernel)

def box10541_13_gram62 : Tree 12 := .split 4 0xa964a643a0434031 3 6 (140980850685605) box10541_13_gram63 box10541_13_gram66
private theorem box10541_13_gram62_checked : box10541_13_gram62.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram62_run box10541_13_gram62_left_eq box10541_13_gram62_right_eq box10541_13_gram63_checked box10541_13_gram66_checked

def box10541_13_gram56 : Tree 12 := .split 2 0x74966194 3 4 (75475711318732) box10541_13_gram57 box10541_13_gram62
private theorem box10541_13_gram56_checked : box10541_13_gram56.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram56_run box10541_13_gram56_left_eq box10541_13_gram56_right_eq box10541_13_gram57_checked box10541_13_gram62_checked

private theorem box10541_13_gram67_run : box10541_13_gram55_right.bind (run row10541Orientation.signs 0 0x0) = box10541_13_gram55_right :=
  run_from_zero row10541Orientation.signs 0 box10541_13_gram55_right

private def box10541_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram55_right 0 0 3 4 (75475711318732) false).map Grid.toRows)
private def box10541_13_gram67_left : Option (Grid 12) := box10541_13_gram67_leftRows.map Grid.ofRows
private theorem box10541_13_gram67_left_eq : splitChild? row10541Orientation.signs box10541_13_gram55_right 0 0 3 4 (75475711318732) false = box10541_13_gram67_left := by decide +kernel

private def box10541_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram55_right 0 0 3 4 (75475711318732) true).map Grid.toRows)
private def box10541_13_gram67_right : Option (Grid 12) := box10541_13_gram67_rightRows.map Grid.ofRows
private theorem box10541_13_gram67_right_eq : splitChild? row10541Orientation.signs box10541_13_gram55_right 0 0 3 4 (75475711318732) true = box10541_13_gram67_right := by decide +kernel

private def box10541_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram67_left.bind (run row10541Orientation.signs 3 0x803140838143))).map Grid.toRows)
private def box10541_13_gram68_run0 : Option (Grid 12) := box10541_13_gram68_run0Rows.map Grid.ofRows
private theorem box10541_13_gram68_run0_eq : (box10541_13_gram67_left.bind (run row10541Orientation.signs 3 0x803140838143)) = box10541_13_gram68_run0 := by decide +kernel

private theorem box10541_13_gram68_run : box10541_13_gram67_left.bind (run row10541Orientation.signs 3 0x803140838143) = box10541_13_gram68_run0 :=
  box10541_13_gram68_run0_eq

private def box10541_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram68_run0 0 0 3 6 (140980850685605) false).map Grid.toRows)
private def box10541_13_gram68_left : Option (Grid 12) := box10541_13_gram68_leftRows.map Grid.ofRows
private theorem box10541_13_gram68_left_eq : splitChild? row10541Orientation.signs box10541_13_gram68_run0 0 0 3 6 (140980850685605) false = box10541_13_gram68_left := by decide +kernel

private def box10541_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram68_run0 0 0 3 6 (140980850685605) true).map Grid.toRows)
private def box10541_13_gram68_right : Option (Grid 12) := box10541_13_gram68_rightRows.map Grid.ofRows
private theorem box10541_13_gram68_right_eq : splitChild? row10541Orientation.signs box10541_13_gram68_run0 0 0 3 6 (140980850685605) true = box10541_13_gram68_right := by decide +kernel

private def box10541_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram68_left.bind (run row10541Orientation.signs 14 0x90849062987192719761217061309764726370638143604343807430))).map Grid.toRows)
private def box10541_13_gram69_run0 : Option (Grid 12) := box10541_13_gram69_run0Rows.map Grid.ofRows
private theorem box10541_13_gram69_run0_eq : (box10541_13_gram68_left.bind (run row10541Orientation.signs 14 0x90849062987192719761217061309764726370638143604343807430)) = box10541_13_gram69_run0 := by decide +kernel

private theorem box10541_13_gram69_run : box10541_13_gram68_left.bind (run row10541Orientation.signs 14 0x90849062987192719761217061309764726370638143604343807430) = box10541_13_gram69_run0 :=
  box10541_13_gram69_run0_eq

def box10541_13_gram69 : Tree 12 := .close 14 0x90849062987192719761217061309764726370638143604343807430
private theorem box10541_13_gram69_checked : box10541_13_gram69.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram69_run (by decide +kernel)

private def box10541_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram68_right.bind (run row10541Orientation.signs 14 0x80949062987192719761613097646043217074306073726370634380))).map Grid.toRows)
private def box10541_13_gram70_run0 : Option (Grid 12) := box10541_13_gram70_run0Rows.map Grid.ofRows
private theorem box10541_13_gram70_run0_eq : (box10541_13_gram68_right.bind (run row10541Orientation.signs 14 0x80949062987192719761613097646043217074306073726370634380)) = box10541_13_gram70_run0 := by decide +kernel

private theorem box10541_13_gram70_run : box10541_13_gram68_right.bind (run row10541Orientation.signs 14 0x80949062987192719761613097646043217074306073726370634380) = box10541_13_gram70_run0 :=
  box10541_13_gram70_run0_eq

def box10541_13_gram70 : Tree 12 := .close 14 0x80949062987192719761613097646043217074306073726370634380
private theorem box10541_13_gram70_checked : box10541_13_gram70.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram70_run (by decide +kernel)

def box10541_13_gram68 : Tree 12 := .split 3 0x803140838143 3 6 (140980850685605) box10541_13_gram69 box10541_13_gram70
private theorem box10541_13_gram68_checked : box10541_13_gram68.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram68_run box10541_13_gram68_left_eq box10541_13_gram68_right_eq box10541_13_gram69_checked box10541_13_gram70_checked

private def box10541_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram67_right.bind (run row10541Orientation.signs 4 0x9764743081434031))).map Grid.toRows)
private def box10541_13_gram71_run0 : Option (Grid 12) := box10541_13_gram71_run0Rows.map Grid.ofRows
private theorem box10541_13_gram71_run0_eq : (box10541_13_gram67_right.bind (run row10541Orientation.signs 4 0x9764743081434031)) = box10541_13_gram71_run0 := by decide +kernel

private theorem box10541_13_gram71_run : box10541_13_gram67_right.bind (run row10541Orientation.signs 4 0x9764743081434031) = box10541_13_gram71_run0 :=
  box10541_13_gram71_run0_eq

private def box10541_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram71_run0 0 0 3 6 (140980850685605) false).map Grid.toRows)
private def box10541_13_gram71_left : Option (Grid 12) := box10541_13_gram71_leftRows.map Grid.ofRows
private theorem box10541_13_gram71_left_eq : splitChild? row10541Orientation.signs box10541_13_gram71_run0 0 0 3 6 (140980850685605) false = box10541_13_gram71_left := by decide +kernel

private def box10541_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram71_run0 0 0 3 6 (140980850685605) true).map Grid.toRows)
private def box10541_13_gram71_right : Option (Grid 12) := box10541_13_gram71_rightRows.map Grid.ofRows
private theorem box10541_13_gram71_right_eq : splitChild? row10541Orientation.signs box10541_13_gram71_run0 0 0 3 6 (140980850685605) true = box10541_13_gram71_right := by decide +kernel

private def box10541_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram71_left.bind (run row10541Orientation.signs 19 0x9084906298319231934032404296937693849084906298719271976121706130726370636043))).map Grid.toRows)
private def box10541_13_gram72_run0 : Option (Grid 12) := box10541_13_gram72_run0Rows.map Grid.ofRows
private theorem box10541_13_gram72_run0_eq : (box10541_13_gram71_left.bind (run row10541Orientation.signs 19 0x9084906298319231934032404296937693849084906298719271976121706130726370636043)) = box10541_13_gram72_run0 := by decide +kernel

private theorem box10541_13_gram72_run : box10541_13_gram71_left.bind (run row10541Orientation.signs 19 0x9084906298319231934032404296937693849084906298719271976121706130726370636043) = box10541_13_gram72_run0 :=
  box10541_13_gram72_run0_eq

def box10541_13_gram72 : Tree 12 := .close 19 0x9084906298319231934032404296937693849084906298719271976121706130726370636043
private theorem box10541_13_gram72_checked : box10541_13_gram72.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram72_run (by decide +kernel)

private def box10541_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram71_right.bind (run row10541Orientation.signs 24 0x80949062987192719761217072406130742087a3a3427042613260324231324021404210429692712170743072637063))).map Grid.toRows)
private def box10541_13_gram73_run0 : Option (Grid 12) := box10541_13_gram73_run0Rows.map Grid.ofRows
private theorem box10541_13_gram73_run0_eq : (box10541_13_gram71_right.bind (run row10541Orientation.signs 24 0x80949062987192719761217072406130742087a3a3427042613260324231324021404210429692712170743072637063)) = box10541_13_gram73_run0 := by decide +kernel

private theorem box10541_13_gram73_run : box10541_13_gram71_right.bind (run row10541Orientation.signs 24 0x80949062987192719761217072406130742087a3a3427042613260324231324021404210429692712170743072637063) = box10541_13_gram73_run0 :=
  box10541_13_gram73_run0_eq

def box10541_13_gram73 : Tree 12 := .close 24 0x80949062987192719761217072406130742087a3a3427042613260324231324021404210429692712170743072637063
private theorem box10541_13_gram73_checked : box10541_13_gram73.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram73_run (by decide +kernel)

def box10541_13_gram71 : Tree 12 := .split 4 0x9764743081434031 3 6 (140980850685605) box10541_13_gram72 box10541_13_gram73
private theorem box10541_13_gram71_checked : box10541_13_gram71.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram67_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram71_run box10541_13_gram71_left_eq box10541_13_gram71_right_eq box10541_13_gram72_checked box10541_13_gram73_checked

def box10541_13_gram67 : Tree 12 := .split 0 0x0 3 4 (75475711318732) box10541_13_gram68 box10541_13_gram71
private theorem box10541_13_gram67_checked : box10541_13_gram67.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram67_run box10541_13_gram67_left_eq box10541_13_gram67_right_eq box10541_13_gram68_checked box10541_13_gram71_checked

def box10541_13_gram55 : Tree 12 := .split 2 0x60737063 4 6 (-163640562402262) box10541_13_gram56 box10541_13_gram67
private theorem box10541_13_gram55_checked : box10541_13_gram55.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram55_run box10541_13_gram55_left_eq box10541_13_gram55_right_eq box10541_13_gram56_checked box10541_13_gram67_checked

private def box10541_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram54_right.bind (run row10541Orientation.signs 10 0x4380213032104031438072602130327660737063))).map Grid.toRows)
private def box10541_13_gram74_run0 : Option (Grid 12) := box10541_13_gram74_run0Rows.map Grid.ofRows
private theorem box10541_13_gram74_run0_eq : (box10541_13_gram54_right.bind (run row10541Orientation.signs 10 0x4380213032104031438072602130327660737063)) = box10541_13_gram74_run0 := by decide +kernel

private theorem box10541_13_gram74_run : box10541_13_gram54_right.bind (run row10541Orientation.signs 10 0x4380213032104031438072602130327660737063) = box10541_13_gram74_run0 :=
  box10541_13_gram74_run0_eq

private def box10541_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram74_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box10541_13_gram74_left : Option (Grid 12) := box10541_13_gram74_leftRows.map Grid.ofRows
private theorem box10541_13_gram74_left_eq : splitChild? row10541Orientation.signs box10541_13_gram74_run0 0 0 4 6 (-163640562402262) false = box10541_13_gram74_left := by decide +kernel

private def box10541_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram74_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box10541_13_gram74_right : Option (Grid 12) := box10541_13_gram74_rightRows.map Grid.ofRows
private theorem box10541_13_gram74_right_eq : splitChild? row10541Orientation.signs box10541_13_gram74_run0 0 0 4 6 (-163640562402262) true = box10541_13_gram74_right := by decide +kernel

private def box10541_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram74_left.bind (run row10541Orientation.signs 1 0x6194))).map Grid.toRows)
private def box10541_13_gram75_run0 : Option (Grid 12) := box10541_13_gram75_run0Rows.map Grid.ofRows
private theorem box10541_13_gram75_run0_eq : (box10541_13_gram74_left.bind (run row10541Orientation.signs 1 0x6194)) = box10541_13_gram75_run0 := by decide +kernel

private theorem box10541_13_gram75_run : box10541_13_gram74_left.bind (run row10541Orientation.signs 1 0x6194) = box10541_13_gram75_run0 :=
  box10541_13_gram75_run0_eq

private def box10541_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram75_run0 0 0 3 4 (75566561247823) false).map Grid.toRows)
private def box10541_13_gram75_left : Option (Grid 12) := box10541_13_gram75_leftRows.map Grid.ofRows
private theorem box10541_13_gram75_left_eq : splitChild? row10541Orientation.signs box10541_13_gram75_run0 0 0 3 4 (75566561247823) false = box10541_13_gram75_left := by decide +kernel

private def box10541_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram75_run0 0 0 3 4 (75566561247823) true).map Grid.toRows)
private def box10541_13_gram75_right : Option (Grid 12) := box10541_13_gram75_rightRows.map Grid.ofRows
private theorem box10541_13_gram75_right_eq : splitChild? row10541Orientation.signs box10541_13_gram75_run0 0 0 3 4 (75566561247823) true = box10541_13_gram75_right := by decide +kernel

private def box10541_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram75_left.bind (run row10541Orientation.signs 29 0x904393729362906292719761972121707240324042969764927172612170743064304230613060737263706363a74263a6434380408380439341))).map Grid.toRows)
private def box10541_13_gram76_run0 : Option (Grid 12) := box10541_13_gram76_run0Rows.map Grid.ofRows
private theorem box10541_13_gram76_run0_eq : (box10541_13_gram75_left.bind (run row10541Orientation.signs 29 0x904393729362906292719761972121707240324042969764927172612170743064304230613060737263706363a74263a6434380408380439341)) = box10541_13_gram76_run0 := by decide +kernel

private theorem box10541_13_gram76_run : box10541_13_gram75_left.bind (run row10541Orientation.signs 29 0x904393729362906292719761972121707240324042969764927172612170743064304230613060737263706363a74263a6434380408380439341) = box10541_13_gram76_run0 :=
  box10541_13_gram76_run0_eq

def box10541_13_gram76 : Tree 12 := .close 29 0x904393729362906292719761972121707240324042969764927172612170743064304230613060737263706363a74263a6434380408380439341
private theorem box10541_13_gram76_checked : box10541_13_gram76.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram76_run (by decide +kernel)

private def box10541_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram75_right.bind (run row10541Orientation.signs 21 0x97409720721021969084746372637063614390629871927197616430613063a797a6a964a64381434031))).map Grid.toRows)
private def box10541_13_gram77_run0 : Option (Grid 12) := box10541_13_gram77_run0Rows.map Grid.ofRows
private theorem box10541_13_gram77_run0_eq : (box10541_13_gram75_right.bind (run row10541Orientation.signs 21 0x97409720721021969084746372637063614390629871927197616430613063a797a6a964a64381434031)) = box10541_13_gram77_run0 := by decide +kernel

private theorem box10541_13_gram77_run : box10541_13_gram75_right.bind (run row10541Orientation.signs 21 0x97409720721021969084746372637063614390629871927197616430613063a797a6a964a64381434031) = box10541_13_gram77_run0 :=
  box10541_13_gram77_run0_eq

def box10541_13_gram77 : Tree 12 := .close 21 0x97409720721021969084746372637063614390629871927197616430613063a797a6a964a64381434031
private theorem box10541_13_gram77_checked : box10541_13_gram77.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram77_run (by decide +kernel)

def box10541_13_gram75 : Tree 12 := .split 1 0x6194 3 4 (75566561247823) box10541_13_gram76 box10541_13_gram77
private theorem box10541_13_gram75_checked : box10541_13_gram75.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram75_run box10541_13_gram75_left_eq box10541_13_gram75_right_eq box10541_13_gram76_checked box10541_13_gram77_checked

private theorem box10541_13_gram78_run : box10541_13_gram74_right.bind (run row10541Orientation.signs 0 0x0) = box10541_13_gram74_right :=
  run_from_zero row10541Orientation.signs 0 box10541_13_gram74_right

private def box10541_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram74_right 0 0 3 4 (75566561247823) false).map Grid.toRows)
private def box10541_13_gram78_left : Option (Grid 12) := box10541_13_gram78_leftRows.map Grid.ofRows
private theorem box10541_13_gram78_left_eq : splitChild? row10541Orientation.signs box10541_13_gram74_right 0 0 3 4 (75566561247823) false = box10541_13_gram78_left := by decide +kernel

private def box10541_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram74_right 0 0 3 4 (75566561247823) true).map Grid.toRows)
private def box10541_13_gram78_right : Option (Grid 12) := box10541_13_gram78_rightRows.map Grid.ofRows
private theorem box10541_13_gram78_right_eq : splitChild? row10541Orientation.signs box10541_13_gram74_right 0 0 3 4 (75566561247823) true = box10541_13_gram78_right := by decide +kernel

private def box10541_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram78_left.bind (run row10541Orientation.signs 32 0x904393729362906272919271976172619721723021306320612061324380324021404296927172a8976482318730743081438043824143804210408380439341))).map Grid.toRows)
private def box10541_13_gram79_run0 : Option (Grid 12) := box10541_13_gram79_run0Rows.map Grid.ofRows
private theorem box10541_13_gram79_run0_eq : (box10541_13_gram78_left.bind (run row10541Orientation.signs 32 0x904393729362906272919271976172619721723021306320612061324380324021404296927172a8976482318730743081438043824143804210408380439341)) = box10541_13_gram79_run0 := by decide +kernel

private theorem box10541_13_gram79_run : box10541_13_gram78_left.bind (run row10541Orientation.signs 32 0x904393729362906272919271976172619721723021306320612061324380324021404296927172a8976482318730743081438043824143804210408380439341) = box10541_13_gram79_run0 :=
  box10541_13_gram79_run0_eq

def box10541_13_gram79 : Tree 12 := .close 32 0x904393729362906272919271976172619721723021306320612061324380324021404296927172a8976482318730743081438043824143804210408380439341
private theorem box10541_13_gram79_checked : box10541_13_gram79.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram79_run (by decide +kernel)

private def box10541_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram78_right.bind (run row10541Orientation.signs 5 0x976474304210a0434031))).map Grid.toRows)
private def box10541_13_gram80_run0 : Option (Grid 12) := box10541_13_gram80_run0Rows.map Grid.ofRows
private theorem box10541_13_gram80_run0_eq : (box10541_13_gram78_right.bind (run row10541Orientation.signs 5 0x976474304210a0434031)) = box10541_13_gram80_run0 := by decide +kernel

private theorem box10541_13_gram80_run : box10541_13_gram78_right.bind (run row10541Orientation.signs 5 0x976474304210a0434031) = box10541_13_gram80_run0 :=
  box10541_13_gram80_run0_eq

private def box10541_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram80_run0 0 0 3 6 (186300274118917) false).map Grid.toRows)
private def box10541_13_gram80_left : Option (Grid 12) := box10541_13_gram80_leftRows.map Grid.ofRows
private theorem box10541_13_gram80_left_eq : splitChild? row10541Orientation.signs box10541_13_gram80_run0 0 0 3 6 (186300274118917) false = box10541_13_gram80_left := by decide +kernel

private def box10541_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram80_run0 0 0 3 6 (186300274118917) true).map Grid.toRows)
private def box10541_13_gram80_right : Option (Grid 12) := box10541_13_gram80_rightRows.map Grid.ofRows
private theorem box10541_13_gram80_right_eq : splitChild? row10541Orientation.signs box10541_13_gram80_run0 0 0 3 6 (186300274118917) true = box10541_13_gram80_right := by decide +kernel

private def box10541_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram80_left.bind (run row10541Orientation.signs 13 0x9740742097104296908490629271976121706130607372637063))).map Grid.toRows)
private def box10541_13_gram81_run0 : Option (Grid 12) := box10541_13_gram81_run0Rows.map Grid.ofRows
private theorem box10541_13_gram81_run0_eq : (box10541_13_gram80_left.bind (run row10541Orientation.signs 13 0x9740742097104296908490629271976121706130607372637063)) = box10541_13_gram81_run0 := by decide +kernel

private theorem box10541_13_gram81_run : box10541_13_gram80_left.bind (run row10541Orientation.signs 13 0x9740742097104296908490629271976121706130607372637063) = box10541_13_gram81_run0 :=
  box10541_13_gram81_run0_eq

def box10541_13_gram81 : Tree 12 := .close 13 0x9740742097104296908490629271976121706130607372637063
private theorem box10541_13_gram81_checked : box10541_13_gram81.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram80_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram81_run (by decide +kernel)

private def box10541_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram80_right.bind (run row10541Orientation.signs 13 0x649292719761726142a042307130613021303276a07360737063))).map Grid.toRows)
private def box10541_13_gram82_run0 : Option (Grid 12) := box10541_13_gram82_run0Rows.map Grid.ofRows
private theorem box10541_13_gram82_run0_eq : (box10541_13_gram80_right.bind (run row10541Orientation.signs 13 0x649292719761726142a042307130613021303276a07360737063)) = box10541_13_gram82_run0 := by decide +kernel

private theorem box10541_13_gram82_run : box10541_13_gram80_right.bind (run row10541Orientation.signs 13 0x649292719761726142a042307130613021303276a07360737063) = box10541_13_gram82_run0 :=
  box10541_13_gram82_run0_eq

def box10541_13_gram82 : Tree 12 := .close 13 0x649292719761726142a042307130613021303276a07360737063
private theorem box10541_13_gram82_checked : box10541_13_gram82.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram80_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram82_run (by decide +kernel)

def box10541_13_gram80 : Tree 12 := .split 5 0x976474304210a0434031 3 6 (186300274118917) box10541_13_gram81 box10541_13_gram82
private theorem box10541_13_gram80_checked : box10541_13_gram80.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram78_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram80_run box10541_13_gram80_left_eq box10541_13_gram80_right_eq box10541_13_gram81_checked box10541_13_gram82_checked

def box10541_13_gram78 : Tree 12 := .split 0 0x0 3 4 (75566561247823) box10541_13_gram79 box10541_13_gram80
private theorem box10541_13_gram78_checked : box10541_13_gram78.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram74_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram78_run box10541_13_gram78_left_eq box10541_13_gram78_right_eq box10541_13_gram79_checked box10541_13_gram80_checked

def box10541_13_gram74 : Tree 12 := .split 10 0x4380213032104031438072602130327660737063 4 6 (-163640562402262) box10541_13_gram75 box10541_13_gram78
private theorem box10541_13_gram74_checked : box10541_13_gram74.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram74_run box10541_13_gram74_left_eq box10541_13_gram74_right_eq box10541_13_gram75_checked box10541_13_gram78_checked

def box10541_13_gram54 : Tree 12 := .split 2 0x90414031 3 6 (163640562402261) box10541_13_gram55 box10541_13_gram74
private theorem box10541_13_gram54_checked : box10541_13_gram54.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram54_run box10541_13_gram54_left_eq box10541_13_gram54_right_eq box10541_13_gram55_checked box10541_13_gram74_checked

private def box10541_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram53_right.bind (run row10541Orientation.signs 10 0x7083804343104031431040314310403143104031))).map Grid.toRows)
private def box10541_13_gram83_run0 : Option (Grid 12) := box10541_13_gram83_run0Rows.map Grid.ofRows
private theorem box10541_13_gram83_run0_eq : (box10541_13_gram53_right.bind (run row10541Orientation.signs 10 0x7083804343104031431040314310403143104031)) = box10541_13_gram83_run0 := by decide +kernel

private theorem box10541_13_gram83_run : box10541_13_gram53_right.bind (run row10541Orientation.signs 10 0x7083804343104031431040314310403143104031) = box10541_13_gram83_run0 :=
  box10541_13_gram83_run0_eq

private def box10541_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram83_run0 0 0 3 6 (163640562402261) false).map Grid.toRows)
private def box10541_13_gram83_left : Option (Grid 12) := box10541_13_gram83_leftRows.map Grid.ofRows
private theorem box10541_13_gram83_left_eq : splitChild? row10541Orientation.signs box10541_13_gram83_run0 0 0 3 6 (163640562402261) false = box10541_13_gram83_left := by decide +kernel

private def box10541_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram83_run0 0 0 3 6 (163640562402261) true).map Grid.toRows)
private def box10541_13_gram83_right : Option (Grid 12) := box10541_13_gram83_rightRows.map Grid.ofRows
private theorem box10541_13_gram83_right_eq : splitChild? row10541Orientation.signs box10541_13_gram83_run0 0 0 3 6 (163640562402261) true = box10541_13_gram83_right := by decide +kernel

private def box10541_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram83_left.bind (run row10541Orientation.signs 13 0x60738143804342109384403174304310a0437263706390414031))).map Grid.toRows)
private def box10541_13_gram84_run0 : Option (Grid 12) := box10541_13_gram84_run0Rows.map Grid.ofRows
private theorem box10541_13_gram84_run0_eq : (box10541_13_gram83_left.bind (run row10541Orientation.signs 13 0x60738143804342109384403174304310a0437263706390414031)) = box10541_13_gram84_run0 := by decide +kernel

private theorem box10541_13_gram84_run : box10541_13_gram83_left.bind (run row10541Orientation.signs 13 0x60738143804342109384403174304310a0437263706390414031) = box10541_13_gram84_run0 :=
  box10541_13_gram84_run0_eq

private def box10541_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram84_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box10541_13_gram84_left : Option (Grid 12) := box10541_13_gram84_leftRows.map Grid.ofRows
private theorem box10541_13_gram84_left_eq : splitChild? row10541Orientation.signs box10541_13_gram84_run0 0 0 4 6 (-163640562402262) false = box10541_13_gram84_left := by decide +kernel

private def box10541_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram84_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box10541_13_gram84_right : Option (Grid 12) := box10541_13_gram84_rightRows.map Grid.ofRows
private theorem box10541_13_gram84_right_eq : splitChild? row10541Orientation.signs box10541_13_gram84_run0 0 0 4 6 (-163640562402262) true = box10541_13_gram84_right := by decide +kernel

private def box10541_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram84_left.bind (run row10541Orientation.signs 32 0x90629231934090849062927198a02140213042969764726374a29062a0429271423132407430213097a642a372634263a9433240a394938442a3983193a4a394a9644263a643))).map Grid.toRows)
private def box10541_13_gram85_run0 : Option (Grid 12) := box10541_13_gram85_run0Rows.map Grid.ofRows
private theorem box10541_13_gram85_run0_eq : (box10541_13_gram84_left.bind (run row10541Orientation.signs 32 0x90629231934090849062927198a02140213042969764726374a29062a0429271423132407430213097a642a372634263a9433240a394938442a3983193a4a394a9644263a643)) = box10541_13_gram85_run0 := by decide +kernel

private def box10541_13_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram85_run0.bind (run row10541Orientation.signs 3 0x906292319340))).map Grid.toRows)
private def box10541_13_gram85_run32 : Option (Grid 12) := box10541_13_gram85_run32Rows.map Grid.ofRows
private theorem box10541_13_gram85_run32_eq : (box10541_13_gram85_run0.bind (run row10541Orientation.signs 3 0x906292319340)) = box10541_13_gram85_run32 := by decide +kernel

private theorem box10541_13_gram85_run : box10541_13_gram84_left.bind (run row10541Orientation.signs 35 0x90629231934090849062927198a02140213042969764726374a29062a0429271423132407430213097a642a372634263a9433240a394938442a3983193a4a394a9644263a643) = box10541_13_gram85_run32 :=
  run_from_eq row10541Orientation.signs 32 3 0x90629231934090849062927198a02140213042969764726374a29062a0429271423132407430213097a642a372634263a9433240a394938442a3983193a4a394a9644263a643 box10541_13_gram85_run0_eq (box10541_13_gram85_run32_eq)

def box10541_13_gram85 : Tree 12 := .close 35 0x90629231934090849062927198a02140213042969764726374a29062a0429271423132407430213097a642a372634263a9433240a394938442a3983193a4a394a9644263a643
private theorem box10541_13_gram85_checked : box10541_13_gram85.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram84_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram85_run (by decide +kernel)

private def box10541_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram84_right.bind (run row10541Orientation.signs 13 0xa98098409062a0429271423121307263324042969271a9649764))).map Grid.toRows)
private def box10541_13_gram86_run0 : Option (Grid 12) := box10541_13_gram86_run0Rows.map Grid.ofRows
private theorem box10541_13_gram86_run0_eq : (box10541_13_gram84_right.bind (run row10541Orientation.signs 13 0xa98098409062a0429271423121307263324042969271a9649764)) = box10541_13_gram86_run0 := by decide +kernel

private theorem box10541_13_gram86_run : box10541_13_gram84_right.bind (run row10541Orientation.signs 13 0xa98098409062a0429271423121307263324042969271a9649764) = box10541_13_gram86_run0 :=
  box10541_13_gram86_run0_eq

def box10541_13_gram86 : Tree 12 := .close 13 0xa98098409062a0429271423121307263324042969271a9649764
private theorem box10541_13_gram86_checked : box10541_13_gram86.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram86_run (by decide +kernel)

def box10541_13_gram84 : Tree 12 := .split 13 0x60738143804342109384403174304310a0437263706390414031 4 6 (-163640562402262) box10541_13_gram85 box10541_13_gram86
private theorem box10541_13_gram84_checked : box10541_13_gram84.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram84_run box10541_13_gram84_left_eq box10541_13_gram84_right_eq box10541_13_gram85_checked box10541_13_gram86_checked

private def box10541_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram83_right.bind (run row10541Orientation.signs 24 0x908490629871927197616140642042969764814374a29271726140314270217072606140743064306130421060737063))).map Grid.toRows)
private def box10541_13_gram87_run0 : Option (Grid 12) := box10541_13_gram87_run0Rows.map Grid.ofRows
private theorem box10541_13_gram87_run0_eq : (box10541_13_gram83_right.bind (run row10541Orientation.signs 24 0x908490629871927197616140642042969764814374a29271726140314270217072606140743064306130421060737063)) = box10541_13_gram87_run0 := by decide +kernel

private theorem box10541_13_gram87_run : box10541_13_gram83_right.bind (run row10541Orientation.signs 24 0x908490629871927197616140642042969764814374a29271726140314270217072606140743064306130421060737063) = box10541_13_gram87_run0 :=
  box10541_13_gram87_run0_eq

def box10541_13_gram87 : Tree 12 := .close 24 0x908490629871927197616140642042969764814374a29271726140314270217072606140743064306130421060737063
private theorem box10541_13_gram87_checked : box10541_13_gram87.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram87_run (by decide +kernel)

def box10541_13_gram83 : Tree 12 := .split 10 0x7083804343104031431040314310403143104031 3 6 (163640562402261) box10541_13_gram84 box10541_13_gram87
private theorem box10541_13_gram83_checked : box10541_13_gram83.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram83_run box10541_13_gram83_left_eq box10541_13_gram83_right_eq box10541_13_gram84_checked box10541_13_gram87_checked

def box10541_13_gram53 : Tree 12 := .split 1 0x4380 3 4 (99131384662645) box10541_13_gram54 box10541_13_gram83
private theorem box10541_13_gram53_checked : box10541_13_gram53.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram53_run box10541_13_gram53_left_eq box10541_13_gram53_right_eq box10541_13_gram54_checked box10541_13_gram83_checked

private theorem box10541_13_gram88_run : box10541_13_gram52_right.bind (run row10541Orientation.signs 0 0x0) = box10541_13_gram52_right :=
  run_from_zero row10541Orientation.signs 0 box10541_13_gram52_right

private def box10541_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram52_right 0 0 3 4 (99131384662645) false).map Grid.toRows)
private def box10541_13_gram88_left : Option (Grid 12) := box10541_13_gram88_leftRows.map Grid.ofRows
private theorem box10541_13_gram88_left_eq : splitChild? row10541Orientation.signs box10541_13_gram52_right 0 0 3 4 (99131384662645) false = box10541_13_gram88_left := by decide +kernel

private def box10541_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram52_right 0 0 3 4 (99131384662645) true).map Grid.toRows)
private def box10541_13_gram88_right : Option (Grid 12) := box10541_13_gram88_rightRows.map Grid.ofRows
private theorem box10541_13_gram88_right_eq : splitChild? row10541Orientation.signs box10541_13_gram52_right 0 0 3 4 (99131384662645) true = box10541_13_gram88_right := by decide +kernel

private def box10541_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram88_left.bind (run row10541Orientation.signs 6 0x403143804031438040314380))).map Grid.toRows)
private def box10541_13_gram89_run0 : Option (Grid 12) := box10541_13_gram89_run0Rows.map Grid.ofRows
private theorem box10541_13_gram89_run0_eq : (box10541_13_gram88_left.bind (run row10541Orientation.signs 6 0x403143804031438040314380)) = box10541_13_gram89_run0 := by decide +kernel

private theorem box10541_13_gram89_run : box10541_13_gram88_left.bind (run row10541Orientation.signs 6 0x403143804031438040314380) = box10541_13_gram89_run0 :=
  box10541_13_gram89_run0_eq

private def box10541_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram89_run0 0 0 3 6 (163640562402261) false).map Grid.toRows)
private def box10541_13_gram89_left : Option (Grid 12) := box10541_13_gram89_leftRows.map Grid.ofRows
private theorem box10541_13_gram89_left_eq : splitChild? row10541Orientation.signs box10541_13_gram89_run0 0 0 3 6 (163640562402261) false = box10541_13_gram89_left := by decide +kernel

private def box10541_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram89_run0 0 0 3 6 (163640562402261) true).map Grid.toRows)
private def box10541_13_gram89_right : Option (Grid 12) := box10541_13_gram89_rightRows.map Grid.ofRows
private theorem box10541_13_gram89_right_eq : splitChild? row10541Orientation.signs box10541_13_gram89_run0 0 0 3 6 (163640562402261) true = box10541_13_gram89_right := by decide +kernel

private def box10541_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram89_left.bind (run row10541Orientation.signs 1 0x6043))).map Grid.toRows)
private def box10541_13_gram90_run0 : Option (Grid 12) := box10541_13_gram90_run0Rows.map Grid.ofRows
private theorem box10541_13_gram90_run0_eq : (box10541_13_gram89_left.bind (run row10541Orientation.signs 1 0x6043)) = box10541_13_gram90_run0 := by decide +kernel

private theorem box10541_13_gram90_run : box10541_13_gram89_left.bind (run row10541Orientation.signs 1 0x6043) = box10541_13_gram90_run0 :=
  box10541_13_gram90_run0_eq

private def box10541_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram90_run0 0 0 4 6 (-93720155654973) false).map Grid.toRows)
private def box10541_13_gram90_left : Option (Grid 12) := box10541_13_gram90_leftRows.map Grid.ofRows
private theorem box10541_13_gram90_left_eq : splitChild? row10541Orientation.signs box10541_13_gram90_run0 0 0 4 6 (-93720155654973) false = box10541_13_gram90_left := by decide +kernel

private def box10541_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram90_run0 0 0 4 6 (-93720155654973) true).map Grid.toRows)
private def box10541_13_gram90_right : Option (Grid 12) := box10541_13_gram90_rightRows.map Grid.ofRows
private theorem box10541_13_gram90_right_eq : splitChild? row10541Orientation.signs box10541_13_gram90_run0 0 0 4 6 (-93720155654973) true = box10541_13_gram90_right := by decide +kernel

private theorem box10541_13_gram91_run : box10541_13_gram90_left.bind (run row10541Orientation.signs 0 0x0) = box10541_13_gram90_left :=
  run_from_zero row10541Orientation.signs 0 box10541_13_gram90_left

private def box10541_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram90_left 0 0 3 4 (75475711318732) false).map Grid.toRows)
private def box10541_13_gram91_left : Option (Grid 12) := box10541_13_gram91_leftRows.map Grid.ofRows
private theorem box10541_13_gram91_left_eq : splitChild? row10541Orientation.signs box10541_13_gram90_left 0 0 3 4 (75475711318732) false = box10541_13_gram91_left := by decide +kernel

private def box10541_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram90_left 0 0 3 4 (75475711318732) true).map Grid.toRows)
private def box10541_13_gram91_right : Option (Grid 12) := box10541_13_gram91_rightRows.map Grid.ofRows
private theorem box10541_13_gram91_right_eq : splitChild? row10541Orientation.signs box10541_13_gram90_left 0 0 3 4 (75475711318732) true = box10541_13_gram91_right := by decide +kernel

private def box10541_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram91_left.bind (run row10541Orientation.signs 3 0x643040836043))).map Grid.toRows)
private def box10541_13_gram92_run0 : Option (Grid 12) := box10541_13_gram92_run0Rows.map Grid.ofRows
private theorem box10541_13_gram92_run0_eq : (box10541_13_gram91_left.bind (run row10541Orientation.signs 3 0x643040836043)) = box10541_13_gram92_run0 := by decide +kernel

private theorem box10541_13_gram92_run : box10541_13_gram91_left.bind (run row10541Orientation.signs 3 0x643040836043) = box10541_13_gram92_run0 :=
  box10541_13_gram92_run0_eq

def box10541_13_gram92 : Tree 12 := .close 3 0x643040836043
private theorem box10541_13_gram92_checked : box10541_13_gram92.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram92_run (by decide +kernel)

private def box10541_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram91_right.bind (run row10541Orientation.signs 4 0x4063634060434031))).map Grid.toRows)
private def box10541_13_gram93_run0 : Option (Grid 12) := box10541_13_gram93_run0Rows.map Grid.ofRows
private theorem box10541_13_gram93_run0_eq : (box10541_13_gram91_right.bind (run row10541Orientation.signs 4 0x4063634060434031)) = box10541_13_gram93_run0 := by decide +kernel

private theorem box10541_13_gram93_run : box10541_13_gram91_right.bind (run row10541Orientation.signs 4 0x4063634060434031) = box10541_13_gram93_run0 :=
  box10541_13_gram93_run0_eq

def box10541_13_gram93 : Tree 12 := .close 4 0x4063634060434031
private theorem box10541_13_gram93_checked : box10541_13_gram93.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram93_run (by decide +kernel)

def box10541_13_gram91 : Tree 12 := .split 0 0x0 3 4 (75475711318732) box10541_13_gram92 box10541_13_gram93
private theorem box10541_13_gram91_checked : box10541_13_gram91.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram90_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram91_run box10541_13_gram91_left_eq box10541_13_gram91_right_eq box10541_13_gram92_checked box10541_13_gram93_checked

private def box10541_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram90_right.bind (run row10541Orientation.signs 4 0x6430406360436340))).map Grid.toRows)
private def box10541_13_gram94_run0 : Option (Grid 12) := box10541_13_gram94_run0Rows.map Grid.ofRows
private theorem box10541_13_gram94_run0_eq : (box10541_13_gram90_right.bind (run row10541Orientation.signs 4 0x6430406360436340)) = box10541_13_gram94_run0 := by decide +kernel

private theorem box10541_13_gram94_run : box10541_13_gram90_right.bind (run row10541Orientation.signs 4 0x6430406360436340) = box10541_13_gram94_run0 :=
  box10541_13_gram94_run0_eq

def box10541_13_gram94 : Tree 12 := .close 4 0x6430406360436340
private theorem box10541_13_gram94_checked : box10541_13_gram94.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram94_run (by decide +kernel)

def box10541_13_gram90 : Tree 12 := .split 1 0x6043 4 6 (-93720155654973) box10541_13_gram91 box10541_13_gram94
private theorem box10541_13_gram90_checked : box10541_13_gram90.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram89_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram90_run box10541_13_gram90_left_eq box10541_13_gram90_right_eq box10541_13_gram91_checked box10541_13_gram94_checked

private def box10541_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram89_right.bind (run row10541Orientation.signs 14 0x43802130321040314380403143804031438021303276807360737063))).map Grid.toRows)
private def box10541_13_gram95_run0 : Option (Grid 12) := box10541_13_gram95_run0Rows.map Grid.ofRows
private theorem box10541_13_gram95_run0_eq : (box10541_13_gram89_right.bind (run row10541Orientation.signs 14 0x43802130321040314380403143804031438021303276807360737063)) = box10541_13_gram95_run0 := by decide +kernel

private theorem box10541_13_gram95_run : box10541_13_gram89_right.bind (run row10541Orientation.signs 14 0x43802130321040314380403143804031438021303276807360737063) = box10541_13_gram95_run0 :=
  box10541_13_gram95_run0_eq

private def box10541_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram95_run0 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box10541_13_gram95_left : Option (Grid 12) := box10541_13_gram95_leftRows.map Grid.ofRows
private theorem box10541_13_gram95_left_eq : splitChild? row10541Orientation.signs box10541_13_gram95_run0 0 0 4 6 (-73001715535640) false = box10541_13_gram95_left := by decide +kernel

private def box10541_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram95_run0 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box10541_13_gram95_right : Option (Grid 12) := box10541_13_gram95_rightRows.map Grid.ofRows
private theorem box10541_13_gram95_right_eq : splitChild? row10541Orientation.signs box10541_13_gram95_run0 0 0 4 6 (-73001715535640) true = box10541_13_gram95_right := by decide +kernel

private theorem box10541_13_gram96_run : box10541_13_gram95_left.bind (run row10541Orientation.signs 0 0x0) = box10541_13_gram95_left :=
  run_from_zero row10541Orientation.signs 0 box10541_13_gram95_left

private def box10541_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram95_left 0 0 3 4 (75566561247823) false).map Grid.toRows)
private def box10541_13_gram96_left : Option (Grid 12) := box10541_13_gram96_leftRows.map Grid.ofRows
private theorem box10541_13_gram96_left_eq : splitChild? row10541Orientation.signs box10541_13_gram95_left 0 0 3 4 (75566561247823) false = box10541_13_gram96_left := by decide +kernel

private def box10541_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram95_left 0 0 3 4 (75566561247823) true).map Grid.toRows)
private def box10541_13_gram96_right : Option (Grid 12) := box10541_13_gram96_rightRows.map Grid.ofRows
private theorem box10541_13_gram96_right_eq : splitChild? row10541Orientation.signs box10541_13_gram95_left 0 0 3 4 (75566561247823) true = box10541_13_gram96_right := by decide +kernel

private def box10541_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram96_left.bind (run row10541Orientation.signs 25 0x6420429692717261618042702170726086407430613070868673814380436043438086408730421040838643804360434031))).map Grid.toRows)
private def box10541_13_gram97_run0 : Option (Grid 12) := box10541_13_gram97_run0Rows.map Grid.ofRows
private theorem box10541_13_gram97_run0_eq : (box10541_13_gram96_left.bind (run row10541Orientation.signs 25 0x6420429692717261618042702170726086407430613070868673814380436043438086408730421040838643804360434031)) = box10541_13_gram97_run0 := by decide +kernel

private theorem box10541_13_gram97_run : box10541_13_gram96_left.bind (run row10541Orientation.signs 25 0x6420429692717261618042702170726086407430613070868673814380436043438086408730421040838643804360434031) = box10541_13_gram97_run0 :=
  box10541_13_gram97_run0_eq

def box10541_13_gram97 : Tree 12 := .close 25 0x6420429692717261618042702170726086407430613070868673814380436043438086408730421040838643804360434031
private theorem box10541_13_gram97_checked : box10541_13_gram97.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram96_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram97_run (by decide +kernel)

private def box10541_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram96_right.bind (run row10541Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box10541_13_gram98_run0 : Option (Grid 12) := box10541_13_gram98_run0Rows.map Grid.ofRows
private theorem box10541_13_gram98_run0_eq : (box10541_13_gram96_right.bind (run row10541Orientation.signs 2 0x42104031)) = box10541_13_gram98_run0 := by decide +kernel

private theorem box10541_13_gram98_run : box10541_13_gram96_right.bind (run row10541Orientation.signs 2 0x42104031) = box10541_13_gram98_run0 :=
  box10541_13_gram98_run0_eq

private def box10541_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram98_run0 0 0 3 6 (186300274118917) false).map Grid.toRows)
private def box10541_13_gram98_left : Option (Grid 12) := box10541_13_gram98_leftRows.map Grid.ofRows
private theorem box10541_13_gram98_left_eq : splitChild? row10541Orientation.signs box10541_13_gram98_run0 0 0 3 6 (186300274118917) false = box10541_13_gram98_left := by decide +kernel

private def box10541_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram98_run0 0 0 3 6 (186300274118917) true).map Grid.toRows)
private def box10541_13_gram98_right : Option (Grid 12) := box10541_13_gram98_rightRows.map Grid.ofRows
private theorem box10541_13_gram98_right_eq : splitChild? row10541Orientation.signs box10541_13_gram98_run0 0 0 3 6 (186300274118917) true = box10541_13_gram98_right := by decide +kernel

private def box10541_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram98_left.bind (run row10541Orientation.signs 8 0x64204296927142702170743072637063))).map Grid.toRows)
private def box10541_13_gram99_run0 : Option (Grid 12) := box10541_13_gram99_run0Rows.map Grid.ofRows
private theorem box10541_13_gram99_run0_eq : (box10541_13_gram98_left.bind (run row10541Orientation.signs 8 0x64204296927142702170743072637063)) = box10541_13_gram99_run0 := by decide +kernel

private theorem box10541_13_gram99_run : box10541_13_gram98_left.bind (run row10541Orientation.signs 8 0x64204296927142702170743072637063) = box10541_13_gram99_run0 :=
  box10541_13_gram99_run0_eq

def box10541_13_gram99 : Tree 12 := .close 8 0x64204296927142702170743072637063
private theorem box10541_13_gram99_checked : box10541_13_gram99.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram98_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram99_run (by decide +kernel)

private def box10541_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram98_right.bind (run row10541Orientation.signs 17 0x709490749764706474a2906292717261972172607430423061302130327660737063))).map Grid.toRows)
private def box10541_13_gram100_run0 : Option (Grid 12) := box10541_13_gram100_run0Rows.map Grid.ofRows
private theorem box10541_13_gram100_run0_eq : (box10541_13_gram98_right.bind (run row10541Orientation.signs 17 0x709490749764706474a2906292717261972172607430423061302130327660737063)) = box10541_13_gram100_run0 := by decide +kernel

private theorem box10541_13_gram100_run : box10541_13_gram98_right.bind (run row10541Orientation.signs 17 0x709490749764706474a2906292717261972172607430423061302130327660737063) = box10541_13_gram100_run0 :=
  box10541_13_gram100_run0_eq

def box10541_13_gram100 : Tree 12 := .close 17 0x709490749764706474a2906292717261972172607430423061302130327660737063
private theorem box10541_13_gram100_checked : box10541_13_gram100.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram100_run (by decide +kernel)

def box10541_13_gram98 : Tree 12 := .split 2 0x42104031 3 6 (186300274118917) box10541_13_gram99 box10541_13_gram100
private theorem box10541_13_gram98_checked : box10541_13_gram98.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram96_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram98_run box10541_13_gram98_left_eq box10541_13_gram98_right_eq box10541_13_gram99_checked box10541_13_gram100_checked

def box10541_13_gram96 : Tree 12 := .split 0 0x0 3 4 (75566561247823) box10541_13_gram97 box10541_13_gram98
private theorem box10541_13_gram96_checked : box10541_13_gram96.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram96_run box10541_13_gram96_left_eq box10541_13_gram96_right_eq box10541_13_gram97_checked box10541_13_gram98_checked

private def box10541_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram95_right.bind (run row10541Orientation.signs 15 0x624042306420432042103276604363402130427632766043726063406043))).map Grid.toRows)
private def box10541_13_gram101_run0 : Option (Grid 12) := box10541_13_gram101_run0Rows.map Grid.ofRows
private theorem box10541_13_gram101_run0_eq : (box10541_13_gram95_right.bind (run row10541Orientation.signs 15 0x624042306420432042103276604363402130427632766043726063406043)) = box10541_13_gram101_run0 := by decide +kernel

private theorem box10541_13_gram101_run : box10541_13_gram95_right.bind (run row10541Orientation.signs 15 0x624042306420432042103276604363402130427632766043726063406043) = box10541_13_gram101_run0 :=
  box10541_13_gram101_run0_eq

def box10541_13_gram101 : Tree 12 := .close 15 0x624042306420432042103276604363402130427632766043726063406043
private theorem box10541_13_gram101_checked : box10541_13_gram101.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram101_run (by decide +kernel)

def box10541_13_gram95 : Tree 12 := .split 14 0x43802130321040314380403143804031438021303276807360737063 4 6 (-73001715535640) box10541_13_gram96 box10541_13_gram101
private theorem box10541_13_gram95_checked : box10541_13_gram95.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram95_run box10541_13_gram95_left_eq box10541_13_gram95_right_eq box10541_13_gram96_checked box10541_13_gram101_checked

def box10541_13_gram89 : Tree 12 := .split 6 0x403143804031438040314380 3 6 (163640562402261) box10541_13_gram90 box10541_13_gram95
private theorem box10541_13_gram89_checked : box10541_13_gram89.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box10541_13_gram89_run box10541_13_gram89_left_eq box10541_13_gram89_right_eq box10541_13_gram90_checked box10541_13_gram95_checked

private def box10541_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram88_right.bind (run row10541Orientation.signs 18 0x607340314310708380434031431040314310403143104031431040314310403143104031))).map Grid.toRows)
private def box10541_13_gram102_run0 : Option (Grid 12) := box10541_13_gram102_run0Rows.map Grid.ofRows
private theorem box10541_13_gram102_run0_eq : (box10541_13_gram88_right.bind (run row10541Orientation.signs 18 0x607340314310708380434031431040314310403143104031431040314310403143104031)) = box10541_13_gram102_run0 := by decide +kernel

private theorem box10541_13_gram102_run : box10541_13_gram88_right.bind (run row10541Orientation.signs 18 0x607340314310708380434031431040314310403143104031431040314310403143104031) = box10541_13_gram102_run0 :=
  box10541_13_gram102_run0_eq

private def box10541_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram102_run0 0 0 3 6 (163640562402261) false).map Grid.toRows)
private def box10541_13_gram102_left : Option (Grid 12) := box10541_13_gram102_leftRows.map Grid.ofRows
private theorem box10541_13_gram102_left_eq : splitChild? row10541Orientation.signs box10541_13_gram102_run0 0 0 3 6 (163640562402261) false = box10541_13_gram102_left := by decide +kernel

private def box10541_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_13_gram102_run0 0 0 3 6 (163640562402261) true).map Grid.toRows)
private def box10541_13_gram102_right : Option (Grid 12) := box10541_13_gram102_rightRows.map Grid.ofRows
private theorem box10541_13_gram102_right_eq : splitChild? row10541Orientation.signs box10541_13_gram102_run0 0 0 3 6 (163640562402261) true = box10541_13_gram102_right := by decide +kernel

private def box10541_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram102_left.bind (run row10541Orientation.signs 5 0x63406043403164304310))).map Grid.toRows)
private def box10541_13_gram103_run0 : Option (Grid 12) := box10541_13_gram103_run0Rows.map Grid.ofRows
private theorem box10541_13_gram103_run0_eq : (box10541_13_gram102_left.bind (run row10541Orientation.signs 5 0x63406043403164304310)) = box10541_13_gram103_run0 := by decide +kernel

private theorem box10541_13_gram103_run : box10541_13_gram102_left.bind (run row10541Orientation.signs 5 0x63406043403164304310) = box10541_13_gram103_run0 :=
  box10541_13_gram103_run0_eq

def box10541_13_gram103 : Tree 12 := .close 5 0x63406043403164304310
private theorem box10541_13_gram103_checked : box10541_13_gram103.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram102_left = true :=
  Tree.checkToFrom_close_eq box10541_13_gram103_run (by decide +kernel)

private def box10541_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_13_gram102_right.bind (run row10541Orientation.signs 17 0x743074204296706474a2927172614270217072606140743064306130421060737063))).map Grid.toRows)
private def box10541_13_gram104_run0 : Option (Grid 12) := box10541_13_gram104_run0Rows.map Grid.ofRows
private theorem box10541_13_gram104_run0_eq : (box10541_13_gram102_right.bind (run row10541Orientation.signs 17 0x743074204296706474a2927172614270217072606140743064306130421060737063)) = box10541_13_gram104_run0 := by decide +kernel

private theorem box10541_13_gram104_run : box10541_13_gram102_right.bind (run row10541Orientation.signs 17 0x743074204296706474a2927172614270217072606140743064306130421060737063) = box10541_13_gram104_run0 :=
  box10541_13_gram104_run0_eq

def box10541_13_gram104 : Tree 12 := .close 17 0x743074204296706474a2927172614270217072606140743064306130421060737063
private theorem box10541_13_gram104_checked : box10541_13_gram104.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box10541_13_gram104_run (by decide +kernel)

def box10541_13_gram102 : Tree 12 := .split 18 0x607340314310708380434031431040314310403143104031431040314310403143104031 3 6 (163640562402261) box10541_13_gram103 box10541_13_gram104
private theorem box10541_13_gram102_checked : box10541_13_gram102.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram102_run box10541_13_gram102_left_eq box10541_13_gram102_right_eq box10541_13_gram103_checked box10541_13_gram104_checked

def box10541_13_gram88 : Tree 12 := .split 0 0x0 3 4 (99131384662645) box10541_13_gram89 box10541_13_gram102
private theorem box10541_13_gram88_checked : box10541_13_gram88.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram88_run box10541_13_gram88_left_eq box10541_13_gram88_right_eq box10541_13_gram89_checked box10541_13_gram102_checked

def box10541_13_gram52 : Tree 12 := .split 1 0x6073 4 6 (-118321138968951) box10541_13_gram53 box10541_13_gram88
theorem box10541_13_gram52_checked : box10541_13_gram52.checkToFrom row10541Orientation.signs (fun _ => false) box10541_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box10541_13_gram52_run box10541_13_gram52_left_eq box10541_13_gram52_right_eq box10541_13_gram53_checked box10541_13_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
