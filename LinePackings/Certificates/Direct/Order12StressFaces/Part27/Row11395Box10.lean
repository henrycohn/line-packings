module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11395_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11395_10_start : Option (Grid 12) := box11395_10_startRows.map Grid.ofRows
private theorem box11395_10_start_eq : (some (angleStart row11395Pattern row11395Cuts (207482242207841, 207851678114774))) = box11395_10_start := by decide +kernel

private def box11395_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_start.bind (run row11395Orientation.signs 10 0x4031327043817081a18442537053814363724381))).map Grid.toRows)
private def box11395_10_gram0_run0 : Option (Grid 12) := box11395_10_gram0_run0Rows.map Grid.ofRows
private theorem box11395_10_gram0_run0_eq : (box11395_10_start.bind (run row11395Orientation.signs 10 0x4031327043817081a18442537053814363724381)) = box11395_10_gram0_run0 := by decide +kernel

private theorem box11395_10_gram0_run : box11395_10_start.bind (run row11395Orientation.signs 10 0x4031327043817081a18442537053814363724381) = box11395_10_gram0_run0 :=
  box11395_10_gram0_run0_eq

private def box11395_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram0_run0 0 0 3 6 (65006945710788) false).map Grid.toRows)
private def box11395_10_gram0_left : Option (Grid 12) := box11395_10_gram0_leftRows.map Grid.ofRows
private theorem box11395_10_gram0_left_eq : splitChild? row11395Orientation.signs box11395_10_gram0_run0 0 0 3 6 (65006945710788) false = box11395_10_gram0_left := by decide +kernel

private def box11395_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram0_run0 0 0 3 6 (65006945710788) true).map Grid.toRows)
private def box11395_10_gram0_right : Option (Grid 12) := box11395_10_gram0_rightRows.map Grid.ofRows
private theorem box11395_10_gram0_right_eq : splitChild? row11395Orientation.signs box11395_10_gram0_run0 0 0 3 6 (65006945710788) true = box11395_10_gram0_right := by decide +kernel

private theorem box11395_10_gram1_run : box11395_10_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_10_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_10_gram0_left

private def box11395_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram0_left 0 0 3 6 (-6415420491205) false).map Grid.toRows)
private def box11395_10_gram1_left : Option (Grid 12) := box11395_10_gram1_leftRows.map Grid.ofRows
private theorem box11395_10_gram1_left_eq : splitChild? row11395Orientation.signs box11395_10_gram0_left 0 0 3 6 (-6415420491205) false = box11395_10_gram1_left := by decide +kernel

private def box11395_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram0_left 0 0 3 6 (-6415420491205) true).map Grid.toRows)
private def box11395_10_gram1_right : Option (Grid 12) := box11395_10_gram1_rightRows.map Grid.ofRows
private theorem box11395_10_gram1_right_eq : splitChild? row11395Orientation.signs box11395_10_gram0_left 0 0 3 6 (-6415420491205) true = box11395_10_gram1_right := by decide +kernel

private def box11395_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram1_left.bind (run row11395Orientation.signs 3 0x327661737653))).map Grid.toRows)
private def box11395_10_gram2_run0 : Option (Grid 12) := box11395_10_gram2_run0Rows.map Grid.ofRows
private theorem box11395_10_gram2_run0_eq : (box11395_10_gram1_left.bind (run row11395Orientation.signs 3 0x327661737653)) = box11395_10_gram2_run0 := by decide +kernel

private theorem box11395_10_gram2_run : box11395_10_gram1_left.bind (run row11395Orientation.signs 3 0x327661737653) = box11395_10_gram2_run0 :=
  box11395_10_gram2_run0_eq

private def box11395_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram2_run0 0 0 2 3 (60974499781534) false).map Grid.toRows)
private def box11395_10_gram2_left : Option (Grid 12) := box11395_10_gram2_leftRows.map Grid.ofRows
private theorem box11395_10_gram2_left_eq : splitChild? row11395Orientation.signs box11395_10_gram2_run0 0 0 2 3 (60974499781534) false = box11395_10_gram2_left := by decide +kernel

private def box11395_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram2_run0 0 0 2 3 (60974499781534) true).map Grid.toRows)
private def box11395_10_gram2_right : Option (Grid 12) := box11395_10_gram2_rightRows.map Grid.ofRows
private theorem box11395_10_gram2_right_eq : splitChild? row11395Orientation.signs box11395_10_gram2_run0 0 0 2 3 (60974499781534) true = box11395_10_gram2_right := by decide +kernel

private def box11395_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram2_left.bind (run row11395Orientation.signs 13 0xa582a3726372a1726172a2767285765382536452653282712130))).map Grid.toRows)
private def box11395_10_gram3_run0 : Option (Grid 12) := box11395_10_gram3_run0Rows.map Grid.ofRows
private theorem box11395_10_gram3_run0_eq : (box11395_10_gram2_left.bind (run row11395Orientation.signs 13 0xa582a3726372a1726172a2767285765382536452653282712130)) = box11395_10_gram3_run0 := by decide +kernel

private theorem box11395_10_gram3_run : box11395_10_gram2_left.bind (run row11395Orientation.signs 13 0xa582a3726372a1726172a2767285765382536452653282712130) = box11395_10_gram3_run0 :=
  box11395_10_gram3_run0_eq

private def box11395_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram3_run0 0 0 3 6 (-39343007509391) false).map Grid.toRows)
private def box11395_10_gram3_left : Option (Grid 12) := box11395_10_gram3_leftRows.map Grid.ofRows
private theorem box11395_10_gram3_left_eq : splitChild? row11395Orientation.signs box11395_10_gram3_run0 0 0 3 6 (-39343007509391) false = box11395_10_gram3_left := by decide +kernel

private def box11395_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram3_run0 0 0 3 6 (-39343007509391) true).map Grid.toRows)
private def box11395_10_gram3_right : Option (Grid 12) := box11395_10_gram3_rightRows.map Grid.ofRows
private theorem box11395_10_gram3_right_eq : splitChild? row11395Orientation.signs box11395_10_gram3_run0 0 0 3 6 (-39343007509391) true = box11395_10_gram3_right := by decide +kernel

private def box11395_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram3_left.bind (run row11395Orientation.signs 13 0x10636032326163212130321061a721a7a276a176765365326132))).map Grid.toRows)
private def box11395_10_gram4_run0 : Option (Grid 12) := box11395_10_gram4_run0Rows.map Grid.ofRows
private theorem box11395_10_gram4_run0_eq : (box11395_10_gram3_left.bind (run row11395Orientation.signs 13 0x10636032326163212130321061a721a7a276a176765365326132)) = box11395_10_gram4_run0 := by decide +kernel

private theorem box11395_10_gram4_run : box11395_10_gram3_left.bind (run row11395Orientation.signs 13 0x10636032326163212130321061a721a7a276a176765365326132) = box11395_10_gram4_run0 :=
  box11395_10_gram4_run0_eq

def box11395_10_gram4 : Tree 12 := .close 13 0x10636032326163212130321061a721a7a276a176765365326132
private theorem box11395_10_gram4_checked : box11395_10_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11395_10_gram4_run (by decide +kernel)

private theorem box11395_10_gram5_run : box11395_10_gram3_right.bind (run row11395Orientation.signs 0 0x0) = box11395_10_gram3_right :=
  run_from_zero row11395Orientation.signs 0 box11395_10_gram3_right

private def box11395_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram3_right 0 0 2 3 (42690109322892) false).map Grid.toRows)
private def box11395_10_gram5_left : Option (Grid 12) := box11395_10_gram5_leftRows.map Grid.ofRows
private theorem box11395_10_gram5_left_eq : splitChild? row11395Orientation.signs box11395_10_gram3_right 0 0 2 3 (42690109322892) false = box11395_10_gram5_left := by decide +kernel

private def box11395_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram3_right 0 0 2 3 (42690109322892) true).map Grid.toRows)
private def box11395_10_gram5_right : Option (Grid 12) := box11395_10_gram5_rightRows.map Grid.ofRows
private theorem box11395_10_gram5_right_eq : splitChild? row11395Orientation.signs box11395_10_gram3_right 0 0 2 3 (42690109322892) true = box11395_10_gram5_right := by decide +kernel

private def box11395_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram5_left.bind (run row11395Orientation.signs 32 0x64b9b4a9a475a58374536453ba72b43274324321a365a583b26321634253b3724361645096b861a7b276a2767285a365a58386537653645382535062653264327132613260325032a2712130))).map Grid.toRows)
private def box11395_10_gram6_run0 : Option (Grid 12) := box11395_10_gram6_run0Rows.map Grid.ofRows
private theorem box11395_10_gram6_run0_eq : (box11395_10_gram5_left.bind (run row11395Orientation.signs 32 0x64b9b4a9a475a58374536453ba72b43274324321a365a583b26321634253b3724361645096b861a7b276a2767285a365a58386537653645382535062653264327132613260325032a2712130)) = box11395_10_gram6_run0 := by decide +kernel

private def box11395_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram6_run0.bind (run row11395Orientation.signs 6 0x64b9b4a9a475a58374536453))).map Grid.toRows)
private def box11395_10_gram6_run32 : Option (Grid 12) := box11395_10_gram6_run32Rows.map Grid.ofRows
private theorem box11395_10_gram6_run32_eq : (box11395_10_gram6_run0.bind (run row11395Orientation.signs 6 0x64b9b4a9a475a58374536453)) = box11395_10_gram6_run32 := by decide +kernel

private theorem box11395_10_gram6_run : box11395_10_gram5_left.bind (run row11395Orientation.signs 38 0x64b9b4a9a475a58374536453ba72b43274324321a365a583b26321634253b3724361645096b861a7b276a2767285a365a58386537653645382535062653264327132613260325032a2712130) = box11395_10_gram6_run32 :=
  run_from_eq row11395Orientation.signs 32 6 0x64b9b4a9a475a58374536453ba72b43274324321a365a583b26321634253b3724361645096b861a7b276a2767285a365a58386537653645382535062653264327132613260325032a2712130 box11395_10_gram6_run0_eq (box11395_10_gram6_run32_eq)

def box11395_10_gram6 : Tree 12 := .close 38 0x64b9b4a9a475a58374536453ba72b43274324321a365a583b26321634253b3724361645096b861a7b276a2767285a365a58386537653645382535062653264327132613260325032a2712130
private theorem box11395_10_gram6_checked : box11395_10_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box11395_10_gram6_run (by decide +kernel)

private def box11395_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_10_gram7_run0 : Option (Grid 12) := box11395_10_gram7_run0Rows.map Grid.ofRows
private theorem box11395_10_gram7_run0_eq : (box11395_10_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_10_gram7_run0 := by decide +kernel

private theorem box11395_10_gram7_run : box11395_10_gram5_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_10_gram7_run0 :=
  box11395_10_gram7_run0_eq

def box11395_10_gram7 : Tree 12 := .close 3 0x304140212130
private theorem box11395_10_gram7_checked : box11395_10_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram7_run (by decide +kernel)

def box11395_10_gram5 : Tree 12 := .split 0 0x0 2 3 (42690109322892) box11395_10_gram6 box11395_10_gram7
private theorem box11395_10_gram5_checked : box11395_10_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11395_10_gram5_run box11395_10_gram5_left_eq box11395_10_gram5_right_eq box11395_10_gram6_checked box11395_10_gram7_checked

def box11395_10_gram3 : Tree 12 := .split 13 0xa582a3726372a1726172a2767285765382536452653282712130 3 6 (-39343007509391) box11395_10_gram4 box11395_10_gram5
private theorem box11395_10_gram3_checked : box11395_10_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram3_run box11395_10_gram3_left_eq box11395_10_gram3_right_eq box11395_10_gram4_checked box11395_10_gram5_checked

private def box11395_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_10_gram8_run0 : Option (Grid 12) := box11395_10_gram8_run0Rows.map Grid.ofRows
private theorem box11395_10_gram8_run0_eq : (box11395_10_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_10_gram8_run0 := by decide +kernel

private theorem box11395_10_gram8_run : box11395_10_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_10_gram8_run0 :=
  box11395_10_gram8_run0_eq

def box11395_10_gram8 : Tree 12 := .close 3 0x304140212130
private theorem box11395_10_gram8_checked : box11395_10_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram8_run (by decide +kernel)

def box11395_10_gram2 : Tree 12 := .split 3 0x327661737653 2 3 (60974499781534) box11395_10_gram3 box11395_10_gram8
private theorem box11395_10_gram2_checked : box11395_10_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram2_run box11395_10_gram2_left_eq box11395_10_gram2_right_eq box11395_10_gram3_checked box11395_10_gram8_checked

private theorem box11395_10_gram9_run : box11395_10_gram1_right.bind (run row11395Orientation.signs 0 0x0) = box11395_10_gram1_right :=
  run_from_zero row11395Orientation.signs 0 box11395_10_gram1_right

private def box11395_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram1_right 0 0 2 3 (81262723119517) false).map Grid.toRows)
private def box11395_10_gram9_left : Option (Grid 12) := box11395_10_gram9_leftRows.map Grid.ofRows
private theorem box11395_10_gram9_left_eq : splitChild? row11395Orientation.signs box11395_10_gram1_right 0 0 2 3 (81262723119517) false = box11395_10_gram9_left := by decide +kernel

private def box11395_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram1_right 0 0 2 3 (81262723119517) true).map Grid.toRows)
private def box11395_10_gram9_right : Option (Grid 12) := box11395_10_gram9_rightRows.map Grid.ofRows
private theorem box11395_10_gram9_right_eq : splitChild? row11395Orientation.signs box11395_10_gram1_right 0 0 2 3 (81262723119517) true = box11395_10_gram9_right := by decide +kernel

private def box11395_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram9_left.bind (run row11395Orientation.signs 3 0x603282712130))).map Grid.toRows)
private def box11395_10_gram10_run0 : Option (Grid 12) := box11395_10_gram10_run0Rows.map Grid.ofRows
private theorem box11395_10_gram10_run0_eq : (box11395_10_gram9_left.bind (run row11395Orientation.signs 3 0x603282712130)) = box11395_10_gram10_run0 := by decide +kernel

private theorem box11395_10_gram10_run : box11395_10_gram9_left.bind (run row11395Orientation.signs 3 0x603282712130) = box11395_10_gram10_run0 :=
  box11395_10_gram10_run0_eq

private def box11395_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram10_run0 0 0 3 6 (29295762609791) false).map Grid.toRows)
private def box11395_10_gram10_left : Option (Grid 12) := box11395_10_gram10_leftRows.map Grid.ofRows
private theorem box11395_10_gram10_left_eq : splitChild? row11395Orientation.signs box11395_10_gram10_run0 0 0 3 6 (29295762609791) false = box11395_10_gram10_left := by decide +kernel

private def box11395_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram10_run0 0 0 3 6 (29295762609791) true).map Grid.toRows)
private def box11395_10_gram10_right : Option (Grid 12) := box11395_10_gram10_rightRows.map Grid.ofRows
private theorem box11395_10_gram10_right_eq : splitChild? row11395Orientation.signs box11395_10_gram10_run0 0 0 3 6 (29295762609791) true = box11395_10_gram10_right := by decide +kernel

private theorem box11395_10_gram11_run : box11395_10_gram10_left.bind (run row11395Orientation.signs 0 0x0) = box11395_10_gram10_left :=
  run_from_zero row11395Orientation.signs 0 box11395_10_gram10_left

private def box11395_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram10_left 0 0 2 3 (52834220991883) false).map Grid.toRows)
private def box11395_10_gram11_left : Option (Grid 12) := box11395_10_gram11_leftRows.map Grid.ofRows
private theorem box11395_10_gram11_left_eq : splitChild? row11395Orientation.signs box11395_10_gram10_left 0 0 2 3 (52834220991883) false = box11395_10_gram11_left := by decide +kernel

private def box11395_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram10_left 0 0 2 3 (52834220991883) true).map Grid.toRows)
private def box11395_10_gram11_right : Option (Grid 12) := box11395_10_gram11_rightRows.map Grid.ofRows
private theorem box11395_10_gram11_right_eq : splitChild? row11395Orientation.signs box11395_10_gram10_left 0 0 2 3 (52834220991883) true = box11395_10_gram11_right := by decide +kernel

private def box11395_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram11_left.bind (run row11395Orientation.signs 32 0xa365b263b372b072a583b263b372b263b372b263b3724210b263b372b263b3724031b263b3724381b2638143b372a2718170a365b263b372a17271327032a586a286b2767285865376538253645265322130))).map Grid.toRows)
private def box11395_10_gram12_run0 : Option (Grid 12) := box11395_10_gram12_run0Rows.map Grid.ofRows
private theorem box11395_10_gram12_run0_eq : (box11395_10_gram11_left.bind (run row11395Orientation.signs 32 0xa365b263b372b072a583b263b372b263b372b263b3724210b263b372b263b3724031b263b3724381b2638143b372a2718170a365b263b372a17271327032a586a286b2767285865376538253645265322130)) = box11395_10_gram12_run0 := by decide +kernel

private def box11395_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram12_run0.bind (run row11395Orientation.signs 9 0xa365b263b372b072a583b263b372b263b372))).map Grid.toRows)
private def box11395_10_gram12_run32 : Option (Grid 12) := box11395_10_gram12_run32Rows.map Grid.ofRows
private theorem box11395_10_gram12_run32_eq : (box11395_10_gram12_run0.bind (run row11395Orientation.signs 9 0xa365b263b372b072a583b263b372b263b372)) = box11395_10_gram12_run32 := by decide +kernel

private theorem box11395_10_gram12_run : box11395_10_gram11_left.bind (run row11395Orientation.signs 41 0xa365b263b372b072a583b263b372b263b372b263b3724210b263b372b263b3724031b263b3724381b2638143b372a2718170a365b263b372a17271327032a586a286b2767285865376538253645265322130) = box11395_10_gram12_run32 :=
  run_from_eq row11395Orientation.signs 32 9 0xa365b263b372b072a583b263b372b263b372b263b3724210b263b372b263b3724031b263b3724381b2638143b372a2718170a365b263b372a17271327032a586a286b2767285865376538253645265322130 box11395_10_gram12_run0_eq (box11395_10_gram12_run32_eq)

private def box11395_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram12_run32 0 0 3 6 (11440171059293) false).map Grid.toRows)
private def box11395_10_gram12_left : Option (Grid 12) := box11395_10_gram12_leftRows.map Grid.ofRows
private theorem box11395_10_gram12_left_eq : splitChild? row11395Orientation.signs box11395_10_gram12_run32 0 0 3 6 (11440171059293) false = box11395_10_gram12_left := by decide +kernel

private def box11395_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram12_run32 0 0 3 6 (11440171059293) true).map Grid.toRows)
private def box11395_10_gram12_right : Option (Grid 12) := box11395_10_gram12_rightRows.map Grid.ofRows
private theorem box11395_10_gram12_right_eq : splitChild? row11395Orientation.signs box11395_10_gram12_run32 0 0 3 6 (11440171059293) true = box11395_10_gram12_right := by decide +kernel

private def box11395_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram12_left.bind (run row11395Orientation.signs 23 0x4063403140b864a843a8a365a583a4b9a365a583ba72b480a286a365b084a583b263b0638653b372653264326032))).map Grid.toRows)
private def box11395_10_gram13_run0 : Option (Grid 12) := box11395_10_gram13_run0Rows.map Grid.ofRows
private theorem box11395_10_gram13_run0_eq : (box11395_10_gram12_left.bind (run row11395Orientation.signs 23 0x4063403140b864a843a8a365a583a4b9a365a583ba72b480a286a365b084a583b263b0638653b372653264326032)) = box11395_10_gram13_run0 := by decide +kernel

private theorem box11395_10_gram13_run : box11395_10_gram12_left.bind (run row11395Orientation.signs 23 0x4063403140b864a843a8a365a583a4b9a365a583ba72b480a286a365b084a583b263b0638653b372653264326032) = box11395_10_gram13_run0 :=
  box11395_10_gram13_run0_eq

def box11395_10_gram13 : Tree 12 := .close 23 0x4063403140b864a843a8a365a583a4b9a365a583ba72b480a286a365b084a583b263b0638653b372653264326032
private theorem box11395_10_gram13_checked : box11395_10_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box11395_10_gram13_run (by decide +kernel)

private def box11395_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram12_right.bind (run row11395Orientation.signs 32 0x5064506364536543604340314360431040b864a880b3b0636453b37240314310a4b940b880b3b263b063ba72b372b480a286b084b263b0638653b37265326032b480))).map Grid.toRows)
private def box11395_10_gram14_run0 : Option (Grid 12) := box11395_10_gram14_run0Rows.map Grid.ofRows
private theorem box11395_10_gram14_run0_eq : (box11395_10_gram12_right.bind (run row11395Orientation.signs 32 0x5064506364536543604340314360431040b864a880b3b0636453b37240314310a4b940b880b3b263b063ba72b372b480a286b084b263b0638653b37265326032b480)) = box11395_10_gram14_run0 := by decide +kernel

private def box11395_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram14_run0.bind (run row11395Orientation.signs 1 0x5064))).map Grid.toRows)
private def box11395_10_gram14_run32 : Option (Grid 12) := box11395_10_gram14_run32Rows.map Grid.ofRows
private theorem box11395_10_gram14_run32_eq : (box11395_10_gram14_run0.bind (run row11395Orientation.signs 1 0x5064)) = box11395_10_gram14_run32 := by decide +kernel

private theorem box11395_10_gram14_run : box11395_10_gram12_right.bind (run row11395Orientation.signs 33 0x5064506364536543604340314360431040b864a880b3b0636453b37240314310a4b940b880b3b263b063ba72b372b480a286b084b263b0638653b37265326032b480) = box11395_10_gram14_run32 :=
  run_from_eq row11395Orientation.signs 32 1 0x5064506364536543604340314360431040b864a880b3b0636453b37240314310a4b940b880b3b263b063ba72b372b480a286b084b263b0638653b37265326032b480 box11395_10_gram14_run0_eq (box11395_10_gram14_run32_eq)

def box11395_10_gram14 : Tree 12 := .close 33 0x5064506364536543604340314360431040b864a880b3b0636453b37240314310a4b940b880b3b263b063ba72b372b480a286b084b263b0638653b37265326032b480
private theorem box11395_10_gram14_checked : box11395_10_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram14_run (by decide +kernel)

def box11395_10_gram12 : Tree 12 := .split 41 0xa365b263b372b072a583b263b372b263b372b263b3724210b263b372b263b3724031b263b3724381b2638143b372a2718170a365b263b372a17271327032a586a286b2767285865376538253645265322130 3 6 (11440171059293) box11395_10_gram13 box11395_10_gram14
private theorem box11395_10_gram12_checked : box11395_10_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram12_run box11395_10_gram12_left_eq box11395_10_gram12_right_eq box11395_10_gram13_checked box11395_10_gram14_checked

private def box11395_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram11_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_10_gram15_run0 : Option (Grid 12) := box11395_10_gram15_run0Rows.map Grid.ofRows
private theorem box11395_10_gram15_run0_eq : (box11395_10_gram11_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_10_gram15_run0 := by decide +kernel

private theorem box11395_10_gram15_run : box11395_10_gram11_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_10_gram15_run0 :=
  box11395_10_gram15_run0_eq

def box11395_10_gram15 : Tree 12 := .close 3 0x304140212130
private theorem box11395_10_gram15_checked : box11395_10_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram15_run (by decide +kernel)

def box11395_10_gram11 : Tree 12 := .split 0 0x0 2 3 (52834220991883) box11395_10_gram12 box11395_10_gram15
private theorem box11395_10_gram11_checked : box11395_10_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram11_run box11395_10_gram11_left_eq box11395_10_gram11_right_eq box11395_10_gram12_checked box11395_10_gram15_checked

private def box11395_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram10_right.bind (run row11395Orientation.signs 3 0x645265326130))).map Grid.toRows)
private def box11395_10_gram16_run0 : Option (Grid 12) := box11395_10_gram16_run0Rows.map Grid.ofRows
private theorem box11395_10_gram16_run0_eq : (box11395_10_gram10_right.bind (run row11395Orientation.signs 3 0x645265326130)) = box11395_10_gram16_run0 := by decide +kernel

private theorem box11395_10_gram16_run : box11395_10_gram10_right.bind (run row11395Orientation.signs 3 0x645265326130) = box11395_10_gram16_run0 :=
  box11395_10_gram16_run0_eq

private def box11395_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram16_run0 0 0 2 3 (52834220991883) false).map Grid.toRows)
private def box11395_10_gram16_left : Option (Grid 12) := box11395_10_gram16_leftRows.map Grid.ofRows
private theorem box11395_10_gram16_left_eq : splitChild? row11395Orientation.signs box11395_10_gram16_run0 0 0 2 3 (52834220991883) false = box11395_10_gram16_left := by decide +kernel

private def box11395_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram16_run0 0 0 2 3 (52834220991883) true).map Grid.toRows)
private def box11395_10_gram16_right : Option (Grid 12) := box11395_10_gram16_rightRows.map Grid.ofRows
private theorem box11395_10_gram16_right_eq : splitChild? row11395Orientation.signs box11395_10_gram16_run0 0 0 2 3 (52834220991883) true = box11395_10_gram16_right := by decide +kernel

private def box11395_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram16_left.bind (run row11395Orientation.signs 32 0xb08480b3b263b372b072b480b084b263b372b072b263b372b263b372b263b3724031b263b3724381b2638143b37243818170b263b3727032b27672857653825365322130))).map Grid.toRows)
private def box11395_10_gram17_run0 : Option (Grid 12) := box11395_10_gram17_run0Rows.map Grid.ofRows
private theorem box11395_10_gram17_run0_eq : (box11395_10_gram16_left.bind (run row11395Orientation.signs 32 0xb08480b3b263b372b072b480b084b263b372b072b263b372b263b372b263b3724031b263b3724381b2638143b37243818170b263b3727032b27672857653825365322130)) = box11395_10_gram17_run0 := by decide +kernel

private def box11395_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram17_run0.bind (run row11395Orientation.signs 2 0xb08480b3))).map Grid.toRows)
private def box11395_10_gram17_run32 : Option (Grid 12) := box11395_10_gram17_run32Rows.map Grid.ofRows
private theorem box11395_10_gram17_run32_eq : (box11395_10_gram17_run0.bind (run row11395Orientation.signs 2 0xb08480b3)) = box11395_10_gram17_run32 := by decide +kernel

private theorem box11395_10_gram17_run : box11395_10_gram16_left.bind (run row11395Orientation.signs 34 0xb08480b3b263b372b072b480b084b263b372b072b263b372b263b372b263b3724031b263b3724381b2638143b37243818170b263b3727032b27672857653825365322130) = box11395_10_gram17_run32 :=
  run_from_eq row11395Orientation.signs 32 2 0xb08480b3b263b372b072b480b084b263b372b072b263b372b263b372b263b3724031b263b3724381b2638143b37243818170b263b3727032b27672857653825365322130 box11395_10_gram17_run0_eq (box11395_10_gram17_run32_eq)

private def box11395_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram17_run32 0 0 3 6 (47151354160289) false).map Grid.toRows)
private def box11395_10_gram17_left : Option (Grid 12) := box11395_10_gram17_leftRows.map Grid.ofRows
private theorem box11395_10_gram17_left_eq : splitChild? row11395Orientation.signs box11395_10_gram17_run32 0 0 3 6 (47151354160289) false = box11395_10_gram17_left := by decide +kernel

private def box11395_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram17_run32 0 0 3 6 (47151354160289) true).map Grid.toRows)
private def box11395_10_gram17_right : Option (Grid 12) := box11395_10_gram17_rightRows.map Grid.ofRows
private theorem box11395_10_gram17_right_eq : splitChild? row11395Orientation.signs box11395_10_gram17_run32 0 0 3 6 (47151354160289) true = box11395_10_gram17_right := by decide +kernel

private def box11395_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram17_left.bind (run row11395Orientation.signs 22 0x64a884757453645374804310a4b940b8b063ba72b3724031b480431040b8a28680b3b263b063865365326032))).map Grid.toRows)
private def box11395_10_gram18_run0 : Option (Grid 12) := box11395_10_gram18_run0Rows.map Grid.ofRows
private theorem box11395_10_gram18_run0_eq : (box11395_10_gram17_left.bind (run row11395Orientation.signs 22 0x64a884757453645374804310a4b940b8b063ba72b3724031b480431040b8a28680b3b263b063865365326032)) = box11395_10_gram18_run0 := by decide +kernel

private theorem box11395_10_gram18_run : box11395_10_gram17_left.bind (run row11395Orientation.signs 22 0x64a884757453645374804310a4b940b8b063ba72b3724031b480431040b8a28680b3b263b063865365326032) = box11395_10_gram18_run0 :=
  box11395_10_gram18_run0_eq

def box11395_10_gram18 : Tree 12 := .close 22 0x64a884757453645374804310a4b940b8b063ba72b3724031b480431040b8a28680b3b263b063865365326032
private theorem box11395_10_gram18_checked : box11395_10_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box11395_10_gram18_run (by decide +kernel)

private def box11395_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram17_right.bind (run row11395Orientation.signs 32 0x6154518381638143614343b2b3724310b4a940b864a842b7b475a4758475b08480b3b563b263b063745364534253ba72b372403174804310a4b940b8b08480b3b263b063ba72b3724031b480431040b8a586a286b08480b3b263b0638653b372653261326032b480))).map Grid.toRows)
private def box11395_10_gram19_run0 : Option (Grid 12) := box11395_10_gram19_run0Rows.map Grid.ofRows
private theorem box11395_10_gram19_run0_eq : (box11395_10_gram17_right.bind (run row11395Orientation.signs 32 0x6154518381638143614343b2b3724310b4a940b864a842b7b475a4758475b08480b3b563b263b063745364534253ba72b372403174804310a4b940b8b08480b3b263b063ba72b3724031b480431040b8a586a286b08480b3b263b0638653b372653261326032b480)) = box11395_10_gram19_run0 := by decide +kernel

private def box11395_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram19_run0.bind (run row11395Orientation.signs 20 0x6154518381638143614343b2b3724310b4a940b864a842b7b475a4758475b08480b3b563b263b063))).map Grid.toRows)
private def box11395_10_gram19_run32 : Option (Grid 12) := box11395_10_gram19_run32Rows.map Grid.ofRows
private theorem box11395_10_gram19_run32_eq : (box11395_10_gram19_run0.bind (run row11395Orientation.signs 20 0x6154518381638143614343b2b3724310b4a940b864a842b7b475a4758475b08480b3b563b263b063)) = box11395_10_gram19_run32 := by decide +kernel

private theorem box11395_10_gram19_run : box11395_10_gram17_right.bind (run row11395Orientation.signs 52 0x6154518381638143614343b2b3724310b4a940b864a842b7b475a4758475b08480b3b563b263b063745364534253ba72b372403174804310a4b940b8b08480b3b263b063ba72b3724031b480431040b8a586a286b08480b3b263b0638653b372653261326032b480) = box11395_10_gram19_run32 :=
  run_from_eq row11395Orientation.signs 32 20 0x6154518381638143614343b2b3724310b4a940b864a842b7b475a4758475b08480b3b563b263b063745364534253ba72b372403174804310a4b940b8b08480b3b263b063ba72b3724031b480431040b8a586a286b08480b3b263b0638653b372653261326032b480 box11395_10_gram19_run0_eq (box11395_10_gram19_run32_eq)

def box11395_10_gram19 : Tree 12 := .close 52 0x6154518381638143614343b2b3724310b4a940b864a842b7b475a4758475b08480b3b563b263b063745364534253ba72b372403174804310a4b940b8b08480b3b263b063ba72b3724031b480431040b8a586a286b08480b3b263b0638653b372653261326032b480
private theorem box11395_10_gram19_checked : box11395_10_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram19_run (by decide +kernel)

def box11395_10_gram17 : Tree 12 := .split 34 0xb08480b3b263b372b072b480b084b263b372b072b263b372b263b372b263b3724031b263b3724381b2638143b37243818170b263b3727032b27672857653825365322130 3 6 (47151354160289) box11395_10_gram18 box11395_10_gram19
private theorem box11395_10_gram17_checked : box11395_10_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram17_run box11395_10_gram17_left_eq box11395_10_gram17_right_eq box11395_10_gram18_checked box11395_10_gram19_checked

private def box11395_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram16_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_10_gram20_run0 : Option (Grid 12) := box11395_10_gram20_run0Rows.map Grid.ofRows
private theorem box11395_10_gram20_run0_eq : (box11395_10_gram16_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_10_gram20_run0 := by decide +kernel

private theorem box11395_10_gram20_run : box11395_10_gram16_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_10_gram20_run0 :=
  box11395_10_gram20_run0_eq

def box11395_10_gram20 : Tree 12 := .close 3 0x304140212130
private theorem box11395_10_gram20_checked : box11395_10_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram20_run (by decide +kernel)

def box11395_10_gram16 : Tree 12 := .split 3 0x645265326130 2 3 (52834220991883) box11395_10_gram17 box11395_10_gram20
private theorem box11395_10_gram16_checked : box11395_10_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box11395_10_gram16_run box11395_10_gram16_left_eq box11395_10_gram16_right_eq box11395_10_gram17_checked box11395_10_gram20_checked

def box11395_10_gram10 : Tree 12 := .split 3 0x603282712130 3 6 (29295762609791) box11395_10_gram11 box11395_10_gram16
private theorem box11395_10_gram10_checked : box11395_10_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram10_run box11395_10_gram10_left_eq box11395_10_gram10_right_eq box11395_10_gram11_checked box11395_10_gram16_checked

private def box11395_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram9_right.bind (run row11395Orientation.signs 5 0x40314321402121304320))).map Grid.toRows)
private def box11395_10_gram21_run0 : Option (Grid 12) := box11395_10_gram21_run0Rows.map Grid.ofRows
private theorem box11395_10_gram21_run0_eq : (box11395_10_gram9_right.bind (run row11395Orientation.signs 5 0x40314321402121304320)) = box11395_10_gram21_run0 := by decide +kernel

private theorem box11395_10_gram21_run : box11395_10_gram9_right.bind (run row11395Orientation.signs 5 0x40314321402121304320) = box11395_10_gram21_run0 :=
  box11395_10_gram21_run0_eq

def box11395_10_gram21 : Tree 12 := .close 5 0x40314321402121304320
private theorem box11395_10_gram21_checked : box11395_10_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram21_run (by decide +kernel)

def box11395_10_gram9 : Tree 12 := .split 0 0x0 2 3 (81262723119517) box11395_10_gram10 box11395_10_gram21
private theorem box11395_10_gram9_checked : box11395_10_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_10_gram9_run box11395_10_gram9_left_eq box11395_10_gram9_right_eq box11395_10_gram10_checked box11395_10_gram21_checked

def box11395_10_gram1 : Tree 12 := .split 0 0x0 3 6 (-6415420491205) box11395_10_gram2 box11395_10_gram9
private theorem box11395_10_gram1_checked : box11395_10_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram1_run box11395_10_gram1_left_eq box11395_10_gram1_right_eq box11395_10_gram2_checked box11395_10_gram9_checked

private theorem box11395_10_gram22_run : box11395_10_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_10_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_10_gram0_right

private def box11395_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram0_right 0 0 3 6 (136429311912781) false).map Grid.toRows)
private def box11395_10_gram22_left : Option (Grid 12) := box11395_10_gram22_leftRows.map Grid.ofRows
private theorem box11395_10_gram22_left_eq : splitChild? row11395Orientation.signs box11395_10_gram0_right 0 0 3 6 (136429311912781) false = box11395_10_gram22_left := by decide +kernel

private def box11395_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram0_right 0 0 3 6 (136429311912781) true).map Grid.toRows)
private def box11395_10_gram22_right : Option (Grid 12) := box11395_10_gram22_rightRows.map Grid.ofRows
private theorem box11395_10_gram22_right_eq : splitChild? row11395Orientation.signs box11395_10_gram0_right 0 0 3 6 (136429311912781) true = box11395_10_gram22_right := by decide +kernel

private theorem box11395_10_gram23_run : box11395_10_gram22_left.bind (run row11395Orientation.signs 0 0x0) = box11395_10_gram22_left :=
  run_from_zero row11395Orientation.signs 0 box11395_10_gram22_left

private def box11395_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram22_left 0 0 2 3 (81262723119517) false).map Grid.toRows)
private def box11395_10_gram23_left : Option (Grid 12) := box11395_10_gram23_leftRows.map Grid.ofRows
private theorem box11395_10_gram23_left_eq : splitChild? row11395Orientation.signs box11395_10_gram22_left 0 0 2 3 (81262723119517) false = box11395_10_gram23_left := by decide +kernel

private def box11395_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram22_left 0 0 2 3 (81262723119517) true).map Grid.toRows)
private def box11395_10_gram23_right : Option (Grid 12) := box11395_10_gram23_rightRows.map Grid.ofRows
private theorem box11395_10_gram23_right_eq : splitChild? row11395Orientation.signs box11395_10_gram22_left 0 0 2 3 (81262723119517) true = box11395_10_gram23_right := by decide +kernel

private def box11395_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram23_left.bind (run row11395Orientation.signs 4 0x7285825382737253))).map Grid.toRows)
private def box11395_10_gram24_run0 : Option (Grid 12) := box11395_10_gram24_run0Rows.map Grid.ofRows
private theorem box11395_10_gram24_run0_eq : (box11395_10_gram23_left.bind (run row11395Orientation.signs 4 0x7285825382737253)) = box11395_10_gram24_run0 := by decide +kernel

private theorem box11395_10_gram24_run : box11395_10_gram23_left.bind (run row11395Orientation.signs 4 0x7285825382737253) = box11395_10_gram24_run0 :=
  box11395_10_gram24_run0_eq

private def box11395_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram24_run0 0 0 3 6 (100718128811784) false).map Grid.toRows)
private def box11395_10_gram24_left : Option (Grid 12) := box11395_10_gram24_leftRows.map Grid.ofRows
private theorem box11395_10_gram24_left_eq : splitChild? row11395Orientation.signs box11395_10_gram24_run0 0 0 3 6 (100718128811784) false = box11395_10_gram24_left := by decide +kernel

private def box11395_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram24_run0 0 0 3 6 (100718128811784) true).map Grid.toRows)
private def box11395_10_gram24_right : Option (Grid 12) := box11395_10_gram24_rightRows.map Grid.ofRows
private theorem box11395_10_gram24_right_eq : splitChild? row11395Orientation.signs box11395_10_gram24_run0 0 0 3 6 (100718128811784) true = box11395_10_gram24_right := by decide +kernel

private theorem box11395_10_gram25_run : box11395_10_gram24_left.bind (run row11395Orientation.signs 0 0x0) = box11395_10_gram24_left :=
  run_from_zero row11395Orientation.signs 0 box11395_10_gram24_left

private def box11395_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram24_left 0 0 2 3 (52834220991883) false).map Grid.toRows)
private def box11395_10_gram25_left : Option (Grid 12) := box11395_10_gram25_leftRows.map Grid.ofRows
private theorem box11395_10_gram25_left_eq : splitChild? row11395Orientation.signs box11395_10_gram24_left 0 0 2 3 (52834220991883) false = box11395_10_gram25_left := by decide +kernel

private def box11395_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram24_left 0 0 2 3 (52834220991883) true).map Grid.toRows)
private def box11395_10_gram25_right : Option (Grid 12) := box11395_10_gram25_rightRows.map Grid.ofRows
private theorem box11395_10_gram25_right_eq : splitChild? row11395Orientation.signs box11395_10_gram24_left 0 0 2 3 (52834220991883) true = box11395_10_gram25_right := by decide +kernel

private def box11395_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram25_left.bind (run row11395Orientation.signs 25 0xb084b263b372b072b263b372b263b372b263b3724031b263713270324381817092b8b376728576538253b372653270322130))).map Grid.toRows)
private def box11395_10_gram26_run0 : Option (Grid 12) := box11395_10_gram26_run0Rows.map Grid.ofRows
private theorem box11395_10_gram26_run0_eq : (box11395_10_gram25_left.bind (run row11395Orientation.signs 25 0xb084b263b372b072b263b372b263b372b263b3724031b263713270324381817092b8b376728576538253b372653270322130)) = box11395_10_gram26_run0 := by decide +kernel

private theorem box11395_10_gram26_run : box11395_10_gram25_left.bind (run row11395Orientation.signs 25 0xb084b263b372b072b263b372b263b372b263b3724031b263713270324381817092b8b376728576538253b372653270322130) = box11395_10_gram26_run0 :=
  box11395_10_gram26_run0_eq

private def box11395_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram26_run0 0 0 3 6 (82862537261286) false).map Grid.toRows)
private def box11395_10_gram26_left : Option (Grid 12) := box11395_10_gram26_leftRows.map Grid.ofRows
private theorem box11395_10_gram26_left_eq : splitChild? row11395Orientation.signs box11395_10_gram26_run0 0 0 3 6 (82862537261286) false = box11395_10_gram26_left := by decide +kernel

private def box11395_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram26_run0 0 0 3 6 (82862537261286) true).map Grid.toRows)
private def box11395_10_gram26_right : Option (Grid 12) := box11395_10_gram26_rightRows.map Grid.ofRows
private theorem box11395_10_gram26_right_eq : splitChild? row11395Orientation.signs box11395_10_gram26_run0 0 0 3 6 (82862537261286) true = box11395_10_gram26_right := by decide +kernel

private def box11395_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram26_left.bind (run row11395Orientation.signs 32 0xb53232b1b531b32151b4b19421b3b54391b2b372b432b1329241431040b891b5b875b475847595b451b4b194b563b263b06374534253b3729172b432b13240317480431040b8518792b6b15480b3b563b263b0634253814397b2b3724031b480431040b897b692b6b08480b3b263b063b3724031b480431040b896a780b3b263b063765376b2b37265326032b480))).map Grid.toRows)
private def box11395_10_gram27_run0 : Option (Grid 12) := box11395_10_gram27_run0Rows.map Grid.ofRows
private theorem box11395_10_gram27_run0_eq : (box11395_10_gram26_left.bind (run row11395Orientation.signs 32 0xb53232b1b531b32151b4b19421b3b54391b2b372b432b1329241431040b891b5b875b475847595b451b4b194b563b263b06374534253b3729172b432b13240317480431040b8518792b6b15480b3b563b263b0634253814397b2b3724031b480431040b897b692b6b08480b3b263b063b3724031b480431040b896a780b3b263b063765376b2b37265326032b480)) = box11395_10_gram27_run0 := by decide +kernel

private def box11395_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram27_run0.bind (run row11395Orientation.signs 32 0xb53232b1b531b32151b4b19421b3b54391b2b372b432b1329241431040b891b5b875b475847595b451b4b194b563b263b06374534253b3729172b432b13240317480431040b8518792b6b15480b3))).map Grid.toRows)
private def box11395_10_gram27_run32 : Option (Grid 12) := box11395_10_gram27_run32Rows.map Grid.ofRows
private theorem box11395_10_gram27_run32_eq : (box11395_10_gram27_run0.bind (run row11395Orientation.signs 32 0xb53232b1b531b32151b4b19421b3b54391b2b372b432b1329241431040b891b5b875b475847595b451b4b194b563b263b06374534253b3729172b432b13240317480431040b8518792b6b15480b3)) = box11395_10_gram27_run32 := by decide +kernel

private def box11395_10_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram27_run32.bind (run row11395Orientation.signs 7 0xb53232b1b531b32151b4b19421b3))).map Grid.toRows)
private def box11395_10_gram27_run64 : Option (Grid 12) := box11395_10_gram27_run64Rows.map Grid.ofRows
private theorem box11395_10_gram27_run64_eq : (box11395_10_gram27_run32.bind (run row11395Orientation.signs 7 0xb53232b1b531b32151b4b19421b3)) = box11395_10_gram27_run64 := by decide +kernel

private theorem box11395_10_gram27_run : box11395_10_gram26_left.bind (run row11395Orientation.signs 71 0xb53232b1b531b32151b4b19421b3b54391b2b372b432b1329241431040b891b5b875b475847595b451b4b194b563b263b06374534253b3729172b432b13240317480431040b8518792b6b15480b3b563b263b0634253814397b2b3724031b480431040b897b692b6b08480b3b263b063b3724031b480431040b896a780b3b263b063765376b2b37265326032b480) = box11395_10_gram27_run64 :=
  run_from_eq row11395Orientation.signs 32 39 0xb53232b1b531b32151b4b19421b3b54391b2b372b432b1329241431040b891b5b875b475847595b451b4b194b563b263b06374534253b3729172b432b13240317480431040b8518792b6b15480b3b563b263b0634253814397b2b3724031b480431040b897b692b6b08480b3b263b063b3724031b480431040b896a780b3b263b063765376b2b37265326032b480 box11395_10_gram27_run0_eq (run_from_eq row11395Orientation.signs 32 7 0xb53232b1b531b32151b4b19421b3b54391b2b372b432b1329241431040b891b5b875b475847595b451b4b194b563b263b06374534253b3729172b432b13240317480431040b8518792b6b15480b3 box11395_10_gram27_run32_eq (box11395_10_gram27_run64_eq))

def box11395_10_gram27 : Tree 12 := .close 71 0xb53232b1b531b32151b4b19421b3b54391b2b372b432b1329241431040b891b5b875b475847595b451b4b194b563b263b06374534253b3729172b432b13240317480431040b8518792b6b15480b3b563b263b0634253814397b2b3724031b480431040b897b692b6b08480b3b263b063b3724031b480431040b896a780b3b263b063765376b2b37265326032b480
private theorem box11395_10_gram27_checked : box11395_10_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box11395_10_gram27_run (by decide +kernel)

private def box11395_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram26_right.bind (run row11395Orientation.signs 25 0x65b3b573b563b372b362653232412130431042b840b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480))).map Grid.toRows)
private def box11395_10_gram28_run0 : Option (Grid 12) := box11395_10_gram28_run0Rows.map Grid.ofRows
private theorem box11395_10_gram28_run0_eq : (box11395_10_gram26_right.bind (run row11395Orientation.signs 25 0x65b3b573b563b372b362653232412130431042b840b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480)) = box11395_10_gram28_run0 := by decide +kernel

private theorem box11395_10_gram28_run : box11395_10_gram26_right.bind (run row11395Orientation.signs 25 0x65b3b573b563b372b362653232412130431042b840b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480) = box11395_10_gram28_run0 :=
  box11395_10_gram28_run0_eq

def box11395_10_gram28 : Tree 12 := .close 25 0x65b3b573b563b372b362653232412130431042b840b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480
private theorem box11395_10_gram28_checked : box11395_10_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram28_run (by decide +kernel)

def box11395_10_gram26 : Tree 12 := .split 25 0xb084b263b372b072b263b372b263b372b263b3724031b263713270324381817092b8b376728576538253b372653270322130 3 6 (82862537261286) box11395_10_gram27 box11395_10_gram28
private theorem box11395_10_gram26_checked : box11395_10_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram26_run box11395_10_gram26_left_eq box11395_10_gram26_right_eq box11395_10_gram27_checked box11395_10_gram28_checked

private def box11395_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram25_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_10_gram29_run0 : Option (Grid 12) := box11395_10_gram29_run0Rows.map Grid.ofRows
private theorem box11395_10_gram29_run0_eq : (box11395_10_gram25_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_10_gram29_run0 := by decide +kernel

private theorem box11395_10_gram29_run : box11395_10_gram25_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_10_gram29_run0 :=
  box11395_10_gram29_run0_eq

def box11395_10_gram29 : Tree 12 := .close 3 0x304140212130
private theorem box11395_10_gram29_checked : box11395_10_gram29.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram29_run (by decide +kernel)

def box11395_10_gram25 : Tree 12 := .split 0 0x0 2 3 (52834220991883) box11395_10_gram26 box11395_10_gram29
private theorem box11395_10_gram25_checked : box11395_10_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram25_run box11395_10_gram25_left_eq box11395_10_gram25_right_eq box11395_10_gram26_checked box11395_10_gram29_checked

private def box11395_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram24_right.bind (run row11395Orientation.signs 5 0x6582b276867376537632))).map Grid.toRows)
private def box11395_10_gram30_run0 : Option (Grid 12) := box11395_10_gram30_run0Rows.map Grid.ofRows
private theorem box11395_10_gram30_run0_eq : (box11395_10_gram24_right.bind (run row11395Orientation.signs 5 0x6582b276867376537632)) = box11395_10_gram30_run0 := by decide +kernel

private theorem box11395_10_gram30_run : box11395_10_gram24_right.bind (run row11395Orientation.signs 5 0x6582b276867376537632) = box11395_10_gram30_run0 :=
  box11395_10_gram30_run0_eq

private def box11395_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram30_run0 0 0 2 3 (52834220991883) false).map Grid.toRows)
private def box11395_10_gram30_left : Option (Grid 12) := box11395_10_gram30_leftRows.map Grid.ofRows
private theorem box11395_10_gram30_left_eq : splitChild? row11395Orientation.signs box11395_10_gram30_run0 0 0 2 3 (52834220991883) false = box11395_10_gram30_left := by decide +kernel

private def box11395_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram30_run0 0 0 2 3 (52834220991883) true).map Grid.toRows)
private def box11395_10_gram30_right : Option (Grid 12) := box11395_10_gram30_rightRows.map Grid.ofRows
private theorem box11395_10_gram30_right_eq : splitChild? row11395Orientation.signs box11395_10_gram30_run0 0 0 2 3 (52834220991883) true = box11395_10_gram30_right := by decide +kernel

private def box11395_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram30_left.bind (run row11395Orientation.signs 16 0x32b6b285b573b372b362b263b372b362b2867285b26386538253b372b3626532))).map Grid.toRows)
private def box11395_10_gram31_run0 : Option (Grid 12) := box11395_10_gram31_run0Rows.map Grid.ofRows
private theorem box11395_10_gram31_run0_eq : (box11395_10_gram30_left.bind (run row11395Orientation.signs 16 0x32b6b285b573b372b362b263b372b362b2867285b26386538253b372b3626532)) = box11395_10_gram31_run0 := by decide +kernel

private theorem box11395_10_gram31_run : box11395_10_gram30_left.bind (run row11395Orientation.signs 16 0x32b6b285b573b372b362b263b372b362b2867285b26386538253b372b3626532) = box11395_10_gram31_run0 :=
  box11395_10_gram31_run0_eq

def box11395_10_gram31 : Tree 12 := .close 16 0x32b6b285b573b372b362b263b372b362b2867285b26386538253b372b3626532
private theorem box11395_10_gram31_checked : box11395_10_gram31.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box11395_10_gram31_run (by decide +kernel)

private def box11395_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram30_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_10_gram32_run0 : Option (Grid 12) := box11395_10_gram32_run0Rows.map Grid.ofRows
private theorem box11395_10_gram32_run0_eq : (box11395_10_gram30_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_10_gram32_run0 := by decide +kernel

private theorem box11395_10_gram32_run : box11395_10_gram30_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_10_gram32_run0 :=
  box11395_10_gram32_run0_eq

def box11395_10_gram32 : Tree 12 := .close 3 0x304140212130
private theorem box11395_10_gram32_checked : box11395_10_gram32.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram32_run (by decide +kernel)

def box11395_10_gram30 : Tree 12 := .split 5 0x6582b276867376537632 2 3 (52834220991883) box11395_10_gram31 box11395_10_gram32
private theorem box11395_10_gram30_checked : box11395_10_gram30.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box11395_10_gram30_run box11395_10_gram30_left_eq box11395_10_gram30_right_eq box11395_10_gram31_checked box11395_10_gram32_checked

def box11395_10_gram24 : Tree 12 := .split 4 0x7285825382737253 3 6 (100718128811784) box11395_10_gram25 box11395_10_gram30
private theorem box11395_10_gram24_checked : box11395_10_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram24_run box11395_10_gram24_left_eq box11395_10_gram24_right_eq box11395_10_gram25_checked box11395_10_gram30_checked

private def box11395_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram23_right.bind (run row11395Orientation.signs 5 0x40314321402121304320))).map Grid.toRows)
private def box11395_10_gram33_run0 : Option (Grid 12) := box11395_10_gram33_run0Rows.map Grid.ofRows
private theorem box11395_10_gram33_run0_eq : (box11395_10_gram23_right.bind (run row11395Orientation.signs 5 0x40314321402121304320)) = box11395_10_gram33_run0 := by decide +kernel

private theorem box11395_10_gram33_run : box11395_10_gram23_right.bind (run row11395Orientation.signs 5 0x40314321402121304320) = box11395_10_gram33_run0 :=
  box11395_10_gram33_run0_eq

def box11395_10_gram33 : Tree 12 := .close 5 0x40314321402121304320
private theorem box11395_10_gram33_checked : box11395_10_gram33.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram33_run (by decide +kernel)

def box11395_10_gram23 : Tree 12 := .split 0 0x0 2 3 (81262723119517) box11395_10_gram24 box11395_10_gram33
private theorem box11395_10_gram23_checked : box11395_10_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram23_run box11395_10_gram23_left_eq box11395_10_gram23_right_eq box11395_10_gram24_checked box11395_10_gram33_checked

private theorem box11395_10_gram34_run : box11395_10_gram22_right.bind (run row11395Orientation.signs 0 0x0) = box11395_10_gram22_right :=
  run_from_zero row11395Orientation.signs 0 box11395_10_gram22_right

private def box11395_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram22_right 0 0 2 3 (81262723119517) false).map Grid.toRows)
private def box11395_10_gram34_left : Option (Grid 12) := box11395_10_gram34_leftRows.map Grid.ofRows
private theorem box11395_10_gram34_left_eq : splitChild? row11395Orientation.signs box11395_10_gram22_right 0 0 2 3 (81262723119517) false = box11395_10_gram34_left := by decide +kernel

private def box11395_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram22_right 0 0 2 3 (81262723119517) true).map Grid.toRows)
private def box11395_10_gram34_right : Option (Grid 12) := box11395_10_gram34_rightRows.map Grid.ofRows
private theorem box11395_10_gram34_right_eq : splitChild? row11395Orientation.signs box11395_10_gram22_right 0 0 2 3 (81262723119517) true = box11395_10_gram34_right := by decide +kernel

private def box11395_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram34_left.bind (run row11395Orientation.signs 4 0x7285825382737253))).map Grid.toRows)
private def box11395_10_gram35_run0 : Option (Grid 12) := box11395_10_gram35_run0Rows.map Grid.ofRows
private theorem box11395_10_gram35_run0_eq : (box11395_10_gram34_left.bind (run row11395Orientation.signs 4 0x7285825382737253)) = box11395_10_gram35_run0 := by decide +kernel

private theorem box11395_10_gram35_run : box11395_10_gram34_left.bind (run row11395Orientation.signs 4 0x7285825382737253) = box11395_10_gram35_run0 :=
  box11395_10_gram35_run0_eq

private def box11395_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram35_run0 0 0 3 6 (172140495013777) false).map Grid.toRows)
private def box11395_10_gram35_left : Option (Grid 12) := box11395_10_gram35_leftRows.map Grid.ofRows
private theorem box11395_10_gram35_left_eq : splitChild? row11395Orientation.signs box11395_10_gram35_run0 0 0 3 6 (172140495013777) false = box11395_10_gram35_left := by decide +kernel

private def box11395_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram35_run0 0 0 3 6 (172140495013777) true).map Grid.toRows)
private def box11395_10_gram35_right : Option (Grid 12) := box11395_10_gram35_rightRows.map Grid.ofRows
private theorem box11395_10_gram35_right_eq : splitChild? row11395Orientation.signs box11395_10_gram35_run0 0 0 3 6 (172140495013777) true = box11395_10_gram35_right := by decide +kernel

private def box11395_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram35_left.bind (run row11395Orientation.signs 3 0xb27676837632))).map Grid.toRows)
private def box11395_10_gram36_run0 : Option (Grid 12) := box11395_10_gram36_run0Rows.map Grid.ofRows
private theorem box11395_10_gram36_run0_eq : (box11395_10_gram35_left.bind (run row11395Orientation.signs 3 0xb27676837632)) = box11395_10_gram36_run0 := by decide +kernel

private theorem box11395_10_gram36_run : box11395_10_gram35_left.bind (run row11395Orientation.signs 3 0xb27676837632) = box11395_10_gram36_run0 :=
  box11395_10_gram36_run0_eq

private def box11395_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram36_run0 0 0 2 3 (52834220991883) false).map Grid.toRows)
private def box11395_10_gram36_left : Option (Grid 12) := box11395_10_gram36_leftRows.map Grid.ofRows
private theorem box11395_10_gram36_left_eq : splitChild? row11395Orientation.signs box11395_10_gram36_run0 0 0 2 3 (52834220991883) false = box11395_10_gram36_left := by decide +kernel

private def box11395_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_10_gram36_run0 0 0 2 3 (52834220991883) true).map Grid.toRows)
private def box11395_10_gram36_right : Option (Grid 12) := box11395_10_gram36_rightRows.map Grid.ofRows
private theorem box11395_10_gram36_right_eq : splitChild? row11395Orientation.signs box11395_10_gram36_run0 0 0 2 3 (52834220991883) true = box11395_10_gram36_right := by decide +kernel

private def box11395_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram36_left.bind (run row11395Orientation.signs 4 0x32b6b273b372b362))).map Grid.toRows)
private def box11395_10_gram37_run0 : Option (Grid 12) := box11395_10_gram37_run0Rows.map Grid.ofRows
private theorem box11395_10_gram37_run0_eq : (box11395_10_gram36_left.bind (run row11395Orientation.signs 4 0x32b6b273b372b362)) = box11395_10_gram37_run0 := by decide +kernel

private theorem box11395_10_gram37_run : box11395_10_gram36_left.bind (run row11395Orientation.signs 4 0x32b6b273b372b362) = box11395_10_gram37_run0 :=
  box11395_10_gram37_run0_eq

def box11395_10_gram37 : Tree 12 := .close 4 0x32b6b273b372b362
private theorem box11395_10_gram37_checked : box11395_10_gram37.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box11395_10_gram37_run (by decide +kernel)

private def box11395_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram36_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_10_gram38_run0 : Option (Grid 12) := box11395_10_gram38_run0Rows.map Grid.ofRows
private theorem box11395_10_gram38_run0_eq : (box11395_10_gram36_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_10_gram38_run0 := by decide +kernel

private theorem box11395_10_gram38_run : box11395_10_gram36_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_10_gram38_run0 :=
  box11395_10_gram38_run0_eq

def box11395_10_gram38 : Tree 12 := .close 3 0x304140212130
private theorem box11395_10_gram38_checked : box11395_10_gram38.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram38_run (by decide +kernel)

def box11395_10_gram36 : Tree 12 := .split 3 0xb27676837632 2 3 (52834220991883) box11395_10_gram37 box11395_10_gram38
private theorem box11395_10_gram36_checked : box11395_10_gram36.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram35_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram36_run box11395_10_gram36_left_eq box11395_10_gram36_right_eq box11395_10_gram37_checked box11395_10_gram38_checked

private def box11395_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram35_right.bind (run row11395Orientation.signs 1 0x8063))).map Grid.toRows)
private def box11395_10_gram39_run0 : Option (Grid 12) := box11395_10_gram39_run0Rows.map Grid.ofRows
private theorem box11395_10_gram39_run0_eq : (box11395_10_gram35_right.bind (run row11395Orientation.signs 1 0x8063)) = box11395_10_gram39_run0 := by decide +kernel

private theorem box11395_10_gram39_run : box11395_10_gram35_right.bind (run row11395Orientation.signs 1 0x8063) = box11395_10_gram39_run0 :=
  box11395_10_gram39_run0_eq

def box11395_10_gram39 : Tree 12 := .close 1 0x8063
private theorem box11395_10_gram39_checked : box11395_10_gram39.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram39_run (by decide +kernel)

def box11395_10_gram35 : Tree 12 := .split 4 0x7285825382737253 3 6 (172140495013777) box11395_10_gram36 box11395_10_gram39
private theorem box11395_10_gram35_checked : box11395_10_gram35.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box11395_10_gram35_run box11395_10_gram35_left_eq box11395_10_gram35_right_eq box11395_10_gram36_checked box11395_10_gram39_checked

private def box11395_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_10_gram34_right.bind (run row11395Orientation.signs 5 0x40314321402121304320))).map Grid.toRows)
private def box11395_10_gram40_run0 : Option (Grid 12) := box11395_10_gram40_run0Rows.map Grid.ofRows
private theorem box11395_10_gram40_run0_eq : (box11395_10_gram34_right.bind (run row11395Orientation.signs 5 0x40314321402121304320)) = box11395_10_gram40_run0 := by decide +kernel

private theorem box11395_10_gram40_run : box11395_10_gram34_right.bind (run row11395Orientation.signs 5 0x40314321402121304320) = box11395_10_gram40_run0 :=
  box11395_10_gram40_run0_eq

def box11395_10_gram40 : Tree 12 := .close 5 0x40314321402121304320
private theorem box11395_10_gram40_checked : box11395_10_gram40.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box11395_10_gram40_run (by decide +kernel)

def box11395_10_gram34 : Tree 12 := .split 0 0x0 2 3 (81262723119517) box11395_10_gram35 box11395_10_gram40
private theorem box11395_10_gram34_checked : box11395_10_gram34.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box11395_10_gram34_run box11395_10_gram34_left_eq box11395_10_gram34_right_eq box11395_10_gram35_checked box11395_10_gram40_checked

def box11395_10_gram22 : Tree 12 := .split 0 0x0 3 6 (136429311912781) box11395_10_gram23 box11395_10_gram34
private theorem box11395_10_gram22_checked : box11395_10_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_10_gram22_run box11395_10_gram22_left_eq box11395_10_gram22_right_eq box11395_10_gram23_checked box11395_10_gram34_checked

def box11395_10_gram0 : Tree 12 := .split 10 0x4031327043817081a18442537053814363724381 3 6 (65006945710788) box11395_10_gram1 box11395_10_gram22
private theorem box11395_10_gram0_checked : box11395_10_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_10_start = true :=
  Tree.checkToFrom_split_eq box11395_10_gram0_run box11395_10_gram0_left_eq box11395_10_gram0_right_eq box11395_10_gram1_checked box11395_10_gram22_checked

def box11395_10 : CoherenceTree 12 := .box box11395_10_gram0

theorem box11395_10_checked : box11395_10.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11395_10_gram0)
    box11395_10_start_eq box11395_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
