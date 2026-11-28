module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11395_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11395_7_start : Option (Grid 12) := box11395_7_startRows.map Grid.ofRows
private theorem box11395_7_start_eq : (some (angleStart row11395Pattern row11395Cuts (206373934487043, 206743370393976))) = box11395_7_start := by decide +kernel

private def box11395_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_start.bind (run row11395Orientation.signs 6 0x3270a384a184425381436372))).map Grid.toRows)
private def box11395_7_gram0_run0 : Option (Grid 12) := box11395_7_gram0_run0Rows.map Grid.ofRows
private theorem box11395_7_gram0_run0_eq : (box11395_7_start.bind (run row11395Orientation.signs 6 0x3270a384a184425381436372)) = box11395_7_gram0_run0 := by decide +kernel

private theorem box11395_7_gram0_run : box11395_7_start.bind (run row11395Orientation.signs 6 0x3270a384a184425381436372) = box11395_7_gram0_run0 :=
  box11395_7_gram0_run0_eq

private def box11395_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram0_run0 0 0 3 6 (59242420837233) false).map Grid.toRows)
private def box11395_7_gram0_left : Option (Grid 12) := box11395_7_gram0_leftRows.map Grid.ofRows
private theorem box11395_7_gram0_left_eq : splitChild? row11395Orientation.signs box11395_7_gram0_run0 0 0 3 6 (59242420837233) false = box11395_7_gram0_left := by decide +kernel

private def box11395_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram0_run0 0 0 3 6 (59242420837233) true).map Grid.toRows)
private def box11395_7_gram0_right : Option (Grid 12) := box11395_7_gram0_rightRows.map Grid.ofRows
private theorem box11395_7_gram0_right_eq : splitChild? row11395Orientation.signs box11395_7_gram0_run0 0 0 3 6 (59242420837233) true = box11395_7_gram0_right := by decide +kernel

private theorem box11395_7_gram1_run : box11395_7_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_7_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_7_gram0_left

private def box11395_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram0_left 0 0 3 6 (-14508053941138) false).map Grid.toRows)
private def box11395_7_gram1_left : Option (Grid 12) := box11395_7_gram1_leftRows.map Grid.ofRows
private theorem box11395_7_gram1_left_eq : splitChild? row11395Orientation.signs box11395_7_gram0_left 0 0 3 6 (-14508053941138) false = box11395_7_gram1_left := by decide +kernel

private def box11395_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram0_left 0 0 3 6 (-14508053941138) true).map Grid.toRows)
private def box11395_7_gram1_right : Option (Grid 12) := box11395_7_gram1_rightRows.map Grid.ofRows
private theorem box11395_7_gram1_right_eq : splitChild? row11395Orientation.signs box11395_7_gram0_left 0 0 3 6 (-14508053941138) true = box11395_7_gram1_right := by decide +kernel

private def box11395_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram1_left.bind (run row11395Orientation.signs 3 0x613032767653))).map Grid.toRows)
private def box11395_7_gram2_run0 : Option (Grid 12) := box11395_7_gram2_run0Rows.map Grid.ofRows
private theorem box11395_7_gram2_run0_eq : (box11395_7_gram1_left.bind (run row11395Orientation.signs 3 0x613032767653)) = box11395_7_gram2_run0 := by decide +kernel

private theorem box11395_7_gram2_run : box11395_7_gram1_left.bind (run row11395Orientation.signs 3 0x613032767653) = box11395_7_gram2_run0 :=
  box11395_7_gram2_run0_eq

private def box11395_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram2_run0 0 0 2 3 (59779817226797) false).map Grid.toRows)
private def box11395_7_gram2_left : Option (Grid 12) := box11395_7_gram2_leftRows.map Grid.ofRows
private theorem box11395_7_gram2_left_eq : splitChild? row11395Orientation.signs box11395_7_gram2_run0 0 0 2 3 (59779817226797) false = box11395_7_gram2_left := by decide +kernel

private def box11395_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram2_run0 0 0 2 3 (59779817226797) true).map Grid.toRows)
private def box11395_7_gram2_right : Option (Grid 12) := box11395_7_gram2_rightRows.map Grid.ofRows
private theorem box11395_7_gram2_right_eq : splitChild? row11395Orientation.signs box11395_7_gram2_run0 0 0 2 3 (59779817226797) true = box11395_7_gram2_right := by decide +kernel

private def box11395_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram2_left.bind (run row11395Orientation.signs 32 0x64a9a076a58364527081a4804210a365a5834031a076a365a583a071603196b861a7a365a583a1726172713261324381a031817021a7a276a365a5836573b263865376538143a582a3726372a1726172865270324381a2767285765382536532603282712130))).map Grid.toRows)
private def box11395_7_gram3_run0 : Option (Grid 12) := box11395_7_gram3_run0Rows.map Grid.ofRows
private theorem box11395_7_gram3_run0_eq : (box11395_7_gram2_left.bind (run row11395Orientation.signs 32 0x64a9a076a58364527081a4804210a365a5834031a076a365a583a071603196b861a7a365a583a1726172713261324381a031817021a7a276a365a5836573b263865376538143a582a3726372a1726172865270324381a2767285765382536532603282712130)) = box11395_7_gram3_run0 := by decide +kernel

private def box11395_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram3_run0.bind (run row11395Orientation.signs 19 0x64a9a076a58364527081a4804210a365a5834031a076a365a583a071603196b861a7a365a583))).map Grid.toRows)
private def box11395_7_gram3_run32 : Option (Grid 12) := box11395_7_gram3_run32Rows.map Grid.ofRows
private theorem box11395_7_gram3_run32_eq : (box11395_7_gram3_run0.bind (run row11395Orientation.signs 19 0x64a9a076a58364527081a4804210a365a5834031a076a365a583a071603196b861a7a365a583)) = box11395_7_gram3_run32 := by decide +kernel

private theorem box11395_7_gram3_run : box11395_7_gram2_left.bind (run row11395Orientation.signs 51 0x64a9a076a58364527081a4804210a365a5834031a076a365a583a071603196b861a7a365a583a1726172713261324381a031817021a7a276a365a5836573b263865376538143a582a3726372a1726172865270324381a2767285765382536532603282712130) = box11395_7_gram3_run32 :=
  run_from_eq row11395Orientation.signs 32 19 0x64a9a076a58364527081a4804210a365a5834031a076a365a583a071603196b861a7a365a583a1726172713261324381a031817021a7a276a365a5836573b263865376538143a582a3726372a1726172865270324381a2767285765382536532603282712130 box11395_7_gram3_run0_eq (box11395_7_gram3_run32_eq)

private def box11395_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram3_run32 0 0 3 6 (-48037061092165) false).map Grid.toRows)
private def box11395_7_gram3_left : Option (Grid 12) := box11395_7_gram3_leftRows.map Grid.ofRows
private theorem box11395_7_gram3_left_eq : splitChild? row11395Orientation.signs box11395_7_gram3_run32 0 0 3 6 (-48037061092165) false = box11395_7_gram3_left := by decide +kernel

private def box11395_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram3_run32 0 0 3 6 (-48037061092165) true).map Grid.toRows)
private def box11395_7_gram3_right : Option (Grid 12) := box11395_7_gram3_rightRows.map Grid.ofRows
private theorem box11395_7_gram3_right_eq : splitChild? row11395Orientation.signs box11395_7_gram3_run32 0 0 3 6 (-48037061092165) true = box11395_7_gram3_right := by decide +kernel

private def box11395_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram3_left.bind (run row11395Orientation.signs 11 0x3160613061a763a5a765a3656573a563765365326032))).map Grid.toRows)
private def box11395_7_gram4_run0 : Option (Grid 12) := box11395_7_gram4_run0Rows.map Grid.ofRows
private theorem box11395_7_gram4_run0_eq : (box11395_7_gram3_left.bind (run row11395Orientation.signs 11 0x3160613061a763a5a765a3656573a563765365326032)) = box11395_7_gram4_run0 := by decide +kernel

private theorem box11395_7_gram4_run : box11395_7_gram3_left.bind (run row11395Orientation.signs 11 0x3160613061a763a5a765a3656573a563765365326032) = box11395_7_gram4_run0 :=
  box11395_7_gram4_run0_eq

def box11395_7_gram4 : Tree 12 := .close 11 0x3160613061a763a5a765a3656573a563765365326032
private theorem box11395_7_gram4_checked : box11395_7_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box11395_7_gram4_run (by decide +kernel)

private def box11395_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram3_right.bind (run row11395Orientation.signs 32 0x64b9b4a9a4759674a58374536453ba726532b432a27143212130321064a9b376b276a2767285a475a365a58374837163216376538253425365324361a4802130321064a996b861a7a076a3657163216370638653765364536532643261324361a480))).map Grid.toRows)
private def box11395_7_gram5_run0 : Option (Grid 12) := box11395_7_gram5_run0Rows.map Grid.ofRows
private theorem box11395_7_gram5_run0_eq : (box11395_7_gram3_right.bind (run row11395Orientation.signs 32 0x64b9b4a9a4759674a58374536453ba726532b432a27143212130321064a9b376b276a2767285a475a365a58374837163216376538253425365324361a4802130321064a996b861a7a076a3657163216370638653765364536532643261324361a480)) = box11395_7_gram5_run0 := by decide +kernel

private def box11395_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram5_run0.bind (run row11395Orientation.signs 17 0x64b9b4a9a4759674a58374536453ba726532b432a27143212130321064a9b376b276))).map Grid.toRows)
private def box11395_7_gram5_run32 : Option (Grid 12) := box11395_7_gram5_run32Rows.map Grid.ofRows
private theorem box11395_7_gram5_run32_eq : (box11395_7_gram5_run0.bind (run row11395Orientation.signs 17 0x64b9b4a9a4759674a58374536453ba726532b432a27143212130321064a9b376b276)) = box11395_7_gram5_run32 := by decide +kernel

private theorem box11395_7_gram5_run : box11395_7_gram3_right.bind (run row11395Orientation.signs 49 0x64b9b4a9a4759674a58374536453ba726532b432a27143212130321064a9b376b276a2767285a475a365a58374837163216376538253425365324361a4802130321064a996b861a7a076a3657163216370638653765364536532643261324361a480) = box11395_7_gram5_run32 :=
  run_from_eq row11395Orientation.signs 32 17 0x64b9b4a9a4759674a58374536453ba726532b432a27143212130321064a9b376b276a2767285a475a365a58374837163216376538253425365324361a4802130321064a996b861a7a076a3657163216370638653765364536532643261324361a480 box11395_7_gram5_run0_eq (box11395_7_gram5_run32_eq)

def box11395_7_gram5 : Tree 12 := .close 49 0x64b9b4a9a4759674a58374536453ba726532b432a27143212130321064a9b376b276a2767285a475a365a58374837163216376538253425365324361a4802130321064a996b861a7a076a3657163216370638653765364536532643261324361a480
private theorem box11395_7_gram5_checked : box11395_7_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box11395_7_gram5_run (by decide +kernel)

def box11395_7_gram3 : Tree 12 := .split 51 0x64a9a076a58364527081a4804210a365a5834031a076a365a583a071603196b861a7a365a583a1726172713261324381a031817021a7a276a365a5836573b263865376538143a582a3726372a1726172865270324381a2767285765382536532603282712130 3 6 (-48037061092165) box11395_7_gram4 box11395_7_gram5
private theorem box11395_7_gram3_checked : box11395_7_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11395_7_gram3_run box11395_7_gram3_left_eq box11395_7_gram3_right_eq box11395_7_gram4_checked box11395_7_gram5_checked

private def box11395_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_7_gram6_run0 : Option (Grid 12) := box11395_7_gram6_run0Rows.map Grid.ofRows
private theorem box11395_7_gram6_run0_eq : (box11395_7_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_7_gram6_run0 := by decide +kernel

private theorem box11395_7_gram6_run : box11395_7_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_7_gram6_run0 :=
  box11395_7_gram6_run0_eq

def box11395_7_gram6 : Tree 12 := .close 3 0x304140212130
private theorem box11395_7_gram6_checked : box11395_7_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box11395_7_gram6_run (by decide +kernel)

def box11395_7_gram2 : Tree 12 := .split 3 0x613032767653 2 3 (59779817226797) box11395_7_gram3 box11395_7_gram6
private theorem box11395_7_gram2_checked : box11395_7_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_7_gram2_run box11395_7_gram2_left_eq box11395_7_gram2_right_eq box11395_7_gram3_checked box11395_7_gram6_checked

private theorem box11395_7_gram7_run : box11395_7_gram1_right.bind (run row11395Orientation.signs 0 0x0) = box11395_7_gram1_right :=
  run_from_zero row11395Orientation.signs 0 box11395_7_gram1_right

private def box11395_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram1_right 0 0 2 3 (80197949028077) false).map Grid.toRows)
private def box11395_7_gram7_left : Option (Grid 12) := box11395_7_gram7_leftRows.map Grid.ofRows
private theorem box11395_7_gram7_left_eq : splitChild? row11395Orientation.signs box11395_7_gram1_right 0 0 2 3 (80197949028077) false = box11395_7_gram7_left := by decide +kernel

private def box11395_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram1_right 0 0 2 3 (80197949028077) true).map Grid.toRows)
private def box11395_7_gram7_right : Option (Grid 12) := box11395_7_gram7_rightRows.map Grid.ofRows
private theorem box11395_7_gram7_right_eq : splitChild? row11395Orientation.signs box11395_7_gram1_right 0 0 2 3 (80197949028077) true = box11395_7_gram7_right := by decide +kernel

private def box11395_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram7_left.bind (run row11395Orientation.signs 1 0x8273))).map Grid.toRows)
private def box11395_7_gram8_run0 : Option (Grid 12) := box11395_7_gram8_run0Rows.map Grid.ofRows
private theorem box11395_7_gram8_run0_eq : (box11395_7_gram7_left.bind (run row11395Orientation.signs 1 0x8273)) = box11395_7_gram8_run0 := by decide +kernel

private theorem box11395_7_gram8_run : box11395_7_gram7_left.bind (run row11395Orientation.signs 1 0x8273) = box11395_7_gram8_run0 :=
  box11395_7_gram8_run0_eq

private def box11395_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram8_run0 0 0 3 6 (22367183448047) false).map Grid.toRows)
private def box11395_7_gram8_left : Option (Grid 12) := box11395_7_gram8_leftRows.map Grid.ofRows
private theorem box11395_7_gram8_left_eq : splitChild? row11395Orientation.signs box11395_7_gram8_run0 0 0 3 6 (22367183448047) false = box11395_7_gram8_left := by decide +kernel

private def box11395_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram8_run0 0 0 3 6 (22367183448047) true).map Grid.toRows)
private def box11395_7_gram8_right : Option (Grid 12) := box11395_7_gram8_rightRows.map Grid.ofRows
private theorem box11395_7_gram8_right_eq : splitChild? row11395Orientation.signs box11395_7_gram8_run0 0 0 3 6 (22367183448047) true = box11395_7_gram8_right := by decide +kernel

private theorem box11395_7_gram9_run : box11395_7_gram8_left.bind (run row11395Orientation.signs 0 0x0) = box11395_7_gram8_left :=
  run_from_zero row11395Orientation.signs 0 box11395_7_gram8_left

private def box11395_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram8_left 0 0 2 3 (50672275250428) false).map Grid.toRows)
private def box11395_7_gram9_left : Option (Grid 12) := box11395_7_gram9_leftRows.map Grid.ofRows
private theorem box11395_7_gram9_left_eq : splitChild? row11395Orientation.signs box11395_7_gram8_left 0 0 2 3 (50672275250428) false = box11395_7_gram9_left := by decide +kernel

private def box11395_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram8_left 0 0 2 3 (50672275250428) true).map Grid.toRows)
private def box11395_7_gram9_right : Option (Grid 12) := box11395_7_gram9_rightRows.map Grid.ofRows
private theorem box11395_7_gram9_right_eq : splitChild? row11395Orientation.signs box11395_7_gram8_left 0 0 2 3 (50672275250428) true = box11395_7_gram9_right := by decide +kernel

private def box11395_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram9_left.bind (run row11395Orientation.signs 32 0x204142314031436564a8a4b9ba72b480b263b372b0724031b263b372b084b263b372b0724381b2638143b372b263b372a27140318170a276b263b372a172713270324381a286b2767285865376538253645265322130))).map Grid.toRows)
private def box11395_7_gram10_run0 : Option (Grid 12) := box11395_7_gram10_run0Rows.map Grid.ofRows
private theorem box11395_7_gram10_run0_eq : (box11395_7_gram9_left.bind (run row11395Orientation.signs 32 0x204142314031436564a8a4b9ba72b480b263b372b0724031b263b372b084b263b372b0724381b2638143b372b263b372a27140318170a276b263b372a172713270324381a286b2767285865376538253645265322130)) = box11395_7_gram10_run0 := by decide +kernel

private def box11395_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram10_run0.bind (run row11395Orientation.signs 11 0x204142314031436564a8a4b9ba72b480b263b372b072))).map Grid.toRows)
private def box11395_7_gram10_run32 : Option (Grid 12) := box11395_7_gram10_run32Rows.map Grid.ofRows
private theorem box11395_7_gram10_run32_eq : (box11395_7_gram10_run0.bind (run row11395Orientation.signs 11 0x204142314031436564a8a4b9ba72b480b263b372b072)) = box11395_7_gram10_run32 := by decide +kernel

private theorem box11395_7_gram10_run : box11395_7_gram9_left.bind (run row11395Orientation.signs 43 0x204142314031436564a8a4b9ba72b480b263b372b0724031b263b372b084b263b372b0724381b2638143b372b263b372a27140318170a276b263b372a172713270324381a286b2767285865376538253645265322130) = box11395_7_gram10_run32 :=
  run_from_eq row11395Orientation.signs 32 11 0x204142314031436564a8a4b9ba72b480b263b372b0724031b263b372b084b263b372b0724381b2638143b372b263b372a27140318170a276b263b372a172713270324381a286b2767285865376538253645265322130 box11395_7_gram10_run0_eq (box11395_7_gram10_run32_eq)

def box11395_7_gram10 : Tree 12 := .close 43 0x204142314031436564a8a4b9ba72b480b263b372b0724031b263b372b084b263b372b0724381b2638143b372b263b372a27140318170a276b263b372a172713270324381a286b2767285865376538253645265322130
private theorem box11395_7_gram10_checked : box11395_7_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box11395_7_gram10_run (by decide +kernel)

private def box11395_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_7_gram11_run0 : Option (Grid 12) := box11395_7_gram11_run0Rows.map Grid.ofRows
private theorem box11395_7_gram11_run0_eq : (box11395_7_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_7_gram11_run0 := by decide +kernel

private theorem box11395_7_gram11_run : box11395_7_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_7_gram11_run0 :=
  box11395_7_gram11_run0_eq

def box11395_7_gram11 : Tree 12 := .close 3 0x304140212130
private theorem box11395_7_gram11_checked : box11395_7_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box11395_7_gram11_run (by decide +kernel)

def box11395_7_gram9 : Tree 12 := .split 0 0x0 2 3 (50672275250428) box11395_7_gram10 box11395_7_gram11
private theorem box11395_7_gram9_checked : box11395_7_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box11395_7_gram9_run box11395_7_gram9_left_eq box11395_7_gram9_right_eq box11395_7_gram10_checked box11395_7_gram11_checked

private theorem box11395_7_gram12_run : box11395_7_gram8_right.bind (run row11395Orientation.signs 0 0x0) = box11395_7_gram8_right :=
  run_from_zero row11395Orientation.signs 0 box11395_7_gram8_right

private def box11395_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram8_right 0 0 2 3 (50672275250428) false).map Grid.toRows)
private def box11395_7_gram12_left : Option (Grid 12) := box11395_7_gram12_leftRows.map Grid.ofRows
private theorem box11395_7_gram12_left_eq : splitChild? row11395Orientation.signs box11395_7_gram8_right 0 0 2 3 (50672275250428) false = box11395_7_gram12_left := by decide +kernel

private def box11395_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram8_right 0 0 2 3 (50672275250428) true).map Grid.toRows)
private def box11395_7_gram12_right : Option (Grid 12) := box11395_7_gram12_rightRows.map Grid.ofRows
private theorem box11395_7_gram12_right_eq : splitChild? row11395Orientation.signs box11395_7_gram8_right 0 0 2 3 (50672275250428) true = box11395_7_gram12_right := by decide +kernel

private def box11395_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram12_left.bind (run row11395Orientation.signs 32 0x4031431040b88465436586a4b08480b36453b372b0724031b4804310a4b940b864a8b08480b3b263b480a4b9ba72b372b0724031b480431040b8b08480b3b263b372b0724031b480b084b263b372b0724381a27140318170b263b372713270324381b2767285865376538253a172645265322130))).map Grid.toRows)
private def box11395_7_gram13_run0 : Option (Grid 12) := box11395_7_gram13_run0Rows.map Grid.ofRows
private theorem box11395_7_gram13_run0_eq : (box11395_7_gram12_left.bind (run row11395Orientation.signs 32 0x4031431040b88465436586a4b08480b36453b372b0724031b4804310a4b940b864a8b08480b3b263b480a4b9ba72b372b0724031b480431040b8b08480b3b263b372b0724031b480b084b263b372b0724381a27140318170b263b372713270324381b2767285865376538253a172645265322130)) = box11395_7_gram13_run0 := by decide +kernel

private def box11395_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram13_run0.bind (run row11395Orientation.signs 26 0x4031431040b88465436586a4b08480b36453b372b0724031b4804310a4b940b864a8b08480b3b263b480a4b9ba72b372b0724031))).map Grid.toRows)
private def box11395_7_gram13_run32 : Option (Grid 12) := box11395_7_gram13_run32Rows.map Grid.ofRows
private theorem box11395_7_gram13_run32_eq : (box11395_7_gram13_run0.bind (run row11395Orientation.signs 26 0x4031431040b88465436586a4b08480b36453b372b0724031b4804310a4b940b864a8b08480b3b263b480a4b9ba72b372b0724031)) = box11395_7_gram13_run32 := by decide +kernel

private theorem box11395_7_gram13_run : box11395_7_gram12_left.bind (run row11395Orientation.signs 58 0x4031431040b88465436586a4b08480b36453b372b0724031b4804310a4b940b864a8b08480b3b263b480a4b9ba72b372b0724031b480431040b8b08480b3b263b372b0724031b480b084b263b372b0724381a27140318170b263b372713270324381b2767285865376538253a172645265322130) = box11395_7_gram13_run32 :=
  run_from_eq row11395Orientation.signs 32 26 0x4031431040b88465436586a4b08480b36453b372b0724031b4804310a4b940b864a8b08480b3b263b480a4b9ba72b372b0724031b480431040b8b08480b3b263b372b0724031b480b084b263b372b0724381a27140318170b263b372713270324381b2767285865376538253a172645265322130 box11395_7_gram13_run0_eq (box11395_7_gram13_run32_eq)

def box11395_7_gram13 : Tree 12 := .close 58 0x4031431040b88465436586a4b08480b36453b372b0724031b4804310a4b940b864a8b08480b3b263b480a4b9ba72b372b0724031b480431040b8b08480b3b263b372b0724031b480b084b263b372b0724381a27140318170b263b372713270324381b2767285865376538253a172645265322130
private theorem box11395_7_gram13_checked : box11395_7_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box11395_7_gram13_run (by decide +kernel)

private def box11395_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram12_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_7_gram14_run0 : Option (Grid 12) := box11395_7_gram14_run0Rows.map Grid.ofRows
private theorem box11395_7_gram14_run0_eq : (box11395_7_gram12_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_7_gram14_run0 := by decide +kernel

private theorem box11395_7_gram14_run : box11395_7_gram12_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_7_gram14_run0 :=
  box11395_7_gram14_run0_eq

def box11395_7_gram14 : Tree 12 := .close 3 0x304140212130
private theorem box11395_7_gram14_checked : box11395_7_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box11395_7_gram14_run (by decide +kernel)

def box11395_7_gram12 : Tree 12 := .split 0 0x0 2 3 (50672275250428) box11395_7_gram13 box11395_7_gram14
private theorem box11395_7_gram12_checked : box11395_7_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box11395_7_gram12_run box11395_7_gram12_left_eq box11395_7_gram12_right_eq box11395_7_gram13_checked box11395_7_gram14_checked

def box11395_7_gram8 : Tree 12 := .split 1 0x8273 3 6 (22367183448047) box11395_7_gram9 box11395_7_gram12
private theorem box11395_7_gram8_checked : box11395_7_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box11395_7_gram8_run box11395_7_gram8_left_eq box11395_7_gram8_right_eq box11395_7_gram9_checked box11395_7_gram12_checked

private def box11395_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_7_gram15_run0 : Option (Grid 12) := box11395_7_gram15_run0Rows.map Grid.ofRows
private theorem box11395_7_gram15_run0_eq : (box11395_7_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_7_gram15_run0 := by decide +kernel

private theorem box11395_7_gram15_run : box11395_7_gram7_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_7_gram15_run0 :=
  box11395_7_gram15_run0_eq

def box11395_7_gram15 : Tree 12 := .close 3 0x304140212130
private theorem box11395_7_gram15_checked : box11395_7_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box11395_7_gram15_run (by decide +kernel)

def box11395_7_gram7 : Tree 12 := .split 0 0x0 2 3 (80197949028077) box11395_7_gram8 box11395_7_gram15
private theorem box11395_7_gram7_checked : box11395_7_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_7_gram7_run box11395_7_gram7_left_eq box11395_7_gram7_right_eq box11395_7_gram8_checked box11395_7_gram15_checked

def box11395_7_gram1 : Tree 12 := .split 0 0x0 3 6 (-14508053941138) box11395_7_gram2 box11395_7_gram7
private theorem box11395_7_gram1_checked : box11395_7_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_7_gram1_run box11395_7_gram1_left_eq box11395_7_gram1_right_eq box11395_7_gram2_checked box11395_7_gram7_checked

private theorem box11395_7_gram16_run : box11395_7_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_7_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_7_gram0_right

private def box11395_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram0_right 0 0 3 6 (132992895615604) false).map Grid.toRows)
private def box11395_7_gram16_left : Option (Grid 12) := box11395_7_gram16_leftRows.map Grid.ofRows
private theorem box11395_7_gram16_left_eq : splitChild? row11395Orientation.signs box11395_7_gram0_right 0 0 3 6 (132992895615604) false = box11395_7_gram16_left := by decide +kernel

private def box11395_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram0_right 0 0 3 6 (132992895615604) true).map Grid.toRows)
private def box11395_7_gram16_right : Option (Grid 12) := box11395_7_gram16_rightRows.map Grid.ofRows
private theorem box11395_7_gram16_right_eq : splitChild? row11395Orientation.signs box11395_7_gram0_right 0 0 3 6 (132992895615604) true = box11395_7_gram16_right := by decide +kernel

private theorem box11395_7_gram17_run : box11395_7_gram16_left.bind (run row11395Orientation.signs 0 0x0) = box11395_7_gram16_left :=
  run_from_zero row11395Orientation.signs 0 box11395_7_gram16_left

private def box11395_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram16_left 0 0 2 3 (80197949028077) false).map Grid.toRows)
private def box11395_7_gram17_left : Option (Grid 12) := box11395_7_gram17_leftRows.map Grid.ofRows
private theorem box11395_7_gram17_left_eq : splitChild? row11395Orientation.signs box11395_7_gram16_left 0 0 2 3 (80197949028077) false = box11395_7_gram17_left := by decide +kernel

private def box11395_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram16_left 0 0 2 3 (80197949028077) true).map Grid.toRows)
private def box11395_7_gram17_right : Option (Grid 12) := box11395_7_gram17_rightRows.map Grid.ofRows
private theorem box11395_7_gram17_right_eq : splitChild? row11395Orientation.signs box11395_7_gram16_left 0 0 2 3 (80197949028077) true = box11395_7_gram17_right := by decide +kernel

private def box11395_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram17_left.bind (run row11395Orientation.signs 5 0x65727632728582538273))).map Grid.toRows)
private def box11395_7_gram18_run0 : Option (Grid 12) := box11395_7_gram18_run0Rows.map Grid.ofRows
private theorem box11395_7_gram18_run0_eq : (box11395_7_gram17_left.bind (run row11395Orientation.signs 5 0x65727632728582538273)) = box11395_7_gram18_run0 := by decide +kernel

private theorem box11395_7_gram18_run : box11395_7_gram17_left.bind (run row11395Orientation.signs 5 0x65727632728582538273) = box11395_7_gram18_run0 :=
  box11395_7_gram18_run0_eq

private def box11395_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram18_run0 0 0 3 6 (96117658226418) false).map Grid.toRows)
private def box11395_7_gram18_left : Option (Grid 12) := box11395_7_gram18_leftRows.map Grid.ofRows
private theorem box11395_7_gram18_left_eq : splitChild? row11395Orientation.signs box11395_7_gram18_run0 0 0 3 6 (96117658226418) false = box11395_7_gram18_left := by decide +kernel

private def box11395_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram18_run0 0 0 3 6 (96117658226418) true).map Grid.toRows)
private def box11395_7_gram18_right : Option (Grid 12) := box11395_7_gram18_rightRows.map Grid.ofRows
private theorem box11395_7_gram18_right_eq : splitChild? row11395Orientation.signs box11395_7_gram18_run0 0 0 3 6 (96117658226418) true = box11395_7_gram18_right := by decide +kernel

private def box11395_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram18_left.bind (run row11395Orientation.signs 3 0xb27676536532))).map Grid.toRows)
private def box11395_7_gram19_run0 : Option (Grid 12) := box11395_7_gram19_run0Rows.map Grid.ofRows
private theorem box11395_7_gram19_run0_eq : (box11395_7_gram18_left.bind (run row11395Orientation.signs 3 0xb27676536532)) = box11395_7_gram19_run0 := by decide +kernel

private theorem box11395_7_gram19_run : box11395_7_gram18_left.bind (run row11395Orientation.signs 3 0xb27676536532) = box11395_7_gram19_run0 :=
  box11395_7_gram19_run0_eq

private def box11395_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram19_run0 0 0 2 3 (50672275250428) false).map Grid.toRows)
private def box11395_7_gram19_left : Option (Grid 12) := box11395_7_gram19_leftRows.map Grid.ofRows
private theorem box11395_7_gram19_left_eq : splitChild? row11395Orientation.signs box11395_7_gram19_run0 0 0 2 3 (50672275250428) false = box11395_7_gram19_left := by decide +kernel

private def box11395_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram19_run0 0 0 2 3 (50672275250428) true).map Grid.toRows)
private def box11395_7_gram19_right : Option (Grid 12) := box11395_7_gram19_rightRows.map Grid.ofRows
private theorem box11395_7_gram19_right_eq : splitChild? row11395Orientation.signs box11395_7_gram19_run0 0 0 2 3 (50672275250428) true = box11395_7_gram19_right := by decide +kernel

private def box11395_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram19_left.bind (run row11395Orientation.signs 32 0xa4b964b891a4a28421b34253ba724321a4b9b194a28421b34253ba72b372b432432161b791a4b194a284425376b2b4324321a4b991a44253ba72a1724321a4b9a284b2634253ba72b372431040b8a284b08480b3b2634253b372b072b432b13240314310a4b940b8b194b08480b3b2634253ba72b372b0724031b480431040b880b3b263b372b0724031b480431040b8b084b263b372b0724031b480b263b372b072438140318170b2638143b372713270324381a2867285b26386538253b37265322130))).map Grid.toRows)
private def box11395_7_gram20_run0 : Option (Grid 12) := box11395_7_gram20_run0Rows.map Grid.ofRows
private theorem box11395_7_gram20_run0_eq : (box11395_7_gram19_left.bind (run row11395Orientation.signs 32 0xa4b964b891a4a28421b34253ba724321a4b9b194a28421b34253ba72b372b432432161b791a4b194a284425376b2b4324321a4b991a44253ba72a1724321a4b9a284b2634253ba72b372431040b8a284b08480b3b2634253b372b072b432b13240314310a4b940b8b194b08480b3b2634253ba72b372b0724031b480431040b880b3b263b372b0724031b480431040b8b084b263b372b0724031b480b263b372b072438140318170b2638143b372713270324381a2867285b26386538253b37265322130)) = box11395_7_gram20_run0 := by decide +kernel

private def box11395_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram20_run0.bind (run row11395Orientation.signs 32 0xa4b964b891a4a28421b34253ba724321a4b9b194a28421b34253ba72b372b432432161b791a4b194a284425376b2b4324321a4b991a44253ba72a1724321a4b9a284b2634253ba72b372431040b8a284b08480b3b2634253b372b072b432b13240314310a4b940b8b194b08480b3b2634253ba72b372b0724031b480431040b880b3b263))).map Grid.toRows)
private def box11395_7_gram20_run32 : Option (Grid 12) := box11395_7_gram20_run32Rows.map Grid.ofRows
private theorem box11395_7_gram20_run32_eq : (box11395_7_gram20_run0.bind (run row11395Orientation.signs 32 0xa4b964b891a4a28421b34253ba724321a4b9b194a28421b34253ba72b372b432432161b791a4b194a284425376b2b4324321a4b991a44253ba72a1724321a4b9a284b2634253ba72b372431040b8a284b08480b3b2634253b372b072b432b13240314310a4b940b8b194b08480b3b2634253ba72b372b0724031b480431040b880b3b263)) = box11395_7_gram20_run32 := by decide +kernel

private def box11395_7_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram20_run32.bind (run row11395Orientation.signs 32 0xa4b964b891a4a28421b34253ba724321a4b9b194a28421b34253ba72b372b432432161b791a4b194a284425376b2b4324321a4b991a44253ba72a1724321a4b9a284b263))).map Grid.toRows)
private def box11395_7_gram20_run64 : Option (Grid 12) := box11395_7_gram20_run64Rows.map Grid.ofRows
private theorem box11395_7_gram20_run64_eq : (box11395_7_gram20_run32.bind (run row11395Orientation.signs 32 0xa4b964b891a4a28421b34253ba724321a4b9b194a28421b34253ba72b372b432432161b791a4b194a284425376b2b4324321a4b991a44253ba72a1724321a4b9a284b263)) = box11395_7_gram20_run64 := by decide +kernel

private def box11395_7_gram20_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram20_run64.bind (run row11395Orientation.signs 2 0xa4b964b8))).map Grid.toRows)
private def box11395_7_gram20_run96 : Option (Grid 12) := box11395_7_gram20_run96Rows.map Grid.ofRows
private theorem box11395_7_gram20_run96_eq : (box11395_7_gram20_run64.bind (run row11395Orientation.signs 2 0xa4b964b8)) = box11395_7_gram20_run96 := by decide +kernel

private theorem box11395_7_gram20_run : box11395_7_gram19_left.bind (run row11395Orientation.signs 98 0xa4b964b891a4a28421b34253ba724321a4b9b194a28421b34253ba72b372b432432161b791a4b194a284425376b2b4324321a4b991a44253ba72a1724321a4b9a284b2634253ba72b372431040b8a284b08480b3b2634253b372b072b432b13240314310a4b940b8b194b08480b3b2634253ba72b372b0724031b480431040b880b3b263b372b0724031b480431040b8b084b263b372b0724031b480b263b372b072438140318170b2638143b372713270324381a2867285b26386538253b37265322130) = box11395_7_gram20_run96 :=
  run_from_eq row11395Orientation.signs 32 66 0xa4b964b891a4a28421b34253ba724321a4b9b194a28421b34253ba72b372b432432161b791a4b194a284425376b2b4324321a4b991a44253ba72a1724321a4b9a284b2634253ba72b372431040b8a284b08480b3b2634253b372b072b432b13240314310a4b940b8b194b08480b3b2634253ba72b372b0724031b480431040b880b3b263b372b0724031b480431040b8b084b263b372b0724031b480b263b372b072438140318170b2638143b372713270324381a2867285b26386538253b37265322130 box11395_7_gram20_run0_eq (run_from_eq row11395Orientation.signs 32 34 0xa4b964b891a4a28421b34253ba724321a4b9b194a28421b34253ba72b372b432432161b791a4b194a284425376b2b4324321a4b991a44253ba72a1724321a4b9a284b2634253ba72b372431040b8a284b08480b3b2634253b372b072b432b13240314310a4b940b8b194b08480b3b2634253ba72b372b0724031b480431040b880b3b263 box11395_7_gram20_run32_eq (run_from_eq row11395Orientation.signs 32 2 0xa4b964b891a4a28421b34253ba724321a4b9b194a28421b34253ba72b372b432432161b791a4b194a284425376b2b4324321a4b991a44253ba72a1724321a4b9a284b263 box11395_7_gram20_run64_eq (box11395_7_gram20_run96_eq)))

private def box11395_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram20_run96 0 0 3 6 (77680039531825) false).map Grid.toRows)
private def box11395_7_gram20_left : Option (Grid 12) := box11395_7_gram20_leftRows.map Grid.ofRows
private theorem box11395_7_gram20_left_eq : splitChild? row11395Orientation.signs box11395_7_gram20_run96 0 0 3 6 (77680039531825) false = box11395_7_gram20_left := by decide +kernel

private def box11395_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram20_run96 0 0 3 6 (77680039531825) true).map Grid.toRows)
private def box11395_7_gram20_right : Option (Grid 12) := box11395_7_gram20_rightRows.map Grid.ofRows
private theorem box11395_7_gram20_right_eq : splitChild? row11395Orientation.signs box11395_7_gram20_run96 0 0 3 6 (77680039531825) true = box11395_7_gram20_right := by decide +kernel

private def box11395_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram20_left.bind (run row11395Orientation.signs 28 0x43b2b372b3424361b4a964a842b761b7a48674b5b4758475b19464b3b563b26386537653745364534253ba726532b4327432713261324321))).map Grid.toRows)
private def box11395_7_gram21_run0 : Option (Grid 12) := box11395_7_gram21_run0Rows.map Grid.ofRows
private theorem box11395_7_gram21_run0_eq : (box11395_7_gram20_left.bind (run row11395Orientation.signs 28 0x43b2b372b3424361b4a964a842b761b7a48674b5b4758475b19464b3b563b26386537653745364534253ba726532b4327432713261324321)) = box11395_7_gram21_run0 := by decide +kernel

private theorem box11395_7_gram21_run : box11395_7_gram20_left.bind (run row11395Orientation.signs 28 0x43b2b372b3424361b4a964a842b761b7a48674b5b4758475b19464b3b563b26386537653745364534253ba726532b4327432713261324321) = box11395_7_gram21_run0 :=
  box11395_7_gram21_run0_eq

def box11395_7_gram21 : Tree 12 := .close 28 0x43b2b372b3424361b4a964a842b761b7a48674b5b4758475b19464b3b563b26386537653745364534253ba726532b4327432713261324321
private theorem box11395_7_gram21_checked : box11395_7_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box11395_7_gram21_run (by decide +kernel)

private def box11395_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram20_right.bind (run row11395Orientation.signs 15 0x432042b732b674b543b5b375b573b563b2637453b3626532743240314321))).map Grid.toRows)
private def box11395_7_gram22_run0 : Option (Grid 12) := box11395_7_gram22_run0Rows.map Grid.ofRows
private theorem box11395_7_gram22_run0_eq : (box11395_7_gram20_right.bind (run row11395Orientation.signs 15 0x432042b732b674b543b5b375b573b563b2637453b3626532743240314321)) = box11395_7_gram22_run0 := by decide +kernel

private theorem box11395_7_gram22_run : box11395_7_gram20_right.bind (run row11395Orientation.signs 15 0x432042b732b674b543b5b375b573b563b2637453b3626532743240314321) = box11395_7_gram22_run0 :=
  box11395_7_gram22_run0_eq

def box11395_7_gram22 : Tree 12 := .close 15 0x432042b732b674b543b5b375b573b563b2637453b3626532743240314321
private theorem box11395_7_gram22_checked : box11395_7_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box11395_7_gram22_run (by decide +kernel)

def box11395_7_gram20 : Tree 12 := .split 98 0xa4b964b891a4a28421b34253ba724321a4b9b194a28421b34253ba72b372b432432161b791a4b194a284425376b2b4324321a4b991a44253ba72a1724321a4b9a284b2634253ba72b372431040b8a284b08480b3b2634253b372b072b432b13240314310a4b940b8b194b08480b3b2634253ba72b372b0724031b480431040b880b3b263b372b0724031b480431040b8b084b263b372b0724031b480b263b372b072438140318170b2638143b372713270324381a2867285b26386538253b37265322130 3 6 (77680039531825) box11395_7_gram21 box11395_7_gram22
private theorem box11395_7_gram20_checked : box11395_7_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box11395_7_gram20_run box11395_7_gram20_left_eq box11395_7_gram20_right_eq box11395_7_gram21_checked box11395_7_gram22_checked

private def box11395_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_7_gram23_run0 : Option (Grid 12) := box11395_7_gram23_run0Rows.map Grid.ofRows
private theorem box11395_7_gram23_run0_eq : (box11395_7_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_7_gram23_run0 := by decide +kernel

private theorem box11395_7_gram23_run : box11395_7_gram19_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_7_gram23_run0 :=
  box11395_7_gram23_run0_eq

def box11395_7_gram23 : Tree 12 := .close 3 0x304140212130
private theorem box11395_7_gram23_checked : box11395_7_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box11395_7_gram23_run (by decide +kernel)

def box11395_7_gram19 : Tree 12 := .split 3 0xb27676536532 2 3 (50672275250428) box11395_7_gram20 box11395_7_gram23
private theorem box11395_7_gram19_checked : box11395_7_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box11395_7_gram19_run box11395_7_gram19_left_eq box11395_7_gram19_right_eq box11395_7_gram20_checked box11395_7_gram23_checked

private def box11395_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram18_right.bind (run row11395Orientation.signs 2 0xb2767653))).map Grid.toRows)
private def box11395_7_gram24_run0 : Option (Grid 12) := box11395_7_gram24_run0Rows.map Grid.ofRows
private theorem box11395_7_gram24_run0_eq : (box11395_7_gram18_right.bind (run row11395Orientation.signs 2 0xb2767653)) = box11395_7_gram24_run0 := by decide +kernel

private theorem box11395_7_gram24_run : box11395_7_gram18_right.bind (run row11395Orientation.signs 2 0xb2767653) = box11395_7_gram24_run0 :=
  box11395_7_gram24_run0_eq

private def box11395_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram24_run0 0 0 2 3 (50672275250428) false).map Grid.toRows)
private def box11395_7_gram24_left : Option (Grid 12) := box11395_7_gram24_leftRows.map Grid.ofRows
private theorem box11395_7_gram24_left_eq : splitChild? row11395Orientation.signs box11395_7_gram24_run0 0 0 2 3 (50672275250428) false = box11395_7_gram24_left := by decide +kernel

private def box11395_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram24_run0 0 0 2 3 (50672275250428) true).map Grid.toRows)
private def box11395_7_gram24_right : Option (Grid 12) := box11395_7_gram24_rightRows.map Grid.ofRows
private theorem box11395_7_gram24_right_eq : splitChild? row11395Orientation.signs box11395_7_gram24_run0 0 0 2 3 (50672275250428) true = box11395_7_gram24_right := by decide +kernel

private def box11395_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram24_left.bind (run row11395Orientation.signs 13 0x32b6b285b573b372b362b263b372b3627285b2638253b372b362))).map Grid.toRows)
private def box11395_7_gram25_run0 : Option (Grid 12) := box11395_7_gram25_run0Rows.map Grid.ofRows
private theorem box11395_7_gram25_run0_eq : (box11395_7_gram24_left.bind (run row11395Orientation.signs 13 0x32b6b285b573b372b362b263b372b3627285b2638253b372b362)) = box11395_7_gram25_run0 := by decide +kernel

private theorem box11395_7_gram25_run : box11395_7_gram24_left.bind (run row11395Orientation.signs 13 0x32b6b285b573b372b362b263b372b3627285b2638253b372b362) = box11395_7_gram25_run0 :=
  box11395_7_gram25_run0_eq

def box11395_7_gram25 : Tree 12 := .close 13 0x32b6b285b573b372b362b263b372b3627285b2638253b372b362
private theorem box11395_7_gram25_checked : box11395_7_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box11395_7_gram25_run (by decide +kernel)

private def box11395_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram24_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_7_gram26_run0 : Option (Grid 12) := box11395_7_gram26_run0Rows.map Grid.ofRows
private theorem box11395_7_gram26_run0_eq : (box11395_7_gram24_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_7_gram26_run0 := by decide +kernel

private theorem box11395_7_gram26_run : box11395_7_gram24_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_7_gram26_run0 :=
  box11395_7_gram26_run0_eq

def box11395_7_gram26 : Tree 12 := .close 3 0x304140212130
private theorem box11395_7_gram26_checked : box11395_7_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box11395_7_gram26_run (by decide +kernel)

def box11395_7_gram24 : Tree 12 := .split 2 0xb2767653 2 3 (50672275250428) box11395_7_gram25 box11395_7_gram26
private theorem box11395_7_gram24_checked : box11395_7_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box11395_7_gram24_run box11395_7_gram24_left_eq box11395_7_gram24_right_eq box11395_7_gram25_checked box11395_7_gram26_checked

def box11395_7_gram18 : Tree 12 := .split 5 0x65727632728582538273 3 6 (96117658226418) box11395_7_gram19 box11395_7_gram24
private theorem box11395_7_gram18_checked : box11395_7_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box11395_7_gram18_run box11395_7_gram18_left_eq box11395_7_gram18_right_eq box11395_7_gram19_checked box11395_7_gram24_checked

private def box11395_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_7_gram27_run0 : Option (Grid 12) := box11395_7_gram27_run0Rows.map Grid.ofRows
private theorem box11395_7_gram27_run0_eq : (box11395_7_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_7_gram27_run0 := by decide +kernel

private theorem box11395_7_gram27_run : box11395_7_gram17_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_7_gram27_run0 :=
  box11395_7_gram27_run0_eq

def box11395_7_gram27 : Tree 12 := .close 3 0x304140212130
private theorem box11395_7_gram27_checked : box11395_7_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box11395_7_gram27_run (by decide +kernel)

def box11395_7_gram17 : Tree 12 := .split 0 0x0 2 3 (80197949028077) box11395_7_gram18 box11395_7_gram27
private theorem box11395_7_gram17_checked : box11395_7_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box11395_7_gram17_run box11395_7_gram17_left_eq box11395_7_gram17_right_eq box11395_7_gram18_checked box11395_7_gram27_checked

private theorem box11395_7_gram28_run : box11395_7_gram16_right.bind (run row11395Orientation.signs 0 0x0) = box11395_7_gram16_right :=
  run_from_zero row11395Orientation.signs 0 box11395_7_gram16_right

private def box11395_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram16_right 0 0 2 3 (80197949028077) false).map Grid.toRows)
private def box11395_7_gram28_left : Option (Grid 12) := box11395_7_gram28_leftRows.map Grid.ofRows
private theorem box11395_7_gram28_left_eq : splitChild? row11395Orientation.signs box11395_7_gram16_right 0 0 2 3 (80197949028077) false = box11395_7_gram28_left := by decide +kernel

private def box11395_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram16_right 0 0 2 3 (80197949028077) true).map Grid.toRows)
private def box11395_7_gram28_right : Option (Grid 12) := box11395_7_gram28_rightRows.map Grid.ofRows
private theorem box11395_7_gram28_right_eq : splitChild? row11395Orientation.signs box11395_7_gram16_right 0 0 2 3 (80197949028077) true = box11395_7_gram28_right := by decide +kernel

private def box11395_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram28_left.bind (run row11395Orientation.signs 3 0x728582538273))).map Grid.toRows)
private def box11395_7_gram29_run0 : Option (Grid 12) := box11395_7_gram29_run0Rows.map Grid.ofRows
private theorem box11395_7_gram29_run0_eq : (box11395_7_gram28_left.bind (run row11395Orientation.signs 3 0x728582538273)) = box11395_7_gram29_run0 := by decide +kernel

private theorem box11395_7_gram29_run : box11395_7_gram28_left.bind (run row11395Orientation.signs 3 0x728582538273) = box11395_7_gram29_run0 :=
  box11395_7_gram29_run0_eq

private def box11395_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram29_run0 0 0 3 6 (169868133004790) false).map Grid.toRows)
private def box11395_7_gram29_left : Option (Grid 12) := box11395_7_gram29_leftRows.map Grid.ofRows
private theorem box11395_7_gram29_left_eq : splitChild? row11395Orientation.signs box11395_7_gram29_run0 0 0 3 6 (169868133004790) false = box11395_7_gram29_left := by decide +kernel

private def box11395_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram29_run0 0 0 3 6 (169868133004790) true).map Grid.toRows)
private def box11395_7_gram29_right : Option (Grid 12) := box11395_7_gram29_rightRows.map Grid.ofRows
private theorem box11395_7_gram29_right_eq : splitChild? row11395Orientation.signs box11395_7_gram29_run0 0 0 3 6 (169868133004790) true = box11395_7_gram29_right := by decide +kernel

private def box11395_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram29_left.bind (run row11395Orientation.signs 2 0xb2767653))).map Grid.toRows)
private def box11395_7_gram30_run0 : Option (Grid 12) := box11395_7_gram30_run0Rows.map Grid.ofRows
private theorem box11395_7_gram30_run0_eq : (box11395_7_gram29_left.bind (run row11395Orientation.signs 2 0xb2767653)) = box11395_7_gram30_run0 := by decide +kernel

private theorem box11395_7_gram30_run : box11395_7_gram29_left.bind (run row11395Orientation.signs 2 0xb2767653) = box11395_7_gram30_run0 :=
  box11395_7_gram30_run0_eq

private def box11395_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram30_run0 0 0 2 3 (50672275250428) false).map Grid.toRows)
private def box11395_7_gram30_left : Option (Grid 12) := box11395_7_gram30_leftRows.map Grid.ofRows
private theorem box11395_7_gram30_left_eq : splitChild? row11395Orientation.signs box11395_7_gram30_run0 0 0 2 3 (50672275250428) false = box11395_7_gram30_left := by decide +kernel

private def box11395_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_7_gram30_run0 0 0 2 3 (50672275250428) true).map Grid.toRows)
private def box11395_7_gram30_right : Option (Grid 12) := box11395_7_gram30_rightRows.map Grid.ofRows
private theorem box11395_7_gram30_right_eq : splitChild? row11395Orientation.signs box11395_7_gram30_run0 0 0 2 3 (50672275250428) true = box11395_7_gram30_right := by decide +kernel

private def box11395_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram30_left.bind (run row11395Orientation.signs 4 0x32b6b273b372b362))).map Grid.toRows)
private def box11395_7_gram31_run0 : Option (Grid 12) := box11395_7_gram31_run0Rows.map Grid.ofRows
private theorem box11395_7_gram31_run0_eq : (box11395_7_gram30_left.bind (run row11395Orientation.signs 4 0x32b6b273b372b362)) = box11395_7_gram31_run0 := by decide +kernel

private theorem box11395_7_gram31_run : box11395_7_gram30_left.bind (run row11395Orientation.signs 4 0x32b6b273b372b362) = box11395_7_gram31_run0 :=
  box11395_7_gram31_run0_eq

def box11395_7_gram31 : Tree 12 := .close 4 0x32b6b273b372b362
private theorem box11395_7_gram31_checked : box11395_7_gram31.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box11395_7_gram31_run (by decide +kernel)

private def box11395_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram30_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_7_gram32_run0 : Option (Grid 12) := box11395_7_gram32_run0Rows.map Grid.ofRows
private theorem box11395_7_gram32_run0_eq : (box11395_7_gram30_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_7_gram32_run0 := by decide +kernel

private theorem box11395_7_gram32_run : box11395_7_gram30_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_7_gram32_run0 :=
  box11395_7_gram32_run0_eq

def box11395_7_gram32 : Tree 12 := .close 3 0x304140212130
private theorem box11395_7_gram32_checked : box11395_7_gram32.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box11395_7_gram32_run (by decide +kernel)

def box11395_7_gram30 : Tree 12 := .split 2 0xb2767653 2 3 (50672275250428) box11395_7_gram31 box11395_7_gram32
private theorem box11395_7_gram30_checked : box11395_7_gram30.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box11395_7_gram30_run box11395_7_gram30_left_eq box11395_7_gram30_right_eq box11395_7_gram31_checked box11395_7_gram32_checked

private def box11395_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram29_right.bind (run row11395Orientation.signs 1 0xa063))).map Grid.toRows)
private def box11395_7_gram33_run0 : Option (Grid 12) := box11395_7_gram33_run0Rows.map Grid.ofRows
private theorem box11395_7_gram33_run0_eq : (box11395_7_gram29_right.bind (run row11395Orientation.signs 1 0xa063)) = box11395_7_gram33_run0 := by decide +kernel

private theorem box11395_7_gram33_run : box11395_7_gram29_right.bind (run row11395Orientation.signs 1 0xa063) = box11395_7_gram33_run0 :=
  box11395_7_gram33_run0_eq

def box11395_7_gram33 : Tree 12 := .close 1 0xa063
private theorem box11395_7_gram33_checked : box11395_7_gram33.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box11395_7_gram33_run (by decide +kernel)

def box11395_7_gram29 : Tree 12 := .split 3 0x728582538273 3 6 (169868133004790) box11395_7_gram30 box11395_7_gram33
private theorem box11395_7_gram29_checked : box11395_7_gram29.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box11395_7_gram29_run box11395_7_gram29_left_eq box11395_7_gram29_right_eq box11395_7_gram30_checked box11395_7_gram33_checked

private def box11395_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_7_gram28_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_7_gram34_run0 : Option (Grid 12) := box11395_7_gram34_run0Rows.map Grid.ofRows
private theorem box11395_7_gram34_run0_eq : (box11395_7_gram28_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_7_gram34_run0 := by decide +kernel

private theorem box11395_7_gram34_run : box11395_7_gram28_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_7_gram34_run0 :=
  box11395_7_gram34_run0_eq

def box11395_7_gram34 : Tree 12 := .close 3 0x304140212130
private theorem box11395_7_gram34_checked : box11395_7_gram34.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box11395_7_gram34_run (by decide +kernel)

def box11395_7_gram28 : Tree 12 := .split 0 0x0 2 3 (80197949028077) box11395_7_gram29 box11395_7_gram34
private theorem box11395_7_gram28_checked : box11395_7_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box11395_7_gram28_run box11395_7_gram28_left_eq box11395_7_gram28_right_eq box11395_7_gram29_checked box11395_7_gram34_checked

def box11395_7_gram16 : Tree 12 := .split 0 0x0 3 6 (132992895615604) box11395_7_gram17 box11395_7_gram28
private theorem box11395_7_gram16_checked : box11395_7_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_7_gram16_run box11395_7_gram16_left_eq box11395_7_gram16_right_eq box11395_7_gram17_checked box11395_7_gram28_checked

def box11395_7_gram0 : Tree 12 := .split 6 0x3270a384a184425381436372 3 6 (59242420837233) box11395_7_gram1 box11395_7_gram16
private theorem box11395_7_gram0_checked : box11395_7_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_7_start = true :=
  Tree.checkToFrom_split_eq box11395_7_gram0_run box11395_7_gram0_left_eq box11395_7_gram0_right_eq box11395_7_gram1_checked box11395_7_gram16_checked

def box11395_7 : CoherenceTree 12 := .box box11395_7_gram0

theorem box11395_7_checked : box11395_7.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11395_7_gram0)
    box11395_7_start_eq box11395_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
