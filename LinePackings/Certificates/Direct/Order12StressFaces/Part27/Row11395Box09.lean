module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11395Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11395 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11395_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11395Pattern row11395Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11395_9_start : Option (Grid 12) := box11395_9_startRows.map Grid.ofRows
private theorem box11395_9_start_eq : (some (angleStart row11395Pattern row11395Cuts (207112806300908, 207482242207841))) = box11395_9_start := by decide +kernel

private def box11395_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_start.bind (run row11395Orientation.signs 11 0x403132704381708181434381a1844253705381436372))).map Grid.toRows)
private def box11395_9_gram0_run0 : Option (Grid 12) := box11395_9_gram0_run0Rows.map Grid.ofRows
private theorem box11395_9_gram0_run0_eq : (box11395_9_start.bind (run row11395Orientation.signs 11 0x403132704381708181434381a1844253705381436372)) = box11395_9_gram0_run0 := by decide +kernel

private theorem box11395_9_gram0_run : box11395_9_start.bind (run row11395Orientation.signs 11 0x403132704381708181434381a1844253705381436372) = box11395_9_gram0_run0 :=
  box11395_9_gram0_run0_eq

private def box11395_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram0_run0 0 0 3 6 (63055486524495) false).map Grid.toRows)
private def box11395_9_gram0_left : Option (Grid 12) := box11395_9_gram0_leftRows.map Grid.ofRows
private theorem box11395_9_gram0_left_eq : splitChild? row11395Orientation.signs box11395_9_gram0_run0 0 0 3 6 (63055486524495) false = box11395_9_gram0_left := by decide +kernel

private def box11395_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram0_run0 0 0 3 6 (63055486524495) true).map Grid.toRows)
private def box11395_9_gram0_right : Option (Grid 12) := box11395_9_gram0_rightRows.map Grid.ofRows
private theorem box11395_9_gram0_right_eq : splitChild? row11395Orientation.signs box11395_9_gram0_run0 0 0 3 6 (63055486524495) true = box11395_9_gram0_right := by decide +kernel

private theorem box11395_9_gram1_run : box11395_9_gram0_left.bind (run row11395Orientation.signs 0 0x0) = box11395_9_gram0_left :=
  run_from_zero row11395Orientation.signs 0 box11395_9_gram0_left

private def box11395_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram0_left 0 0 3 6 (-9157891317178) false).map Grid.toRows)
private def box11395_9_gram1_left : Option (Grid 12) := box11395_9_gram1_leftRows.map Grid.ofRows
private theorem box11395_9_gram1_left_eq : splitChild? row11395Orientation.signs box11395_9_gram0_left 0 0 3 6 (-9157891317178) false = box11395_9_gram1_left := by decide +kernel

private def box11395_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram0_left 0 0 3 6 (-9157891317178) true).map Grid.toRows)
private def box11395_9_gram1_right : Option (Grid 12) := box11395_9_gram1_rightRows.map Grid.ofRows
private theorem box11395_9_gram1_right_eq : splitChild? row11395Orientation.signs box11395_9_gram0_left 0 0 3 6 (-9157891317178) true = box11395_9_gram1_right := by decide +kernel

private def box11395_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram1_left.bind (run row11395Orientation.signs 3 0x613032767653))).map Grid.toRows)
private def box11395_9_gram2_run0 : Option (Grid 12) := box11395_9_gram2_run0Rows.map Grid.ofRows
private theorem box11395_9_gram2_run0_eq : (box11395_9_gram1_left.bind (run row11395Orientation.signs 3 0x613032767653)) = box11395_9_gram2_run0 := by decide +kernel

private theorem box11395_9_gram2_run : box11395_9_gram1_left.bind (run row11395Orientation.signs 3 0x613032767653) = box11395_9_gram2_run0 :=
  box11395_9_gram2_run0_eq

private def box11395_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram2_run0 0 0 2 3 (60572968403179) false).map Grid.toRows)
private def box11395_9_gram2_left : Option (Grid 12) := box11395_9_gram2_leftRows.map Grid.ofRows
private theorem box11395_9_gram2_left_eq : splitChild? row11395Orientation.signs box11395_9_gram2_run0 0 0 2 3 (60572968403179) false = box11395_9_gram2_left := by decide +kernel

private def box11395_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram2_run0 0 0 2 3 (60572968403179) true).map Grid.toRows)
private def box11395_9_gram2_right : Option (Grid 12) := box11395_9_gram2_rightRows.map Grid.ofRows
private theorem box11395_9_gram2_right_eq : splitChild? row11395Orientation.signs box11395_9_gram2_run0 0 0 2 3 (60572968403179) true = box11395_9_gram2_right := by decide +kernel

private def box11395_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram2_left.bind (run row11395Orientation.signs 18 0xa17261726452438165737653a582637281704210a2767285765382536532703282712130))).map Grid.toRows)
private def box11395_9_gram3_run0 : Option (Grid 12) := box11395_9_gram3_run0Rows.map Grid.ofRows
private theorem box11395_9_gram3_run0_eq : (box11395_9_gram2_left.bind (run row11395Orientation.signs 18 0xa17261726452438165737653a582637281704210a2767285765382536532703282712130)) = box11395_9_gram3_run0 := by decide +kernel

private theorem box11395_9_gram3_run : box11395_9_gram2_left.bind (run row11395Orientation.signs 18 0xa17261726452438165737653a582637281704210a2767285765382536532703282712130) = box11395_9_gram3_run0 :=
  box11395_9_gram3_run0_eq

private def box11395_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram3_run0 0 0 3 6 (-42276591980405) false).map Grid.toRows)
private def box11395_9_gram3_left : Option (Grid 12) := box11395_9_gram3_leftRows.map Grid.ofRows
private theorem box11395_9_gram3_left_eq : splitChild? row11395Orientation.signs box11395_9_gram3_run0 0 0 3 6 (-42276591980405) false = box11395_9_gram3_left := by decide +kernel

private def box11395_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram3_run0 0 0 3 6 (-42276591980405) true).map Grid.toRows)
private def box11395_9_gram3_right : Option (Grid 12) := box11395_9_gram3_rightRows.map Grid.ofRows
private theorem box11395_9_gram3_right_eq : splitChild? row11395Orientation.signs box11395_9_gram3_run0 0 0 3 6 (-42276591980405) true = box11395_9_gram3_right := by decide +kernel

private def box11395_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram3_left.bind (run row11395Orientation.signs 9 0x63212130321061a721a7a276765365326132))).map Grid.toRows)
private def box11395_9_gram4_run0 : Option (Grid 12) := box11395_9_gram4_run0Rows.map Grid.ofRows
private theorem box11395_9_gram4_run0_eq : (box11395_9_gram3_left.bind (run row11395Orientation.signs 9 0x63212130321061a721a7a276765365326132)) = box11395_9_gram4_run0 := by decide +kernel

private theorem box11395_9_gram4_run : box11395_9_gram3_left.bind (run row11395Orientation.signs 9 0x63212130321061a721a7a276765365326132) = box11395_9_gram4_run0 :=
  box11395_9_gram4_run0_eq

def box11395_9_gram4 : Tree 12 := .close 9 0x63212130321061a721a7a276765365326132
private theorem box11395_9_gram4_checked : box11395_9_gram4.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11395_9_gram4_run (by decide +kernel)

private def box11395_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram3_right.bind (run row11395Orientation.signs 32 0x43a9a475a3659364a58364536543436164a993a861a7a475a365a5837453645374324321a365a5834253432142534361a365a583716321636453436161a7a365a583a1726172713296b821a793b6a276a365865376536453653264326132))).map Grid.toRows)
private def box11395_9_gram5_run0 : Option (Grid 12) := box11395_9_gram5_run0Rows.map Grid.ofRows
private theorem box11395_9_gram5_run0_eq : (box11395_9_gram3_right.bind (run row11395Orientation.signs 32 0x43a9a475a3659364a58364536543436164a993a861a7a475a365a5837453645374324321a365a5834253432142534361a365a583716321636453436161a7a365a583a1726172713296b821a793b6a276a365865376536453653264326132)) = box11395_9_gram5_run0 := by decide +kernel

private def box11395_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram5_run0.bind (run row11395Orientation.signs 15 0x43a9a475a3659364a58364536543436164a993a861a7a475a365a5837453))).map Grid.toRows)
private def box11395_9_gram5_run32 : Option (Grid 12) := box11395_9_gram5_run32Rows.map Grid.ofRows
private theorem box11395_9_gram5_run32_eq : (box11395_9_gram5_run0.bind (run row11395Orientation.signs 15 0x43a9a475a3659364a58364536543436164a993a861a7a475a365a5837453)) = box11395_9_gram5_run32 := by decide +kernel

private theorem box11395_9_gram5_run : box11395_9_gram3_right.bind (run row11395Orientation.signs 47 0x43a9a475a3659364a58364536543436164a993a861a7a475a365a5837453645374324321a365a5834253432142534361a365a583716321636453436161a7a365a583a1726172713296b821a793b6a276a365865376536453653264326132) = box11395_9_gram5_run32 :=
  run_from_eq row11395Orientation.signs 32 15 0x43a9a475a3659364a58364536543436164a993a861a7a475a365a5837453645374324321a365a5834253432142534361a365a583716321636453436161a7a365a583a1726172713296b821a793b6a276a365865376536453653264326132 box11395_9_gram5_run0_eq (box11395_9_gram5_run32_eq)

def box11395_9_gram5 : Tree 12 := .close 47 0x43a9a475a3659364a58364536543436164a993a861a7a475a365a5837453645374324321a365a5834253432142534361a365a583716321636453436161a7a365a583a1726172713296b821a793b6a276a365865376536453653264326132
private theorem box11395_9_gram5_checked : box11395_9_gram5.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram5_run (by decide +kernel)

def box11395_9_gram3 : Tree 12 := .split 18 0xa17261726452438165737653a582637281704210a2767285765382536532703282712130 3 6 (-42276591980405) box11395_9_gram4 box11395_9_gram5
private theorem box11395_9_gram3_checked : box11395_9_gram3.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram3_run box11395_9_gram3_left_eq box11395_9_gram3_right_eq box11395_9_gram4_checked box11395_9_gram5_checked

private def box11395_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_9_gram6_run0 : Option (Grid 12) := box11395_9_gram6_run0Rows.map Grid.ofRows
private theorem box11395_9_gram6_run0_eq : (box11395_9_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_9_gram6_run0 := by decide +kernel

private theorem box11395_9_gram6_run : box11395_9_gram2_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_9_gram6_run0 :=
  box11395_9_gram6_run0_eq

def box11395_9_gram6 : Tree 12 := .close 3 0x304140212130
private theorem box11395_9_gram6_checked : box11395_9_gram6.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram6_run (by decide +kernel)

def box11395_9_gram2 : Tree 12 := .split 3 0x613032767653 2 3 (60572968403179) box11395_9_gram3 box11395_9_gram6
private theorem box11395_9_gram2_checked : box11395_9_gram2.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram2_run box11395_9_gram2_left_eq box11395_9_gram2_right_eq box11395_9_gram3_checked box11395_9_gram6_checked

private theorem box11395_9_gram7_run : box11395_9_gram1_right.bind (run row11395Orientation.signs 0 0x0) = box11395_9_gram1_right :=
  run_from_zero row11395Orientation.signs 0 box11395_9_gram1_right

private def box11395_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram1_right 0 0 2 3 (80921600198800) false).map Grid.toRows)
private def box11395_9_gram7_left : Option (Grid 12) := box11395_9_gram7_leftRows.map Grid.ofRows
private theorem box11395_9_gram7_left_eq : splitChild? row11395Orientation.signs box11395_9_gram1_right 0 0 2 3 (80921600198800) false = box11395_9_gram7_left := by decide +kernel

private def box11395_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram1_right 0 0 2 3 (80921600198800) true).map Grid.toRows)
private def box11395_9_gram7_right : Option (Grid 12) := box11395_9_gram7_rightRows.map Grid.ofRows
private theorem box11395_9_gram7_right_eq : splitChild? row11395Orientation.signs box11395_9_gram1_right 0 0 2 3 (80921600198800) true = box11395_9_gram7_right := by decide +kernel

private def box11395_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram7_left.bind (run row11395Orientation.signs 1 0x8273))).map Grid.toRows)
private def box11395_9_gram8_run0 : Option (Grid 12) := box11395_9_gram8_run0Rows.map Grid.ofRows
private theorem box11395_9_gram8_run0_eq : (box11395_9_gram7_left.bind (run row11395Orientation.signs 1 0x8273)) = box11395_9_gram8_run0 := by decide +kernel

private theorem box11395_9_gram8_run : box11395_9_gram7_left.bind (run row11395Orientation.signs 1 0x8273) = box11395_9_gram8_run0 :=
  box11395_9_gram8_run0_eq

private def box11395_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram8_run0 0 0 3 6 (26948797603658) false).map Grid.toRows)
private def box11395_9_gram8_left : Option (Grid 12) := box11395_9_gram8_leftRows.map Grid.ofRows
private theorem box11395_9_gram8_left_eq : splitChild? row11395Orientation.signs box11395_9_gram8_run0 0 0 3 6 (26948797603658) false = box11395_9_gram8_left := by decide +kernel

private def box11395_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram8_run0 0 0 3 6 (26948797603658) true).map Grid.toRows)
private def box11395_9_gram8_right : Option (Grid 12) := box11395_9_gram8_rightRows.map Grid.ofRows
private theorem box11395_9_gram8_right_eq : splitChild? row11395Orientation.signs box11395_9_gram8_run0 0 0 3 6 (26948797603658) true = box11395_9_gram8_right := by decide +kernel

private theorem box11395_9_gram9_run : box11395_9_gram8_left.bind (run row11395Orientation.signs 0 0x0) = box11395_9_gram8_left :=
  run_from_zero row11395Orientation.signs 0 box11395_9_gram8_left

private def box11395_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram8_left 0 0 2 3 (52119503530357) false).map Grid.toRows)
private def box11395_9_gram9_left : Option (Grid 12) := box11395_9_gram9_leftRows.map Grid.ofRows
private theorem box11395_9_gram9_left_eq : splitChild? row11395Orientation.signs box11395_9_gram8_left 0 0 2 3 (52119503530357) false = box11395_9_gram9_left := by decide +kernel

private def box11395_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram8_left 0 0 2 3 (52119503530357) true).map Grid.toRows)
private def box11395_9_gram9_right : Option (Grid 12) := box11395_9_gram9_rightRows.map Grid.ofRows
private theorem box11395_9_gram9_right_eq : splitChild? row11395Orientation.signs box11395_9_gram8_left 0 0 2 3 (52119503530357) true = box11395_9_gram9_right := by decide +kernel

private def box11395_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram9_left.bind (run row11395Orientation.signs 32 0xa365b084a583b263b372b072b263b372b263b372b263b372b263b3724031b263b372b263b3724381b263b372b263b372a2718170a276a365b263b372a17271327032a586a286b27672858653765382536452653250322130))).map Grid.toRows)
private def box11395_9_gram10_run0 : Option (Grid 12) := box11395_9_gram10_run0Rows.map Grid.ofRows
private theorem box11395_9_gram10_run0_eq : (box11395_9_gram9_left.bind (run row11395Orientation.signs 32 0xa365b084a583b263b372b072b263b372b263b372b263b372b263b3724031b263b372b263b3724381b263b372b263b372a2718170a276a365b263b372a17271327032a586a286b27672858653765382536452653250322130)) = box11395_9_gram10_run0 := by decide +kernel

private def box11395_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram10_run0.bind (run row11395Orientation.signs 12 0xa365b084a583b263b372b072b263b372b263b372b263b372))).map Grid.toRows)
private def box11395_9_gram10_run32 : Option (Grid 12) := box11395_9_gram10_run32Rows.map Grid.ofRows
private theorem box11395_9_gram10_run32_eq : (box11395_9_gram10_run0.bind (run row11395Orientation.signs 12 0xa365b084a583b263b372b072b263b372b263b372b263b372)) = box11395_9_gram10_run32 := by decide +kernel

private theorem box11395_9_gram10_run : box11395_9_gram9_left.bind (run row11395Orientation.signs 44 0xa365b084a583b263b372b072b263b372b263b372b263b372b263b3724031b263b372b263b3724381b263b372b263b372a2718170a276a365b263b372a17271327032a586a286b27672858653765382536452653250322130) = box11395_9_gram10_run32 :=
  run_from_eq row11395Orientation.signs 32 12 0xa365b084a583b263b372b072b263b372b263b372b263b372b263b3724031b263b372b263b3724381b263b372b263b372a2718170a276a365b263b372a17271327032a586a286b27672858653765382536452653250322130 box11395_9_gram10_run0_eq (box11395_9_gram10_run32_eq)

private def box11395_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram10_run32 0 0 3 6 (8895453143240) false).map Grid.toRows)
private def box11395_9_gram10_left : Option (Grid 12) := box11395_9_gram10_leftRows.map Grid.ofRows
private theorem box11395_9_gram10_left_eq : splitChild? row11395Orientation.signs box11395_9_gram10_run32 0 0 3 6 (8895453143240) false = box11395_9_gram10_left := by decide +kernel

private def box11395_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram10_run32 0 0 3 6 (8895453143240) true).map Grid.toRows)
private def box11395_9_gram10_right : Option (Grid 12) := box11395_9_gram10_rightRows.map Grid.ofRows
private theorem box11395_9_gram10_right_eq : splitChild? row11395Orientation.signs box11395_9_gram10_run32 0 0 3 6 (8895453143240) true = box11395_9_gram10_right := by decide +kernel

private def box11395_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram10_left.bind (run row11395Orientation.signs 19 0x43104387408774a5a583a4b9a365a5837453ba72b480a276a365a583b263b063765365326032))).map Grid.toRows)
private def box11395_9_gram11_run0 : Option (Grid 12) := box11395_9_gram11_run0Rows.map Grid.ofRows
private theorem box11395_9_gram11_run0_eq : (box11395_9_gram10_left.bind (run row11395Orientation.signs 19 0x43104387408774a5a583a4b9a365a5837453ba72b480a276a365a583b263b063765365326032)) = box11395_9_gram11_run0 := by decide +kernel

private theorem box11395_9_gram11_run : box11395_9_gram10_left.bind (run row11395Orientation.signs 19 0x43104387408774a5a583a4b9a365a5837453ba72b480a276a365a583b263b063765365326032) = box11395_9_gram11_run0 :=
  box11395_9_gram11_run0_eq

def box11395_9_gram11 : Tree 12 := .close 19 0x43104387408774a5a583a4b9a365a5837453ba72b480a276a365a583b263b063765365326032
private theorem box11395_9_gram11_checked : box11395_9_gram11.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box11395_9_gram11_run (by decide +kernel)

private def box11395_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram10_right.bind (run row11395Orientation.signs 32 0x6430431064a843a840a8a386a08660a5a06586a4a384a08480b3a583b0636453b372a07140314310a4b940b864a8a36580b3a583b263b063ba72b372a1724031b4804310a4b940b8a286a365a065a583b263b06350638653ba72b37265326032b480))).map Grid.toRows)
private def box11395_9_gram12_run0 : Option (Grid 12) := box11395_9_gram12_run0Rows.map Grid.ofRows
private theorem box11395_9_gram12_run0_eq : (box11395_9_gram10_right.bind (run row11395Orientation.signs 32 0x6430431064a843a840a8a386a08660a5a06586a4a384a08480b3a583b0636453b372a07140314310a4b940b864a8a36580b3a583b263b063ba72b372a1724031b4804310a4b940b8a286a365a065a583b263b06350638653ba72b37265326032b480)) = box11395_9_gram12_run0 := by decide +kernel

private def box11395_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram12_run0.bind (run row11395Orientation.signs 17 0x6430431064a843a840a8a386a08660a5a06586a4a384a08480b3a583b0636453b372))).map Grid.toRows)
private def box11395_9_gram12_run32 : Option (Grid 12) := box11395_9_gram12_run32Rows.map Grid.ofRows
private theorem box11395_9_gram12_run32_eq : (box11395_9_gram12_run0.bind (run row11395Orientation.signs 17 0x6430431064a843a840a8a386a08660a5a06586a4a384a08480b3a583b0636453b372)) = box11395_9_gram12_run32 := by decide +kernel

private theorem box11395_9_gram12_run : box11395_9_gram10_right.bind (run row11395Orientation.signs 49 0x6430431064a843a840a8a386a08660a5a06586a4a384a08480b3a583b0636453b372a07140314310a4b940b864a8a36580b3a583b263b063ba72b372a1724031b4804310a4b940b8a286a365a065a583b263b06350638653ba72b37265326032b480) = box11395_9_gram12_run32 :=
  run_from_eq row11395Orientation.signs 32 17 0x6430431064a843a840a8a386a08660a5a06586a4a384a08480b3a583b0636453b372a07140314310a4b940b864a8a36580b3a583b263b063ba72b372a1724031b4804310a4b940b8a286a365a065a583b263b06350638653ba72b37265326032b480 box11395_9_gram12_run0_eq (box11395_9_gram12_run32_eq)

def box11395_9_gram12 : Tree 12 := .close 49 0x6430431064a843a840a8a386a08660a5a06586a4a384a08480b3a583b0636453b372a07140314310a4b940b864a8a36580b3a583b263b063ba72b372a1724031b4804310a4b940b8a286a365a065a583b263b06350638653ba72b37265326032b480
private theorem box11395_9_gram12_checked : box11395_9_gram12.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram12_run (by decide +kernel)

def box11395_9_gram10 : Tree 12 := .split 44 0xa365b084a583b263b372b072b263b372b263b372b263b372b263b3724031b263b372b263b3724381b263b372b263b372a2718170a276a365b263b372a17271327032a586a286b27672858653765382536452653250322130 3 6 (8895453143240) box11395_9_gram11 box11395_9_gram12
private theorem box11395_9_gram10_checked : box11395_9_gram10.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram10_run box11395_9_gram10_left_eq box11395_9_gram10_right_eq box11395_9_gram11_checked box11395_9_gram12_checked

private def box11395_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_9_gram13_run0 : Option (Grid 12) := box11395_9_gram13_run0Rows.map Grid.ofRows
private theorem box11395_9_gram13_run0_eq : (box11395_9_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_9_gram13_run0 := by decide +kernel

private theorem box11395_9_gram13_run : box11395_9_gram9_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_9_gram13_run0 :=
  box11395_9_gram13_run0_eq

def box11395_9_gram13 : Tree 12 := .close 3 0x304140212130
private theorem box11395_9_gram13_checked : box11395_9_gram13.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram13_run (by decide +kernel)

def box11395_9_gram9 : Tree 12 := .split 0 0x0 2 3 (52119503530357) box11395_9_gram10 box11395_9_gram13
private theorem box11395_9_gram9_checked : box11395_9_gram9.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram9_run box11395_9_gram9_left_eq box11395_9_gram9_right_eq box11395_9_gram10_checked box11395_9_gram13_checked

private def box11395_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram8_right.bind (run row11395Orientation.signs 2 0x64526532))).map Grid.toRows)
private def box11395_9_gram14_run0 : Option (Grid 12) := box11395_9_gram14_run0Rows.map Grid.ofRows
private theorem box11395_9_gram14_run0_eq : (box11395_9_gram8_right.bind (run row11395Orientation.signs 2 0x64526532)) = box11395_9_gram14_run0 := by decide +kernel

private theorem box11395_9_gram14_run : box11395_9_gram8_right.bind (run row11395Orientation.signs 2 0x64526532) = box11395_9_gram14_run0 :=
  box11395_9_gram14_run0_eq

private def box11395_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram14_run0 0 0 2 3 (52119503530357) false).map Grid.toRows)
private def box11395_9_gram14_left : Option (Grid 12) := box11395_9_gram14_leftRows.map Grid.ofRows
private theorem box11395_9_gram14_left_eq : splitChild? row11395Orientation.signs box11395_9_gram14_run0 0 0 2 3 (52119503530357) false = box11395_9_gram14_left := by decide +kernel

private def box11395_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram14_run0 0 0 2 3 (52119503530357) true).map Grid.toRows)
private def box11395_9_gram14_right : Option (Grid 12) := box11395_9_gram14_rightRows.map Grid.ofRows
private theorem box11395_9_gram14_right_eq : splitChild? row11395Orientation.signs box11395_9_gram14_run0 0 0 2 3 (52119503530357) true = box11395_9_gram14_right := by decide +kernel

private def box11395_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram14_left.bind (run row11395Orientation.signs 32 0xa4b940b84031b4804310b08480b3ba72b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b08480b3b263b372b0724031b480b263b372b263b372b072b084b263b372b07243818170b263b3727032a286b27672858653765382536532))).map Grid.toRows)
private def box11395_9_gram15_run0 : Option (Grid 12) := box11395_9_gram15_run0Rows.map Grid.ofRows
private theorem box11395_9_gram15_run0_eq : (box11395_9_gram14_left.bind (run row11395Orientation.signs 32 0xa4b940b84031b4804310b08480b3ba72b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b08480b3b263b372b0724031b480b263b372b263b372b072b084b263b372b07243818170b263b3727032a286b27672858653765382536532)) = box11395_9_gram15_run0 := by decide +kernel

private def box11395_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram15_run0.bind (run row11395Orientation.signs 27 0xa4b940b84031b4804310b08480b3ba72b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b08480b3b263b372b072))).map Grid.toRows)
private def box11395_9_gram15_run32 : Option (Grid 12) := box11395_9_gram15_run32Rows.map Grid.ofRows
private theorem box11395_9_gram15_run32_eq : (box11395_9_gram15_run0.bind (run row11395Orientation.signs 27 0xa4b940b84031b4804310b08480b3ba72b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b08480b3b263b372b072)) = box11395_9_gram15_run32 := by decide +kernel

private theorem box11395_9_gram15_run : box11395_9_gram14_left.bind (run row11395Orientation.signs 59 0xa4b940b84031b4804310b08480b3ba72b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b08480b3b263b372b0724031b480b263b372b263b372b072b084b263b372b07243818170b263b3727032a286b27672858653765382536532) = box11395_9_gram15_run32 :=
  run_from_eq row11395Orientation.signs 32 27 0xa4b940b84031b4804310b08480b3ba72b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b08480b3b263b372b0724031b480b263b372b263b372b072b084b263b372b07243818170b263b3727032a286b27672858653765382536532 box11395_9_gram15_run0_eq (box11395_9_gram15_run32_eq)

private def box11395_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram15_run32 0 0 3 6 (45002142064076) false).map Grid.toRows)
private def box11395_9_gram15_left : Option (Grid 12) := box11395_9_gram15_leftRows.map Grid.ofRows
private theorem box11395_9_gram15_left_eq : splitChild? row11395Orientation.signs box11395_9_gram15_run32 0 0 3 6 (45002142064076) false = box11395_9_gram15_left := by decide +kernel

private def box11395_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram15_run32 0 0 3 6 (45002142064076) true).map Grid.toRows)
private def box11395_9_gram15_right : Option (Grid 12) := box11395_9_gram15_rightRows.map Grid.ofRows
private theorem box11395_9_gram15_right_eq : splitChild? row11395Orientation.signs box11395_9_gram15_run32 0 0 3 6 (45002142064076) true = box11395_9_gram15_right := by decide +kernel

private def box11395_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram15_left.bind (run row11395Orientation.signs 15 0xb4a9a48686a4b4636453ba72431040b864a8a28680b3b263b06386536032))).map Grid.toRows)
private def box11395_9_gram16_run0 : Option (Grid 12) := box11395_9_gram16_run0Rows.map Grid.ofRows
private theorem box11395_9_gram16_run0_eq : (box11395_9_gram15_left.bind (run row11395Orientation.signs 15 0xb4a9a48686a4b4636453ba72431040b864a8a28680b3b263b06386536032)) = box11395_9_gram16_run0 := by decide +kernel

private theorem box11395_9_gram16_run : box11395_9_gram15_left.bind (run row11395Orientation.signs 15 0xb4a9a48686a4b4636453ba72431040b864a8a28680b3b263b06386536032) = box11395_9_gram16_run0 :=
  box11395_9_gram16_run0_eq

def box11395_9_gram16 : Tree 12 := .close 15 0xb4a9a48686a4b4636453ba72431040b864a8a28680b3b263b06386536032
private theorem box11395_9_gram16_checked : box11395_9_gram16.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box11395_9_gram16_run (by decide +kernel)

private def box11395_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram15_right.bind (run row11395Orientation.signs 32 0xb0a6ba86b87586a4ba94b084a08464b380b3b563b063b853b453a45384536453b543b372a362a06240314310a4b940b8a3654365a284b084a56480b3b563b463b263b06364534253ba72b3724031431040b864a8a586a286b08480b3b263b0638653b372653260324031b4804310))).map Grid.toRows)
private def box11395_9_gram17_run0 : Option (Grid 12) := box11395_9_gram17_run0Rows.map Grid.ofRows
private theorem box11395_9_gram17_run0_eq : (box11395_9_gram15_right.bind (run row11395Orientation.signs 32 0xb0a6ba86b87586a4ba94b084a08464b380b3b563b063b853b453a45384536453b543b372a362a06240314310a4b940b8a3654365a284b084a56480b3b563b463b263b06364534253ba72b3724031431040b864a8a586a286b08480b3b263b0638653b372653260324031b4804310)) = box11395_9_gram17_run0 := by decide +kernel

private def box11395_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram17_run0.bind (run row11395Orientation.signs 23 0xb0a6ba86b87586a4ba94b084a08464b380b3b563b063b853b453a45384536453b543b372a362a06240314310a4b9))).map Grid.toRows)
private def box11395_9_gram17_run32 : Option (Grid 12) := box11395_9_gram17_run32Rows.map Grid.ofRows
private theorem box11395_9_gram17_run32_eq : (box11395_9_gram17_run0.bind (run row11395Orientation.signs 23 0xb0a6ba86b87586a4ba94b084a08464b380b3b563b063b853b453a45384536453b543b372a362a06240314310a4b9)) = box11395_9_gram17_run32 := by decide +kernel

private theorem box11395_9_gram17_run : box11395_9_gram15_right.bind (run row11395Orientation.signs 55 0xb0a6ba86b87586a4ba94b084a08464b380b3b563b063b853b453a45384536453b543b372a362a06240314310a4b940b8a3654365a284b084a56480b3b563b463b263b06364534253ba72b3724031431040b864a8a586a286b08480b3b263b0638653b372653260324031b4804310) = box11395_9_gram17_run32 :=
  run_from_eq row11395Orientation.signs 32 23 0xb0a6ba86b87586a4ba94b084a08464b380b3b563b063b853b453a45384536453b543b372a362a06240314310a4b940b8a3654365a284b084a56480b3b563b463b263b06364534253ba72b3724031431040b864a8a586a286b08480b3b263b0638653b372653260324031b4804310 box11395_9_gram17_run0_eq (box11395_9_gram17_run32_eq)

def box11395_9_gram17 : Tree 12 := .close 55 0xb0a6ba86b87586a4ba94b084a08464b380b3b563b063b853b453a45384536453b543b372a362a06240314310a4b940b8a3654365a284b084a56480b3b563b463b263b06364534253ba72b3724031431040b864a8a586a286b08480b3b263b0638653b372653260324031b4804310
private theorem box11395_9_gram17_checked : box11395_9_gram17.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram17_run (by decide +kernel)

def box11395_9_gram15 : Tree 12 := .split 59 0xa4b940b84031b4804310b08480b3ba72b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b08480b3b263b372b0724031b480431040b8b08480b3b263b372b0724031b480b263b372b263b372b072b084b263b372b07243818170b263b3727032a286b27672858653765382536532 3 6 (45002142064076) box11395_9_gram16 box11395_9_gram17
private theorem box11395_9_gram15_checked : box11395_9_gram15.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram15_run box11395_9_gram15_left_eq box11395_9_gram15_right_eq box11395_9_gram16_checked box11395_9_gram17_checked

private def box11395_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram14_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_9_gram18_run0 : Option (Grid 12) := box11395_9_gram18_run0Rows.map Grid.ofRows
private theorem box11395_9_gram18_run0_eq : (box11395_9_gram14_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_9_gram18_run0 := by decide +kernel

private theorem box11395_9_gram18_run : box11395_9_gram14_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_9_gram18_run0 :=
  box11395_9_gram18_run0_eq

def box11395_9_gram18 : Tree 12 := .close 3 0x304140212130
private theorem box11395_9_gram18_checked : box11395_9_gram18.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram18_run (by decide +kernel)

def box11395_9_gram14 : Tree 12 := .split 2 0x64526532 2 3 (52119503530357) box11395_9_gram15 box11395_9_gram18
private theorem box11395_9_gram14_checked : box11395_9_gram14.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box11395_9_gram14_run box11395_9_gram14_left_eq box11395_9_gram14_right_eq box11395_9_gram15_checked box11395_9_gram18_checked

def box11395_9_gram8 : Tree 12 := .split 1 0x8273 3 6 (26948797603658) box11395_9_gram9 box11395_9_gram14
private theorem box11395_9_gram8_checked : box11395_9_gram8.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram8_run box11395_9_gram8_left_eq box11395_9_gram8_right_eq box11395_9_gram9_checked box11395_9_gram14_checked

private def box11395_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram7_right.bind (run row11395Orientation.signs 5 0x20414031432121304320))).map Grid.toRows)
private def box11395_9_gram19_run0 : Option (Grid 12) := box11395_9_gram19_run0Rows.map Grid.ofRows
private theorem box11395_9_gram19_run0_eq : (box11395_9_gram7_right.bind (run row11395Orientation.signs 5 0x20414031432121304320)) = box11395_9_gram19_run0 := by decide +kernel

private theorem box11395_9_gram19_run : box11395_9_gram7_right.bind (run row11395Orientation.signs 5 0x20414031432121304320) = box11395_9_gram19_run0 :=
  box11395_9_gram19_run0_eq

def box11395_9_gram19 : Tree 12 := .close 5 0x20414031432121304320
private theorem box11395_9_gram19_checked : box11395_9_gram19.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram19_run (by decide +kernel)

def box11395_9_gram7 : Tree 12 := .split 0 0x0 2 3 (80921600198800) box11395_9_gram8 box11395_9_gram19
private theorem box11395_9_gram7_checked : box11395_9_gram7.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11395_9_gram7_run box11395_9_gram7_left_eq box11395_9_gram7_right_eq box11395_9_gram8_checked box11395_9_gram19_checked

def box11395_9_gram1 : Tree 12 := .split 0 0x0 3 6 (-9157891317178) box11395_9_gram2 box11395_9_gram7
private theorem box11395_9_gram1_checked : box11395_9_gram1.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram1_run box11395_9_gram1_left_eq box11395_9_gram1_right_eq box11395_9_gram2_checked box11395_9_gram7_checked

private theorem box11395_9_gram20_run : box11395_9_gram0_right.bind (run row11395Orientation.signs 0 0x0) = box11395_9_gram0_right :=
  run_from_zero row11395Orientation.signs 0 box11395_9_gram0_right

private def box11395_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram0_right 0 0 3 6 (135268864366168) false).map Grid.toRows)
private def box11395_9_gram20_left : Option (Grid 12) := box11395_9_gram20_leftRows.map Grid.ofRows
private theorem box11395_9_gram20_left_eq : splitChild? row11395Orientation.signs box11395_9_gram0_right 0 0 3 6 (135268864366168) false = box11395_9_gram20_left := by decide +kernel

private def box11395_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram0_right 0 0 3 6 (135268864366168) true).map Grid.toRows)
private def box11395_9_gram20_right : Option (Grid 12) := box11395_9_gram20_rightRows.map Grid.ofRows
private theorem box11395_9_gram20_right_eq : splitChild? row11395Orientation.signs box11395_9_gram0_right 0 0 3 6 (135268864366168) true = box11395_9_gram20_right := by decide +kernel

private theorem box11395_9_gram21_run : box11395_9_gram20_left.bind (run row11395Orientation.signs 0 0x0) = box11395_9_gram20_left :=
  run_from_zero row11395Orientation.signs 0 box11395_9_gram20_left

private def box11395_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram20_left 0 0 2 3 (80921600198800) false).map Grid.toRows)
private def box11395_9_gram21_left : Option (Grid 12) := box11395_9_gram21_leftRows.map Grid.ofRows
private theorem box11395_9_gram21_left_eq : splitChild? row11395Orientation.signs box11395_9_gram20_left 0 0 2 3 (80921600198800) false = box11395_9_gram21_left := by decide +kernel

private def box11395_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram20_left 0 0 2 3 (80921600198800) true).map Grid.toRows)
private def box11395_9_gram21_right : Option (Grid 12) := box11395_9_gram21_rightRows.map Grid.ofRows
private theorem box11395_9_gram21_right_eq : splitChild? row11395Orientation.signs box11395_9_gram20_left 0 0 2 3 (80921600198800) true = box11395_9_gram21_right := by decide +kernel

private def box11395_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram21_left.bind (run row11395Orientation.signs 3 0x728582538273))).map Grid.toRows)
private def box11395_9_gram22_run0 : Option (Grid 12) := box11395_9_gram22_run0Rows.map Grid.ofRows
private theorem box11395_9_gram22_run0_eq : (box11395_9_gram21_left.bind (run row11395Orientation.signs 3 0x728582538273)) = box11395_9_gram22_run0 := by decide +kernel

private theorem box11395_9_gram22_run : box11395_9_gram21_left.bind (run row11395Orientation.signs 3 0x728582538273) = box11395_9_gram22_run0 :=
  box11395_9_gram22_run0_eq

private def box11395_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram22_run0 0 0 3 6 (99162175445331) false).map Grid.toRows)
private def box11395_9_gram22_left : Option (Grid 12) := box11395_9_gram22_leftRows.map Grid.ofRows
private theorem box11395_9_gram22_left_eq : splitChild? row11395Orientation.signs box11395_9_gram22_run0 0 0 3 6 (99162175445331) false = box11395_9_gram22_left := by decide +kernel

private def box11395_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram22_run0 0 0 3 6 (99162175445331) true).map Grid.toRows)
private def box11395_9_gram22_right : Option (Grid 12) := box11395_9_gram22_rightRows.map Grid.ofRows
private theorem box11395_9_gram22_right_eq : splitChild? row11395Orientation.signs box11395_9_gram22_run0 0 0 3 6 (99162175445331) true = box11395_9_gram22_right := by decide +kernel

private theorem box11395_9_gram23_run : box11395_9_gram22_left.bind (run row11395Orientation.signs 0 0x0) = box11395_9_gram22_left :=
  run_from_zero row11395Orientation.signs 0 box11395_9_gram22_left

private def box11395_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram22_left 0 0 2 3 (52119503530357) false).map Grid.toRows)
private def box11395_9_gram23_left : Option (Grid 12) := box11395_9_gram23_leftRows.map Grid.ofRows
private theorem box11395_9_gram23_left_eq : splitChild? row11395Orientation.signs box11395_9_gram22_left 0 0 2 3 (52119503530357) false = box11395_9_gram23_left := by decide +kernel

private def box11395_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram22_left 0 0 2 3 (52119503530357) true).map Grid.toRows)
private def box11395_9_gram23_right : Option (Grid 12) := box11395_9_gram23_rightRows.map Grid.ofRows
private theorem box11395_9_gram23_right_eq : splitChild? row11395Orientation.signs box11395_9_gram22_left 0 0 2 3 (52119503530357) true = box11395_9_gram23_right := by decide +kernel

private def box11395_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram23_left.bind (run row11395Orientation.signs 22 0xb084b263b372b072b263b372b263b372b263b372b263b372403143818170b2637032b3767285765382536532))).map Grid.toRows)
private def box11395_9_gram24_run0 : Option (Grid 12) := box11395_9_gram24_run0Rows.map Grid.ofRows
private theorem box11395_9_gram24_run0_eq : (box11395_9_gram23_left.bind (run row11395Orientation.signs 22 0xb084b263b372b072b263b372b263b372b263b372b263b372403143818170b2637032b3767285765382536532)) = box11395_9_gram24_run0 := by decide +kernel

private theorem box11395_9_gram24_run : box11395_9_gram23_left.bind (run row11395Orientation.signs 22 0xb084b263b372b072b263b372b263b372b263b372b263b372403143818170b2637032b3767285765382536532) = box11395_9_gram24_run0 :=
  box11395_9_gram24_run0_eq

private def box11395_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram24_run0 0 0 3 6 (81108830984913) false).map Grid.toRows)
private def box11395_9_gram24_left : Option (Grid 12) := box11395_9_gram24_leftRows.map Grid.ofRows
private theorem box11395_9_gram24_left_eq : splitChild? row11395Orientation.signs box11395_9_gram24_run0 0 0 3 6 (81108830984913) false = box11395_9_gram24_left := by decide +kernel

private def box11395_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram24_run0 0 0 3 6 (81108830984913) true).map Grid.toRows)
private def box11395_9_gram24_right : Option (Grid 12) := box11395_9_gram24_rightRows.map Grid.ofRows
private theorem box11395_9_gram24_right_eq : splitChild? row11395Orientation.signs box11395_9_gram24_run0 0 0 3 6 (81108830984913) true = box11395_9_gram24_right := by decide +kernel

private def box11395_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram24_left.bind (run row11395Orientation.signs 32 0xb49898b698a6b4a684a6ba86a486ba85b875847596b486a4ba949674a564b563b45374536453b54374b2b4324310a4b940b864a8ba76b475a4758475b0637453425376b2ba72b372403174804310a4b940b897b6b08480b3b563b263b063ba72b3724031b480431040b896a7a586a286ba7680b3b263b0638653765376b2b37265326032b480))).map Grid.toRows)
private def box11395_9_gram25_run0 : Option (Grid 12) := box11395_9_gram25_run0Rows.map Grid.ofRows
private theorem box11395_9_gram25_run0_eq : (box11395_9_gram24_left.bind (run row11395Orientation.signs 32 0xb49898b698a6b4a684a6ba86a486ba85b875847596b486a4ba949674a564b563b45374536453b54374b2b4324310a4b940b864a8ba76b475a4758475b0637453425376b2ba72b372403174804310a4b940b897b6b08480b3b563b263b063ba72b3724031b480431040b896a7a586a286ba7680b3b263b0638653765376b2b37265326032b480)) = box11395_9_gram25_run0 := by decide +kernel

private def box11395_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram25_run0.bind (run row11395Orientation.signs 32 0xb49898b698a6b4a684a6ba86a486ba85b875847596b486a4ba949674a564b563b45374536453b54374b2b4324310a4b940b864a8ba76b475a4758475b0637453425376b2ba72))).map Grid.toRows)
private def box11395_9_gram25_run32 : Option (Grid 12) := box11395_9_gram25_run32Rows.map Grid.ofRows
private theorem box11395_9_gram25_run32_eq : (box11395_9_gram25_run0.bind (run row11395Orientation.signs 32 0xb49898b698a6b4a684a6ba86a486ba85b875847596b486a4ba949674a564b563b45374536453b54374b2b4324310a4b940b864a8ba76b475a4758475b0637453425376b2ba72)) = box11395_9_gram25_run32 := by decide +kernel

private def box11395_9_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram25_run32.bind (run row11395Orientation.signs 3 0xb49898b698a6))).map Grid.toRows)
private def box11395_9_gram25_run64 : Option (Grid 12) := box11395_9_gram25_run64Rows.map Grid.ofRows
private theorem box11395_9_gram25_run64_eq : (box11395_9_gram25_run32.bind (run row11395Orientation.signs 3 0xb49898b698a6)) = box11395_9_gram25_run64 := by decide +kernel

private theorem box11395_9_gram25_run : box11395_9_gram24_left.bind (run row11395Orientation.signs 67 0xb49898b698a6b4a684a6ba86a486ba85b875847596b486a4ba949674a564b563b45374536453b54374b2b4324310a4b940b864a8ba76b475a4758475b0637453425376b2ba72b372403174804310a4b940b897b6b08480b3b563b263b063ba72b3724031b480431040b896a7a586a286ba7680b3b263b0638653765376b2b37265326032b480) = box11395_9_gram25_run64 :=
  run_from_eq row11395Orientation.signs 32 35 0xb49898b698a6b4a684a6ba86a486ba85b875847596b486a4ba949674a564b563b45374536453b54374b2b4324310a4b940b864a8ba76b475a4758475b0637453425376b2ba72b372403174804310a4b940b897b6b08480b3b563b263b063ba72b3724031b480431040b896a7a586a286ba7680b3b263b0638653765376b2b37265326032b480 box11395_9_gram25_run0_eq (run_from_eq row11395Orientation.signs 32 3 0xb49898b698a6b4a684a6ba86a486ba85b875847596b486a4ba949674a564b563b45374536453b54374b2b4324310a4b940b864a8ba76b475a4758475b0637453425376b2ba72 box11395_9_gram25_run32_eq (box11395_9_gram25_run64_eq))

def box11395_9_gram25 : Tree 12 := .close 67 0xb49898b698a6b4a684a6ba86a486ba85b875847596b486a4ba949674a564b563b45374536453b54374b2b4324310a4b940b864a8ba76b475a4758475b0637453425376b2ba72b372403174804310a4b940b897b6b08480b3b563b263b063ba72b3724031b480431040b896a7a586a286ba7680b3b263b0638653765376b2b37265326032b480
private theorem box11395_9_gram25_checked : box11395_9_gram25.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box11395_9_gram25_run (by decide +kernel)

private def box11395_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram24_right.bind (run row11395Orientation.signs 19 0x32412130431042b840b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480))).map Grid.toRows)
private def box11395_9_gram26_run0 : Option (Grid 12) := box11395_9_gram26_run0Rows.map Grid.ofRows
private theorem box11395_9_gram26_run0_eq : (box11395_9_gram24_right.bind (run row11395Orientation.signs 19 0x32412130431042b840b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480)) = box11395_9_gram26_run0 := by decide +kernel

private theorem box11395_9_gram26_run : box11395_9_gram24_right.bind (run row11395Orientation.signs 19 0x32412130431042b840b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480) = box11395_9_gram26_run0 :=
  box11395_9_gram26_run0_eq

def box11395_9_gram26 : Tree 12 := .close 19 0x32412130431042b840b832b6b875b375b08480b3b873b573b563b263b063b372b3626532b480
private theorem box11395_9_gram26_checked : box11395_9_gram26.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram26_run (by decide +kernel)

def box11395_9_gram24 : Tree 12 := .split 22 0xb084b263b372b072b263b372b263b372b263b372b263b372403143818170b2637032b3767285765382536532 3 6 (81108830984913) box11395_9_gram25 box11395_9_gram26
private theorem box11395_9_gram24_checked : box11395_9_gram24.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram24_run box11395_9_gram24_left_eq box11395_9_gram24_right_eq box11395_9_gram25_checked box11395_9_gram26_checked

private def box11395_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram23_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_9_gram27_run0 : Option (Grid 12) := box11395_9_gram27_run0Rows.map Grid.ofRows
private theorem box11395_9_gram27_run0_eq : (box11395_9_gram23_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_9_gram27_run0 := by decide +kernel

private theorem box11395_9_gram27_run : box11395_9_gram23_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_9_gram27_run0 :=
  box11395_9_gram27_run0_eq

def box11395_9_gram27 : Tree 12 := .close 3 0x304140212130
private theorem box11395_9_gram27_checked : box11395_9_gram27.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram27_run (by decide +kernel)

def box11395_9_gram23 : Tree 12 := .split 0 0x0 2 3 (52119503530357) box11395_9_gram24 box11395_9_gram27
private theorem box11395_9_gram23_checked : box11395_9_gram23.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram23_run box11395_9_gram23_left_eq box11395_9_gram23_right_eq box11395_9_gram24_checked box11395_9_gram27_checked

private def box11395_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram22_right.bind (run row11395Orientation.signs 5 0xb2767653653265828673))).map Grid.toRows)
private def box11395_9_gram28_run0 : Option (Grid 12) := box11395_9_gram28_run0Rows.map Grid.ofRows
private theorem box11395_9_gram28_run0_eq : (box11395_9_gram22_right.bind (run row11395Orientation.signs 5 0xb2767653653265828673)) = box11395_9_gram28_run0 := by decide +kernel

private theorem box11395_9_gram28_run : box11395_9_gram22_right.bind (run row11395Orientation.signs 5 0xb2767653653265828673) = box11395_9_gram28_run0 :=
  box11395_9_gram28_run0_eq

private def box11395_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram28_run0 0 0 2 3 (52119503530357) false).map Grid.toRows)
private def box11395_9_gram28_left : Option (Grid 12) := box11395_9_gram28_leftRows.map Grid.ofRows
private theorem box11395_9_gram28_left_eq : splitChild? row11395Orientation.signs box11395_9_gram28_run0 0 0 2 3 (52119503530357) false = box11395_9_gram28_left := by decide +kernel

private def box11395_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram28_run0 0 0 2 3 (52119503530357) true).map Grid.toRows)
private def box11395_9_gram28_right : Option (Grid 12) := box11395_9_gram28_rightRows.map Grid.ofRows
private theorem box11395_9_gram28_right_eq : splitChild? row11395Orientation.signs box11395_9_gram28_run0 0 0 2 3 (52119503530357) true = box11395_9_gram28_right := by decide +kernel

private def box11395_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram28_left.bind (run row11395Orientation.signs 13 0x32b6b285b573b372b362b263b372b3627285b2638253b372b362))).map Grid.toRows)
private def box11395_9_gram29_run0 : Option (Grid 12) := box11395_9_gram29_run0Rows.map Grid.ofRows
private theorem box11395_9_gram29_run0_eq : (box11395_9_gram28_left.bind (run row11395Orientation.signs 13 0x32b6b285b573b372b362b263b372b3627285b2638253b372b362)) = box11395_9_gram29_run0 := by decide +kernel

private theorem box11395_9_gram29_run : box11395_9_gram28_left.bind (run row11395Orientation.signs 13 0x32b6b285b573b372b362b263b372b3627285b2638253b372b362) = box11395_9_gram29_run0 :=
  box11395_9_gram29_run0_eq

def box11395_9_gram29 : Tree 12 := .close 13 0x32b6b285b573b372b362b263b372b3627285b2638253b372b362
private theorem box11395_9_gram29_checked : box11395_9_gram29.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box11395_9_gram29_run (by decide +kernel)

private def box11395_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram28_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_9_gram30_run0 : Option (Grid 12) := box11395_9_gram30_run0Rows.map Grid.ofRows
private theorem box11395_9_gram30_run0_eq : (box11395_9_gram28_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_9_gram30_run0 := by decide +kernel

private theorem box11395_9_gram30_run : box11395_9_gram28_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_9_gram30_run0 :=
  box11395_9_gram30_run0_eq

def box11395_9_gram30 : Tree 12 := .close 3 0x304140212130
private theorem box11395_9_gram30_checked : box11395_9_gram30.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram30_run (by decide +kernel)

def box11395_9_gram28 : Tree 12 := .split 5 0xb2767653653265828673 2 3 (52119503530357) box11395_9_gram29 box11395_9_gram30
private theorem box11395_9_gram28_checked : box11395_9_gram28.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box11395_9_gram28_run box11395_9_gram28_left_eq box11395_9_gram28_right_eq box11395_9_gram29_checked box11395_9_gram30_checked

def box11395_9_gram22 : Tree 12 := .split 3 0x728582538273 3 6 (99162175445331) box11395_9_gram23 box11395_9_gram28
private theorem box11395_9_gram22_checked : box11395_9_gram22.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram22_run box11395_9_gram22_left_eq box11395_9_gram22_right_eq box11395_9_gram23_checked box11395_9_gram28_checked

private def box11395_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram21_right.bind (run row11395Orientation.signs 5 0x20414031432121304320))).map Grid.toRows)
private def box11395_9_gram31_run0 : Option (Grid 12) := box11395_9_gram31_run0Rows.map Grid.ofRows
private theorem box11395_9_gram31_run0_eq : (box11395_9_gram21_right.bind (run row11395Orientation.signs 5 0x20414031432121304320)) = box11395_9_gram31_run0 := by decide +kernel

private theorem box11395_9_gram31_run : box11395_9_gram21_right.bind (run row11395Orientation.signs 5 0x20414031432121304320) = box11395_9_gram31_run0 :=
  box11395_9_gram31_run0_eq

def box11395_9_gram31 : Tree 12 := .close 5 0x20414031432121304320
private theorem box11395_9_gram31_checked : box11395_9_gram31.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram31_run (by decide +kernel)

def box11395_9_gram21 : Tree 12 := .split 0 0x0 2 3 (80921600198800) box11395_9_gram22 box11395_9_gram31
private theorem box11395_9_gram21_checked : box11395_9_gram21.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram21_run box11395_9_gram21_left_eq box11395_9_gram21_right_eq box11395_9_gram22_checked box11395_9_gram31_checked

private theorem box11395_9_gram32_run : box11395_9_gram20_right.bind (run row11395Orientation.signs 0 0x0) = box11395_9_gram20_right :=
  run_from_zero row11395Orientation.signs 0 box11395_9_gram20_right

private def box11395_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram20_right 0 0 2 3 (80921600198800) false).map Grid.toRows)
private def box11395_9_gram32_left : Option (Grid 12) := box11395_9_gram32_leftRows.map Grid.ofRows
private theorem box11395_9_gram32_left_eq : splitChild? row11395Orientation.signs box11395_9_gram20_right 0 0 2 3 (80921600198800) false = box11395_9_gram32_left := by decide +kernel

private def box11395_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram20_right 0 0 2 3 (80921600198800) true).map Grid.toRows)
private def box11395_9_gram32_right : Option (Grid 12) := box11395_9_gram32_rightRows.map Grid.ofRows
private theorem box11395_9_gram32_right_eq : splitChild? row11395Orientation.signs box11395_9_gram20_right 0 0 2 3 (80921600198800) true = box11395_9_gram32_right := by decide +kernel

private def box11395_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram32_left.bind (run row11395Orientation.signs 3 0x728582538273))).map Grid.toRows)
private def box11395_9_gram33_run0 : Option (Grid 12) := box11395_9_gram33_run0Rows.map Grid.ofRows
private theorem box11395_9_gram33_run0_eq : (box11395_9_gram32_left.bind (run row11395Orientation.signs 3 0x728582538273)) = box11395_9_gram33_run0 := by decide +kernel

private theorem box11395_9_gram33_run : box11395_9_gram32_left.bind (run row11395Orientation.signs 3 0x728582538273) = box11395_9_gram33_run0 :=
  box11395_9_gram33_run0_eq

private def box11395_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram33_run0 0 0 3 6 (171375553287004) false).map Grid.toRows)
private def box11395_9_gram33_left : Option (Grid 12) := box11395_9_gram33_leftRows.map Grid.ofRows
private theorem box11395_9_gram33_left_eq : splitChild? row11395Orientation.signs box11395_9_gram33_run0 0 0 3 6 (171375553287004) false = box11395_9_gram33_left := by decide +kernel

private def box11395_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram33_run0 0 0 3 6 (171375553287004) true).map Grid.toRows)
private def box11395_9_gram33_right : Option (Grid 12) := box11395_9_gram33_rightRows.map Grid.ofRows
private theorem box11395_9_gram33_right_eq : splitChild? row11395Orientation.signs box11395_9_gram33_run0 0 0 3 6 (171375553287004) true = box11395_9_gram33_right := by decide +kernel

private def box11395_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram33_left.bind (run row11395Orientation.signs 2 0xb2767632))).map Grid.toRows)
private def box11395_9_gram34_run0 : Option (Grid 12) := box11395_9_gram34_run0Rows.map Grid.ofRows
private theorem box11395_9_gram34_run0_eq : (box11395_9_gram33_left.bind (run row11395Orientation.signs 2 0xb2767632)) = box11395_9_gram34_run0 := by decide +kernel

private theorem box11395_9_gram34_run : box11395_9_gram33_left.bind (run row11395Orientation.signs 2 0xb2767632) = box11395_9_gram34_run0 :=
  box11395_9_gram34_run0_eq

private def box11395_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram34_run0 0 0 2 3 (52119503530357) false).map Grid.toRows)
private def box11395_9_gram34_left : Option (Grid 12) := box11395_9_gram34_leftRows.map Grid.ofRows
private theorem box11395_9_gram34_left_eq : splitChild? row11395Orientation.signs box11395_9_gram34_run0 0 0 2 3 (52119503530357) false = box11395_9_gram34_left := by decide +kernel

private def box11395_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11395Orientation.signs box11395_9_gram34_run0 0 0 2 3 (52119503530357) true).map Grid.toRows)
private def box11395_9_gram34_right : Option (Grid 12) := box11395_9_gram34_rightRows.map Grid.ofRows
private theorem box11395_9_gram34_right_eq : splitChild? row11395Orientation.signs box11395_9_gram34_run0 0 0 2 3 (52119503530357) true = box11395_9_gram34_right := by decide +kernel

private def box11395_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram34_left.bind (run row11395Orientation.signs 4 0x32b6b273b372b362))).map Grid.toRows)
private def box11395_9_gram35_run0 : Option (Grid 12) := box11395_9_gram35_run0Rows.map Grid.ofRows
private theorem box11395_9_gram35_run0_eq : (box11395_9_gram34_left.bind (run row11395Orientation.signs 4 0x32b6b273b372b362)) = box11395_9_gram35_run0 := by decide +kernel

private theorem box11395_9_gram35_run : box11395_9_gram34_left.bind (run row11395Orientation.signs 4 0x32b6b273b372b362) = box11395_9_gram35_run0 :=
  box11395_9_gram35_run0_eq

def box11395_9_gram35 : Tree 12 := .close 4 0x32b6b273b372b362
private theorem box11395_9_gram35_checked : box11395_9_gram35.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram34_left = true :=
  Tree.checkToFrom_close_eq box11395_9_gram35_run (by decide +kernel)

private def box11395_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram34_right.bind (run row11395Orientation.signs 3 0x304140212130))).map Grid.toRows)
private def box11395_9_gram36_run0 : Option (Grid 12) := box11395_9_gram36_run0Rows.map Grid.ofRows
private theorem box11395_9_gram36_run0_eq : (box11395_9_gram34_right.bind (run row11395Orientation.signs 3 0x304140212130)) = box11395_9_gram36_run0 := by decide +kernel

private theorem box11395_9_gram36_run : box11395_9_gram34_right.bind (run row11395Orientation.signs 3 0x304140212130) = box11395_9_gram36_run0 :=
  box11395_9_gram36_run0_eq

def box11395_9_gram36 : Tree 12 := .close 3 0x304140212130
private theorem box11395_9_gram36_checked : box11395_9_gram36.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram36_run (by decide +kernel)

def box11395_9_gram34 : Tree 12 := .split 2 0xb2767632 2 3 (52119503530357) box11395_9_gram35 box11395_9_gram36
private theorem box11395_9_gram34_checked : box11395_9_gram34.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram33_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram34_run box11395_9_gram34_left_eq box11395_9_gram34_right_eq box11395_9_gram35_checked box11395_9_gram36_checked

private def box11395_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram33_right.bind (run row11395Orientation.signs 1 0xa063))).map Grid.toRows)
private def box11395_9_gram37_run0 : Option (Grid 12) := box11395_9_gram37_run0Rows.map Grid.ofRows
private theorem box11395_9_gram37_run0_eq : (box11395_9_gram33_right.bind (run row11395Orientation.signs 1 0xa063)) = box11395_9_gram37_run0 := by decide +kernel

private theorem box11395_9_gram37_run : box11395_9_gram33_right.bind (run row11395Orientation.signs 1 0xa063) = box11395_9_gram37_run0 :=
  box11395_9_gram37_run0_eq

def box11395_9_gram37 : Tree 12 := .close 1 0xa063
private theorem box11395_9_gram37_checked : box11395_9_gram37.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram37_run (by decide +kernel)

def box11395_9_gram33 : Tree 12 := .split 3 0x728582538273 3 6 (171375553287004) box11395_9_gram34 box11395_9_gram37
private theorem box11395_9_gram33_checked : box11395_9_gram33.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box11395_9_gram33_run box11395_9_gram33_left_eq box11395_9_gram33_right_eq box11395_9_gram34_checked box11395_9_gram37_checked

private def box11395_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11395_9_gram32_right.bind (run row11395Orientation.signs 5 0x20414031432121304320))).map Grid.toRows)
private def box11395_9_gram38_run0 : Option (Grid 12) := box11395_9_gram38_run0Rows.map Grid.ofRows
private theorem box11395_9_gram38_run0_eq : (box11395_9_gram32_right.bind (run row11395Orientation.signs 5 0x20414031432121304320)) = box11395_9_gram38_run0 := by decide +kernel

private theorem box11395_9_gram38_run : box11395_9_gram32_right.bind (run row11395Orientation.signs 5 0x20414031432121304320) = box11395_9_gram38_run0 :=
  box11395_9_gram38_run0_eq

def box11395_9_gram38 : Tree 12 := .close 5 0x20414031432121304320
private theorem box11395_9_gram38_checked : box11395_9_gram38.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box11395_9_gram38_run (by decide +kernel)

def box11395_9_gram32 : Tree 12 := .split 0 0x0 2 3 (80921600198800) box11395_9_gram33 box11395_9_gram38
private theorem box11395_9_gram32_checked : box11395_9_gram32.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box11395_9_gram32_run box11395_9_gram32_left_eq box11395_9_gram32_right_eq box11395_9_gram33_checked box11395_9_gram38_checked

def box11395_9_gram20 : Tree 12 := .split 0 0x0 3 6 (135268864366168) box11395_9_gram21 box11395_9_gram32
private theorem box11395_9_gram20_checked : box11395_9_gram20.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11395_9_gram20_run box11395_9_gram20_left_eq box11395_9_gram20_right_eq box11395_9_gram21_checked box11395_9_gram32_checked

def box11395_9_gram0 : Tree 12 := .split 11 0x403132704381708181434381a1844253705381436372 3 6 (63055486524495) box11395_9_gram1 box11395_9_gram20
private theorem box11395_9_gram0_checked : box11395_9_gram0.checkToFrom row11395Orientation.signs (fun _ => false) box11395_9_start = true :=
  Tree.checkToFrom_split_eq box11395_9_gram0_run box11395_9_gram0_left_eq box11395_9_gram0_right_eq box11395_9_gram1_checked box11395_9_gram20_checked

def box11395_9 : CoherenceTree 12 := .box box11395_9_gram0

theorem box11395_9_checked : box11395_9.withAngles row11395Pattern row11395Orientation.signs row11395Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11395Pattern) (s := row11395Orientation.signs) (cuts := row11395Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11395_9_gram0)
    box11395_9_start_eq box11395_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
