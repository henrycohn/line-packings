module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30367 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30367_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30367Pattern row30367Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box30367_4_start : Option (Grid 12) := box30367_4_startRows.map Grid.ofRows
private theorem box30367_4_start_eq : (some (angleStart row30367Pattern row30367Cuts (205265626766245, 205635062673177))) = box30367_4_start := by decide +kernel

private def box30367_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_start.bind (run row30367Orientation.signs 19 0x65a274b9b481608175a995b781a582b5a1b5b2a5a64385ba75a9ba97a386438663846084b361))).map Grid.toRows)
private def box30367_4_gram0_run0 : Option (Grid 12) := box30367_4_gram0_run0Rows.map Grid.ofRows
private theorem box30367_4_gram0_run0_eq : (box30367_4_start.bind (run row30367Orientation.signs 19 0x65a274b9b481608175a995b781a582b5a1b5b2a5a64385ba75a9ba97a386438663846084b361)) = box30367_4_gram0_run0 := by decide +kernel

private theorem box30367_4_gram0_run : box30367_4_start.bind (run row30367Orientation.signs 19 0x65a274b9b481608175a995b781a582b5a1b5b2a5a64385ba75a9ba97a386438663846084b361) = box30367_4_gram0_run0 :=
  box30367_4_gram0_run0_eq

private def box30367_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_4_gram0_run0 0 0 5 6 (113627743241322) false).map Grid.toRows)
private def box30367_4_gram0_left : Option (Grid 12) := box30367_4_gram0_leftRows.map Grid.ofRows
private theorem box30367_4_gram0_left_eq : splitChild? row30367Orientation.signs box30367_4_gram0_run0 0 0 5 6 (113627743241322) false = box30367_4_gram0_left := by decide +kernel

private def box30367_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_4_gram0_run0 0 0 5 6 (113627743241322) true).map Grid.toRows)
private def box30367_4_gram0_right : Option (Grid 12) := box30367_4_gram0_rightRows.map Grid.ofRows
private theorem box30367_4_gram0_right_eq : splitChild? row30367Orientation.signs box30367_4_gram0_run0 0 0 5 6 (113627743241322) true = box30367_4_gram0_right := by decide +kernel

private def box30367_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_gram0_left.bind (run row30367Orientation.signs 26 0x3160508640866084608282403240408121808160318681a53284a18260822180824060814081816060824082821021ba82b5b265))).map Grid.toRows)
private def box30367_4_gram1_run0 : Option (Grid 12) := box30367_4_gram1_run0Rows.map Grid.ofRows
private theorem box30367_4_gram1_run0_eq : (box30367_4_gram0_left.bind (run row30367Orientation.signs 26 0x3160508640866084608282403240408121808160318681a53284a18260822180824060814081816060824082821021ba82b5b265)) = box30367_4_gram1_run0 := by decide +kernel

private theorem box30367_4_gram1_run : box30367_4_gram0_left.bind (run row30367Orientation.signs 26 0x3160508640866084608282403240408121808160318681a53284a18260822180824060814081816060824082821021ba82b5b265) = box30367_4_gram1_run0 :=
  box30367_4_gram1_run0_eq

private def box30367_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_4_gram1_run0 0 0 4 5 (112561720191767) false).map Grid.toRows)
private def box30367_4_gram1_left : Option (Grid 12) := box30367_4_gram1_leftRows.map Grid.ofRows
private theorem box30367_4_gram1_left_eq : splitChild? row30367Orientation.signs box30367_4_gram1_run0 0 0 4 5 (112561720191767) false = box30367_4_gram1_left := by decide +kernel

private def box30367_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_4_gram1_run0 0 0 4 5 (112561720191767) true).map Grid.toRows)
private def box30367_4_gram1_right : Option (Grid 12) := box30367_4_gram1_rightRows.map Grid.ofRows
private theorem box30367_4_gram1_right_eq : splitChild? row30367Orientation.signs box30367_4_gram1_run0 0 0 4 5 (112561720191767) true = box30367_4_gram1_right := by decide +kernel

private def box30367_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_gram1_left.bind (run row30367Orientation.signs 17 0x53b8b384b36181603160324031203210b497408674a5608460824081816082403240))).map Grid.toRows)
private def box30367_4_gram2_run0 : Option (Grid 12) := box30367_4_gram2_run0Rows.map Grid.ofRows
private theorem box30367_4_gram2_run0_eq : (box30367_4_gram1_left.bind (run row30367Orientation.signs 17 0x53b8b384b36181603160324031203210b497408674a5608460824081816082403240)) = box30367_4_gram2_run0 := by decide +kernel

private theorem box30367_4_gram2_run : box30367_4_gram1_left.bind (run row30367Orientation.signs 17 0x53b8b384b36181603160324031203210b497408674a5608460824081816082403240) = box30367_4_gram2_run0 :=
  box30367_4_gram2_run0_eq

private def box30367_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_4_gram2_run0 0 0 5 6 (68062859490898) false).map Grid.toRows)
private def box30367_4_gram2_left : Option (Grid 12) := box30367_4_gram2_leftRows.map Grid.ofRows
private theorem box30367_4_gram2_left_eq : splitChild? row30367Orientation.signs box30367_4_gram2_run0 0 0 5 6 (68062859490898) false = box30367_4_gram2_left := by decide +kernel

private def box30367_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_4_gram2_run0 0 0 5 6 (68062859490898) true).map Grid.toRows)
private def box30367_4_gram2_right : Option (Grid 12) := box30367_4_gram2_rightRows.map Grid.ofRows
private theorem box30367_4_gram2_right_eq : splitChild? row30367Orientation.signs box30367_4_gram2_run0 0 0 5 6 (68062859490898) true = box30367_4_gram2_right := by decide +kernel

private def box30367_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_gram2_left.bind (run row30367Orientation.signs 28 0x403243b132b1b481b381438142814081b36181b0b1802180b460316031203286218682b56375b2658165b065b06250626052856153615061))).map Grid.toRows)
private def box30367_4_gram3_run0 : Option (Grid 12) := box30367_4_gram3_run0Rows.map Grid.ofRows
private theorem box30367_4_gram3_run0_eq : (box30367_4_gram2_left.bind (run row30367Orientation.signs 28 0x403243b132b1b481b381438142814081b36181b0b1802180b460316031203286218682b56375b2658165b065b06250626052856153615061)) = box30367_4_gram3_run0 := by decide +kernel

private theorem box30367_4_gram3_run : box30367_4_gram2_left.bind (run row30367Orientation.signs 28 0x403243b132b1b481b381438142814081b36181b0b1802180b460316031203286218682b56375b2658165b065b06250626052856153615061) = box30367_4_gram3_run0 :=
  box30367_4_gram3_run0_eq

def box30367_4_gram3 : Tree 12 := .close 28 0x403243b132b1b481b381438142814081b36181b0b1802180b460316031203286218682b56375b2658165b065b06250626052856153615061
private theorem box30367_4_gram3_checked : box30367_4_gram3.checkToFrom row30367Orientation.signs (fun _ => false) box30367_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30367_4_gram3_run (by decide +kernel)

private def box30367_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_gram2_right.bind (run row30367Orientation.signs 30 0x408682b581a560824081816085baba9782b581a59753608253628240321085ba53a8ba9782b5a375975385ba53b8ba97b395975353b8b3955362a342))).map Grid.toRows)
private def box30367_4_gram4_run0 : Option (Grid 12) := box30367_4_gram4_run0Rows.map Grid.ofRows
private theorem box30367_4_gram4_run0_eq : (box30367_4_gram2_right.bind (run row30367Orientation.signs 30 0x408682b581a560824081816085baba9782b581a59753608253628240321085ba53a8ba9782b5a375975385ba53b8ba97b395975353b8b3955362a342)) = box30367_4_gram4_run0 := by decide +kernel

private theorem box30367_4_gram4_run : box30367_4_gram2_right.bind (run row30367Orientation.signs 30 0x408682b581a560824081816085baba9782b581a59753608253628240321085ba53a8ba9782b5a375975385ba53b8ba97b395975353b8b3955362a342) = box30367_4_gram4_run0 :=
  box30367_4_gram4_run0_eq

private def box30367_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_4_gram4_run0 0 0 4 5 (67529847966120) false).map Grid.toRows)
private def box30367_4_gram4_left : Option (Grid 12) := box30367_4_gram4_leftRows.map Grid.ofRows
private theorem box30367_4_gram4_left_eq : splitChild? row30367Orientation.signs box30367_4_gram4_run0 0 0 4 5 (67529847966120) false = box30367_4_gram4_left := by decide +kernel

private def box30367_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_4_gram4_run0 0 0 4 5 (67529847966120) true).map Grid.toRows)
private def box30367_4_gram4_right : Option (Grid 12) := box30367_4_gram4_rightRows.map Grid.ofRows
private theorem box30367_4_gram4_right_eq : splitChild? row30367Orientation.signs box30367_4_gram4_run0 0 0 4 5 (67529847966120) true = box30367_4_gram4_right := by decide +kernel

private def box30367_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_gram4_left.bind (run row30367Orientation.signs 32 0x63a2a682a382638286323281a25121803160824032408120312042863286218681a5439553848254a154805460546082405285425042408150412180816082403240))).map Grid.toRows)
private def box30367_4_gram5_run0 : Option (Grid 12) := box30367_4_gram5_run0Rows.map Grid.ofRows
private theorem box30367_4_gram5_run0_eq : (box30367_4_gram4_left.bind (run row30367Orientation.signs 32 0x63a2a682a382638286323281a25121803160824032408120312042863286218681a5439553848254a154805460546082405285425042408150412180816082403240)) = box30367_4_gram5_run0 := by decide +kernel

private def box30367_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_gram5_run0.bind (run row30367Orientation.signs 1 0x63a2))).map Grid.toRows)
private def box30367_4_gram5_run32 : Option (Grid 12) := box30367_4_gram5_run32Rows.map Grid.ofRows
private theorem box30367_4_gram5_run32_eq : (box30367_4_gram5_run0.bind (run row30367Orientation.signs 1 0x63a2)) = box30367_4_gram5_run32 := by decide +kernel

private theorem box30367_4_gram5_run : box30367_4_gram4_left.bind (run row30367Orientation.signs 33 0x63a2a682a382638286323281a25121803160824032408120312042863286218681a5439553848254a154805460546082405285425042408150412180816082403240) = box30367_4_gram5_run32 :=
  run_from_eq row30367Orientation.signs 32 1 0x63a2a682a382638286323281a25121803160824032408120312042863286218681a5439553848254a154805460546082405285425042408150412180816082403240 box30367_4_gram5_run0_eq (box30367_4_gram5_run32_eq)

def box30367_4_gram5 : Tree 12 := .close 33 0x63a2a682a382638286323281a25121803160824032408120312042863286218681a5439553848254a154805460546082405285425042408150412180816082403240
private theorem box30367_4_gram5_checked : box30367_4_gram5.checkToFrom row30367Orientation.signs (fun _ => false) box30367_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box30367_4_gram5_run (by decide +kernel)

private def box30367_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_gram4_right.bind (run row30367Orientation.signs 29 0x408682b581a5408121808160316085ba53b896a7ba97b39572959753a68260825362321053b892b6b39574656084965492545362316082403240))).map Grid.toRows)
private def box30367_4_gram6_run0 : Option (Grid 12) := box30367_4_gram6_run0Rows.map Grid.ofRows
private theorem box30367_4_gram6_run0_eq : (box30367_4_gram4_right.bind (run row30367Orientation.signs 29 0x408682b581a5408121808160316085ba53b896a7ba97b39572959753a68260825362321053b892b6b39574656084965492545362316082403240)) = box30367_4_gram6_run0 := by decide +kernel

private theorem box30367_4_gram6_run : box30367_4_gram4_right.bind (run row30367Orientation.signs 29 0x408682b581a5408121808160316085ba53b896a7ba97b39572959753a68260825362321053b892b6b39574656084965492545362316082403240) = box30367_4_gram6_run0 :=
  box30367_4_gram6_run0_eq

private def box30367_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_4_gram6_run0 0 0 5 6 (90845301366110) false).map Grid.toRows)
private def box30367_4_gram6_left : Option (Grid 12) := box30367_4_gram6_leftRows.map Grid.ofRows
private theorem box30367_4_gram6_left_eq : splitChild? row30367Orientation.signs box30367_4_gram6_run0 0 0 5 6 (90845301366110) false = box30367_4_gram6_left := by decide +kernel

private def box30367_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_4_gram6_run0 0 0 5 6 (90845301366110) true).map Grid.toRows)
private def box30367_4_gram6_right : Option (Grid 12) := box30367_4_gram6_rightRows.map Grid.ofRows
private theorem box30367_4_gram6_right_eq : splitChild? row30367Orientation.signs box30367_4_gram6_run0 0 0 5 6 (90845301366110) true = box30367_4_gram6_right := by decide +kernel

private def box30367_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_gram6_left.bind (run row30367Orientation.signs 32 0x43212180436043206310428682b532b581a531a5b395a3752165618460848593a3826082408253626352b3814081316032408120312082105386328640864276729563759865726521652184608497536082536240812180824032403210))).map Grid.toRows)
private def box30367_4_gram7_run0 : Option (Grid 12) := box30367_4_gram7_run0Rows.map Grid.ofRows
private theorem box30367_4_gram7_run0_eq : (box30367_4_gram6_left.bind (run row30367Orientation.signs 32 0x43212180436043206310428682b532b581a531a5b395a3752165618460848593a3826082408253626352b3814081316032408120312082105386328640864276729563759865726521652184608497536082536240812180824032403210)) = box30367_4_gram7_run0 := by decide +kernel

private def box30367_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_gram7_run0.bind (run row30367Orientation.signs 15 0x43212180436043206310428682b532b581a531a5b395a375216561846084))).map Grid.toRows)
private def box30367_4_gram7_run32 : Option (Grid 12) := box30367_4_gram7_run32Rows.map Grid.ofRows
private theorem box30367_4_gram7_run32_eq : (box30367_4_gram7_run0.bind (run row30367Orientation.signs 15 0x43212180436043206310428682b532b581a531a5b395a375216561846084)) = box30367_4_gram7_run32 := by decide +kernel

private theorem box30367_4_gram7_run : box30367_4_gram6_left.bind (run row30367Orientation.signs 47 0x43212180436043206310428682b532b581a531a5b395a3752165618460848593a3826082408253626352b3814081316032408120312082105386328640864276729563759865726521652184608497536082536240812180824032403210) = box30367_4_gram7_run32 :=
  run_from_eq row30367Orientation.signs 32 15 0x43212180436043206310428682b532b581a531a5b395a3752165618460848593a3826082408253626352b3814081316032408120312082105386328640864276729563759865726521652184608497536082536240812180824032403210 box30367_4_gram7_run0_eq (box30367_4_gram7_run32_eq)

def box30367_4_gram7 : Tree 12 := .close 47 0x43212180436043206310428682b532b581a531a5b395a3752165618460848593a3826082408253626352b3814081316032408120312082105386328640864276729563759865726521652184608497536082536240812180824032403210
private theorem box30367_4_gram7_checked : box30367_4_gram7.checkToFrom row30367Orientation.signs (fun _ => false) box30367_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box30367_4_gram7_run (by decide +kernel)

private def box30367_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_gram6_right.bind (run row30367Orientation.signs 12 0x432032a8427682b57295a3757465b2657265975385625362))).map Grid.toRows)
private def box30367_4_gram8_run0 : Option (Grid 12) := box30367_4_gram8_run0Rows.map Grid.ofRows
private theorem box30367_4_gram8_run0_eq : (box30367_4_gram6_right.bind (run row30367Orientation.signs 12 0x432032a8427682b57295a3757465b2657265975385625362)) = box30367_4_gram8_run0 := by decide +kernel

private theorem box30367_4_gram8_run : box30367_4_gram6_right.bind (run row30367Orientation.signs 12 0x432032a8427682b57295a3757465b2657265975385625362) = box30367_4_gram8_run0 :=
  box30367_4_gram8_run0_eq

def box30367_4_gram8 : Tree 12 := .close 12 0x432032a8427682b57295a3757465b2657265975385625362
private theorem box30367_4_gram8_checked : box30367_4_gram8.checkToFrom row30367Orientation.signs (fun _ => false) box30367_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box30367_4_gram8_run (by decide +kernel)

def box30367_4_gram6 : Tree 12 := .split 29 0x408682b581a5408121808160316085ba53b896a7ba97b39572959753a68260825362321053b892b6b39574656084965492545362316082403240 5 6 (90845301366110) box30367_4_gram7 box30367_4_gram8
private theorem box30367_4_gram6_checked : box30367_4_gram6.checkToFrom row30367Orientation.signs (fun _ => false) box30367_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box30367_4_gram6_run box30367_4_gram6_left_eq box30367_4_gram6_right_eq box30367_4_gram7_checked box30367_4_gram8_checked

def box30367_4_gram4 : Tree 12 := .split 30 0x408682b581a560824081816085baba9782b581a59753608253628240321085ba53a8ba9782b5a375975385ba53b8ba97b395975353b8b3955362a342 4 5 (67529847966120) box30367_4_gram5 box30367_4_gram6
private theorem box30367_4_gram4_checked : box30367_4_gram4.checkToFrom row30367Orientation.signs (fun _ => false) box30367_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30367_4_gram4_run box30367_4_gram4_left_eq box30367_4_gram4_right_eq box30367_4_gram5_checked box30367_4_gram6_checked

def box30367_4_gram2 : Tree 12 := .split 17 0x53b8b384b36181603160324031203210b497408674a5608460824081816082403240 5 6 (68062859490898) box30367_4_gram3 box30367_4_gram4
private theorem box30367_4_gram2_checked : box30367_4_gram2.checkToFrom row30367Orientation.signs (fun _ => false) box30367_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30367_4_gram2_run box30367_4_gram2_left_eq box30367_4_gram2_right_eq box30367_4_gram3_checked box30367_4_gram4_checked

private def box30367_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_gram1_right.bind (run row30367Orientation.signs 27 0x60436382608243524051534142803160824032403140431032a8508682b5a37560846543534254324051854153415041816031203210))).map Grid.toRows)
private def box30367_4_gram9_run0 : Option (Grid 12) := box30367_4_gram9_run0Rows.map Grid.ofRows
private theorem box30367_4_gram9_run0_eq : (box30367_4_gram1_right.bind (run row30367Orientation.signs 27 0x60436382608243524051534142803160824032403140431032a8508682b5a37560846543534254324051854153415041816031203210)) = box30367_4_gram9_run0 := by decide +kernel

private theorem box30367_4_gram9_run : box30367_4_gram1_right.bind (run row30367Orientation.signs 27 0x60436382608243524051534142803160824032403140431032a8508682b5a37560846543534254324051854153415041816031203210) = box30367_4_gram9_run0 :=
  box30367_4_gram9_run0_eq

def box30367_4_gram9 : Tree 12 := .close 27 0x60436382608243524051534142803160824032403140431032a8508682b5a37560846543534254324051854153415041816031203210
private theorem box30367_4_gram9_checked : box30367_4_gram9.checkToFrom row30367Orientation.signs (fun _ => false) box30367_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box30367_4_gram9_run (by decide +kernel)

def box30367_4_gram1 : Tree 12 := .split 26 0x3160508640866084608282403240408121808160318681a53284a18260822180824060814081816060824082821021ba82b5b265 4 5 (112561720191767) box30367_4_gram2 box30367_4_gram9
private theorem box30367_4_gram1_checked : box30367_4_gram1.checkToFrom row30367Orientation.signs (fun _ => false) box30367_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box30367_4_gram1_run box30367_4_gram1_left_eq box30367_4_gram1_right_eq box30367_4_gram2_checked box30367_4_gram9_checked

private def box30367_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_4_gram0_right.bind (run row30367Orientation.signs 30 0x32a882b5a375b2657583536287b1b28165712180326082403240321053b871a4b38431842184608440818160b497408674657165a36460525061a651))).map Grid.toRows)
private def box30367_4_gram10_run0 : Option (Grid 12) := box30367_4_gram10_run0Rows.map Grid.ofRows
private theorem box30367_4_gram10_run0_eq : (box30367_4_gram0_right.bind (run row30367Orientation.signs 30 0x32a882b5a375b2657583536287b1b28165712180326082403240321053b871a4b38431842184608440818160b497408674657165a36460525061a651)) = box30367_4_gram10_run0 := by decide +kernel

private theorem box30367_4_gram10_run : box30367_4_gram0_right.bind (run row30367Orientation.signs 30 0x32a882b5a375b2657583536287b1b28165712180326082403240321053b871a4b38431842184608440818160b497408674657165a36460525061a651) = box30367_4_gram10_run0 :=
  box30367_4_gram10_run0_eq

def box30367_4_gram10 : Tree 12 := .close 30 0x32a882b5a375b2657583536287b1b28165712180326082403240321053b871a4b38431842184608440818160b497408674657165a36460525061a651
private theorem box30367_4_gram10_checked : box30367_4_gram10.checkToFrom row30367Orientation.signs (fun _ => false) box30367_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box30367_4_gram10_run (by decide +kernel)

def box30367_4_gram0 : Tree 12 := .split 19 0x65a274b9b481608175a995b781a582b5a1b5b2a5a64385ba75a9ba97a386438663846084b361 5 6 (113627743241322) box30367_4_gram1 box30367_4_gram10
private theorem box30367_4_gram0_checked : box30367_4_gram0.checkToFrom row30367Orientation.signs (fun _ => false) box30367_4_start = true :=
  Tree.checkToFrom_split_eq box30367_4_gram0_run box30367_4_gram0_left_eq box30367_4_gram0_right_eq box30367_4_gram1_checked box30367_4_gram10_checked

def box30367_4 : CoherenceTree 12 := .box box30367_4_gram0

theorem box30367_4_checked : box30367_4.withAngles row30367Pattern row30367Orientation.signs row30367Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30367Pattern) (s := row30367Orientation.signs) (cuts := row30367Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box30367_4_gram0)
    box30367_4_start_eq box30367_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
