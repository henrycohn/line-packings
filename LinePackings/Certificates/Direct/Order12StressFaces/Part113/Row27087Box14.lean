module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27087_14_start : Option (Grid 12) := box27087_14_startRows.map Grid.ofRows
private theorem box27087_14_start_eq : (some (angleStart row27087Pattern row27087Cuts (208959985835573, 209329421742506))) = box27087_14_start := by decide +kernel

private def box27087_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_start.bind (run row27087Orientation.signs 11 0xa2534210321021505021a04361528491549182719041))).map Grid.toRows)
private def box27087_14_gram0_run0 : Option (Grid 12) := box27087_14_gram0_run0Rows.map Grid.ofRows
private theorem box27087_14_gram0_run0_eq : (box27087_14_start.bind (run row27087Orientation.signs 11 0xa2534210321021505021a04361528491549182719041)) = box27087_14_gram0_run0 := by decide +kernel

private theorem box27087_14_gram0_run : box27087_14_start.bind (run row27087Orientation.signs 11 0xa2534210321021505021a04361528491549182719041) = box27087_14_gram0_run0 :=
  box27087_14_gram0_run0_eq

private def box27087_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram0_run0 0 0 3 7 (114699688563961) false).map Grid.toRows)
private def box27087_14_gram0_left : Option (Grid 12) := box27087_14_gram0_leftRows.map Grid.ofRows
private theorem box27087_14_gram0_left_eq : splitChild? row27087Orientation.signs box27087_14_gram0_run0 0 0 3 7 (114699688563961) false = box27087_14_gram0_left := by decide +kernel

private def box27087_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram0_run0 0 0 3 7 (114699688563961) true).map Grid.toRows)
private def box27087_14_gram0_right : Option (Grid 12) := box27087_14_gram0_rightRows.map Grid.ofRows
private theorem box27087_14_gram0_right_eq : splitChild? row27087Orientation.signs box27087_14_gram0_run0 0 0 3 7 (114699688563961) true = box27087_14_gram0_right := by decide +kernel

private theorem box27087_14_gram1_run : box27087_14_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_14_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_14_gram0_left

private def box27087_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram0_left 0 0 0 7 (109942856055479) false).map Grid.toRows)
private def box27087_14_gram1_left : Option (Grid 12) := box27087_14_gram1_leftRows.map Grid.ofRows
private theorem box27087_14_gram1_left_eq : splitChild? row27087Orientation.signs box27087_14_gram0_left 0 0 0 7 (109942856055479) false = box27087_14_gram1_left := by decide +kernel

private def box27087_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram0_left 0 0 0 7 (109942856055479) true).map Grid.toRows)
private def box27087_14_gram1_right : Option (Grid 12) := box27087_14_gram1_rightRows.map Grid.ofRows
private theorem box27087_14_gram1_right_eq : splitChild? row27087Orientation.signs box27087_14_gram0_left 0 0 0 7 (109942856055479) true = box27087_14_gram1_right := by decide +kernel

private theorem box27087_14_gram2_run : box27087_14_gram1_left.bind (run row27087Orientation.signs 0 0x0) = box27087_14_gram1_left :=
  run_from_zero row27087Orientation.signs 0 box27087_14_gram1_left

private def box27087_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram1_left 0 0 3 7 (71739025411335) false).map Grid.toRows)
private def box27087_14_gram2_left : Option (Grid 12) := box27087_14_gram2_leftRows.map Grid.ofRows
private theorem box27087_14_gram2_left_eq : splitChild? row27087Orientation.signs box27087_14_gram1_left 0 0 3 7 (71739025411335) false = box27087_14_gram2_left := by decide +kernel

private def box27087_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram1_left 0 0 3 7 (71739025411335) true).map Grid.toRows)
private def box27087_14_gram2_right : Option (Grid 12) := box27087_14_gram2_rightRows.map Grid.ofRows
private theorem box27087_14_gram2_right_eq : splitChild? row27087Orientation.signs box27087_14_gram1_left 0 0 3 7 (71739025411335) true = box27087_14_gram2_right := by decide +kernel

private def box27087_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram2_left.bind (run row27087Orientation.signs 21 0x10a3a143a043a372a152a5323210a573a273a053a372532150212130321032a7a273a253213032a7a573))).map Grid.toRows)
private def box27087_14_gram3_run0 : Option (Grid 12) := box27087_14_gram3_run0Rows.map Grid.ofRows
private theorem box27087_14_gram3_run0_eq : (box27087_14_gram2_left.bind (run row27087Orientation.signs 21 0x10a3a143a043a372a152a5323210a573a273a053a372532150212130321032a7a273a253213032a7a573)) = box27087_14_gram3_run0 := by decide +kernel

private theorem box27087_14_gram3_run : box27087_14_gram2_left.bind (run row27087Orientation.signs 21 0x10a3a143a043a372a152a5323210a573a273a053a372532150212130321032a7a273a253213032a7a573) = box27087_14_gram3_run0 :=
  box27087_14_gram3_run0_eq

def box27087_14_gram3 : Tree 12 := .close 21 0x10a3a143a043a372a152a5323210a573a273a053a372532150212130321032a7a273a253213032a7a573
private theorem box27087_14_gram3_checked : box27087_14_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_14_gram3_run (by decide +kernel)

private def box27087_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram2_right.bind (run row27087Orientation.signs 6 0x9240421032102130a5733270))).map Grid.toRows)
private def box27087_14_gram4_run0 : Option (Grid 12) := box27087_14_gram4_run0Rows.map Grid.ofRows
private theorem box27087_14_gram4_run0_eq : (box27087_14_gram2_right.bind (run row27087Orientation.signs 6 0x9240421032102130a5733270)) = box27087_14_gram4_run0 := by decide +kernel

private theorem box27087_14_gram4_run : box27087_14_gram2_right.bind (run row27087Orientation.signs 6 0x9240421032102130a5733270) = box27087_14_gram4_run0 :=
  box27087_14_gram4_run0_eq

private def box27087_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram4_run0 0 0 0 7 (69360609157094) false).map Grid.toRows)
private def box27087_14_gram4_left : Option (Grid 12) := box27087_14_gram4_leftRows.map Grid.ofRows
private theorem box27087_14_gram4_left_eq : splitChild? row27087Orientation.signs box27087_14_gram4_run0 0 0 0 7 (69360609157094) false = box27087_14_gram4_left := by decide +kernel

private def box27087_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram4_run0 0 0 0 7 (69360609157094) true).map Grid.toRows)
private def box27087_14_gram4_right : Option (Grid 12) := box27087_14_gram4_rightRows.map Grid.ofRows
private theorem box27087_14_gram4_right_eq : splitChild? row27087Orientation.signs box27087_14_gram4_run0 0 0 0 7 (69360609157094) true = box27087_14_gram4_right := by decide +kernel

private def box27087_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270))).map Grid.toRows)
private def box27087_14_gram5_run0 : Option (Grid 12) := box27087_14_gram5_run0Rows.map Grid.ofRows
private theorem box27087_14_gram5_run0_eq : (box27087_14_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270)) = box27087_14_gram5_run0 := by decide +kernel

private theorem box27087_14_gram5_run : box27087_14_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270) = box27087_14_gram5_run0 :=
  box27087_14_gram5_run0_eq

def box27087_14_gram5 : Tree 12 := .close 10 0xa073a043a372a072703273203210a25321303270
private theorem box27087_14_gram5_checked : box27087_14_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_14_gram5_run (by decide +kernel)

private def box27087_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram4_right.bind (run row27087Orientation.signs 7 0xa072423174a0a253a07232707430))).map Grid.toRows)
private def box27087_14_gram6_run0 : Option (Grid 12) := box27087_14_gram6_run0Rows.map Grid.ofRows
private theorem box27087_14_gram6_run0_eq : (box27087_14_gram4_right.bind (run row27087Orientation.signs 7 0xa072423174a0a253a07232707430)) = box27087_14_gram6_run0 := by decide +kernel

private theorem box27087_14_gram6_run : box27087_14_gram4_right.bind (run row27087Orientation.signs 7 0xa072423174a0a253a07232707430) = box27087_14_gram6_run0 :=
  box27087_14_gram6_run0_eq

private def box27087_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram6_run0 0 0 3 7 (93219356987648) false).map Grid.toRows)
private def box27087_14_gram6_left : Option (Grid 12) := box27087_14_gram6_leftRows.map Grid.ofRows
private theorem box27087_14_gram6_left_eq : splitChild? row27087Orientation.signs box27087_14_gram6_run0 0 0 3 7 (93219356987648) false = box27087_14_gram6_left := by decide +kernel

private def box27087_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram6_run0 0 0 3 7 (93219356987648) true).map Grid.toRows)
private def box27087_14_gram6_right : Option (Grid 12) := box27087_14_gram6_rightRows.map Grid.ofRows
private theorem box27087_14_gram6_right_eq : splitChild? row27087Orientation.signs box27087_14_gram6_run0 0 0 3 7 (93219356987648) true = box27087_14_gram6_right := by decide +kernel

private def box27087_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram6_left.bind (run row27087Orientation.signs 9 0x70a4a073a07270323240423042a732a77430))).map Grid.toRows)
private def box27087_14_gram7_run0 : Option (Grid 12) := box27087_14_gram7_run0Rows.map Grid.ofRows
private theorem box27087_14_gram7_run0_eq : (box27087_14_gram6_left.bind (run row27087Orientation.signs 9 0x70a4a073a07270323240423042a732a77430)) = box27087_14_gram7_run0 := by decide +kernel

private theorem box27087_14_gram7_run : box27087_14_gram6_left.bind (run row27087Orientation.signs 9 0x70a4a073a07270323240423042a732a77430) = box27087_14_gram7_run0 :=
  box27087_14_gram7_run0_eq

def box27087_14_gram7 : Tree 12 := .close 9 0x70a4a073a07270323240423042a732a77430
private theorem box27087_14_gram7_checked : box27087_14_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box27087_14_gram7_run (by decide +kernel)

private def box27087_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram6_right.bind (run row27087Orientation.signs 5 0x3210a2532130a5733270))).map Grid.toRows)
private def box27087_14_gram8_run0 : Option (Grid 12) := box27087_14_gram8_run0Rows.map Grid.ofRows
private theorem box27087_14_gram8_run0_eq : (box27087_14_gram6_right.bind (run row27087Orientation.signs 5 0x3210a2532130a5733270)) = box27087_14_gram8_run0 := by decide +kernel

private theorem box27087_14_gram8_run : box27087_14_gram6_right.bind (run row27087Orientation.signs 5 0x3210a2532130a5733270) = box27087_14_gram8_run0 :=
  box27087_14_gram8_run0_eq

private def box27087_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram8_run0 0 0 0 7 (89651732606286) false).map Grid.toRows)
private def box27087_14_gram8_left : Option (Grid 12) := box27087_14_gram8_leftRows.map Grid.ofRows
private theorem box27087_14_gram8_left_eq : splitChild? row27087Orientation.signs box27087_14_gram8_run0 0 0 0 7 (89651732606286) false = box27087_14_gram8_left := by decide +kernel

private def box27087_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram8_run0 0 0 0 7 (89651732606286) true).map Grid.toRows)
private def box27087_14_gram8_right : Option (Grid 12) := box27087_14_gram8_rightRows.map Grid.ofRows
private theorem box27087_14_gram8_right_eq : splitChild? row27087Orientation.signs box27087_14_gram8_run0 0 0 0 7 (89651732606286) true = box27087_14_gram8_right := by decide +kernel

private def box27087_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram8_left.bind (run row27087Orientation.signs 32 0x8162813286918291926161a861988273916281328691829192819261962186212130321061a882738132928186212130321061a881438470a1408430a130213086208273a0738073a0726052827132707130))).map Grid.toRows)
private def box27087_14_gram9_run0 : Option (Grid 12) := box27087_14_gram9_run0Rows.map Grid.ofRows
private theorem box27087_14_gram9_run0_eq : (box27087_14_gram8_left.bind (run row27087Orientation.signs 32 0x8162813286918291926161a861988273916281328691829192819261962186212130321061a882738132928186212130321061a881438470a1408430a130213086208273a0738073a0726052827132707130)) = box27087_14_gram9_run0 := by decide +kernel

private def box27087_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram9_run0.bind (run row27087Orientation.signs 9 0x8162813286918291926161a8619882739162))).map Grid.toRows)
private def box27087_14_gram9_run32 : Option (Grid 12) := box27087_14_gram9_run32Rows.map Grid.ofRows
private theorem box27087_14_gram9_run32_eq : (box27087_14_gram9_run0.bind (run row27087Orientation.signs 9 0x8162813286918291926161a8619882739162)) = box27087_14_gram9_run32 := by decide +kernel

private theorem box27087_14_gram9_run : box27087_14_gram8_left.bind (run row27087Orientation.signs 41 0x8162813286918291926161a861988273916281328691829192819261962186212130321061a882738132928186212130321061a881438470a1408430a130213086208273a0738073a0726052827132707130) = box27087_14_gram9_run32 :=
  run_from_eq row27087Orientation.signs 32 9 0x8162813286918291926161a861988273916281328691829192819261962186212130321061a882738132928186212130321061a881438470a1408430a130213086208273a0738073a0726052827132707130 box27087_14_gram9_run0_eq (box27087_14_gram9_run32_eq)

def box27087_14_gram9 : Tree 12 := .close 41 0x8162813286918291926161a861988273916281328691829192819261962186212130321061a882738132928186212130321061a881438470a1408430a130213086208273a0738073a0726052827132707130
private theorem box27087_14_gram9_checked : box27087_14_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box27087_14_gram9_run (by decide +kernel)

private def box27087_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram8_right.bind (run row27087Orientation.signs 13 0x742042a770a474a0a073a041a140a130a174a07274a074307130))).map Grid.toRows)
private def box27087_14_gram10_run0 : Option (Grid 12) := box27087_14_gram10_run0Rows.map Grid.ofRows
private theorem box27087_14_gram10_run0_eq : (box27087_14_gram8_right.bind (run row27087Orientation.signs 13 0x742042a770a474a0a073a041a140a130a174a07274a074307130)) = box27087_14_gram10_run0 := by decide +kernel

private theorem box27087_14_gram10_run : box27087_14_gram8_right.bind (run row27087Orientation.signs 13 0x742042a770a474a0a073a041a140a130a174a07274a074307130) = box27087_14_gram10_run0 :=
  box27087_14_gram10_run0_eq

def box27087_14_gram10 : Tree 12 := .close 13 0x742042a770a474a0a073a041a140a130a174a07274a074307130
private theorem box27087_14_gram10_checked : box27087_14_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box27087_14_gram10_run (by decide +kernel)

def box27087_14_gram8 : Tree 12 := .split 5 0x3210a2532130a5733270 0 7 (89651732606286) box27087_14_gram9 box27087_14_gram10
private theorem box27087_14_gram8_checked : box27087_14_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box27087_14_gram8_run box27087_14_gram8_left_eq box27087_14_gram8_right_eq box27087_14_gram9_checked box27087_14_gram10_checked

def box27087_14_gram6 : Tree 12 := .split 7 0xa072423174a0a253a07232707430 3 7 (93219356987648) box27087_14_gram7 box27087_14_gram8
private theorem box27087_14_gram6_checked : box27087_14_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box27087_14_gram6_run box27087_14_gram6_left_eq box27087_14_gram6_right_eq box27087_14_gram7_checked box27087_14_gram8_checked

def box27087_14_gram4 : Tree 12 := .split 6 0x9240421032102130a5733270 0 7 (69360609157094) box27087_14_gram5 box27087_14_gram6
private theorem box27087_14_gram4_checked : box27087_14_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_14_gram4_run box27087_14_gram4_left_eq box27087_14_gram4_right_eq box27087_14_gram5_checked box27087_14_gram6_checked

def box27087_14_gram2 : Tree 12 := .split 0 0x0 3 7 (71739025411335) box27087_14_gram3 box27087_14_gram4
private theorem box27087_14_gram2_checked : box27087_14_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_14_gram2_run box27087_14_gram2_left_eq box27087_14_gram2_right_eq box27087_14_gram3_checked box27087_14_gram4_checked

private def box27087_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram1_right.bind (run row27087Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27087_14_gram11_run0 : Option (Grid 12) := box27087_14_gram11_run0Rows.map Grid.ofRows
private theorem box27087_14_gram11_run0_eq : (box27087_14_gram1_right.bind (run row27087Orientation.signs 1 0x9740)) = box27087_14_gram11_run0 := by decide +kernel

private theorem box27087_14_gram11_run : box27087_14_gram1_right.bind (run row27087Orientation.signs 1 0x9740) = box27087_14_gram11_run0 :=
  box27087_14_gram11_run0_eq

private def box27087_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram11_run0 0 0 3 7 (71739025411335) false).map Grid.toRows)
private def box27087_14_gram11_left : Option (Grid 12) := box27087_14_gram11_leftRows.map Grid.ofRows
private theorem box27087_14_gram11_left_eq : splitChild? row27087Orientation.signs box27087_14_gram11_run0 0 0 3 7 (71739025411335) false = box27087_14_gram11_left := by decide +kernel

private def box27087_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram11_run0 0 0 3 7 (71739025411335) true).map Grid.toRows)
private def box27087_14_gram11_right : Option (Grid 12) := box27087_14_gram11_rightRows.map Grid.ofRows
private theorem box27087_14_gram11_right_eq : splitChild? row27087Orientation.signs box27087_14_gram11_run0 0 0 3 7 (71739025411335) true = box27087_14_gram11_right := by decide +kernel

private def box27087_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7))).map Grid.toRows)
private def box27087_14_gram12_run0 : Option (Grid 12) := box27087_14_gram12_run0Rows.map Grid.ofRows
private theorem box27087_14_gram12_run0_eq : (box27087_14_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7)) = box27087_14_gram12_run0 := by decide +kernel

private theorem box27087_14_gram12_run : box27087_14_gram11_left.bind (run row27087Orientation.signs 2 0x732032a7) = box27087_14_gram12_run0 :=
  box27087_14_gram12_run0_eq

def box27087_14_gram12 : Tree 12 := .close 2 0x732032a7
private theorem box27087_14_gram12_checked : box27087_14_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box27087_14_gram12_run (by decide +kernel)

private def box27087_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram11_right.bind (run row27087Orientation.signs 4 0x7091978171307091))).map Grid.toRows)
private def box27087_14_gram13_run0 : Option (Grid 12) := box27087_14_gram13_run0Rows.map Grid.ofRows
private theorem box27087_14_gram13_run0_eq : (box27087_14_gram11_right.bind (run row27087Orientation.signs 4 0x7091978171307091)) = box27087_14_gram13_run0 := by decide +kernel

private theorem box27087_14_gram13_run : box27087_14_gram11_right.bind (run row27087Orientation.signs 4 0x7091978171307091) = box27087_14_gram13_run0 :=
  box27087_14_gram13_run0_eq

private def box27087_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram13_run0 0 0 0 7 (148296557466940) false).map Grid.toRows)
private def box27087_14_gram13_left : Option (Grid 12) := box27087_14_gram13_leftRows.map Grid.ofRows
private theorem box27087_14_gram13_left_eq : splitChild? row27087Orientation.signs box27087_14_gram13_run0 0 0 0 7 (148296557466940) false = box27087_14_gram13_left := by decide +kernel

private def box27087_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram13_run0 0 0 0 7 (148296557466940) true).map Grid.toRows)
private def box27087_14_gram13_right : Option (Grid 12) := box27087_14_gram13_rightRows.map Grid.ofRows
private theorem box27087_14_gram13_right_eq : splitChild? row27087Orientation.signs box27087_14_gram13_run0 0 0 0 7 (148296557466940) true = box27087_14_gram13_right := by decide +kernel

private def box27087_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram13_left.bind (run row27087Orientation.signs 9 0x423121808270a13080a3a0728073a2533270))).map Grid.toRows)
private def box27087_14_gram14_run0 : Option (Grid 12) := box27087_14_gram14_run0Rows.map Grid.ofRows
private theorem box27087_14_gram14_run0_eq : (box27087_14_gram13_left.bind (run row27087Orientation.signs 9 0x423121808270a13080a3a0728073a2533270)) = box27087_14_gram14_run0 := by decide +kernel

private theorem box27087_14_gram14_run : box27087_14_gram13_left.bind (run row27087Orientation.signs 9 0x423121808270a13080a3a0728073a2533270) = box27087_14_gram14_run0 :=
  box27087_14_gram14_run0_eq

private def box27087_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram14_run0 0 0 3 7 (93219356987648) false).map Grid.toRows)
private def box27087_14_gram14_left : Option (Grid 12) := box27087_14_gram14_leftRows.map Grid.ofRows
private theorem box27087_14_gram14_left_eq : splitChild? row27087Orientation.signs box27087_14_gram14_run0 0 0 3 7 (93219356987648) false = box27087_14_gram14_left := by decide +kernel

private def box27087_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram14_run0 0 0 3 7 (93219356987648) true).map Grid.toRows)
private def box27087_14_gram14_right : Option (Grid 12) := box27087_14_gram14_rightRows.map Grid.ofRows
private theorem box27087_14_gram14_right_eq : splitChild? row27087Orientation.signs box27087_14_gram14_run0 0 0 3 7 (93219356987648) true = box27087_14_gram14_right := by decide +kernel

private def box27087_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram14_left.bind (run row27087Orientation.signs 4 0x732032a7a2533270))).map Grid.toRows)
private def box27087_14_gram15_run0 : Option (Grid 12) := box27087_14_gram15_run0Rows.map Grid.ofRows
private theorem box27087_14_gram15_run0_eq : (box27087_14_gram14_left.bind (run row27087Orientation.signs 4 0x732032a7a2533270)) = box27087_14_gram15_run0 := by decide +kernel

private theorem box27087_14_gram15_run : box27087_14_gram14_left.bind (run row27087Orientation.signs 4 0x732032a7a2533270) = box27087_14_gram15_run0 :=
  box27087_14_gram15_run0_eq

def box27087_14_gram15 : Tree 12 := .close 4 0x732032a7a2533270
private theorem box27087_14_gram15_checked : box27087_14_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box27087_14_gram15_run (by decide +kernel)

private def box27087_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram14_right.bind (run row27087Orientation.signs 23 0xa074a0737043a04173407430742042a7a174704274a0427042a7a04174a0a174a04174a0a140a041a17474307130))).map Grid.toRows)
private def box27087_14_gram16_run0 : Option (Grid 12) := box27087_14_gram16_run0Rows.map Grid.ofRows
private theorem box27087_14_gram16_run0_eq : (box27087_14_gram14_right.bind (run row27087Orientation.signs 23 0xa074a0737043a04173407430742042a7a174704274a0427042a7a04174a0a174a04174a0a140a041a17474307130)) = box27087_14_gram16_run0 := by decide +kernel

private theorem box27087_14_gram16_run : box27087_14_gram14_right.bind (run row27087Orientation.signs 23 0xa074a0737043a04173407430742042a7a174704274a0427042a7a04174a0a174a04174a0a140a041a17474307130) = box27087_14_gram16_run0 :=
  box27087_14_gram16_run0_eq

def box27087_14_gram16 : Tree 12 := .close 23 0xa074a0737043a04173407430742042a7a174704274a0427042a7a04174a0a174a04174a0a140a041a17474307130
private theorem box27087_14_gram16_checked : box27087_14_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box27087_14_gram16_run (by decide +kernel)

def box27087_14_gram14 : Tree 12 := .split 9 0x423121808270a13080a3a0728073a2533270 3 7 (93219356987648) box27087_14_gram15 box27087_14_gram16
private theorem box27087_14_gram14_checked : box27087_14_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box27087_14_gram14_run box27087_14_gram14_left_eq box27087_14_gram14_right_eq box27087_14_gram15_checked box27087_14_gram16_checked

private def box27087_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram13_right.bind (run row27087Orientation.signs 21 0x7240742042a7a25370919781749071904250741054104283827370919781847190715071327071307410))).map Grid.toRows)
private def box27087_14_gram17_run0 : Option (Grid 12) := box27087_14_gram17_run0Rows.map Grid.ofRows
private theorem box27087_14_gram17_run0_eq : (box27087_14_gram13_right.bind (run row27087Orientation.signs 21 0x7240742042a7a25370919781749071904250741054104283827370919781847190715071327071307410)) = box27087_14_gram17_run0 := by decide +kernel

private theorem box27087_14_gram17_run : box27087_14_gram13_right.bind (run row27087Orientation.signs 21 0x7240742042a7a25370919781749071904250741054104283827370919781847190715071327071307410) = box27087_14_gram17_run0 :=
  box27087_14_gram17_run0_eq

def box27087_14_gram17 : Tree 12 := .close 21 0x7240742042a7a25370919781749071904250741054104283827370919781847190715071327071307410
private theorem box27087_14_gram17_checked : box27087_14_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box27087_14_gram17_run (by decide +kernel)

def box27087_14_gram13 : Tree 12 := .split 4 0x7091978171307091 0 7 (148296557466940) box27087_14_gram14 box27087_14_gram17
private theorem box27087_14_gram13_checked : box27087_14_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box27087_14_gram13_run box27087_14_gram13_left_eq box27087_14_gram13_right_eq box27087_14_gram14_checked box27087_14_gram17_checked

def box27087_14_gram11 : Tree 12 := .split 1 0x9740 3 7 (71739025411335) box27087_14_gram12 box27087_14_gram13
private theorem box27087_14_gram11_checked : box27087_14_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_14_gram11_run box27087_14_gram11_left_eq box27087_14_gram11_right_eq box27087_14_gram12_checked box27087_14_gram13_checked

def box27087_14_gram1 : Tree 12 := .split 0 0x0 0 7 (109942856055479) box27087_14_gram2 box27087_14_gram11
private theorem box27087_14_gram1_checked : box27087_14_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_14_gram1_run box27087_14_gram1_left_eq box27087_14_gram1_right_eq box27087_14_gram2_checked box27087_14_gram11_checked

private def box27087_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram0_right.bind (run row27087Orientation.signs 8 0x92414231213063753275a265a5737043))).map Grid.toRows)
private def box27087_14_gram18_run0 : Option (Grid 12) := box27087_14_gram18_run0Rows.map Grid.ofRows
private theorem box27087_14_gram18_run0_eq : (box27087_14_gram0_right.bind (run row27087Orientation.signs 8 0x92414231213063753275a265a5737043)) = box27087_14_gram18_run0 := by decide +kernel

private theorem box27087_14_gram18_run : box27087_14_gram0_right.bind (run row27087Orientation.signs 8 0x92414231213063753275a265a5737043) = box27087_14_gram18_run0 :=
  box27087_14_gram18_run0_eq

private def box27087_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram18_run0 0 0 0 7 (122826663964273) false).map Grid.toRows)
private def box27087_14_gram18_left : Option (Grid 12) := box27087_14_gram18_leftRows.map Grid.ofRows
private theorem box27087_14_gram18_left_eq : splitChild? row27087Orientation.signs box27087_14_gram18_run0 0 0 0 7 (122826663964273) false = box27087_14_gram18_left := by decide +kernel

private def box27087_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram18_run0 0 0 0 7 (122826663964273) true).map Grid.toRows)
private def box27087_14_gram18_right : Option (Grid 12) := box27087_14_gram18_rightRows.map Grid.ofRows
private theorem box27087_14_gram18_right_eq : splitChild? row27087Orientation.signs box27087_14_gram18_run0 0 0 0 7 (122826663964273) true = box27087_14_gram18_right := by decide +kernel

private def box27087_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram18_left.bind (run row27087Orientation.signs 4 0x3210213032709740))).map Grid.toRows)
private def box27087_14_gram19_run0 : Option (Grid 12) := box27087_14_gram19_run0Rows.map Grid.ofRows
private theorem box27087_14_gram19_run0_eq : (box27087_14_gram18_left.bind (run row27087Orientation.signs 4 0x3210213032709740)) = box27087_14_gram19_run0 := by decide +kernel

private theorem box27087_14_gram19_run : box27087_14_gram18_left.bind (run row27087Orientation.signs 4 0x3210213032709740) = box27087_14_gram19_run0 :=
  box27087_14_gram19_run0_eq

private def box27087_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram19_run0 0 0 0 7 (89565737836349) false).map Grid.toRows)
private def box27087_14_gram19_left : Option (Grid 12) := box27087_14_gram19_leftRows.map Grid.ofRows
private theorem box27087_14_gram19_left_eq : splitChild? row27087Orientation.signs box27087_14_gram19_run0 0 0 0 7 (89565737836349) false = box27087_14_gram19_left := by decide +kernel

private def box27087_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram19_run0 0 0 0 7 (89565737836349) true).map Grid.toRows)
private def box27087_14_gram19_right : Option (Grid 12) := box27087_14_gram19_rightRows.map Grid.ofRows
private theorem box27087_14_gram19_right_eq : splitChild? row27087Orientation.signs box27087_14_gram19_run0 0 0 0 7 (89565737836349) true = box27087_14_gram19_right := by decide +kernel

private def box27087_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram19_left.bind (run row27087Orientation.signs 4 0x7320321021303270))).map Grid.toRows)
private def box27087_14_gram20_run0 : Option (Grid 12) := box27087_14_gram20_run0Rows.map Grid.ofRows
private theorem box27087_14_gram20_run0_eq : (box27087_14_gram19_left.bind (run row27087Orientation.signs 4 0x7320321021303270)) = box27087_14_gram20_run0 := by decide +kernel

private theorem box27087_14_gram20_run : box27087_14_gram19_left.bind (run row27087Orientation.signs 4 0x7320321021303270) = box27087_14_gram20_run0 :=
  box27087_14_gram20_run0_eq

def box27087_14_gram20 : Tree 12 := .close 4 0x7320321021303270
private theorem box27087_14_gram20_checked : box27087_14_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box27087_14_gram20_run (by decide +kernel)

private def box27087_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram19_right.bind (run row27087Orientation.signs 19 0x63203210a14021303210a041a140213032106052a041a1302130a174a0729781327074307130))).map Grid.toRows)
private def box27087_14_gram21_run0 : Option (Grid 12) := box27087_14_gram21_run0Rows.map Grid.ofRows
private theorem box27087_14_gram21_run0_eq : (box27087_14_gram19_right.bind (run row27087Orientation.signs 19 0x63203210a14021303210a041a140213032106052a041a1302130a174a0729781327074307130)) = box27087_14_gram21_run0 := by decide +kernel

private theorem box27087_14_gram21_run : box27087_14_gram19_right.bind (run row27087Orientation.signs 19 0x63203210a14021303210a041a140213032106052a041a1302130a174a0729781327074307130) = box27087_14_gram21_run0 :=
  box27087_14_gram21_run0_eq

private def box27087_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram21_run0 0 0 3 7 (135264087701663) false).map Grid.toRows)
private def box27087_14_gram21_left : Option (Grid 12) := box27087_14_gram21_leftRows.map Grid.ofRows
private theorem box27087_14_gram21_left_eq : splitChild? row27087Orientation.signs box27087_14_gram21_run0 0 0 3 7 (135264087701663) false = box27087_14_gram21_left := by decide +kernel

private def box27087_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram21_run0 0 0 3 7 (135264087701663) true).map Grid.toRows)
private def box27087_14_gram21_right : Option (Grid 12) := box27087_14_gram21_rightRows.map Grid.ofRows
private theorem box27087_14_gram21_right_eq : splitChild? row27087Orientation.signs box27087_14_gram21_run0 0 0 3 7 (135264087701663) true = box27087_14_gram21_right := by decide +kernel

private def box27087_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram21_left.bind (run row27087Orientation.signs 19 0x61a860a48621602161a8967164718621762161a8814386218430862061a78473827380737653))).map Grid.toRows)
private def box27087_14_gram22_run0 : Option (Grid 12) := box27087_14_gram22_run0Rows.map Grid.ofRows
private theorem box27087_14_gram22_run0_eq : (box27087_14_gram21_left.bind (run row27087Orientation.signs 19 0x61a860a48621602161a8967164718621762161a8814386218430862061a78473827380737653)) = box27087_14_gram22_run0 := by decide +kernel

private theorem box27087_14_gram22_run : box27087_14_gram21_left.bind (run row27087Orientation.signs 19 0x61a860a48621602161a8967164718621762161a8814386218430862061a78473827380737653) = box27087_14_gram22_run0 :=
  box27087_14_gram22_run0_eq

private def box27087_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram22_run0 0 0 0 7 (106196200900311) false).map Grid.toRows)
private def box27087_14_gram22_left : Option (Grid 12) := box27087_14_gram22_leftRows.map Grid.ofRows
private theorem box27087_14_gram22_left_eq : splitChild? row27087Orientation.signs box27087_14_gram22_run0 0 0 0 7 (106196200900311) false = box27087_14_gram22_left := by decide +kernel

private def box27087_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram22_run0 0 0 0 7 (106196200900311) true).map Grid.toRows)
private def box27087_14_gram22_right : Option (Grid 12) := box27087_14_gram22_rightRows.map Grid.ofRows
private theorem box27087_14_gram22_right_eq : splitChild? row27087Orientation.signs box27087_14_gram22_run0 0 0 0 7 (106196200900311) true = box27087_14_gram22_right := by decide +kernel

private def box27087_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram22_left.bind (run row27087Orientation.signs 25 0x61a8619881949162813286918291928192619621862186a0a14084302130827380738143a072928192718470327074307130))).map Grid.toRows)
private def box27087_14_gram23_run0 : Option (Grid 12) := box27087_14_gram23_run0Rows.map Grid.ofRows
private theorem box27087_14_gram23_run0_eq : (box27087_14_gram22_left.bind (run row27087Orientation.signs 25 0x61a8619881949162813286918291928192619621862186a0a14084302130827380738143a072928192718470327074307130)) = box27087_14_gram23_run0 := by decide +kernel

private theorem box27087_14_gram23_run : box27087_14_gram22_left.bind (run row27087Orientation.signs 25 0x61a8619881949162813286918291928192619621862186a0a14084302130827380738143a072928192718470327074307130) = box27087_14_gram23_run0 :=
  box27087_14_gram23_run0_eq

def box27087_14_gram23 : Tree 12 := .close 25 0x61a8619881949162813286918291928192619621862186a0a14084302130827380738143a072928192718470327074307130
private theorem box27087_14_gram23_checked : box27087_14_gram23.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box27087_14_gram23_run (by decide +kernel)

private def box27087_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram22_right.bind (run row27087Orientation.signs 32 0x92616180619861977653814363726072916286919781928196718621532186a076a08270324084302130762042a660a480738143a072607264719271762176a084704270327074307130))).map Grid.toRows)
private def box27087_14_gram24_run0 : Option (Grid 12) := box27087_14_gram24_run0Rows.map Grid.ofRows
private theorem box27087_14_gram24_run0_eq : (box27087_14_gram22_right.bind (run row27087Orientation.signs 32 0x92616180619861977653814363726072916286919781928196718621532186a076a08270324084302130762042a660a480738143a072607264719271762176a084704270327074307130)) = box27087_14_gram24_run0 := by decide +kernel

private def box27087_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram24_run0.bind (run row27087Orientation.signs 5 0x92616180619861977653))).map Grid.toRows)
private def box27087_14_gram24_run32 : Option (Grid 12) := box27087_14_gram24_run32Rows.map Grid.ofRows
private theorem box27087_14_gram24_run32_eq : (box27087_14_gram24_run0.bind (run row27087Orientation.signs 5 0x92616180619861977653)) = box27087_14_gram24_run32 := by decide +kernel

private theorem box27087_14_gram24_run : box27087_14_gram22_right.bind (run row27087Orientation.signs 37 0x92616180619861977653814363726072916286919781928196718621532186a076a08270324084302130762042a660a480738143a072607264719271762176a084704270327074307130) = box27087_14_gram24_run32 :=
  run_from_eq row27087Orientation.signs 32 5 0x92616180619861977653814363726072916286919781928196718621532186a076a08270324084302130762042a660a480738143a072607264719271762176a084704270327074307130 box27087_14_gram24_run0_eq (box27087_14_gram24_run32_eq)

def box27087_14_gram24 : Tree 12 := .close 37 0x92616180619861977653814363726072916286919781928196718621532186a076a08270324084302130762042a660a480738143a072607264719271762176a084704270327074307130
private theorem box27087_14_gram24_checked : box27087_14_gram24.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box27087_14_gram24_run (by decide +kernel)

def box27087_14_gram22 : Tree 12 := .split 19 0x61a860a48621602161a8967164718621762161a8814386218430862061a78473827380737653 0 7 (106196200900311) box27087_14_gram23 box27087_14_gram24
private theorem box27087_14_gram22_checked : box27087_14_gram22.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box27087_14_gram22_run box27087_14_gram22_left_eq box27087_14_gram22_right_eq box27087_14_gram23_checked box27087_14_gram24_checked

private def box27087_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram21_right.bind (run row27087Orientation.signs 2 0xa065a573))).map Grid.toRows)
private def box27087_14_gram25_run0 : Option (Grid 12) := box27087_14_gram25_run0Rows.map Grid.ofRows
private theorem box27087_14_gram25_run0_eq : (box27087_14_gram21_right.bind (run row27087Orientation.signs 2 0xa065a573)) = box27087_14_gram25_run0 := by decide +kernel

private theorem box27087_14_gram25_run : box27087_14_gram21_right.bind (run row27087Orientation.signs 2 0xa065a573) = box27087_14_gram25_run0 :=
  box27087_14_gram25_run0_eq

def box27087_14_gram25 : Tree 12 := .close 2 0xa065a573
private theorem box27087_14_gram25_checked : box27087_14_gram25.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box27087_14_gram25_run (by decide +kernel)

def box27087_14_gram21 : Tree 12 := .split 19 0x63203210a14021303210a041a140213032106052a041a1302130a174a0729781327074307130 3 7 (135264087701663) box27087_14_gram22 box27087_14_gram25
private theorem box27087_14_gram21_checked : box27087_14_gram21.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box27087_14_gram21_run box27087_14_gram21_left_eq box27087_14_gram21_right_eq box27087_14_gram22_checked box27087_14_gram25_checked

def box27087_14_gram19 : Tree 12 := .split 4 0x3210213032709740 0 7 (89565737836349) box27087_14_gram20 box27087_14_gram21
private theorem box27087_14_gram19_checked : box27087_14_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27087_14_gram19_run box27087_14_gram19_left_eq box27087_14_gram19_right_eq box27087_14_gram20_checked box27087_14_gram21_checked

private def box27087_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram18_right.bind (run row27087Orientation.signs 3 0x607270918071))).map Grid.toRows)
private def box27087_14_gram26_run0 : Option (Grid 12) := box27087_14_gram26_run0Rows.map Grid.ofRows
private theorem box27087_14_gram26_run0_eq : (box27087_14_gram18_right.bind (run row27087Orientation.signs 3 0x607270918071)) = box27087_14_gram26_run0 := by decide +kernel

private theorem box27087_14_gram26_run : box27087_14_gram18_right.bind (run row27087Orientation.signs 3 0x607270918071) = box27087_14_gram26_run0 :=
  box27087_14_gram26_run0_eq

private def box27087_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram26_run0 0 0 0 7 (153415407155039) false).map Grid.toRows)
private def box27087_14_gram26_left : Option (Grid 12) := box27087_14_gram26_leftRows.map Grid.ofRows
private theorem box27087_14_gram26_left_eq : splitChild? row27087Orientation.signs box27087_14_gram26_run0 0 0 0 7 (153415407155039) false = box27087_14_gram26_left := by decide +kernel

private def box27087_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_14_gram26_run0 0 0 0 7 (153415407155039) true).map Grid.toRows)
private def box27087_14_gram26_right : Option (Grid 12) := box27087_14_gram26_rightRows.map Grid.ofRows
private theorem box27087_14_gram26_right_eq : splitChild? row27087Orientation.signs box27087_14_gram26_run0 0 0 0 7 (153415407155039) true = box27087_14_gram26_right := by decide +kernel

private def box27087_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram26_left.bind (run row27087Orientation.signs 32 0x742042a664a064505410508760a485a365a380436072a57164715341504176a084a074a054a06350a140541061a85087637560a485a380436072a5716471a3415341a0415041862176a084a054a0827061a7508760a4a17465a3765380438672647184a074a06350a14061a7508785a365a376538043a341a04184a06350a17465a380436052a571a3415341504184a074a054a0a14021306320605254a1a571a04182703270a140a130a17450a38073a053a07254715071734174307130))).map Grid.toRows)
private def box27087_14_gram27_run0 : Option (Grid 12) := box27087_14_gram27_run0Rows.map Grid.ofRows
private theorem box27087_14_gram27_run0_eq : (box27087_14_gram26_left.bind (run row27087Orientation.signs 32 0x742042a664a064505410508760a485a365a380436072a57164715341504176a084a074a054a06350a140541061a85087637560a485a380436072a5716471a3415341a0415041862176a084a054a0827061a7508760a4a17465a3765380438672647184a074a06350a14061a7508785a365a376538043a341a04184a06350a17465a380436052a571a3415341504184a074a054a0a14021306320605254a1a571a04182703270a140a130a17450a38073a053a07254715071734174307130)) = box27087_14_gram27_run0 := by decide +kernel

private def box27087_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram27_run0.bind (run row27087Orientation.signs 32 0x742042a664a064505410508760a485a365a380436072a57164715341504176a084a074a054a06350a140541061a85087637560a485a380436072a5716471a3415341a0415041862176a084a054a0827061a7508760a4a17465a3765380438672647184a074a06350a14061a7508785a365a376538043a341a04184a06350))).map Grid.toRows)
private def box27087_14_gram27_run32 : Option (Grid 12) := box27087_14_gram27_run32Rows.map Grid.ofRows
private theorem box27087_14_gram27_run32_eq : (box27087_14_gram27_run0.bind (run row27087Orientation.signs 32 0x742042a664a064505410508760a485a365a380436072a57164715341504176a084a074a054a06350a140541061a85087637560a485a380436072a5716471a3415341a0415041862176a084a054a0827061a7508760a4a17465a3765380438672647184a074a06350a14061a7508785a365a376538043a341a04184a06350)) = box27087_14_gram27_run32 := by decide +kernel

private def box27087_14_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram27_run32.bind (run row27087Orientation.signs 31 0x742042a664a064505410508760a485a365a380436072a57164715341504176a084a074a054a06350a140541061a85087637560a485a380436072a5716471))).map Grid.toRows)
private def box27087_14_gram27_run64 : Option (Grid 12) := box27087_14_gram27_run64Rows.map Grid.ofRows
private theorem box27087_14_gram27_run64_eq : (box27087_14_gram27_run32.bind (run row27087Orientation.signs 31 0x742042a664a064505410508760a485a365a380436072a57164715341504176a084a074a054a06350a140541061a85087637560a485a380436072a5716471)) = box27087_14_gram27_run64 := by decide +kernel

private theorem box27087_14_gram27_run : box27087_14_gram26_left.bind (run row27087Orientation.signs 95 0x742042a664a064505410508760a485a365a380436072a57164715341504176a084a074a054a06350a140541061a85087637560a485a380436072a5716471a3415341a0415041862176a084a054a0827061a7508760a4a17465a3765380438672647184a074a06350a14061a7508785a365a376538043a341a04184a06350a17465a380436052a571a3415341504184a074a054a0a14021306320605254a1a571a04182703270a140a130a17450a38073a053a07254715071734174307130) = box27087_14_gram27_run64 :=
  run_from_eq row27087Orientation.signs 32 63 0x742042a664a064505410508760a485a365a380436072a57164715341504176a084a074a054a06350a140541061a85087637560a485a380436072a5716471a3415341a0415041862176a084a054a0827061a7508760a4a17465a3765380438672647184a074a06350a14061a7508785a365a376538043a341a04184a06350a17465a380436052a571a3415341504184a074a054a0a14021306320605254a1a571a04182703270a140a130a17450a38073a053a07254715071734174307130 box27087_14_gram27_run0_eq (run_from_eq row27087Orientation.signs 32 31 0x742042a664a064505410508760a485a365a380436072a57164715341504176a084a074a054a06350a140541061a85087637560a485a380436072a5716471a3415341a0415041862176a084a054a0827061a7508760a4a17465a3765380438672647184a074a06350a14061a7508785a365a376538043a341a04184a06350 box27087_14_gram27_run32_eq (box27087_14_gram27_run64_eq))

def box27087_14_gram27 : Tree 12 := .close 95 0x742042a664a064505410508760a485a365a380436072a57164715341504176a084a074a054a06350a140541061a85087637560a485a380436072a5716471a3415341a0415041862176a084a054a0827061a7508760a4a17465a3765380438672647184a074a06350a14061a7508785a365a376538043a341a04184a06350a17465a380436052a571a3415341504184a074a054a0a14021306320605254a1a571a04182703270a140a130a17450a38073a053a07254715071734174307130
private theorem box27087_14_gram27_checked : box27087_14_gram27.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27087_14_gram27_run (by decide +kernel)

private def box27087_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_14_gram26_right.bind (run row27087Orientation.signs 8 0xa074a053a07250717041743171307410))).map Grid.toRows)
private def box27087_14_gram28_run0 : Option (Grid 12) := box27087_14_gram28_run0Rows.map Grid.ofRows
private theorem box27087_14_gram28_run0_eq : (box27087_14_gram26_right.bind (run row27087Orientation.signs 8 0xa074a053a07250717041743171307410)) = box27087_14_gram28_run0 := by decide +kernel

private theorem box27087_14_gram28_run : box27087_14_gram26_right.bind (run row27087Orientation.signs 8 0xa074a053a07250717041743171307410) = box27087_14_gram28_run0 :=
  box27087_14_gram28_run0_eq

def box27087_14_gram28 : Tree 12 := .close 8 0xa074a053a07250717041743171307410
private theorem box27087_14_gram28_checked : box27087_14_gram28.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box27087_14_gram28_run (by decide +kernel)

def box27087_14_gram26 : Tree 12 := .split 3 0x607270918071 0 7 (153415407155039) box27087_14_gram27 box27087_14_gram28
private theorem box27087_14_gram26_checked : box27087_14_gram26.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27087_14_gram26_run box27087_14_gram26_left_eq box27087_14_gram26_right_eq box27087_14_gram27_checked box27087_14_gram28_checked

def box27087_14_gram18 : Tree 12 := .split 8 0x92414231213063753275a265a5737043 0 7 (122826663964273) box27087_14_gram19 box27087_14_gram26
private theorem box27087_14_gram18_checked : box27087_14_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_14_gram18_run box27087_14_gram18_left_eq box27087_14_gram18_right_eq box27087_14_gram19_checked box27087_14_gram26_checked

def box27087_14_gram0 : Tree 12 := .split 11 0xa2534210321021505021a04361528491549182719041 3 7 (114699688563961) box27087_14_gram1 box27087_14_gram18
private theorem box27087_14_gram0_checked : box27087_14_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_14_start = true :=
  Tree.checkToFrom_split_eq box27087_14_gram0_run box27087_14_gram0_left_eq box27087_14_gram0_right_eq box27087_14_gram1_checked box27087_14_gram18_checked

def box27087_14 : CoherenceTree 12 := .box box27087_14_gram0

theorem box27087_14_checked : box27087_14.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27087_14_gram0)
    box27087_14_start_eq box27087_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
