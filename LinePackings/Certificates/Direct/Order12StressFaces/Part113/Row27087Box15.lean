module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27087Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27087 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27087_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27087Pattern row27087Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27087_15_start : Option (Grid 12) := box27087_15_startRows.map Grid.ofRows
private theorem box27087_15_start_eq : (some (angleStart row27087Pattern row27087Cuts (209329421742506, 209698857649439))) = box27087_15_start := by decide +kernel

private def box27087_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_start.bind (run row27087Orientation.signs 14 0xa25342103210215050212150a573a043615260528491549182719041))).map Grid.toRows)
private def box27087_15_gram0_run0 : Option (Grid 12) := box27087_15_gram0_run0Rows.map Grid.ofRows
private theorem box27087_15_gram0_run0_eq : (box27087_15_start.bind (run row27087Orientation.signs 14 0xa25342103210215050212150a573a043615260528491549182719041)) = box27087_15_gram0_run0 := by decide +kernel

private theorem box27087_15_gram0_run : box27087_15_start.bind (run row27087Orientation.signs 14 0xa25342103210215050212150a573a043615260528491549182719041) = box27087_15_gram0_run0 :=
  box27087_15_gram0_run0_eq

private def box27087_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram0_run0 0 0 3 7 (114111365099609) false).map Grid.toRows)
private def box27087_15_gram0_left : Option (Grid 12) := box27087_15_gram0_leftRows.map Grid.ofRows
private theorem box27087_15_gram0_left_eq : splitChild? row27087Orientation.signs box27087_15_gram0_run0 0 0 3 7 (114111365099609) false = box27087_15_gram0_left := by decide +kernel

private def box27087_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram0_run0 0 0 3 7 (114111365099609) true).map Grid.toRows)
private def box27087_15_gram0_right : Option (Grid 12) := box27087_15_gram0_rightRows.map Grid.ofRows
private theorem box27087_15_gram0_right_eq : splitChild? row27087Orientation.signs box27087_15_gram0_run0 0 0 3 7 (114111365099609) true = box27087_15_gram0_right := by decide +kernel

private theorem box27087_15_gram1_run : box27087_15_gram0_left.bind (run row27087Orientation.signs 0 0x0) = box27087_15_gram0_left :=
  run_from_zero row27087Orientation.signs 0 box27087_15_gram0_left

private def box27087_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram0_left 0 0 0 7 (109940816016431) false).map Grid.toRows)
private def box27087_15_gram1_left : Option (Grid 12) := box27087_15_gram1_leftRows.map Grid.ofRows
private theorem box27087_15_gram1_left_eq : splitChild? row27087Orientation.signs box27087_15_gram0_left 0 0 0 7 (109940816016431) false = box27087_15_gram1_left := by decide +kernel

private def box27087_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram0_left 0 0 0 7 (109940816016431) true).map Grid.toRows)
private def box27087_15_gram1_right : Option (Grid 12) := box27087_15_gram1_rightRows.map Grid.ofRows
private theorem box27087_15_gram1_right_eq : splitChild? row27087Orientation.signs box27087_15_gram0_left 0 0 0 7 (109940816016431) true = box27087_15_gram1_right := by decide +kernel

private def box27087_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram1_left.bind (run row27087Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27087_15_gram2_run0 : Option (Grid 12) := box27087_15_gram2_run0Rows.map Grid.ofRows
private theorem box27087_15_gram2_run0_eq : (box27087_15_gram1_left.bind (run row27087Orientation.signs 1 0x9740)) = box27087_15_gram2_run0 := by decide +kernel

private theorem box27087_15_gram2_run : box27087_15_gram1_left.bind (run row27087Orientation.signs 1 0x9740) = box27087_15_gram2_run0 :=
  box27087_15_gram2_run0_eq

private def box27087_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram2_run0 0 0 3 7 (71993868526605) false).map Grid.toRows)
private def box27087_15_gram2_left : Option (Grid 12) := box27087_15_gram2_leftRows.map Grid.ofRows
private theorem box27087_15_gram2_left_eq : splitChild? row27087Orientation.signs box27087_15_gram2_run0 0 0 3 7 (71993868526605) false = box27087_15_gram2_left := by decide +kernel

private def box27087_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram2_run0 0 0 3 7 (71993868526605) true).map Grid.toRows)
private def box27087_15_gram2_right : Option (Grid 12) := box27087_15_gram2_rightRows.map Grid.ofRows
private theorem box27087_15_gram2_right_eq : splitChild? row27087Orientation.signs box27087_15_gram2_run0 0 0 3 7 (71993868526605) true = box27087_15_gram2_right := by decide +kernel

private def box27087_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram2_left.bind (run row27087Orientation.signs 32 0x52a1a521a140213052a7a573a043a372a062a1526052a5325041542153213210a573a273a053a37221303210a5734231532150212130321032a7a253213032a7a573))).map Grid.toRows)
private def box27087_15_gram3_run0 : Option (Grid 12) := box27087_15_gram3_run0Rows.map Grid.ofRows
private theorem box27087_15_gram3_run0_eq : (box27087_15_gram2_left.bind (run row27087Orientation.signs 32 0x52a1a521a140213052a7a573a043a372a062a1526052a5325041542153213210a573a273a053a37221303210a5734231532150212130321032a7a253213032a7a573)) = box27087_15_gram3_run0 := by decide +kernel

private def box27087_15_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram3_run0.bind (run row27087Orientation.signs 1 0x52a1))).map Grid.toRows)
private def box27087_15_gram3_run32 : Option (Grid 12) := box27087_15_gram3_run32Rows.map Grid.ofRows
private theorem box27087_15_gram3_run32_eq : (box27087_15_gram3_run0.bind (run row27087Orientation.signs 1 0x52a1)) = box27087_15_gram3_run32 := by decide +kernel

private theorem box27087_15_gram3_run : box27087_15_gram2_left.bind (run row27087Orientation.signs 33 0x52a1a521a140213052a7a573a043a372a062a1526052a5325041542153213210a573a273a053a37221303210a5734231532150212130321032a7a253213032a7a573) = box27087_15_gram3_run32 :=
  run_from_eq row27087Orientation.signs 32 1 0x52a1a521a140213052a7a573a043a372a062a1526052a5325041542153213210a573a273a053a37221303210a5734231532150212130321032a7a253213032a7a573 box27087_15_gram3_run0_eq (box27087_15_gram3_run32_eq)

def box27087_15_gram3 : Tree 12 := .close 33 0x52a1a521a140213052a7a573a043a372a062a1526052a5325041542153213210a573a273a053a37221303210a5734231532150212130321032a7a253213032a7a573
private theorem box27087_15_gram3_checked : box27087_15_gram3.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27087_15_gram3_run (by decide +kernel)

private def box27087_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram2_right.bind (run row27087Orientation.signs 6 0x321021309287a57382733270))).map Grid.toRows)
private def box27087_15_gram4_run0 : Option (Grid 12) := box27087_15_gram4_run0Rows.map Grid.ofRows
private theorem box27087_15_gram4_run0_eq : (box27087_15_gram2_right.bind (run row27087Orientation.signs 6 0x321021309287a57382733270)) = box27087_15_gram4_run0 := by decide +kernel

private theorem box27087_15_gram4_run : box27087_15_gram2_right.bind (run row27087Orientation.signs 6 0x321021309287a57382733270) = box27087_15_gram4_run0 :=
  box27087_15_gram4_run0_eq

private def box27087_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram4_run0 0 0 0 7 (69908593985016) false).map Grid.toRows)
private def box27087_15_gram4_left : Option (Grid 12) := box27087_15_gram4_leftRows.map Grid.ofRows
private theorem box27087_15_gram4_left_eq : splitChild? row27087Orientation.signs box27087_15_gram4_run0 0 0 0 7 (69908593985016) false = box27087_15_gram4_left := by decide +kernel

private def box27087_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram4_run0 0 0 0 7 (69908593985016) true).map Grid.toRows)
private def box27087_15_gram4_right : Option (Grid 12) := box27087_15_gram4_rightRows.map Grid.ofRows
private theorem box27087_15_gram4_right_eq : splitChild? row27087Orientation.signs box27087_15_gram4_run0 0 0 0 7 (69908593985016) true = box27087_15_gram4_right := by decide +kernel

private def box27087_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270))).map Grid.toRows)
private def box27087_15_gram5_run0 : Option (Grid 12) := box27087_15_gram5_run0Rows.map Grid.ofRows
private theorem box27087_15_gram5_run0_eq : (box27087_15_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270)) = box27087_15_gram5_run0 := by decide +kernel

private theorem box27087_15_gram5_run : box27087_15_gram4_left.bind (run row27087Orientation.signs 10 0xa073a043a372a072703273203210a25321303270) = box27087_15_gram5_run0 :=
  box27087_15_gram5_run0_eq

def box27087_15_gram5 : Tree 12 := .close 10 0xa073a043a372a072703273203210a25321303270
private theorem box27087_15_gram5_checked : box27087_15_gram5.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27087_15_gram5_run (by decide +kernel)

private def box27087_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram4_right.bind (run row27087Orientation.signs 10 0xa072423174a0a253a07232102130a25332707430))).map Grid.toRows)
private def box27087_15_gram6_run0 : Option (Grid 12) := box27087_15_gram6_run0Rows.map Grid.ofRows
private theorem box27087_15_gram6_run0_eq : (box27087_15_gram4_right.bind (run row27087Orientation.signs 10 0xa072423174a0a253a07232102130a25332707430)) = box27087_15_gram6_run0 := by decide +kernel

private theorem box27087_15_gram6_run : box27087_15_gram4_right.bind (run row27087Orientation.signs 10 0xa072423174a0a253a07232102130a25332707430) = box27087_15_gram6_run0 :=
  box27087_15_gram6_run0_eq

private def box27087_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram6_run0 0 0 3 7 (93052616813107) false).map Grid.toRows)
private def box27087_15_gram6_left : Option (Grid 12) := box27087_15_gram6_leftRows.map Grid.ofRows
private theorem box27087_15_gram6_left_eq : splitChild? row27087Orientation.signs box27087_15_gram6_run0 0 0 3 7 (93052616813107) false = box27087_15_gram6_left := by decide +kernel

private def box27087_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram6_run0 0 0 3 7 (93052616813107) true).map Grid.toRows)
private def box27087_15_gram6_right : Option (Grid 12) := box27087_15_gram6_rightRows.map Grid.ofRows
private theorem box27087_15_gram6_right_eq : splitChild? row27087Orientation.signs box27087_15_gram6_run0 0 0 3 7 (93052616813107) true = box27087_15_gram6_right := by decide +kernel

private def box27087_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram6_left.bind (run row27087Orientation.signs 8 0x70a4a073a0727032324042a732a77430))).map Grid.toRows)
private def box27087_15_gram7_run0 : Option (Grid 12) := box27087_15_gram7_run0Rows.map Grid.ofRows
private theorem box27087_15_gram7_run0_eq : (box27087_15_gram6_left.bind (run row27087Orientation.signs 8 0x70a4a073a0727032324042a732a77430)) = box27087_15_gram7_run0 := by decide +kernel

private theorem box27087_15_gram7_run : box27087_15_gram6_left.bind (run row27087Orientation.signs 8 0x70a4a073a0727032324042a732a77430) = box27087_15_gram7_run0 :=
  box27087_15_gram7_run0_eq

def box27087_15_gram7 : Tree 12 := .close 8 0x70a4a073a0727032324042a732a77430
private theorem box27087_15_gram7_checked : box27087_15_gram7.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box27087_15_gram7_run (by decide +kernel)

private def box27087_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram6_right.bind (run row27087Orientation.signs 12 0x3210a253213032102130321021303210a180213080733270))).map Grid.toRows)
private def box27087_15_gram8_run0 : Option (Grid 12) := box27087_15_gram8_run0Rows.map Grid.ofRows
private theorem box27087_15_gram8_run0_eq : (box27087_15_gram6_right.bind (run row27087Orientation.signs 12 0x3210a253213032102130321021303210a180213080733270)) = box27087_15_gram8_run0 := by decide +kernel

private theorem box27087_15_gram8_run : box27087_15_gram6_right.bind (run row27087Orientation.signs 12 0x3210a253213032102130321021303210a180213080733270) = box27087_15_gram8_run0 :=
  box27087_15_gram8_run0_eq

private def box27087_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram8_run0 0 0 0 7 (89924705000723) false).map Grid.toRows)
private def box27087_15_gram8_left : Option (Grid 12) := box27087_15_gram8_leftRows.map Grid.ofRows
private theorem box27087_15_gram8_left_eq : splitChild? row27087Orientation.signs box27087_15_gram8_run0 0 0 0 7 (89924705000723) false = box27087_15_gram8_left := by decide +kernel

private def box27087_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram8_run0 0 0 0 7 (89924705000723) true).map Grid.toRows)
private def box27087_15_gram8_right : Option (Grid 12) := box27087_15_gram8_rightRows.map Grid.ofRows
private theorem box27087_15_gram8_right_eq : splitChild? row27087Orientation.signs box27087_15_gram8_run0 0 0 0 7 (89924705000723) true = box27087_15_gram8_right := by decide +kernel

private def box27087_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram8_left.bind (run row27087Orientation.signs 32 0x71949783938273829162829192819261932174a0934021307120321061a861988273a073a07291629042813270328691829192819081926142319621862121307320321061a88273813292818621a1402130321061a88143a1728621847084302130862061a78273a0738073a07260525032827132707130))).map Grid.toRows)
private def box27087_15_gram9_run0 : Option (Grid 12) := box27087_15_gram9_run0Rows.map Grid.ofRows
private theorem box27087_15_gram9_run0_eq : (box27087_15_gram8_left.bind (run row27087Orientation.signs 32 0x71949783938273829162829192819261932174a0934021307120321061a861988273a073a07291629042813270328691829192819081926142319621862121307320321061a88273813292818621a1402130321061a88143a1728621847084302130862061a78273a0738073a07260525032827132707130)) = box27087_15_gram9_run0 := by decide +kernel

private def box27087_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram9_run0.bind (run row27087Orientation.signs 28 0x71949783938273829162829192819261932174a0934021307120321061a861988273a073a072916290428132703286918291928190819261))).map Grid.toRows)
private def box27087_15_gram9_run32 : Option (Grid 12) := box27087_15_gram9_run32Rows.map Grid.ofRows
private theorem box27087_15_gram9_run32_eq : (box27087_15_gram9_run0.bind (run row27087Orientation.signs 28 0x71949783938273829162829192819261932174a0934021307120321061a861988273a073a072916290428132703286918291928190819261)) = box27087_15_gram9_run32 := by decide +kernel

private theorem box27087_15_gram9_run : box27087_15_gram8_left.bind (run row27087Orientation.signs 60 0x71949783938273829162829192819261932174a0934021307120321061a861988273a073a07291629042813270328691829192819081926142319621862121307320321061a88273813292818621a1402130321061a88143a1728621847084302130862061a78273a0738073a07260525032827132707130) = box27087_15_gram9_run32 :=
  run_from_eq row27087Orientation.signs 32 28 0x71949783938273829162829192819261932174a0934021307120321061a861988273a073a07291629042813270328691829192819081926142319621862121307320321061a88273813292818621a1402130321061a88143a1728621847084302130862061a78273a0738073a07260525032827132707130 box27087_15_gram9_run0_eq (box27087_15_gram9_run32_eq)

def box27087_15_gram9 : Tree 12 := .close 60 0x71949783938273829162829192819261932174a0934021307120321061a861988273a073a07291629042813270328691829192819081926142319621862121307320321061a88273813292818621a1402130321061a88143a1728621847084302130862061a78273a0738073a07260525032827132707130
private theorem box27087_15_gram9_checked : box27087_15_gram9.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27087_15_gram9_run (by decide +kernel)

private def box27087_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram8_right.bind (run row27087Orientation.signs 23 0x70a4a0727032a04132407420321042a7a17474a02130a0413240a140a13042a7a174a072423174a0327074307130))).map Grid.toRows)
private def box27087_15_gram10_run0 : Option (Grid 12) := box27087_15_gram10_run0Rows.map Grid.ofRows
private theorem box27087_15_gram10_run0_eq : (box27087_15_gram8_right.bind (run row27087Orientation.signs 23 0x70a4a0727032a04132407420321042a7a17474a02130a0413240a140a13042a7a174a072423174a0327074307130)) = box27087_15_gram10_run0 := by decide +kernel

private theorem box27087_15_gram10_run : box27087_15_gram8_right.bind (run row27087Orientation.signs 23 0x70a4a0727032a04132407420321042a7a17474a02130a0413240a140a13042a7a174a072423174a0327074307130) = box27087_15_gram10_run0 :=
  box27087_15_gram10_run0_eq

def box27087_15_gram10 : Tree 12 := .close 23 0x70a4a0727032a04132407420321042a7a17474a02130a0413240a140a13042a7a174a072423174a0327074307130
private theorem box27087_15_gram10_checked : box27087_15_gram10.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box27087_15_gram10_run (by decide +kernel)

def box27087_15_gram8 : Tree 12 := .split 12 0x3210a253213032102130321021303210a180213080733270 0 7 (89924705000723) box27087_15_gram9 box27087_15_gram10
private theorem box27087_15_gram8_checked : box27087_15_gram8.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box27087_15_gram8_run box27087_15_gram8_left_eq box27087_15_gram8_right_eq box27087_15_gram9_checked box27087_15_gram10_checked

def box27087_15_gram6 : Tree 12 := .split 10 0xa072423174a0a253a07232102130a25332707430 3 7 (93052616813107) box27087_15_gram7 box27087_15_gram8
private theorem box27087_15_gram6_checked : box27087_15_gram6.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box27087_15_gram6_run box27087_15_gram6_left_eq box27087_15_gram6_right_eq box27087_15_gram7_checked box27087_15_gram8_checked

def box27087_15_gram4 : Tree 12 := .split 6 0x321021309287a57382733270 0 7 (69908593985016) box27087_15_gram5 box27087_15_gram6
private theorem box27087_15_gram4_checked : box27087_15_gram4.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27087_15_gram4_run box27087_15_gram4_left_eq box27087_15_gram4_right_eq box27087_15_gram5_checked box27087_15_gram6_checked

def box27087_15_gram2 : Tree 12 := .split 1 0x9740 3 7 (71993868526605) box27087_15_gram3 box27087_15_gram4
private theorem box27087_15_gram2_checked : box27087_15_gram2.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27087_15_gram2_run box27087_15_gram2_left_eq box27087_15_gram2_right_eq box27087_15_gram3_checked box27087_15_gram4_checked

private def box27087_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram1_right.bind (run row27087Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27087_15_gram11_run0 : Option (Grid 12) := box27087_15_gram11_run0Rows.map Grid.ofRows
private theorem box27087_15_gram11_run0_eq : (box27087_15_gram1_right.bind (run row27087Orientation.signs 1 0x9740)) = box27087_15_gram11_run0 := by decide +kernel

private theorem box27087_15_gram11_run : box27087_15_gram1_right.bind (run row27087Orientation.signs 1 0x9740) = box27087_15_gram11_run0 :=
  box27087_15_gram11_run0_eq

private def box27087_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram11_run0 0 0 3 7 (71993868526605) false).map Grid.toRows)
private def box27087_15_gram11_left : Option (Grid 12) := box27087_15_gram11_leftRows.map Grid.ofRows
private theorem box27087_15_gram11_left_eq : splitChild? row27087Orientation.signs box27087_15_gram11_run0 0 0 3 7 (71993868526605) false = box27087_15_gram11_left := by decide +kernel

private def box27087_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram11_run0 0 0 3 7 (71993868526605) true).map Grid.toRows)
private def box27087_15_gram11_right : Option (Grid 12) := box27087_15_gram11_rightRows.map Grid.ofRows
private theorem box27087_15_gram11_right_eq : splitChild? row27087Orientation.signs box27087_15_gram11_run0 0 0 3 7 (71993868526605) true = box27087_15_gram11_right := by decide +kernel

private def box27087_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram11_left.bind (run row27087Orientation.signs 3 0x732032a77091))).map Grid.toRows)
private def box27087_15_gram12_run0 : Option (Grid 12) := box27087_15_gram12_run0Rows.map Grid.ofRows
private theorem box27087_15_gram12_run0_eq : (box27087_15_gram11_left.bind (run row27087Orientation.signs 3 0x732032a77091)) = box27087_15_gram12_run0 := by decide +kernel

private theorem box27087_15_gram12_run : box27087_15_gram11_left.bind (run row27087Orientation.signs 3 0x732032a77091) = box27087_15_gram12_run0 :=
  box27087_15_gram12_run0_eq

def box27087_15_gram12 : Tree 12 := .close 3 0x732032a77091
private theorem box27087_15_gram12_checked : box27087_15_gram12.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box27087_15_gram12_run (by decide +kernel)

private def box27087_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram11_right.bind (run row27087Orientation.signs 1 0x7091))).map Grid.toRows)
private def box27087_15_gram13_run0 : Option (Grid 12) := box27087_15_gram13_run0Rows.map Grid.ofRows
private theorem box27087_15_gram13_run0_eq : (box27087_15_gram11_right.bind (run row27087Orientation.signs 1 0x7091)) = box27087_15_gram13_run0 := by decide +kernel

private theorem box27087_15_gram13_run : box27087_15_gram11_right.bind (run row27087Orientation.signs 1 0x7091) = box27087_15_gram13_run0 :=
  box27087_15_gram13_run0_eq

private def box27087_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram13_run0 0 0 0 7 (147798342093193) false).map Grid.toRows)
private def box27087_15_gram13_left : Option (Grid 12) := box27087_15_gram13_leftRows.map Grid.ofRows
private theorem box27087_15_gram13_left_eq : splitChild? row27087Orientation.signs box27087_15_gram13_run0 0 0 0 7 (147798342093193) false = box27087_15_gram13_left := by decide +kernel

private def box27087_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram13_run0 0 0 0 7 (147798342093193) true).map Grid.toRows)
private def box27087_15_gram13_right : Option (Grid 12) := box27087_15_gram13_rightRows.map Grid.ofRows
private theorem box27087_15_gram13_right_eq : splitChild? row27087Orientation.signs box27087_15_gram13_run0 0 0 0 7 (147798342093193) true = box27087_15_gram13_right := by decide +kernel

private def box27087_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram13_left.bind (run row27087Orientation.signs 7 0xa130a072423142838273a2533270))).map Grid.toRows)
private def box27087_15_gram14_run0 : Option (Grid 12) := box27087_15_gram14_run0Rows.map Grid.ofRows
private theorem box27087_15_gram14_run0_eq : (box27087_15_gram13_left.bind (run row27087Orientation.signs 7 0xa130a072423142838273a2533270)) = box27087_15_gram14_run0 := by decide +kernel

private theorem box27087_15_gram14_run : box27087_15_gram13_left.bind (run row27087Orientation.signs 7 0xa130a072423142838273a2533270) = box27087_15_gram14_run0 :=
  box27087_15_gram14_run0_eq

private def box27087_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram14_run0 0 0 3 7 (93052616813107) false).map Grid.toRows)
private def box27087_15_gram14_left : Option (Grid 12) := box27087_15_gram14_leftRows.map Grid.ofRows
private theorem box27087_15_gram14_left_eq : splitChild? row27087Orientation.signs box27087_15_gram14_run0 0 0 3 7 (93052616813107) false = box27087_15_gram14_left := by decide +kernel

private def box27087_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram14_run0 0 0 3 7 (93052616813107) true).map Grid.toRows)
private def box27087_15_gram14_right : Option (Grid 12) := box27087_15_gram14_rightRows.map Grid.ofRows
private theorem box27087_15_gram14_right_eq : splitChild? row27087Orientation.signs box27087_15_gram14_run0 0 0 3 7 (93052616813107) true = box27087_15_gram14_right := by decide +kernel

private def box27087_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram14_left.bind (run row27087Orientation.signs 4 0x732032a7a2533270))).map Grid.toRows)
private def box27087_15_gram15_run0 : Option (Grid 12) := box27087_15_gram15_run0Rows.map Grid.ofRows
private theorem box27087_15_gram15_run0_eq : (box27087_15_gram14_left.bind (run row27087Orientation.signs 4 0x732032a7a2533270)) = box27087_15_gram15_run0 := by decide +kernel

private theorem box27087_15_gram15_run : box27087_15_gram14_left.bind (run row27087Orientation.signs 4 0x732032a7a2533270) = box27087_15_gram15_run0 :=
  box27087_15_gram15_run0_eq

def box27087_15_gram15 : Tree 12 := .close 4 0x732032a7a2533270
private theorem box27087_15_gram15_checked : box27087_15_gram15.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box27087_15_gram15_run (by decide +kernel)

private def box27087_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram14_right.bind (run row27087Orientation.signs 18 0x742042a7742042a774a04270a04174a0a174a04174a0a140a041a130a041a17474307130))).map Grid.toRows)
private def box27087_15_gram16_run0 : Option (Grid 12) := box27087_15_gram16_run0Rows.map Grid.ofRows
private theorem box27087_15_gram16_run0_eq : (box27087_15_gram14_right.bind (run row27087Orientation.signs 18 0x742042a7742042a774a04270a04174a0a174a04174a0a140a041a130a041a17474307130)) = box27087_15_gram16_run0 := by decide +kernel

private theorem box27087_15_gram16_run : box27087_15_gram14_right.bind (run row27087Orientation.signs 18 0x742042a7742042a774a04270a04174a0a174a04174a0a140a041a130a041a17474307130) = box27087_15_gram16_run0 :=
  box27087_15_gram16_run0_eq

def box27087_15_gram16 : Tree 12 := .close 18 0x742042a7742042a774a04270a04174a0a174a04174a0a140a041a130a041a17474307130
private theorem box27087_15_gram16_checked : box27087_15_gram16.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box27087_15_gram16_run (by decide +kernel)

def box27087_15_gram14 : Tree 12 := .split 7 0xa130a072423142838273a2533270 3 7 (93052616813107) box27087_15_gram15 box27087_15_gram16
private theorem box27087_15_gram14_checked : box27087_15_gram14.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box27087_15_gram14_run box27087_15_gram14_left_eq box27087_15_gram14_right_eq box27087_15_gram15_checked box27087_15_gram16_checked

private def box27087_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram13_right.bind (run row27087Orientation.signs 16 0x7240742042a7a253704174904250541042838273847190715071327071307410))).map Grid.toRows)
private def box27087_15_gram17_run0 : Option (Grid 12) := box27087_15_gram17_run0Rows.map Grid.ofRows
private theorem box27087_15_gram17_run0_eq : (box27087_15_gram13_right.bind (run row27087Orientation.signs 16 0x7240742042a7a253704174904250541042838273847190715071327071307410)) = box27087_15_gram17_run0 := by decide +kernel

private theorem box27087_15_gram17_run : box27087_15_gram13_right.bind (run row27087Orientation.signs 16 0x7240742042a7a253704174904250541042838273847190715071327071307410) = box27087_15_gram17_run0 :=
  box27087_15_gram17_run0_eq

def box27087_15_gram17 : Tree 12 := .close 16 0x7240742042a7a253704174904250541042838273847190715071327071307410
private theorem box27087_15_gram17_checked : box27087_15_gram17.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box27087_15_gram17_run (by decide +kernel)

def box27087_15_gram13 : Tree 12 := .split 1 0x7091 0 7 (147798342093193) box27087_15_gram14 box27087_15_gram17
private theorem box27087_15_gram13_checked : box27087_15_gram13.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27087_15_gram13_run box27087_15_gram13_left_eq box27087_15_gram13_right_eq box27087_15_gram14_checked box27087_15_gram17_checked

def box27087_15_gram11 : Tree 12 := .split 1 0x9740 3 7 (71993868526605) box27087_15_gram12 box27087_15_gram13
private theorem box27087_15_gram11_checked : box27087_15_gram11.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27087_15_gram11_run box27087_15_gram11_left_eq box27087_15_gram11_right_eq box27087_15_gram12_checked box27087_15_gram13_checked

def box27087_15_gram1 : Tree 12 := .split 0 0x0 0 7 (109940816016431) box27087_15_gram2 box27087_15_gram11
private theorem box27087_15_gram1_checked : box27087_15_gram1.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27087_15_gram1_run box27087_15_gram1_left_eq box27087_15_gram1_right_eq box27087_15_gram2_checked box27087_15_gram11_checked

private def box27087_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram0_right.bind (run row27087Orientation.signs 8 0x92414231213063753275a265a5737043))).map Grid.toRows)
private def box27087_15_gram18_run0 : Option (Grid 12) := box27087_15_gram18_run0Rows.map Grid.ofRows
private theorem box27087_15_gram18_run0_eq : (box27087_15_gram0_right.bind (run row27087Orientation.signs 8 0x92414231213063753275a265a5737043)) = box27087_15_gram18_run0 := by decide +kernel

private theorem box27087_15_gram18_run : box27087_15_gram0_right.bind (run row27087Orientation.signs 8 0x92414231213063753275a265a5737043) = box27087_15_gram18_run0 :=
  box27087_15_gram18_run0_eq

private def box27087_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram18_run0 0 0 0 7 (122682086649014) false).map Grid.toRows)
private def box27087_15_gram18_left : Option (Grid 12) := box27087_15_gram18_leftRows.map Grid.ofRows
private theorem box27087_15_gram18_left_eq : splitChild? row27087Orientation.signs box27087_15_gram18_run0 0 0 0 7 (122682086649014) false = box27087_15_gram18_left := by decide +kernel

private def box27087_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram18_run0 0 0 0 7 (122682086649014) true).map Grid.toRows)
private def box27087_15_gram18_right : Option (Grid 12) := box27087_15_gram18_rightRows.map Grid.ofRows
private theorem box27087_15_gram18_right_eq : splitChild? row27087Orientation.signs box27087_15_gram18_run0 0 0 0 7 (122682086649014) true = box27087_15_gram18_right := by decide +kernel

private def box27087_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram18_left.bind (run row27087Orientation.signs 4 0x3210213032709740))).map Grid.toRows)
private def box27087_15_gram19_run0 : Option (Grid 12) := box27087_15_gram19_run0Rows.map Grid.ofRows
private theorem box27087_15_gram19_run0_eq : (box27087_15_gram18_left.bind (run row27087Orientation.signs 4 0x3210213032709740)) = box27087_15_gram19_run0 := by decide +kernel

private theorem box27087_15_gram19_run : box27087_15_gram18_left.bind (run row27087Orientation.signs 4 0x3210213032709740) = box27087_15_gram19_run0 :=
  box27087_15_gram19_run0_eq

private def box27087_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram19_run0 0 0 0 7 (89906233575641) false).map Grid.toRows)
private def box27087_15_gram19_left : Option (Grid 12) := box27087_15_gram19_leftRows.map Grid.ofRows
private theorem box27087_15_gram19_left_eq : splitChild? row27087Orientation.signs box27087_15_gram19_run0 0 0 0 7 (89906233575641) false = box27087_15_gram19_left := by decide +kernel

private def box27087_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram19_run0 0 0 0 7 (89906233575641) true).map Grid.toRows)
private def box27087_15_gram19_right : Option (Grid 12) := box27087_15_gram19_rightRows.map Grid.ofRows
private theorem box27087_15_gram19_right_eq : splitChild? row27087Orientation.signs box27087_15_gram19_run0 0 0 0 7 (89906233575641) true = box27087_15_gram19_right := by decide +kernel

private def box27087_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram19_left.bind (run row27087Orientation.signs 4 0x7320321021303270))).map Grid.toRows)
private def box27087_15_gram20_run0 : Option (Grid 12) := box27087_15_gram20_run0Rows.map Grid.ofRows
private theorem box27087_15_gram20_run0_eq : (box27087_15_gram19_left.bind (run row27087Orientation.signs 4 0x7320321021303270)) = box27087_15_gram20_run0 := by decide +kernel

private theorem box27087_15_gram20_run : box27087_15_gram19_left.bind (run row27087Orientation.signs 4 0x7320321021303270) = box27087_15_gram20_run0 :=
  box27087_15_gram20_run0_eq

def box27087_15_gram20 : Tree 12 := .close 4 0x7320321021303270
private theorem box27087_15_gram20_checked : box27087_15_gram20.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27087_15_gram20_run (by decide +kernel)

private def box27087_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram19_right.bind (run row27087Orientation.signs 18 0x63203210a14021303210a041a14021303210a041a1302130a174a0729781327074307130))).map Grid.toRows)
private def box27087_15_gram21_run0 : Option (Grid 12) := box27087_15_gram21_run0Rows.map Grid.ofRows
private theorem box27087_15_gram21_run0_eq : (box27087_15_gram19_right.bind (run row27087Orientation.signs 18 0x63203210a14021303210a041a14021303210a041a1302130a174a0729781327074307130)) = box27087_15_gram21_run0 := by decide +kernel

private theorem box27087_15_gram21_run : box27087_15_gram19_right.bind (run row27087Orientation.signs 18 0x63203210a14021303210a041a14021303210a041a1302130a174a0729781327074307130) = box27087_15_gram21_run0 :=
  box27087_15_gram21_run0_eq

private def box27087_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram21_run0 0 0 3 7 (134374198264153) false).map Grid.toRows)
private def box27087_15_gram21_left : Option (Grid 12) := box27087_15_gram21_leftRows.map Grid.ofRows
private theorem box27087_15_gram21_left_eq : splitChild? row27087Orientation.signs box27087_15_gram21_run0 0 0 3 7 (134374198264153) false = box27087_15_gram21_left := by decide +kernel

private def box27087_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram21_run0 0 0 3 7 (134374198264153) true).map Grid.toRows)
private def box27087_15_gram21_right : Option (Grid 12) := box27087_15_gram21_rightRows.map Grid.ofRows
private theorem box27087_15_gram21_right_eq : splitChild? row27087Orientation.signs box27087_15_gram21_run0 0 0 3 7 (134374198264153) true = box27087_15_gram21_right := by decide +kernel

private def box27087_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram21_left.bind (run row27087Orientation.signs 18 0x61a860a46471862161a896718621762161a8814386218430862061a78473827380737653))).map Grid.toRows)
private def box27087_15_gram22_run0 : Option (Grid 12) := box27087_15_gram22_run0Rows.map Grid.ofRows
private theorem box27087_15_gram22_run0_eq : (box27087_15_gram21_left.bind (run row27087Orientation.signs 18 0x61a860a46471862161a896718621762161a8814386218430862061a78473827380737653)) = box27087_15_gram22_run0 := by decide +kernel

private theorem box27087_15_gram22_run : box27087_15_gram21_left.bind (run row27087Orientation.signs 18 0x61a860a46471862161a896718621762161a8814386218430862061a78473827380737653) = box27087_15_gram22_run0 :=
  box27087_15_gram22_run0_eq

private def box27087_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram22_run0 0 0 0 7 (106294160112327) false).map Grid.toRows)
private def box27087_15_gram22_left : Option (Grid 12) := box27087_15_gram22_leftRows.map Grid.ofRows
private theorem box27087_15_gram22_left_eq : splitChild? row27087Orientation.signs box27087_15_gram22_run0 0 0 0 7 (106294160112327) false = box27087_15_gram22_left := by decide +kernel

private def box27087_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram22_run0 0 0 0 7 (106294160112327) true).map Grid.toRows)
private def box27087_15_gram22_right : Option (Grid 12) := box27087_15_gram22_rightRows.map Grid.ofRows
private theorem box27087_15_gram22_right_eq : splitChild? row27087Orientation.signs box27087_15_gram22_run0 0 0 0 7 (106294160112327) true = box27087_15_gram22_right := by decide +kernel

private def box27087_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram22_left.bind (run row27087Orientation.signs 28 0x96212130321061a8619832878194916286918291928192619621862186a0a14084302130827380738143a072928192718470327074307130))).map Grid.toRows)
private def box27087_15_gram23_run0 : Option (Grid 12) := box27087_15_gram23_run0Rows.map Grid.ofRows
private theorem box27087_15_gram23_run0_eq : (box27087_15_gram22_left.bind (run row27087Orientation.signs 28 0x96212130321061a8619832878194916286918291928192619621862186a0a14084302130827380738143a072928192718470327074307130)) = box27087_15_gram23_run0 := by decide +kernel

private theorem box27087_15_gram23_run : box27087_15_gram22_left.bind (run row27087Orientation.signs 28 0x96212130321061a8619832878194916286918291928192619621862186a0a14084302130827380738143a072928192718470327074307130) = box27087_15_gram23_run0 :=
  box27087_15_gram23_run0_eq

def box27087_15_gram23 : Tree 12 := .close 28 0x96212130321061a8619832878194916286918291928192619621862186a0a14084302130827380738143a072928192718470327074307130
private theorem box27087_15_gram23_checked : box27087_15_gram23.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box27087_15_gram23_run (by decide +kernel)

private def box27087_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram22_right.bind (run row27087Orientation.signs 32 0x80628032869182919261618032402130321042a6617560a48143647260729162869192819671a04186a076a0827032408430213061a842a660a4a17480738143a0726072647192718621762176a0847082704270327074307130))).map Grid.toRows)
private def box27087_15_gram24_run0 : Option (Grid 12) := box27087_15_gram24_run0Rows.map Grid.ofRows
private theorem box27087_15_gram24_run0_eq : (box27087_15_gram22_right.bind (run row27087Orientation.signs 32 0x80628032869182919261618032402130321042a6617560a48143647260729162869192819671a04186a076a0827032408430213061a842a660a4a17480738143a0726072647192718621762176a0847082704270327074307130)) = box27087_15_gram24_run0 := by decide +kernel

private def box27087_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram24_run0.bind (run row27087Orientation.signs 13 0x80628032869182919261618032402130321042a6617560a48143))).map Grid.toRows)
private def box27087_15_gram24_run32 : Option (Grid 12) := box27087_15_gram24_run32Rows.map Grid.ofRows
private theorem box27087_15_gram24_run32_eq : (box27087_15_gram24_run0.bind (run row27087Orientation.signs 13 0x80628032869182919261618032402130321042a6617560a48143)) = box27087_15_gram24_run32 := by decide +kernel

private theorem box27087_15_gram24_run : box27087_15_gram22_right.bind (run row27087Orientation.signs 45 0x80628032869182919261618032402130321042a6617560a48143647260729162869192819671a04186a076a0827032408430213061a842a660a4a17480738143a0726072647192718621762176a0847082704270327074307130) = box27087_15_gram24_run32 :=
  run_from_eq row27087Orientation.signs 32 13 0x80628032869182919261618032402130321042a6617560a48143647260729162869192819671a04186a076a0827032408430213061a842a660a4a17480738143a0726072647192718621762176a0847082704270327074307130 box27087_15_gram24_run0_eq (box27087_15_gram24_run32_eq)

def box27087_15_gram24 : Tree 12 := .close 45 0x80628032869182919261618032402130321042a6617560a48143647260729162869192819671a04186a076a0827032408430213061a842a660a4a17480738143a0726072647192718621762176a0847082704270327074307130
private theorem box27087_15_gram24_checked : box27087_15_gram24.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box27087_15_gram24_run (by decide +kernel)

def box27087_15_gram22 : Tree 12 := .split 18 0x61a860a46471862161a896718621762161a8814386218430862061a78473827380737653 0 7 (106294160112327) box27087_15_gram23 box27087_15_gram24
private theorem box27087_15_gram22_checked : box27087_15_gram22.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box27087_15_gram22_run box27087_15_gram22_left_eq box27087_15_gram22_right_eq box27087_15_gram23_checked box27087_15_gram24_checked

private def box27087_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram21_right.bind (run row27087Orientation.signs 2 0xa065a573))).map Grid.toRows)
private def box27087_15_gram25_run0 : Option (Grid 12) := box27087_15_gram25_run0Rows.map Grid.ofRows
private theorem box27087_15_gram25_run0_eq : (box27087_15_gram21_right.bind (run row27087Orientation.signs 2 0xa065a573)) = box27087_15_gram25_run0 := by decide +kernel

private theorem box27087_15_gram25_run : box27087_15_gram21_right.bind (run row27087Orientation.signs 2 0xa065a573) = box27087_15_gram25_run0 :=
  box27087_15_gram25_run0_eq

def box27087_15_gram25 : Tree 12 := .close 2 0xa065a573
private theorem box27087_15_gram25_checked : box27087_15_gram25.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box27087_15_gram25_run (by decide +kernel)

def box27087_15_gram21 : Tree 12 := .split 18 0x63203210a14021303210a041a14021303210a041a1302130a174a0729781327074307130 3 7 (134374198264153) box27087_15_gram22 box27087_15_gram25
private theorem box27087_15_gram21_checked : box27087_15_gram21.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box27087_15_gram21_run box27087_15_gram21_left_eq box27087_15_gram21_right_eq box27087_15_gram22_checked box27087_15_gram25_checked

def box27087_15_gram19 : Tree 12 := .split 4 0x3210213032709740 0 7 (89906233575641) box27087_15_gram20 box27087_15_gram21
private theorem box27087_15_gram19_checked : box27087_15_gram19.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27087_15_gram19_run box27087_15_gram19_left_eq box27087_15_gram19_right_eq box27087_15_gram20_checked box27087_15_gram21_checked

private def box27087_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram18_right.bind (run row27087Orientation.signs 3 0x607273417130))).map Grid.toRows)
private def box27087_15_gram26_run0 : Option (Grid 12) := box27087_15_gram26_run0Rows.map Grid.ofRows
private theorem box27087_15_gram26_run0_eq : (box27087_15_gram18_right.bind (run row27087Orientation.signs 3 0x607273417130)) = box27087_15_gram26_run0 := by decide +kernel

private theorem box27087_15_gram26_run : box27087_15_gram18_right.bind (run row27087Orientation.signs 3 0x607273417130) = box27087_15_gram26_run0 :=
  box27087_15_gram26_run0_eq

private def box27087_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram26_run0 0 0 0 7 (152459596383987) false).map Grid.toRows)
private def box27087_15_gram26_left : Option (Grid 12) := box27087_15_gram26_leftRows.map Grid.ofRows
private theorem box27087_15_gram26_left_eq : splitChild? row27087Orientation.signs box27087_15_gram26_run0 0 0 0 7 (152459596383987) false = box27087_15_gram26_left := by decide +kernel

private def box27087_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27087Orientation.signs box27087_15_gram26_run0 0 0 0 7 (152459596383987) true).map Grid.toRows)
private def box27087_15_gram26_right : Option (Grid 12) := box27087_15_gram26_rightRows.map Grid.ofRows
private theorem box27087_15_gram26_right_eq : splitChild? row27087Orientation.signs box27087_15_gram26_run0 0 0 0 7 (152459596383987) true = box27087_15_gram26_right := by decide +kernel

private def box27087_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram26_left.bind (run row27087Orientation.signs 32 0x742042a664a064707653607276a0635060a46072647176a061a760a465a376536471a041635061a7a17465a376536072a571a34176a074a06350a14065a36052a571a3415341a041504154a06350a17465a36052504174a054a1a571a041a140a1306320a174a053a072547150717341327074307130))).map Grid.toRows)
private def box27087_15_gram27_run0 : Option (Grid 12) := box27087_15_gram27_run0Rows.map Grid.ofRows
private theorem box27087_15_gram27_run0_eq : (box27087_15_gram26_left.bind (run row27087Orientation.signs 32 0x742042a664a064707653607276a0635060a46072647176a061a760a465a376536471a041635061a7a17465a376536072a571a34176a074a06350a14065a36052a571a3415341a041504154a06350a17465a36052504174a054a1a571a041a140a1306320a174a053a072547150717341327074307130)) = box27087_15_gram27_run0 := by decide +kernel

private def box27087_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram27_run0.bind (run row27087Orientation.signs 27 0x742042a664a064707653607276a0635060a46072647176a061a760a465a376536471a041635061a7a17465a376536072a571a34176a0))).map Grid.toRows)
private def box27087_15_gram27_run32 : Option (Grid 12) := box27087_15_gram27_run32Rows.map Grid.ofRows
private theorem box27087_15_gram27_run32_eq : (box27087_15_gram27_run0.bind (run row27087Orientation.signs 27 0x742042a664a064707653607276a0635060a46072647176a061a760a465a376536471a041635061a7a17465a376536072a571a34176a0)) = box27087_15_gram27_run32 := by decide +kernel

private theorem box27087_15_gram27_run : box27087_15_gram26_left.bind (run row27087Orientation.signs 59 0x742042a664a064707653607276a0635060a46072647176a061a760a465a376536471a041635061a7a17465a376536072a571a34176a074a06350a14065a36052a571a3415341a041504154a06350a17465a36052504174a054a1a571a041a140a1306320a174a053a072547150717341327074307130) = box27087_15_gram27_run32 :=
  run_from_eq row27087Orientation.signs 32 27 0x742042a664a064707653607276a0635060a46072647176a061a760a465a376536471a041635061a7a17465a376536072a571a34176a074a06350a14065a36052a571a3415341a041504154a06350a17465a36052504174a054a1a571a041a140a1306320a174a053a072547150717341327074307130 box27087_15_gram27_run0_eq (box27087_15_gram27_run32_eq)

def box27087_15_gram27 : Tree 12 := .close 59 0x742042a664a064707653607276a0635060a46072647176a061a760a465a376536471a041635061a7a17465a376536072a571a34176a074a06350a14065a36052a571a3415341a041504154a06350a17465a36052504174a054a1a571a041a140a1306320a174a053a072547150717341327074307130
private theorem box27087_15_gram27_checked : box27087_15_gram27.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box27087_15_gram27_run (by decide +kernel)

private def box27087_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27087_15_gram26_right.bind (run row27087Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27087_15_gram28_run0 : Option (Grid 12) := box27087_15_gram28_run0Rows.map Grid.ofRows
private theorem box27087_15_gram28_run0_eq : (box27087_15_gram26_right.bind (run row27087Orientation.signs 1 0x3071)) = box27087_15_gram28_run0 := by decide +kernel

private theorem box27087_15_gram28_run : box27087_15_gram26_right.bind (run row27087Orientation.signs 1 0x3071) = box27087_15_gram28_run0 :=
  box27087_15_gram28_run0_eq

def box27087_15_gram28 : Tree 12 := .close 1 0x3071
private theorem box27087_15_gram28_checked : box27087_15_gram28.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box27087_15_gram28_run (by decide +kernel)

def box27087_15_gram26 : Tree 12 := .split 3 0x607273417130 0 7 (152459596383987) box27087_15_gram27 box27087_15_gram28
private theorem box27087_15_gram26_checked : box27087_15_gram26.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box27087_15_gram26_run box27087_15_gram26_left_eq box27087_15_gram26_right_eq box27087_15_gram27_checked box27087_15_gram28_checked

def box27087_15_gram18 : Tree 12 := .split 8 0x92414231213063753275a265a5737043 0 7 (122682086649014) box27087_15_gram19 box27087_15_gram26
private theorem box27087_15_gram18_checked : box27087_15_gram18.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27087_15_gram18_run box27087_15_gram18_left_eq box27087_15_gram18_right_eq box27087_15_gram19_checked box27087_15_gram26_checked

def box27087_15_gram0 : Tree 12 := .split 14 0xa25342103210215050212150a573a043615260528491549182719041 3 7 (114111365099609) box27087_15_gram1 box27087_15_gram18
private theorem box27087_15_gram0_checked : box27087_15_gram0.checkToFrom row27087Orientation.signs (fun _ => false) box27087_15_start = true :=
  Tree.checkToFrom_split_eq box27087_15_gram0_run box27087_15_gram0_left_eq box27087_15_gram0_right_eq box27087_15_gram1_checked box27087_15_gram18_checked

def box27087_15 : CoherenceTree 12 := .box box27087_15_gram0

theorem box27087_15_checked : box27087_15.withAngles row27087Pattern row27087Orientation.signs row27087Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27087Pattern) (s := row27087Orientation.signs) (cuts := row27087Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27087_15_gram0)
    box27087_15_start_eq box27087_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
