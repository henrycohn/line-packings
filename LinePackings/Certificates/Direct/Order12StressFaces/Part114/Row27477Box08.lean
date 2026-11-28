module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27477Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27477 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27477_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27477Pattern row27477Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27477_8_start : Option (Grid 12) := box27477_8_startRows.map Grid.ofRows
private theorem box27477_8_start_eq : (some (angleStart row27477Pattern row27477Cuts (206743370393976, 207112806300908))) = box27477_8_start := by decide +kernel

private def box27477_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_start.bind (run row27477Orientation.signs 9 0x321021656521602150212165652121656521))).map Grid.toRows)
private def box27477_8_gram0_run0 : Option (Grid 12) := box27477_8_gram0_run0Rows.map Grid.ofRows
private theorem box27477_8_gram0_run0_eq : (box27477_8_start.bind (run row27477Orientation.signs 9 0x321021656521602150212165652121656521)) = box27477_8_gram0_run0 := by decide +kernel

private theorem box27477_8_gram0_run : box27477_8_start.bind (run row27477Orientation.signs 9 0x321021656521602150212165652121656521) = box27477_8_gram0_run0 :=
  box27477_8_gram0_run0_eq

private def box27477_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram0_run0 0 0 1 7 (-116355927454512) false).map Grid.toRows)
private def box27477_8_gram0_left : Option (Grid 12) := box27477_8_gram0_leftRows.map Grid.ofRows
private theorem box27477_8_gram0_left_eq : splitChild? row27477Orientation.signs box27477_8_gram0_run0 0 0 1 7 (-116355927454512) false = box27477_8_gram0_left := by decide +kernel

private def box27477_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram0_run0 0 0 1 7 (-116355927454512) true).map Grid.toRows)
private def box27477_8_gram0_right : Option (Grid 12) := box27477_8_gram0_rightRows.map Grid.ofRows
private theorem box27477_8_gram0_right_eq : splitChild? row27477Orientation.signs box27477_8_gram0_run0 0 0 1 7 (-116355927454512) true = box27477_8_gram0_right := by decide +kernel

private def box27477_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram0_left.bind (run row27477Orientation.signs 4 0x9173704176217321))).map Grid.toRows)
private def box27477_8_gram1_run0 : Option (Grid 12) := box27477_8_gram1_run0Rows.map Grid.ofRows
private theorem box27477_8_gram1_run0_eq : (box27477_8_gram0_left.bind (run row27477Orientation.signs 4 0x9173704176217321)) = box27477_8_gram1_run0 := by decide +kernel

private theorem box27477_8_gram1_run : box27477_8_gram0_left.bind (run row27477Orientation.signs 4 0x9173704176217321) = box27477_8_gram1_run0 :=
  box27477_8_gram1_run0_eq

private def box27477_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram1_run0 0 0 0 7 (80065622958750) false).map Grid.toRows)
private def box27477_8_gram1_left : Option (Grid 12) := box27477_8_gram1_leftRows.map Grid.ofRows
private theorem box27477_8_gram1_left_eq : splitChild? row27477Orientation.signs box27477_8_gram1_run0 0 0 0 7 (80065622958750) false = box27477_8_gram1_left := by decide +kernel

private def box27477_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram1_run0 0 0 0 7 (80065622958750) true).map Grid.toRows)
private def box27477_8_gram1_right : Option (Grid 12) := box27477_8_gram1_rightRows.map Grid.ofRows
private theorem box27477_8_gram1_right_eq : splitChild? row27477Orientation.signs box27477_8_gram1_run0 0 0 0 7 (80065622958750) true = box27477_8_gram1_right := by decide +kernel

private def box27477_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram1_left.bind (run row27477Orientation.signs 2 0x54717130))).map Grid.toRows)
private def box27477_8_gram2_run0 : Option (Grid 12) := box27477_8_gram2_run0Rows.map Grid.ofRows
private theorem box27477_8_gram2_run0_eq : (box27477_8_gram1_left.bind (run row27477Orientation.signs 2 0x54717130)) = box27477_8_gram2_run0 := by decide +kernel

private theorem box27477_8_gram2_run : box27477_8_gram1_left.bind (run row27477Orientation.signs 2 0x54717130) = box27477_8_gram2_run0 :=
  box27477_8_gram2_run0_eq

private def box27477_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram2_run0 0 0 0 7 (51148328678421) false).map Grid.toRows)
private def box27477_8_gram2_left : Option (Grid 12) := box27477_8_gram2_leftRows.map Grid.ofRows
private theorem box27477_8_gram2_left_eq : splitChild? row27477Orientation.signs box27477_8_gram2_run0 0 0 0 7 (51148328678421) false = box27477_8_gram2_left := by decide +kernel

private def box27477_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram2_run0 0 0 0 7 (51148328678421) true).map Grid.toRows)
private def box27477_8_gram2_right : Option (Grid 12) := box27477_8_gram2_rightRows.map Grid.ofRows
private theorem box27477_8_gram2_right_eq : splitChild? row27477Orientation.signs box27477_8_gram2_run0 0 0 0 7 (51148328678421) true = box27477_8_gram2_right := by decide +kernel

private def box27477_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram2_left.bind (run row27477Orientation.signs 32 0x916363729162913261326397926597647693927396539152763263215321957073502130321063956394957392735273907376539231652163215321502196709570735043502130732063203210507353216021502195402130547195415470437092703270974071307320))).map Grid.toRows)
private def box27477_8_gram3_run0 : Option (Grid 12) := box27477_8_gram3_run0Rows.map Grid.ofRows
private theorem box27477_8_gram3_run0_eq : (box27477_8_gram2_left.bind (run row27477Orientation.signs 32 0x916363729162913261326397926597647693927396539152763263215321957073502130321063956394957392735273907376539231652163215321502196709570735043502130732063203210507353216021502195402130547195415470437092703270974071307320)) = box27477_8_gram3_run0 := by decide +kernel

private def box27477_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram3_run0.bind (run row27477Orientation.signs 22 0x9163637291629132613263979265976476939273965391527632632153219570735021303210639563949573))).map Grid.toRows)
private def box27477_8_gram3_run32 : Option (Grid 12) := box27477_8_gram3_run32Rows.map Grid.ofRows
private theorem box27477_8_gram3_run32_eq : (box27477_8_gram3_run0.bind (run row27477Orientation.signs 22 0x9163637291629132613263979265976476939273965391527632632153219570735021303210639563949573)) = box27477_8_gram3_run32 := by decide +kernel

private theorem box27477_8_gram3_run : box27477_8_gram2_left.bind (run row27477Orientation.signs 54 0x916363729162913261326397926597647693927396539152763263215321957073502130321063956394957392735273907376539231652163215321502196709570735043502130732063203210507353216021502195402130547195415470437092703270974071307320) = box27477_8_gram3_run32 :=
  run_from_eq row27477Orientation.signs 32 22 0x916363729162913261326397926597647693927396539152763263215321957073502130321063956394957392735273907376539231652163215321502196709570735043502130732063203210507353216021502195402130547195415470437092703270974071307320 box27477_8_gram3_run0_eq (box27477_8_gram3_run32_eq)

def box27477_8_gram3 : Tree 12 := .close 54 0x916363729162913261326397926597647693927396539152763263215321957073502130321063956394957392735273907376539231652163215321502196709570735043502130732063203210507353216021502195402130547195415470437092703270974071307320
private theorem box27477_8_gram3_checked : box27477_8_gram3.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box27477_8_gram3_run (by decide +kernel)

private def box27477_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram2_right.bind (run row27477Orientation.signs 12 0x502196707620609496709573765363726072954171307310))).map Grid.toRows)
private def box27477_8_gram4_run0 : Option (Grid 12) := box27477_8_gram4_run0Rows.map Grid.ofRows
private theorem box27477_8_gram4_run0_eq : (box27477_8_gram2_right.bind (run row27477Orientation.signs 12 0x502196707620609496709573765363726072954171307310)) = box27477_8_gram4_run0 := by decide +kernel

private theorem box27477_8_gram4_run : box27477_8_gram2_right.bind (run row27477Orientation.signs 12 0x502196707620609496709573765363726072954171307310) = box27477_8_gram4_run0 :=
  box27477_8_gram4_run0_eq

private def box27477_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram4_run0 0 0 1 7 (-132866736799083) false).map Grid.toRows)
private def box27477_8_gram4_left : Option (Grid 12) := box27477_8_gram4_leftRows.map Grid.ofRows
private theorem box27477_8_gram4_left_eq : splitChild? row27477Orientation.signs box27477_8_gram4_run0 0 0 1 7 (-132866736799083) false = box27477_8_gram4_left := by decide +kernel

private def box27477_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram4_run0 0 0 1 7 (-132866736799083) true).map Grid.toRows)
private def box27477_8_gram4_right : Option (Grid 12) := box27477_8_gram4_rightRows.map Grid.ofRows
private theorem box27477_8_gram4_right_eq : splitChild? row27477Orientation.signs box27477_8_gram4_run0 0 0 1 7 (-132866736799083) true = box27477_8_gram4_right := by decide +kernel

private def box27477_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram4_left.bind (run row27477Orientation.signs 23 0x97307310709697649064907360727062405140317690967043507620609497649073507360725471437176217310))).map Grid.toRows)
private def box27477_8_gram5_run0 : Option (Grid 12) := box27477_8_gram5_run0Rows.map Grid.ofRows
private theorem box27477_8_gram5_run0_eq : (box27477_8_gram4_left.bind (run row27477Orientation.signs 23 0x97307310709697649064907360727062405140317690967043507620609497649073507360725471437176217310)) = box27477_8_gram5_run0 := by decide +kernel

private theorem box27477_8_gram5_run : box27477_8_gram4_left.bind (run row27477Orientation.signs 23 0x97307310709697649064907360727062405140317690967043507620609497649073507360725471437176217310) = box27477_8_gram5_run0 :=
  box27477_8_gram5_run0_eq

def box27477_8_gram5 : Tree 12 := .close 23 0x97307310709697649064907360727062405140317690967043507620609497649073507360725471437176217310
private theorem box27477_8_gram5_checked : box27477_8_gram5.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box27477_8_gram5_run (by decide +kernel)

private def box27477_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram4_right.bind (run row27477Orientation.signs 9 0x925353414350954050619264426554714371))).map Grid.toRows)
private def box27477_8_gram6_run0 : Option (Grid 12) := box27477_8_gram6_run0Rows.map Grid.ofRows
private theorem box27477_8_gram6_run0_eq : (box27477_8_gram4_right.bind (run row27477Orientation.signs 9 0x925353414350954050619264426554714371)) = box27477_8_gram6_run0 := by decide +kernel

private theorem box27477_8_gram6_run : box27477_8_gram4_right.bind (run row27477Orientation.signs 9 0x925353414350954050619264426554714371) = box27477_8_gram6_run0 :=
  box27477_8_gram6_run0_eq

private def box27477_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram6_run0 0 0 0 7 (65606975818585) false).map Grid.toRows)
private def box27477_8_gram6_left : Option (Grid 12) := box27477_8_gram6_leftRows.map Grid.ofRows
private theorem box27477_8_gram6_left_eq : splitChild? row27477Orientation.signs box27477_8_gram6_run0 0 0 0 7 (65606975818585) false = box27477_8_gram6_left := by decide +kernel

private def box27477_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram6_run0 0 0 0 7 (65606975818585) true).map Grid.toRows)
private def box27477_8_gram6_right : Option (Grid 12) := box27477_8_gram6_rightRows.map Grid.ofRows
private theorem box27477_8_gram6_right_eq : splitChild? row27477Orientation.signs box27477_8_gram6_run0 0 0 0 7 (65606975818585) true = box27477_8_gram6_right := by decide +kernel

private def box27477_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram6_left.bind (run row27477Orientation.signs 32 0x319291329231913032109176917561749264907390729670927042709540213076203210609497649264425140316021967042704350213076203210609497645073427153414031602150214350213050739670327076207310))).map Grid.toRows)
private def box27477_8_gram7_run0 : Option (Grid 12) := box27477_8_gram7_run0Rows.map Grid.ofRows
private theorem box27477_8_gram7_run0_eq : (box27477_8_gram6_left.bind (run row27477Orientation.signs 32 0x319291329231913032109176917561749264907390729670927042709540213076203210609497649264425140316021967042704350213076203210609497645073427153414031602150214350213050739670327076207310)) = box27477_8_gram7_run0 := by decide +kernel

private def box27477_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram7_run0.bind (run row27477Orientation.signs 13 0x3192913292319130321091769175617492649073907296709270))).map Grid.toRows)
private def box27477_8_gram7_run32 : Option (Grid 12) := box27477_8_gram7_run32Rows.map Grid.ofRows
private theorem box27477_8_gram7_run32_eq : (box27477_8_gram7_run0.bind (run row27477Orientation.signs 13 0x3192913292319130321091769175617492649073907296709270)) = box27477_8_gram7_run32 := by decide +kernel

private theorem box27477_8_gram7_run : box27477_8_gram6_left.bind (run row27477Orientation.signs 45 0x319291329231913032109176917561749264907390729670927042709540213076203210609497649264425140316021967042704350213076203210609497645073427153414031602150214350213050739670327076207310) = box27477_8_gram7_run32 :=
  run_from_eq row27477Orientation.signs 32 13 0x319291329231913032109176917561749264907390729670927042709540213076203210609497649264425140316021967042704350213076203210609497645073427153414031602150214350213050739670327076207310 box27477_8_gram7_run0_eq (box27477_8_gram7_run32_eq)

def box27477_8_gram7 : Tree 12 := .close 45 0x319291329231913032109176917561749264907390729670927042709540213076203210609497649264425140316021967042704350213076203210609497645073427153414031602150214350213050739670327076207310
private theorem box27477_8_gram7_checked : box27477_8_gram7.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27477_8_gram7_run (by decide +kernel)

private def box27477_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram6_right.bind (run row27477Orientation.signs 9 0x709660949764907360729670764076207310))).map Grid.toRows)
private def box27477_8_gram8_run0 : Option (Grid 12) := box27477_8_gram8_run0Rows.map Grid.ofRows
private theorem box27477_8_gram8_run0_eq : (box27477_8_gram6_right.bind (run row27477Orientation.signs 9 0x709660949764907360729670764076207310)) = box27477_8_gram8_run0 := by decide +kernel

private theorem box27477_8_gram8_run : box27477_8_gram6_right.bind (run row27477Orientation.signs 9 0x709660949764907360729670764076207310) = box27477_8_gram8_run0 :=
  box27477_8_gram8_run0_eq

def box27477_8_gram8 : Tree 12 := .close 9 0x709660949764907360729670764076207310
private theorem box27477_8_gram8_checked : box27477_8_gram8.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27477_8_gram8_run (by decide +kernel)

def box27477_8_gram6 : Tree 12 := .split 9 0x925353414350954050619264426554714371 0 7 (65606975818585) box27477_8_gram7 box27477_8_gram8
private theorem box27477_8_gram6_checked : box27477_8_gram6.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27477_8_gram6_run box27477_8_gram6_left_eq box27477_8_gram6_right_eq box27477_8_gram7_checked box27477_8_gram8_checked

def box27477_8_gram4 : Tree 12 := .split 12 0x502196707620609496709573765363726072954171307310 1 7 (-132866736799083) box27477_8_gram5 box27477_8_gram6
private theorem box27477_8_gram4_checked : box27477_8_gram4.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27477_8_gram4_run box27477_8_gram4_left_eq box27477_8_gram4_right_eq box27477_8_gram5_checked box27477_8_gram6_checked

def box27477_8_gram2 : Tree 12 := .split 2 0x54717130 0 7 (51148328678421) box27477_8_gram3 box27477_8_gram4
private theorem box27477_8_gram2_checked : box27477_8_gram2.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box27477_8_gram2_run box27477_8_gram2_left_eq box27477_8_gram2_right_eq box27477_8_gram3_checked box27477_8_gram4_checked

private def box27477_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram1_right.bind (run row27477Orientation.signs 14 0x90646072403176909650435095406072547143715071954154707130))).map Grid.toRows)
private def box27477_8_gram9_run0 : Option (Grid 12) := box27477_8_gram9_run0Rows.map Grid.ofRows
private theorem box27477_8_gram9_run0_eq : (box27477_8_gram1_right.bind (run row27477Orientation.signs 14 0x90646072403176909650435095406072547143715071954154707130)) = box27477_8_gram9_run0 := by decide +kernel

private theorem box27477_8_gram9_run : box27477_8_gram1_right.bind (run row27477Orientation.signs 14 0x90646072403176909650435095406072547143715071954154707130) = box27477_8_gram9_run0 :=
  box27477_8_gram9_run0_eq

def box27477_8_gram9 : Tree 12 := .close 14 0x90646072403176909650435095406072547143715071954154707130
private theorem box27477_8_gram9_checked : box27477_8_gram9.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box27477_8_gram9_run (by decide +kernel)

def box27477_8_gram1 : Tree 12 := .split 4 0x9173704176217321 0 7 (80065622958750) box27477_8_gram2 box27477_8_gram9
private theorem box27477_8_gram1_checked : box27477_8_gram1.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27477_8_gram1_run box27477_8_gram1_left_eq box27477_8_gram1_right_eq box27477_8_gram2_checked box27477_8_gram9_checked

private def box27477_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram0_right.bind (run row27477Orientation.signs 4 0x6094917496717651))).map Grid.toRows)
private def box27477_8_gram10_run0 : Option (Grid 12) := box27477_8_gram10_run0Rows.map Grid.ofRows
private theorem box27477_8_gram10_run0_eq : (box27477_8_gram0_right.bind (run row27477Orientation.signs 4 0x6094917496717651)) = box27477_8_gram10_run0 := by decide +kernel

private theorem box27477_8_gram10_run : box27477_8_gram0_right.bind (run row27477Orientation.signs 4 0x6094917496717651) = box27477_8_gram10_run0 :=
  box27477_8_gram10_run0_eq

private def box27477_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram10_run0 0 0 0 7 (88290318642861) false).map Grid.toRows)
private def box27477_8_gram10_left : Option (Grid 12) := box27477_8_gram10_leftRows.map Grid.ofRows
private theorem box27477_8_gram10_left_eq : splitChild? row27477Orientation.signs box27477_8_gram10_run0 0 0 0 7 (88290318642861) false = box27477_8_gram10_left := by decide +kernel

private def box27477_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram10_run0 0 0 0 7 (88290318642861) true).map Grid.toRows)
private def box27477_8_gram10_right : Option (Grid 12) := box27477_8_gram10_rightRows.map Grid.ofRows
private theorem box27477_8_gram10_right_eq : splitChild? row27477Orientation.signs box27477_8_gram10_run0 0 0 0 7 (88290318642861) true = box27477_8_gram10_right := by decide +kernel

private theorem box27477_8_gram11_run : box27477_8_gram10_left.bind (run row27477Orientation.signs 0 0x0) = box27477_8_gram10_left :=
  run_from_zero row27477Orientation.signs 0 box27477_8_gram10_left

private def box27477_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram10_left 0 0 1 7 (-74606196075352) false).map Grid.toRows)
private def box27477_8_gram11_left : Option (Grid 12) := box27477_8_gram11_leftRows.map Grid.ofRows
private theorem box27477_8_gram11_left_eq : splitChild? row27477Orientation.signs box27477_8_gram10_left 0 0 1 7 (-74606196075352) false = box27477_8_gram11_left := by decide +kernel

private def box27477_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram10_left 0 0 1 7 (-74606196075352) true).map Grid.toRows)
private def box27477_8_gram11_right : Option (Grid 12) := box27477_8_gram11_rightRows.map Grid.ofRows
private theorem box27477_8_gram11_right_eq : splitChild? row27477Orientation.signs box27477_8_gram10_left 0 0 1 7 (-74606196075352) true = box27477_8_gram11_right := by decide +kernel

private theorem box27477_8_gram12_run : box27477_8_gram11_left.bind (run row27477Orientation.signs 0 0x0) = box27477_8_gram11_left :=
  run_from_zero row27477Orientation.signs 0 box27477_8_gram11_left

private def box27477_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram11_left 0 0 0 7 (55260676520476) false).map Grid.toRows)
private def box27477_8_gram12_left : Option (Grid 12) := box27477_8_gram12_leftRows.map Grid.ofRows
private theorem box27477_8_gram12_left_eq : splitChild? row27477Orientation.signs box27477_8_gram11_left 0 0 0 7 (55260676520476) false = box27477_8_gram12_left := by decide +kernel

private def box27477_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram11_left 0 0 0 7 (55260676520476) true).map Grid.toRows)
private def box27477_8_gram12_right : Option (Grid 12) := box27477_8_gram12_rightRows.map Grid.ofRows
private theorem box27477_8_gram12_right_eq : splitChild? row27477Orientation.signs box27477_8_gram11_left 0 0 0 7 (55260676520476) true = box27477_8_gram12_right := by decide +kernel

private def box27477_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram12_left.bind (run row27477Orientation.signs 6 0x307173203210213032707310))).map Grid.toRows)
private def box27477_8_gram13_run0 : Option (Grid 12) := box27477_8_gram13_run0Rows.map Grid.ofRows
private theorem box27477_8_gram13_run0_eq : (box27477_8_gram12_left.bind (run row27477Orientation.signs 6 0x307173203210213032707310)) = box27477_8_gram13_run0 := by decide +kernel

private theorem box27477_8_gram13_run : box27477_8_gram12_left.bind (run row27477Orientation.signs 6 0x307173203210213032707310) = box27477_8_gram13_run0 :=
  box27477_8_gram13_run0_eq

def box27477_8_gram13 : Tree 12 := .close 6 0x307173203210213032707310
private theorem box27477_8_gram13_checked : box27477_8_gram13.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27477_8_gram13_run (by decide +kernel)

private def box27477_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram12_right.bind (run row27477Orientation.signs 6 0x967060727640609496707640))).map Grid.toRows)
private def box27477_8_gram14_run0 : Option (Grid 12) := box27477_8_gram14_run0Rows.map Grid.ofRows
private theorem box27477_8_gram14_run0_eq : (box27477_8_gram12_right.bind (run row27477Orientation.signs 6 0x967060727640609496707640)) = box27477_8_gram14_run0 := by decide +kernel

private theorem box27477_8_gram14_run : box27477_8_gram12_right.bind (run row27477Orientation.signs 6 0x967060727640609496707640) = box27477_8_gram14_run0 :=
  box27477_8_gram14_run0_eq

private def box27477_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram14_run0 0 0 1 7 (-95481061764932) false).map Grid.toRows)
private def box27477_8_gram14_left : Option (Grid 12) := box27477_8_gram14_leftRows.map Grid.ofRows
private theorem box27477_8_gram14_left_eq : splitChild? row27477Orientation.signs box27477_8_gram14_run0 0 0 1 7 (-95481061764932) false = box27477_8_gram14_left := by decide +kernel

private def box27477_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram14_run0 0 0 1 7 (-95481061764932) true).map Grid.toRows)
private def box27477_8_gram14_right : Option (Grid 12) := box27477_8_gram14_rightRows.map Grid.ofRows
private theorem box27477_8_gram14_right_eq : splitChild? row27477Orientation.signs box27477_8_gram14_run0 0 0 1 7 (-95481061764932) true = box27477_8_gram14_right := by decide +kernel

private def box27477_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram14_left.bind (run row27477Orientation.signs 6 0x925395409264954142655471))).map Grid.toRows)
private def box27477_8_gram15_run0 : Option (Grid 12) := box27477_8_gram15_run0Rows.map Grid.ofRows
private theorem box27477_8_gram15_run0_eq : (box27477_8_gram14_left.bind (run row27477Orientation.signs 6 0x925395409264954142655471)) = box27477_8_gram15_run0 := by decide +kernel

private theorem box27477_8_gram15_run : box27477_8_gram14_left.bind (run row27477Orientation.signs 6 0x925395409264954142655471) = box27477_8_gram15_run0 :=
  box27477_8_gram15_run0_eq

private def box27477_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram15_run0 0 0 0 7 (71775497581668) false).map Grid.toRows)
private def box27477_8_gram15_left : Option (Grid 12) := box27477_8_gram15_leftRows.map Grid.ofRows
private theorem box27477_8_gram15_left_eq : splitChild? row27477Orientation.signs box27477_8_gram15_run0 0 0 0 7 (71775497581668) false = box27477_8_gram15_left := by decide +kernel

private def box27477_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27477Orientation.signs box27477_8_gram15_run0 0 0 0 7 (71775497581668) true).map Grid.toRows)
private def box27477_8_gram15_right : Option (Grid 12) := box27477_8_gram15_rightRows.map Grid.ofRows
private theorem box27477_8_gram15_right_eq : splitChild? row27477Orientation.signs box27477_8_gram15_run0 0 0 0 7 (71775497581668) true = box27477_8_gram15_right := by decide +kernel

private def box27477_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram15_left.bind (run row27477Orientation.signs 32 0x97609730762073203210709690766072706276407620609497649064405160219670213032106174976460725071506121707640213076206094617440719670327076207310))).map Grid.toRows)
private def box27477_8_gram16_run0 : Option (Grid 12) := box27477_8_gram16_run0Rows.map Grid.ofRows
private theorem box27477_8_gram16_run0_eq : (box27477_8_gram15_left.bind (run row27477Orientation.signs 32 0x97609730762073203210709690766072706276407620609497649064405160219670213032106174976460725071506121707640213076206094617440719670327076207310)) = box27477_8_gram16_run0 := by decide +kernel

private def box27477_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram16_run0.bind (run row27477Orientation.signs 3 0x976097307620))).map Grid.toRows)
private def box27477_8_gram16_run32 : Option (Grid 12) := box27477_8_gram16_run32Rows.map Grid.ofRows
private theorem box27477_8_gram16_run32_eq : (box27477_8_gram16_run0.bind (run row27477Orientation.signs 3 0x976097307620)) = box27477_8_gram16_run32 := by decide +kernel

private theorem box27477_8_gram16_run : box27477_8_gram15_left.bind (run row27477Orientation.signs 35 0x97609730762073203210709690766072706276407620609497649064405160219670213032106174976460725071506121707640213076206094617440719670327076207310) = box27477_8_gram16_run32 :=
  run_from_eq row27477Orientation.signs 32 3 0x97609730762073203210709690766072706276407620609497649064405160219670213032106174976460725071506121707640213076206094617440719670327076207310 box27477_8_gram16_run0_eq (box27477_8_gram16_run32_eq)

def box27477_8_gram16 : Tree 12 := .close 35 0x97609730762073203210709690766072706276407620609497649064405160219670213032106174976460725071506121707640213076206094617440719670327076207310
private theorem box27477_8_gram16_checked : box27477_8_gram16.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box27477_8_gram16_run (by decide +kernel)

private def box27477_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram15_right.bind (run row27477Orientation.signs 7 0x7096976496726072927076407620))).map Grid.toRows)
private def box27477_8_gram17_run0 : Option (Grid 12) := box27477_8_gram17_run0Rows.map Grid.ofRows
private theorem box27477_8_gram17_run0_eq : (box27477_8_gram15_right.bind (run row27477Orientation.signs 7 0x7096976496726072927076407620)) = box27477_8_gram17_run0 := by decide +kernel

private theorem box27477_8_gram17_run : box27477_8_gram15_right.bind (run row27477Orientation.signs 7 0x7096976496726072927076407620) = box27477_8_gram17_run0 :=
  box27477_8_gram17_run0_eq

def box27477_8_gram17 : Tree 12 := .close 7 0x7096976496726072927076407620
private theorem box27477_8_gram17_checked : box27477_8_gram17.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27477_8_gram17_run (by decide +kernel)

def box27477_8_gram15 : Tree 12 := .split 6 0x925395409264954142655471 0 7 (71775497581668) box27477_8_gram16 box27477_8_gram17
private theorem box27477_8_gram15_checked : box27477_8_gram15.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box27477_8_gram15_run box27477_8_gram15_left_eq box27477_8_gram15_right_eq box27477_8_gram16_checked box27477_8_gram17_checked

private def box27477_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram14_right.bind (run row27477Orientation.signs 12 0x706276416120609440515071546150616094617454717651))).map Grid.toRows)
private def box27477_8_gram18_run0 : Option (Grid 12) := box27477_8_gram18_run0Rows.map Grid.ofRows
private theorem box27477_8_gram18_run0_eq : (box27477_8_gram14_right.bind (run row27477Orientation.signs 12 0x706276416120609440515071546150616094617454717651)) = box27477_8_gram18_run0 := by decide +kernel

private theorem box27477_8_gram18_run : box27477_8_gram14_right.bind (run row27477Orientation.signs 12 0x706276416120609440515071546150616094617454717651) = box27477_8_gram18_run0 :=
  box27477_8_gram18_run0_eq

def box27477_8_gram18 : Tree 12 := .close 12 0x706276416120609440515071546150616094617454717651
private theorem box27477_8_gram18_checked : box27477_8_gram18.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box27477_8_gram18_run (by decide +kernel)

def box27477_8_gram14 : Tree 12 := .split 6 0x967060727640609496707640 1 7 (-95481061764932) box27477_8_gram15 box27477_8_gram18
private theorem box27477_8_gram14_checked : box27477_8_gram14.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box27477_8_gram14_run box27477_8_gram14_left_eq box27477_8_gram14_right_eq box27477_8_gram15_checked box27477_8_gram18_checked

def box27477_8_gram12 : Tree 12 := .split 0 0x0 0 7 (55260676520476) box27477_8_gram13 box27477_8_gram14
private theorem box27477_8_gram12_checked : box27477_8_gram12.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box27477_8_gram12_run box27477_8_gram12_left_eq box27477_8_gram12_right_eq box27477_8_gram13_checked box27477_8_gram14_checked

private def box27477_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram11_right.bind (run row27477Orientation.signs 2 0x60545471))).map Grid.toRows)
private def box27477_8_gram19_run0 : Option (Grid 12) := box27477_8_gram19_run0Rows.map Grid.ofRows
private theorem box27477_8_gram19_run0_eq : (box27477_8_gram11_right.bind (run row27477Orientation.signs 2 0x60545471)) = box27477_8_gram19_run0 := by decide +kernel

private theorem box27477_8_gram19_run : box27477_8_gram11_right.bind (run row27477Orientation.signs 2 0x60545471) = box27477_8_gram19_run0 :=
  box27477_8_gram19_run0_eq

def box27477_8_gram19 : Tree 12 := .close 2 0x60545471
private theorem box27477_8_gram19_checked : box27477_8_gram19.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box27477_8_gram19_run (by decide +kernel)

def box27477_8_gram11 : Tree 12 := .split 0 0x0 1 7 (-74606196075352) box27477_8_gram12 box27477_8_gram19
private theorem box27477_8_gram11_checked : box27477_8_gram11.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box27477_8_gram11_run box27477_8_gram11_left_eq box27477_8_gram11_right_eq box27477_8_gram12_checked box27477_8_gram19_checked

private def box27477_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27477_8_gram10_right.bind (run row27477Orientation.signs 5 0x97607620607270627640))).map Grid.toRows)
private def box27477_8_gram20_run0 : Option (Grid 12) := box27477_8_gram20_run0Rows.map Grid.ofRows
private theorem box27477_8_gram20_run0_eq : (box27477_8_gram10_right.bind (run row27477Orientation.signs 5 0x97607620607270627640)) = box27477_8_gram20_run0 := by decide +kernel

private theorem box27477_8_gram20_run : box27477_8_gram10_right.bind (run row27477Orientation.signs 5 0x97607620607270627640) = box27477_8_gram20_run0 :=
  box27477_8_gram20_run0_eq

def box27477_8_gram20 : Tree 12 := .close 5 0x97607620607270627640
private theorem box27477_8_gram20_checked : box27477_8_gram20.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27477_8_gram20_run (by decide +kernel)

def box27477_8_gram10 : Tree 12 := .split 4 0x6094917496717651 0 7 (88290318642861) box27477_8_gram11 box27477_8_gram20
private theorem box27477_8_gram10_checked : box27477_8_gram10.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27477_8_gram10_run box27477_8_gram10_left_eq box27477_8_gram10_right_eq box27477_8_gram11_checked box27477_8_gram20_checked

def box27477_8_gram0 : Tree 12 := .split 9 0x321021656521602150212165652121656521 1 7 (-116355927454512) box27477_8_gram1 box27477_8_gram10
private theorem box27477_8_gram0_checked : box27477_8_gram0.checkToFrom row27477Orientation.signs (fun _ => false) box27477_8_start = true :=
  Tree.checkToFrom_split_eq box27477_8_gram0_run box27477_8_gram0_left_eq box27477_8_gram0_right_eq box27477_8_gram1_checked box27477_8_gram10_checked

def box27477_8 : CoherenceTree 12 := .box box27477_8_gram0

theorem box27477_8_checked : box27477_8.withAngles row27477Pattern row27477Orientation.signs row27477Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27477Pattern) (s := row27477Orientation.signs) (cuts := row27477Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27477_8_gram0)
    box27477_8_start_eq box27477_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
