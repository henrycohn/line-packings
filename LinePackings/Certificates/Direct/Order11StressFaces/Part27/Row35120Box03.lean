module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part27.Row35120Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35120 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35120_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35120Pattern row35120Cuts (195507329128337, 195937194194333)))).map Grid.toRows)
private def box35120_3_start : Option (Grid 11) := box35120_3_startRows.map Grid.ofRows
private theorem box35120_3_start_eq : (some (angleStart row35120Pattern row35120Cuts (195507329128337, 195937194194333))) = box35120_3_start := by decide +kernel

private def box35120_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_start.bind (run row35120Orientation.signs 8 0x6320321063856185958391835481803150312130))).map Grid.toRows)
private def box35120_3_gram0_run0 : Option (Grid 11) := box35120_3_gram0_run0Rows.map Grid.ofRows
private theorem box35120_3_gram0_run0_eq : (box35120_3_start.bind (run row35120Orientation.signs 8 0x6320321063856185958391835481803150312130)) = box35120_3_gram0_run0 := by decide +kernel

private def box35120_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram0_run0.bind (run row35120Orientation.signs 2 0x63203210))).map Grid.toRows)
private def box35120_3_gram0_run8 : Option (Grid 11) := box35120_3_gram0_run8Rows.map Grid.ofRows
private theorem box35120_3_gram0_run8_eq : (box35120_3_gram0_run0.bind (run row35120Orientation.signs 2 0x63203210)) = box35120_3_gram0_run8 := by decide +kernel

private theorem box35120_3_gram0_run : box35120_3_start.bind (run row35120Orientation.signs 10 0x6320321063856185958391835481803150312130) = box35120_3_gram0_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x6320321063856185958391835481803150312130 box35120_3_gram0_run0_eq (box35120_3_gram0_run8_eq)

private def box35120_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram0_run8 0 0 0 7 (93026894887998) false).map Grid.toRows)
private def box35120_3_gram0_left : Option (Grid 11) := box35120_3_gram0_leftRows.map Grid.ofRows
private theorem box35120_3_gram0_left_eq : splitChild? row35120Orientation.signs box35120_3_gram0_run8 0 0 0 7 (93026894887998) false = box35120_3_gram0_left := by decide +kernel

private def box35120_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram0_run8 0 0 0 7 (93026894887998) true).map Grid.toRows)
private def box35120_3_gram0_right : Option (Grid 11) := box35120_3_gram0_rightRows.map Grid.ofRows
private theorem box35120_3_gram0_right_eq : splitChild? row35120Orientation.signs box35120_3_gram0_run8 0 0 0 7 (93026894887998) true = box35120_3_gram0_right := by decide +kernel

private def box35120_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram0_left.bind (run row35120Orientation.signs 4 0x7184847084909470))).map Grid.toRows)
private def box35120_3_gram1_run0 : Option (Grid 11) := box35120_3_gram1_run0Rows.map Grid.ofRows
private theorem box35120_3_gram1_run0_eq : (box35120_3_gram0_left.bind (run row35120Orientation.signs 4 0x7184847084909470)) = box35120_3_gram1_run0 := by decide +kernel

private theorem box35120_3_gram1_run : box35120_3_gram0_left.bind (run row35120Orientation.signs 4 0x7184847084909470) = box35120_3_gram1_run0 :=
  box35120_3_gram1_run0_eq

private def box35120_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram1_run0 0 0 3 7 (89724385774174) false).map Grid.toRows)
private def box35120_3_gram1_left : Option (Grid 11) := box35120_3_gram1_leftRows.map Grid.ofRows
private theorem box35120_3_gram1_left_eq : splitChild? row35120Orientation.signs box35120_3_gram1_run0 0 0 3 7 (89724385774174) false = box35120_3_gram1_left := by decide +kernel

private def box35120_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram1_run0 0 0 3 7 (89724385774174) true).map Grid.toRows)
private def box35120_3_gram1_right : Option (Grid 11) := box35120_3_gram1_rightRows.map Grid.ofRows
private theorem box35120_3_gram1_right_eq : splitChild? row35120Orientation.signs box35120_3_gram1_run0 0 0 3 7 (89724385774174) true = box35120_3_gram1_right := by decide +kernel

private def box35120_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram1_left.bind (run row35120Orientation.signs 3 0x765375817130))).map Grid.toRows)
private def box35120_3_gram2_run0 : Option (Grid 11) := box35120_3_gram2_run0Rows.map Grid.ofRows
private theorem box35120_3_gram2_run0_eq : (box35120_3_gram1_left.bind (run row35120Orientation.signs 3 0x765375817130)) = box35120_3_gram2_run0 := by decide +kernel

private theorem box35120_3_gram2_run : box35120_3_gram1_left.bind (run row35120Orientation.signs 3 0x765375817130) = box35120_3_gram2_run0 :=
  box35120_3_gram2_run0_eq

private def box35120_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram2_run0 0 0 0 7 (41571745234831) false).map Grid.toRows)
private def box35120_3_gram2_left : Option (Grid 11) := box35120_3_gram2_leftRows.map Grid.ofRows
private theorem box35120_3_gram2_left_eq : splitChild? row35120Orientation.signs box35120_3_gram2_run0 0 0 0 7 (41571745234831) false = box35120_3_gram2_left := by decide +kernel

private def box35120_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram2_run0 0 0 0 7 (41571745234831) true).map Grid.toRows)
private def box35120_3_gram2_right : Option (Grid 11) := box35120_3_gram2_rightRows.map Grid.ofRows
private theorem box35120_3_gram2_right_eq : splitChild? row35120Orientation.signs box35120_3_gram2_run0 0 0 0 7 (41571745234831) true = box35120_3_gram2_right := by decide +kernel

private def box35120_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram2_left.bind (run row35120Orientation.signs 8 0xa0646072a062a2818251647076402130321064a9a0946074765370514051a0319670637021306320731064a96097a394a1947184507476537581847154719670947043703270917071307310))).map Grid.toRows)
private def box35120_3_gram3_run0 : Option (Grid 11) := box35120_3_gram3_run0Rows.map Grid.ofRows
private theorem box35120_3_gram3_run0_eq : (box35120_3_gram2_left.bind (run row35120Orientation.signs 8 0xa0646072a062a2818251647076402130321064a9a0946074765370514051a0319670637021306320731064a96097a394a1947184507476537581847154719670947043703270917071307310)) = box35120_3_gram3_run0 := by decide +kernel

private def box35120_3_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram3_run0.bind (run row35120Orientation.signs 8 0xa0646072a062a2818251647076402130321064a9a0946074765370514051a0319670637021306320731064a96097a394a19471845074765375818471))).map Grid.toRows)
private def box35120_3_gram3_run8 : Option (Grid 11) := box35120_3_gram3_run8Rows.map Grid.ofRows
private theorem box35120_3_gram3_run8_eq : (box35120_3_gram3_run0.bind (run row35120Orientation.signs 8 0xa0646072a062a2818251647076402130321064a9a0946074765370514051a0319670637021306320731064a96097a394a19471845074765375818471)) = box35120_3_gram3_run8 := by decide +kernel

private def box35120_3_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram3_run8.bind (run row35120Orientation.signs 8 0xa0646072a062a2818251647076402130321064a9a0946074765370514051a0319670637021306320731064a9))).map Grid.toRows)
private def box35120_3_gram3_run16 : Option (Grid 11) := box35120_3_gram3_run16Rows.map Grid.ofRows
private theorem box35120_3_gram3_run16_eq : (box35120_3_gram3_run8.bind (run row35120Orientation.signs 8 0xa0646072a062a2818251647076402130321064a9a0946074765370514051a0319670637021306320731064a9)) = box35120_3_gram3_run16 := by decide +kernel

private def box35120_3_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram3_run16.bind (run row35120Orientation.signs 8 0xa0646072a062a2818251647076402130321064a9a094607476537051))).map Grid.toRows)
private def box35120_3_gram3_run24 : Option (Grid 11) := box35120_3_gram3_run24Rows.map Grid.ofRows
private theorem box35120_3_gram3_run24_eq : (box35120_3_gram3_run16.bind (run row35120Orientation.signs 8 0xa0646072a062a2818251647076402130321064a9a094607476537051)) = box35120_3_gram3_run24 := by decide +kernel

private def box35120_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram3_run24.bind (run row35120Orientation.signs 6 0xa0646072a062a28182516470))).map Grid.toRows)
private def box35120_3_gram3_run32 : Option (Grid 11) := box35120_3_gram3_run32Rows.map Grid.ofRows
private theorem box35120_3_gram3_run32_eq : (box35120_3_gram3_run24.bind (run row35120Orientation.signs 6 0xa0646072a062a28182516470)) = box35120_3_gram3_run32 := by decide +kernel

private theorem box35120_3_gram3_run : box35120_3_gram2_left.bind (run row35120Orientation.signs 38 0xa0646072a062a2818251647076402130321064a9a0946074765370514051a0319670637021306320731064a96097a394a1947184507476537581847154719670947043703270917071307310) = box35120_3_gram3_run32 :=
  run_from_eq row35120Orientation.signs 8 30 0xa0646072a062a2818251647076402130321064a9a0946074765370514051a0319670637021306320731064a96097a394a1947184507476537581847154719670947043703270917071307310 box35120_3_gram3_run0_eq (run_from_eq row35120Orientation.signs 8 22 0xa0646072a062a2818251647076402130321064a9a0946074765370514051a0319670637021306320731064a96097a394a19471845074765375818471 box35120_3_gram3_run8_eq (run_from_eq row35120Orientation.signs 8 14 0xa0646072a062a2818251647076402130321064a9a0946074765370514051a0319670637021306320731064a9 box35120_3_gram3_run16_eq (run_from_eq row35120Orientation.signs 8 6 0xa0646072a062a2818251647076402130321064a9a094607476537051 box35120_3_gram3_run24_eq (box35120_3_gram3_run32_eq))))

def box35120_3_gram3 : Tree 11 := .close 38 0xa0646072a062a2818251647076402130321064a9a0946074765370514051a0319670637021306320731064a96097a394a1947184507476537581847154719670947043703270917071307310
private theorem box35120_3_gram3_checked : box35120_3_gram3.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram3_run (by decide +kernel)

private def box35120_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram2_right.bind (run row35120Orientation.signs 8 0x64a996706097765375816320947032707130))).map Grid.toRows)
private def box35120_3_gram4_run0 : Option (Grid 11) := box35120_3_gram4_run0Rows.map Grid.ofRows
private theorem box35120_3_gram4_run0_eq : (box35120_3_gram2_right.bind (run row35120Orientation.signs 8 0x64a996706097765375816320947032707130)) = box35120_3_gram4_run0 := by decide +kernel

private def box35120_3_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram4_run0.bind (run row35120Orientation.signs 1 0x64a9))).map Grid.toRows)
private def box35120_3_gram4_run8 : Option (Grid 11) := box35120_3_gram4_run8Rows.map Grid.ofRows
private theorem box35120_3_gram4_run8_eq : (box35120_3_gram4_run0.bind (run row35120Orientation.signs 1 0x64a9)) = box35120_3_gram4_run8 := by decide +kernel

private theorem box35120_3_gram4_run : box35120_3_gram2_right.bind (run row35120Orientation.signs 9 0x64a996706097765375816320947032707130) = box35120_3_gram4_run8 :=
  run_from_eq row35120Orientation.signs 8 1 0x64a996706097765375816320947032707130 box35120_3_gram4_run0_eq (box35120_3_gram4_run8_eq)

private def box35120_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram4_run8 0 0 3 7 (43256416603982) false).map Grid.toRows)
private def box35120_3_gram4_left : Option (Grid 11) := box35120_3_gram4_leftRows.map Grid.ofRows
private theorem box35120_3_gram4_left_eq : splitChild? row35120Orientation.signs box35120_3_gram4_run8 0 0 3 7 (43256416603982) false = box35120_3_gram4_left := by decide +kernel

private def box35120_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram4_run8 0 0 3 7 (43256416603982) true).map Grid.toRows)
private def box35120_3_gram4_right : Option (Grid 11) := box35120_3_gram4_rightRows.map Grid.ofRows
private theorem box35120_3_gram4_right_eq : splitChild? row35120Orientation.signs box35120_3_gram4_run8 0 0 3 7 (43256416603982) true = box35120_3_gram4_right := by decide +kernel

private def box35120_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram4_left.bind (run row35120Orientation.signs 8 0x409794a6907696a476539670647063706097907376536372758132707130))).map Grid.toRows)
private def box35120_3_gram5_run0 : Option (Grid 11) := box35120_3_gram5_run0Rows.map Grid.ofRows
private theorem box35120_3_gram5_run0_eq : (box35120_3_gram4_left.bind (run row35120Orientation.signs 8 0x409794a6907696a476539670647063706097907376536372758132707130)) = box35120_3_gram5_run0 := by decide +kernel

private def box35120_3_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram5_run0.bind (run row35120Orientation.signs 7 0x409794a6907696a4765396706470))).map Grid.toRows)
private def box35120_3_gram5_run8 : Option (Grid 11) := box35120_3_gram5_run8Rows.map Grid.ofRows
private theorem box35120_3_gram5_run8_eq : (box35120_3_gram5_run0.bind (run row35120Orientation.signs 7 0x409794a6907696a4765396706470)) = box35120_3_gram5_run8 := by decide +kernel

private theorem box35120_3_gram5_run : box35120_3_gram4_left.bind (run row35120Orientation.signs 15 0x409794a6907696a476539670647063706097907376536372758132707130) = box35120_3_gram5_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x409794a6907696a476539670647063706097907376536372758132707130 box35120_3_gram5_run0_eq (box35120_3_gram5_run8_eq)

def box35120_3_gram5 : Tree 11 := .close 15 0x409794a6907696a476539670647063706097907376536372758132707130
private theorem box35120_3_gram5_checked : box35120_3_gram5.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram5_run (by decide +kernel)

private def box35120_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram4_right.bind (run row35120Orientation.signs 8 0x409794a696a440819670947084706470762060979783907380737653637275817130))).map Grid.toRows)
private def box35120_3_gram6_run0 : Option (Grid 11) := box35120_3_gram6_run0Rows.map Grid.ofRows
private theorem box35120_3_gram6_run0_eq : (box35120_3_gram4_right.bind (run row35120Orientation.signs 8 0x409794a696a440819670947084706470762060979783907380737653637275817130)) = box35120_3_gram6_run0 := by decide +kernel

private def box35120_3_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram6_run0.bind (run row35120Orientation.signs 8 0x409794a696a4408196709470847064707620))).map Grid.toRows)
private def box35120_3_gram6_run8 : Option (Grid 11) := box35120_3_gram6_run8Rows.map Grid.ofRows
private theorem box35120_3_gram6_run8_eq : (box35120_3_gram6_run0.bind (run row35120Orientation.signs 8 0x409794a696a4408196709470847064707620)) = box35120_3_gram6_run8 := by decide +kernel

private def box35120_3_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram6_run8.bind (run row35120Orientation.signs 1 0x4097))).map Grid.toRows)
private def box35120_3_gram6_run16 : Option (Grid 11) := box35120_3_gram6_run16Rows.map Grid.ofRows
private theorem box35120_3_gram6_run16_eq : (box35120_3_gram6_run8.bind (run row35120Orientation.signs 1 0x4097)) = box35120_3_gram6_run16 := by decide +kernel

private theorem box35120_3_gram6_run : box35120_3_gram4_right.bind (run row35120Orientation.signs 17 0x409794a696a440819670947084706470762060979783907380737653637275817130) = box35120_3_gram6_run16 :=
  run_from_eq row35120Orientation.signs 8 9 0x409794a696a440819670947084706470762060979783907380737653637275817130 box35120_3_gram6_run0_eq (run_from_eq row35120Orientation.signs 8 1 0x409794a696a4408196709470847064707620 box35120_3_gram6_run8_eq (box35120_3_gram6_run16_eq))

def box35120_3_gram6 : Tree 11 := .close 17 0x409794a696a440819670947084706470762060979783907380737653637275817130
private theorem box35120_3_gram6_checked : box35120_3_gram6.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box35120_3_gram6_run (by decide +kernel)

def box35120_3_gram4 : Tree 11 := .split 9 0x64a996706097765375816320947032707130 3 7 (43256416603982) box35120_3_gram5 box35120_3_gram6
private theorem box35120_3_gram4_checked : box35120_3_gram4.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram4_run box35120_3_gram4_left_eq box35120_3_gram4_right_eq box35120_3_gram5_checked box35120_3_gram6_checked

def box35120_3_gram2 : Tree 11 := .split 3 0x765375817130 0 7 (41571745234831) box35120_3_gram3 box35120_3_gram4
private theorem box35120_3_gram2_checked : box35120_3_gram2.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box35120_3_gram2_run box35120_3_gram2_left_eq box35120_3_gram2_right_eq box35120_3_gram3_checked box35120_3_gram4_checked

private def box35120_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram1_right.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a1949283827376537581428140819180718094708470327021307320632032108273807370324081632160218470327021307320321071938073703221307320321021303270))).map Grid.toRows)
private def box35120_3_gram7_run0 : Option (Grid 11) := box35120_3_gram7_run0Rows.map Grid.ofRows
private theorem box35120_3_gram7_run0_eq : (box35120_3_gram1_right.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a1949283827376537581428140819180718094708470327021307320632032108273807370324081632160218470327021307320321071938073703221307320321021303270)) = box35120_3_gram7_run0 := by decide +kernel

private def box35120_3_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram7_run0.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a19492838273765375814281408191807180947084703270213073206320321082738073703240816321602184703270213073203210))).map Grid.toRows)
private def box35120_3_gram7_run8 : Option (Grid 11) := box35120_3_gram7_run8Rows.map Grid.ofRows
private theorem box35120_3_gram7_run8_eq : (box35120_3_gram7_run0.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a19492838273765375814281408191807180947084703270213073206320321082738073703240816321602184703270213073203210)) = box35120_3_gram7_run8 := by decide +kernel

private def box35120_3_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram7_run8.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a194928382737653758142814081918071809470847032702130732063203210827380737032))).map Grid.toRows)
private def box35120_3_gram7_run16 : Option (Grid 11) := box35120_3_gram7_run16Rows.map Grid.ofRows
private theorem box35120_3_gram7_run16_eq : (box35120_3_gram7_run8.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a194928382737653758142814081918071809470847032702130732063203210827380737032)) = box35120_3_gram7_run16 := by decide +kernel

private def box35120_3_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram7_run16.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a1949283827376537581428140819180718094708470))).map Grid.toRows)
private def box35120_3_gram7_run24 : Option (Grid 11) := box35120_3_gram7_run24Rows.map Grid.ofRows
private theorem box35120_3_gram7_run24_eq : (box35120_3_gram7_run16.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a1949283827376537581428140819180718094708470)) = box35120_3_gram7_run24 := by decide +kernel

private def box35120_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram7_run24.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a19492838273))).map Grid.toRows)
private def box35120_3_gram7_run32 : Option (Grid 11) := box35120_3_gram7_run32Rows.map Grid.ofRows
private theorem box35120_3_gram7_run32_eq : (box35120_3_gram7_run24.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a19492838273)) = box35120_3_gram7_run32 := by decide +kernel

private def box35120_3_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram7_run32.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a821967094708470))).map Grid.toRows)
private def box35120_3_gram7_run40 : Option (Grid 11) := box35120_3_gram7_run40Rows.map Grid.ofRows
private theorem box35120_3_gram7_run40_eq : (box35120_3_gram7_run32.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a821967094708470)) = box35120_3_gram7_run40 := by decide +kernel

private def box35120_3_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram7_run40.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a1948073))).map Grid.toRows)
private def box35120_3_gram7_run48 : Option (Grid 11) := box35120_3_gram7_run48Rows.map Grid.ofRows
private theorem box35120_3_gram7_run48_eq : (box35120_3_gram7_run40.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a1948073)) = box35120_3_gram7_run48 := by decide +kernel

private def box35120_3_gram7_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram7_run48.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a790))).map Grid.toRows)
private def box35120_3_gram7_run56 : Option (Grid 11) := box35120_3_gram7_run56Rows.map Grid.ofRows
private theorem box35120_3_gram7_run56_eq : (box35120_3_gram7_run48.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a790)) = box35120_3_gram7_run56 := by decide +kernel

private def box35120_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram7_run56.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a2748073))).map Grid.toRows)
private def box35120_3_gram7_run64 : Option (Grid 11) := box35120_3_gram7_run64Rows.map Grid.ofRows
private theorem box35120_3_gram7_run64_eq : (box35120_3_gram7_run56.bind (run row35120Orientation.signs 8 0xa0747092a0624081a7908470609792a6a094a2748073)) = box35120_3_gram7_run64 := by decide +kernel

private def box35120_3_gram7_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram7_run64.bind (run row35120Orientation.signs 3 0xa0747092a062))).map Grid.toRows)
private def box35120_3_gram7_run72 : Option (Grid 11) := box35120_3_gram7_run72Rows.map Grid.ofRows
private theorem box35120_3_gram7_run72_eq : (box35120_3_gram7_run64.bind (run row35120Orientation.signs 3 0xa0747092a062)) = box35120_3_gram7_run72 := by decide +kernel

private theorem box35120_3_gram7_run : box35120_3_gram1_right.bind (run row35120Orientation.signs 75 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a1949283827376537581428140819180718094708470327021307320632032108273807370324081632160218470327021307320321071938073703221307320321021303270) = box35120_3_gram7_run72 :=
  run_from_eq row35120Orientation.signs 8 67 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a1949283827376537581428140819180718094708470327021307320632032108273807370324081632160218470327021307320321071938073703221307320321021303270 box35120_3_gram7_run0_eq (run_from_eq row35120Orientation.signs 8 59 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a19492838273765375814281408191807180947084703270213073206320321082738073703240816321602184703270213073203210 box35120_3_gram7_run8_eq (run_from_eq row35120Orientation.signs 8 51 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a194928382737653758142814081918071809470847032702130732063203210827380737032 box35120_3_gram7_run16_eq (run_from_eq row35120Orientation.signs 8 43 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a1949283827376537581428140819180718094708470 box35120_3_gram7_run24_eq (run_from_eq row35120Orientation.signs 8 35 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a19492838273 box35120_3_gram7_run32_eq (run_from_eq row35120Orientation.signs 8 27 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a821967094708470 box35120_3_gram7_run40_eq (run_from_eq row35120Orientation.signs 8 19 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a1948073 box35120_3_gram7_run48_eq (run_from_eq row35120Orientation.signs 8 11 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a790 box35120_3_gram7_run56_eq (run_from_eq row35120Orientation.signs 8 3 0xa0747092a0624081a7908470609792a6a094a2748073 box35120_3_gram7_run64_eq (box35120_3_gram7_run72_eq)))))))))

def box35120_3_gram7 : Tree 11 := .close 75 0xa0747092a0624081a7908470609792a6a094a27480737653a06270327581a2814081a031a7907180732063203210a3986097a19480737653a062a281a041a82196709470847021307320632032106097a1949283827376537581428140819180718094708470327021307320632032108273807370324081632160218470327021307320321071938073703221307320321021303270
private theorem box35120_3_gram7_checked : box35120_3_gram7.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box35120_3_gram7_run (by decide +kernel)

def box35120_3_gram1 : Tree 11 := .split 4 0x7184847084909470 3 7 (89724385774174) box35120_3_gram2 box35120_3_gram7
private theorem box35120_3_gram1_checked : box35120_3_gram1.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box35120_3_gram1_run box35120_3_gram1_left_eq box35120_3_gram1_right_eq box35120_3_gram2_checked box35120_3_gram7_checked

private def box35120_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram0_right.bind (run row35120Orientation.signs 1 0x6072))).map Grid.toRows)
private def box35120_3_gram8_run0 : Option (Grid 11) := box35120_3_gram8_run0Rows.map Grid.ofRows
private theorem box35120_3_gram8_run0_eq : (box35120_3_gram0_right.bind (run row35120Orientation.signs 1 0x6072)) = box35120_3_gram8_run0 := by decide +kernel

private theorem box35120_3_gram8_run : box35120_3_gram0_right.bind (run row35120Orientation.signs 1 0x6072) = box35120_3_gram8_run0 :=
  box35120_3_gram8_run0_eq

private def box35120_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram8_run0 0 0 3 7 (96362820814061) false).map Grid.toRows)
private def box35120_3_gram8_left : Option (Grid 11) := box35120_3_gram8_leftRows.map Grid.ofRows
private theorem box35120_3_gram8_left_eq : splitChild? row35120Orientation.signs box35120_3_gram8_run0 0 0 3 7 (96362820814061) false = box35120_3_gram8_left := by decide +kernel

private def box35120_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram8_run0 0 0 3 7 (96362820814061) true).map Grid.toRows)
private def box35120_3_gram8_right : Option (Grid 11) := box35120_3_gram8_rightRows.map Grid.ofRows
private theorem box35120_3_gram8_right_eq : splitChild? row35120Orientation.signs box35120_3_gram8_run0 0 0 3 7 (96362820814061) true = box35120_3_gram8_right := by decide +kernel

private def box35120_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram8_left.bind (run row35120Orientation.signs 1 0x7583))).map Grid.toRows)
private def box35120_3_gram9_run0 : Option (Grid 11) := box35120_3_gram9_run0Rows.map Grid.ofRows
private theorem box35120_3_gram9_run0_eq : (box35120_3_gram8_left.bind (run row35120Orientation.signs 1 0x7583)) = box35120_3_gram9_run0 := by decide +kernel

private theorem box35120_3_gram9_run : box35120_3_gram8_left.bind (run row35120Orientation.signs 1 0x7583) = box35120_3_gram9_run0 :=
  box35120_3_gram9_run0_eq

private def box35120_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram9_run0 0 0 0 7 (144482044541165) false).map Grid.toRows)
private def box35120_3_gram9_left : Option (Grid 11) := box35120_3_gram9_leftRows.map Grid.ofRows
private theorem box35120_3_gram9_left_eq : splitChild? row35120Orientation.signs box35120_3_gram9_run0 0 0 0 7 (144482044541165) false = box35120_3_gram9_left := by decide +kernel

private def box35120_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram9_run0 0 0 0 7 (144482044541165) true).map Grid.toRows)
private def box35120_3_gram9_right : Option (Grid 11) := box35120_3_gram9_rightRows.map Grid.ofRows
private theorem box35120_3_gram9_right_eq : splitChild? row35120Orientation.signs box35120_3_gram9_run0 0 0 0 7 (144482044541165) true = box35120_3_gram9_right := by decide +kernel

private def box35120_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram9_left.bind (run row35120Orientation.signs 3 0x928382703270))).map Grid.toRows)
private def box35120_3_gram10_run0 : Option (Grid 11) := box35120_3_gram10_run0Rows.map Grid.ofRows
private theorem box35120_3_gram10_run0_eq : (box35120_3_gram9_left.bind (run row35120Orientation.signs 3 0x928382703270)) = box35120_3_gram10_run0 := by decide +kernel

private theorem box35120_3_gram10_run : box35120_3_gram9_left.bind (run row35120Orientation.signs 3 0x928382703270) = box35120_3_gram10_run0 :=
  box35120_3_gram10_run0_eq

private def box35120_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram10_run0 0 0 3 7 (46575634123925) false).map Grid.toRows)
private def box35120_3_gram10_left : Option (Grid 11) := box35120_3_gram10_leftRows.map Grid.ofRows
private theorem box35120_3_gram10_left_eq : splitChild? row35120Orientation.signs box35120_3_gram10_run0 0 0 3 7 (46575634123925) false = box35120_3_gram10_left := by decide +kernel

private def box35120_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram10_run0 0 0 3 7 (46575634123925) true).map Grid.toRows)
private def box35120_3_gram10_right : Option (Grid 11) := box35120_3_gram10_rightRows.map Grid.ofRows
private theorem box35120_3_gram10_right_eq : splitChild? row35120Orientation.signs box35120_3_gram10_run0 0 0 3 7 (46575634123925) true = box35120_3_gram10_right := by decide +kernel

private def box35120_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram10_left.bind (run row35120Orientation.signs 8 0x92a6a253a59696709270327076206097528776857583908395738073))).map Grid.toRows)
private def box35120_3_gram11_run0 : Option (Grid 11) := box35120_3_gram11_run0Rows.map Grid.ofRows
private theorem box35120_3_gram11_run0_eq : (box35120_3_gram10_left.bind (run row35120Orientation.signs 8 0x92a6a253a59696709270327076206097528776857583908395738073)) = box35120_3_gram11_run0 := by decide +kernel

private def box35120_3_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram11_run0.bind (run row35120Orientation.signs 6 0x92a6a253a596967092703270))).map Grid.toRows)
private def box35120_3_gram11_run8 : Option (Grid 11) := box35120_3_gram11_run8Rows.map Grid.ofRows
private theorem box35120_3_gram11_run8_eq : (box35120_3_gram11_run0.bind (run row35120Orientation.signs 6 0x92a6a253a596967092703270)) = box35120_3_gram11_run8 := by decide +kernel

private theorem box35120_3_gram11_run : box35120_3_gram10_left.bind (run row35120Orientation.signs 14 0x92a6a253a59696709270327076206097528776857583908395738073) = box35120_3_gram11_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x92a6a253a59696709270327076206097528776857583908395738073 box35120_3_gram11_run0_eq (box35120_3_gram11_run8_eq)

def box35120_3_gram11 : Tree 11 := .close 14 0x92a6a253a59696709270327076206097528776857583908395738073
private theorem box35120_3_gram11_checked : box35120_3_gram11.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram11_run (by decide +kernel)

private def box35120_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram10_right.bind (run row35120Orientation.signs 7 0x7653637297837653637275817130))).map Grid.toRows)
private def box35120_3_gram12_run0 : Option (Grid 11) := box35120_3_gram12_run0Rows.map Grid.ofRows
private theorem box35120_3_gram12_run0_eq : (box35120_3_gram10_right.bind (run row35120Orientation.signs 7 0x7653637297837653637275817130)) = box35120_3_gram12_run0 := by decide +kernel

private theorem box35120_3_gram12_run : box35120_3_gram10_right.bind (run row35120Orientation.signs 7 0x7653637297837653637275817130) = box35120_3_gram12_run0 :=
  box35120_3_gram12_run0_eq

private def box35120_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram12_run0 0 0 0 7 (118754469714581) false).map Grid.toRows)
private def box35120_3_gram12_left : Option (Grid 11) := box35120_3_gram12_leftRows.map Grid.ofRows
private theorem box35120_3_gram12_left_eq : splitChild? row35120Orientation.signs box35120_3_gram12_run0 0 0 0 7 (118754469714581) false = box35120_3_gram12_left := by decide +kernel

private def box35120_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram12_run0 0 0 0 7 (118754469714581) true).map Grid.toRows)
private def box35120_3_gram12_right : Option (Grid 11) := box35120_3_gram12_rightRows.map Grid.ofRows
private theorem box35120_3_gram12_right_eq : splitChild? row35120Orientation.signs box35120_3_gram12_run0 0 0 0 7 (118754469714581) true = box35120_3_gram12_right := by decide +kernel

private def box35120_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram12_left.bind (run row35120Orientation.signs 8 0xa074a764a793a362a0627632a281213064a9a39863973297609794a692a6a896a276a1948653967094706470637092708270762064a96097907380737653637275819670947032707130))).map Grid.toRows)
private def box35120_3_gram13_run0 : Option (Grid 11) := box35120_3_gram13_run0Rows.map Grid.ofRows
private theorem box35120_3_gram13_run0_eq : (box35120_3_gram12_left.bind (run row35120Orientation.signs 8 0xa074a764a793a362a0627632a281213064a9a39863973297609794a692a6a896a276a1948653967094706470637092708270762064a96097907380737653637275819670947032707130)) = box35120_3_gram13_run0 := by decide +kernel

private def box35120_3_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram13_run0.bind (run row35120Orientation.signs 8 0xa074a764a793a362a0627632a281213064a9a39863973297609794a692a6a896a276a1948653967094706470637092708270762064a960979073))).map Grid.toRows)
private def box35120_3_gram13_run8 : Option (Grid 11) := box35120_3_gram13_run8Rows.map Grid.ofRows
private theorem box35120_3_gram13_run8_eq : (box35120_3_gram13_run0.bind (run row35120Orientation.signs 8 0xa074a764a793a362a0627632a281213064a9a39863973297609794a692a6a896a276a1948653967094706470637092708270762064a960979073)) = box35120_3_gram13_run8 := by decide +kernel

private def box35120_3_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram13_run8.bind (run row35120Orientation.signs 8 0xa074a764a793a362a0627632a281213064a9a39863973297609794a692a6a896a276a194865396709470))).map Grid.toRows)
private def box35120_3_gram13_run16 : Option (Grid 11) := box35120_3_gram13_run16Rows.map Grid.ofRows
private theorem box35120_3_gram13_run16_eq : (box35120_3_gram13_run8.bind (run row35120Orientation.signs 8 0xa074a764a793a362a0627632a281213064a9a39863973297609794a692a6a896a276a194865396709470)) = box35120_3_gram13_run16 := by decide +kernel

private def box35120_3_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram13_run16.bind (run row35120Orientation.signs 8 0xa074a764a793a362a0627632a281213064a9a398639732976097))).map Grid.toRows)
private def box35120_3_gram13_run24 : Option (Grid 11) := box35120_3_gram13_run24Rows.map Grid.ofRows
private theorem box35120_3_gram13_run24_eq : (box35120_3_gram13_run16.bind (run row35120Orientation.signs 8 0xa074a764a793a362a0627632a281213064a9a398639732976097)) = box35120_3_gram13_run24 := by decide +kernel

private def box35120_3_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram13_run24.bind (run row35120Orientation.signs 5 0xa074a764a793a362a062))).map Grid.toRows)
private def box35120_3_gram13_run32 : Option (Grid 11) := box35120_3_gram13_run32Rows.map Grid.ofRows
private theorem box35120_3_gram13_run32_eq : (box35120_3_gram13_run24.bind (run row35120Orientation.signs 5 0xa074a764a793a362a062)) = box35120_3_gram13_run32 := by decide +kernel

private theorem box35120_3_gram13_run : box35120_3_gram12_left.bind (run row35120Orientation.signs 37 0xa074a764a793a362a0627632a281213064a9a39863973297609794a692a6a896a276a1948653967094706470637092708270762064a96097907380737653637275819670947032707130) = box35120_3_gram13_run32 :=
  run_from_eq row35120Orientation.signs 8 29 0xa074a764a793a362a0627632a281213064a9a39863973297609794a692a6a896a276a1948653967094706470637092708270762064a96097907380737653637275819670947032707130 box35120_3_gram13_run0_eq (run_from_eq row35120Orientation.signs 8 21 0xa074a764a793a362a0627632a281213064a9a39863973297609794a692a6a896a276a1948653967094706470637092708270762064a960979073 box35120_3_gram13_run8_eq (run_from_eq row35120Orientation.signs 8 13 0xa074a764a793a362a0627632a281213064a9a39863973297609794a692a6a896a276a194865396709470 box35120_3_gram13_run16_eq (run_from_eq row35120Orientation.signs 8 5 0xa074a764a793a362a0627632a281213064a9a398639732976097 box35120_3_gram13_run24_eq (box35120_3_gram13_run32_eq))))

def box35120_3_gram13 : Tree 11 := .close 37 0xa074a764a793a362a0627632a281213064a9a39863973297609794a692a6a896a276a1948653967094706470637092708270762064a96097907380737653637275819670947032707130
private theorem box35120_3_gram13_checked : box35120_3_gram13.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram13_run (by decide +kernel)

private def box35120_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram12_right.bind (run row35120Orientation.signs 8 0x92a6a27676909670927076206097765363726072758132707130))).map Grid.toRows)
private def box35120_3_gram14_run0 : Option (Grid 11) := box35120_3_gram14_run0Rows.map Grid.ofRows
private theorem box35120_3_gram14_run0_eq : (box35120_3_gram12_right.bind (run row35120Orientation.signs 8 0x92a6a27676909670927076206097765363726072758132707130)) = box35120_3_gram14_run0 := by decide +kernel

private def box35120_3_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram14_run0.bind (run row35120Orientation.signs 5 0x92a6a276769096709270))).map Grid.toRows)
private def box35120_3_gram14_run8 : Option (Grid 11) := box35120_3_gram14_run8Rows.map Grid.ofRows
private theorem box35120_3_gram14_run8_eq : (box35120_3_gram14_run0.bind (run row35120Orientation.signs 5 0x92a6a276769096709270)) = box35120_3_gram14_run8 := by decide +kernel

private theorem box35120_3_gram14_run : box35120_3_gram12_right.bind (run row35120Orientation.signs 13 0x92a6a27676909670927076206097765363726072758132707130) = box35120_3_gram14_run8 :=
  run_from_eq row35120Orientation.signs 8 5 0x92a6a27676909670927076206097765363726072758132707130 box35120_3_gram14_run0_eq (box35120_3_gram14_run8_eq)

def box35120_3_gram14 : Tree 11 := .close 13 0x92a6a27676909670927076206097765363726072758132707130
private theorem box35120_3_gram14_checked : box35120_3_gram14.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box35120_3_gram14_run (by decide +kernel)

def box35120_3_gram12 : Tree 11 := .split 7 0x7653637297837653637275817130 0 7 (118754469714581) box35120_3_gram13 box35120_3_gram14
private theorem box35120_3_gram12_checked : box35120_3_gram12.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram12_run box35120_3_gram12_left_eq box35120_3_gram12_right_eq box35120_3_gram13_checked box35120_3_gram14_checked

def box35120_3_gram10 : Tree 11 := .split 3 0x928382703270 3 7 (46575634123925) box35120_3_gram11 box35120_3_gram12
private theorem box35120_3_gram10_checked : box35120_3_gram10.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box35120_3_gram10_run box35120_3_gram10_left_eq box35120_3_gram10_right_eq box35120_3_gram11_checked box35120_3_gram12_checked

private def box35120_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram9_right.bind (run row35120Orientation.signs 5 0x60723270765373817190))).map Grid.toRows)
private def box35120_3_gram15_run0 : Option (Grid 11) := box35120_3_gram15_run0Rows.map Grid.ofRows
private theorem box35120_3_gram15_run0_eq : (box35120_3_gram9_right.bind (run row35120Orientation.signs 5 0x60723270765373817190)) = box35120_3_gram15_run0 := by decide +kernel

private theorem box35120_3_gram15_run : box35120_3_gram9_right.bind (run row35120Orientation.signs 5 0x60723270765373817190) = box35120_3_gram15_run0 :=
  box35120_3_gram15_run0_eq

private def box35120_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram15_run0 0 0 3 7 (54400823801837) false).map Grid.toRows)
private def box35120_3_gram15_left : Option (Grid 11) := box35120_3_gram15_leftRows.map Grid.ofRows
private theorem box35120_3_gram15_left_eq : splitChild? row35120Orientation.signs box35120_3_gram15_run0 0 0 3 7 (54400823801837) false = box35120_3_gram15_left := by decide +kernel

private def box35120_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram15_run0 0 0 3 7 (54400823801837) true).map Grid.toRows)
private def box35120_3_gram15_right : Option (Grid 11) := box35120_3_gram15_rightRows.map Grid.ofRows
private theorem box35120_3_gram15_right_eq : splitChild? row35120Orientation.signs box35120_3_gram15_run0 0 0 3 7 (54400823801837) true = box35120_3_gram15_right := by decide +kernel

private def box35120_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram15_left.bind (run row35120Orientation.signs 8 0x95609650609790839573807350737653607270329781739096857685758371839083957391738073865332706320))).map Grid.toRows)
private def box35120_3_gram16_run0 : Option (Grid 11) := box35120_3_gram16_run0Rows.map Grid.ofRows
private theorem box35120_3_gram16_run0_eq : (box35120_3_gram15_left.bind (run row35120Orientation.signs 8 0x95609650609790839573807350737653607270329781739096857685758371839083957391738073865332706320)) = box35120_3_gram16_run0 := by decide +kernel

private def box35120_3_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram16_run0.bind (run row35120Orientation.signs 8 0x956096506097908395738073507376536072703297817390968576857583))).map Grid.toRows)
private def box35120_3_gram16_run8 : Option (Grid 11) := box35120_3_gram16_run8Rows.map Grid.ofRows
private theorem box35120_3_gram16_run8_eq : (box35120_3_gram16_run0.bind (run row35120Orientation.signs 8 0x956096506097908395738073507376536072703297817390968576857583)) = box35120_3_gram16_run8 := by decide +kernel

private def box35120_3_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram16_run8.bind (run row35120Orientation.signs 7 0x9560965060979083957380735073))).map Grid.toRows)
private def box35120_3_gram16_run16 : Option (Grid 11) := box35120_3_gram16_run16Rows.map Grid.ofRows
private theorem box35120_3_gram16_run16_eq : (box35120_3_gram16_run8.bind (run row35120Orientation.signs 7 0x9560965060979083957380735073)) = box35120_3_gram16_run16 := by decide +kernel

private theorem box35120_3_gram16_run : box35120_3_gram15_left.bind (run row35120Orientation.signs 23 0x95609650609790839573807350737653607270329781739096857685758371839083957391738073865332706320) = box35120_3_gram16_run16 :=
  run_from_eq row35120Orientation.signs 8 15 0x95609650609790839573807350737653607270329781739096857685758371839083957391738073865332706320 box35120_3_gram16_run0_eq (run_from_eq row35120Orientation.signs 8 7 0x956096506097908395738073507376536072703297817390968576857583 box35120_3_gram16_run8_eq (box35120_3_gram16_run16_eq))

def box35120_3_gram16 : Tree 11 := .close 23 0x95609650609790839573807350737653607270329781739096857685758371839083957391738073865332706320
private theorem box35120_3_gram16_checked : box35120_3_gram16.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram16_run (by decide +kernel)

private def box35120_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram15_right.bind (run row35120Orientation.signs 8 0x765363206072765363206072978390838073765363723270))).map Grid.toRows)
private def box35120_3_gram17_run0 : Option (Grid 11) := box35120_3_gram17_run0Rows.map Grid.ofRows
private theorem box35120_3_gram17_run0_eq : (box35120_3_gram15_right.bind (run row35120Orientation.signs 8 0x765363206072765363206072978390838073765363723270)) = box35120_3_gram17_run0 := by decide +kernel

private def box35120_3_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram17_run0.bind (run row35120Orientation.signs 4 0x7653632060727653))).map Grid.toRows)
private def box35120_3_gram17_run8 : Option (Grid 11) := box35120_3_gram17_run8Rows.map Grid.ofRows
private theorem box35120_3_gram17_run8_eq : (box35120_3_gram17_run0.bind (run row35120Orientation.signs 4 0x7653632060727653)) = box35120_3_gram17_run8 := by decide +kernel

private theorem box35120_3_gram17_run : box35120_3_gram15_right.bind (run row35120Orientation.signs 12 0x765363206072765363206072978390838073765363723270) = box35120_3_gram17_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x765363206072765363206072978390838073765363723270 box35120_3_gram17_run0_eq (box35120_3_gram17_run8_eq)

private def box35120_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram17_run8 0 0 0 7 (170209619367749) false).map Grid.toRows)
private def box35120_3_gram17_left : Option (Grid 11) := box35120_3_gram17_leftRows.map Grid.ofRows
private theorem box35120_3_gram17_left_eq : splitChild? row35120Orientation.signs box35120_3_gram17_run8 0 0 0 7 (170209619367749) false = box35120_3_gram17_left := by decide +kernel

private def box35120_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram17_run8 0 0 0 7 (170209619367749) true).map Grid.toRows)
private def box35120_3_gram17_right : Option (Grid 11) := box35120_3_gram17_rightRows.map Grid.ofRows
private theorem box35120_3_gram17_right_eq : splitChild? row35120Orientation.signs box35120_3_gram17_run8 0 0 0 7 (170209619367749) true = box35120_3_gram17_right := by decide +kernel

private def box35120_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram17_left.bind (run row35120Orientation.signs 8 0x9076908380736072769073607630639760727632639886537653637296706398865376536372607296703270))).map Grid.toRows)
private def box35120_3_gram18_run0 : Option (Grid 11) := box35120_3_gram18_run0Rows.map Grid.ofRows
private theorem box35120_3_gram18_run0_eq : (box35120_3_gram17_left.bind (run row35120Orientation.signs 8 0x9076908380736072769073607630639760727632639886537653637296706398865376536372607296703270)) = box35120_3_gram18_run0 := by decide +kernel

private def box35120_3_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram18_run0.bind (run row35120Orientation.signs 8 0x90769083807360727690736076306397607276326398865376536372))).map Grid.toRows)
private def box35120_3_gram18_run8 : Option (Grid 11) := box35120_3_gram18_run8Rows.map Grid.ofRows
private theorem box35120_3_gram18_run8_eq : (box35120_3_gram18_run0.bind (run row35120Orientation.signs 8 0x90769083807360727690736076306397607276326398865376536372)) = box35120_3_gram18_run8 := by decide +kernel

private def box35120_3_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram18_run8.bind (run row35120Orientation.signs 6 0x907690838073607276907360))).map Grid.toRows)
private def box35120_3_gram18_run16 : Option (Grid 11) := box35120_3_gram18_run16Rows.map Grid.ofRows
private theorem box35120_3_gram18_run16_eq : (box35120_3_gram18_run8.bind (run row35120Orientation.signs 6 0x907690838073607276907360)) = box35120_3_gram18_run16 := by decide +kernel

private theorem box35120_3_gram18_run : box35120_3_gram17_left.bind (run row35120Orientation.signs 22 0x9076908380736072769073607630639760727632639886537653637296706398865376536372607296703270) = box35120_3_gram18_run16 :=
  run_from_eq row35120Orientation.signs 8 14 0x9076908380736072769073607630639760727632639886537653637296706398865376536372607296703270 box35120_3_gram18_run0_eq (run_from_eq row35120Orientation.signs 8 6 0x90769083807360727690736076306397607276326398865376536372 box35120_3_gram18_run8_eq (box35120_3_gram18_run16_eq))

def box35120_3_gram18 : Tree 11 := .close 22 0x9076908380736072769073607630639760727632639886537653637296706398865376536372607296703270
private theorem box35120_3_gram18_checked : box35120_3_gram18.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram17_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram18_run (by decide +kernel)

private def box35120_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram17_right.bind (run row35120Orientation.signs 8 0x63988653607296506320957376536372607275815081719096709083917380737653637271903270))).map Grid.toRows)
private def box35120_3_gram19_run0 : Option (Grid 11) := box35120_3_gram19_run0Rows.map Grid.ofRows
private theorem box35120_3_gram19_run0_eq : (box35120_3_gram17_right.bind (run row35120Orientation.signs 8 0x63988653607296506320957376536372607275815081719096709083917380737653637271903270)) = box35120_3_gram19_run0 := by decide +kernel

private def box35120_3_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram19_run0.bind (run row35120Orientation.signs 8 0x639886536072965063209573765363726072758150817190))).map Grid.toRows)
private def box35120_3_gram19_run8 : Option (Grid 11) := box35120_3_gram19_run8Rows.map Grid.ofRows
private theorem box35120_3_gram19_run8_eq : (box35120_3_gram19_run0.bind (run row35120Orientation.signs 8 0x639886536072965063209573765363726072758150817190)) = box35120_3_gram19_run8 := by decide +kernel

private def box35120_3_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram19_run8.bind (run row35120Orientation.signs 4 0x6398865360729650))).map Grid.toRows)
private def box35120_3_gram19_run16 : Option (Grid 11) := box35120_3_gram19_run16Rows.map Grid.ofRows
private theorem box35120_3_gram19_run16_eq : (box35120_3_gram19_run8.bind (run row35120Orientation.signs 4 0x6398865360729650)) = box35120_3_gram19_run16 := by decide +kernel

private theorem box35120_3_gram19_run : box35120_3_gram17_right.bind (run row35120Orientation.signs 20 0x63988653607296506320957376536372607275815081719096709083917380737653637271903270) = box35120_3_gram19_run16 :=
  run_from_eq row35120Orientation.signs 8 12 0x63988653607296506320957376536372607275815081719096709083917380737653637271903270 box35120_3_gram19_run0_eq (run_from_eq row35120Orientation.signs 8 4 0x639886536072965063209573765363726072758150817190 box35120_3_gram19_run8_eq (box35120_3_gram19_run16_eq))

private def box35120_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram19_run16 0 0 3 7 (75381822307949) false).map Grid.toRows)
private def box35120_3_gram19_left : Option (Grid 11) := box35120_3_gram19_leftRows.map Grid.ofRows
private theorem box35120_3_gram19_left_eq : splitChild? row35120Orientation.signs box35120_3_gram19_run16 0 0 3 7 (75381822307949) false = box35120_3_gram19_left := by decide +kernel

private def box35120_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram19_run16 0 0 3 7 (75381822307949) true).map Grid.toRows)
private def box35120_3_gram19_right : Option (Grid 11) := box35120_3_gram19_rightRows.map Grid.ofRows
private theorem box35120_3_gram19_right_eq : splitChild? row35120Orientation.signs box35120_3_gram19_run16 0 0 3 7 (75381822307949) true = box35120_3_gram19_right := by decide +kernel

private def box35120_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram19_left.bind (run row35120Orientation.signs 8 0x5360639760979783908380736072763232706320))).map Grid.toRows)
private def box35120_3_gram20_run0 : Option (Grid 11) := box35120_3_gram20_run0Rows.map Grid.ofRows
private theorem box35120_3_gram20_run0_eq : (box35120_3_gram19_left.bind (run row35120Orientation.signs 8 0x5360639760979783908380736072763232706320)) = box35120_3_gram20_run0 := by decide +kernel

private def box35120_3_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram20_run0.bind (run row35120Orientation.signs 2 0x53606397))).map Grid.toRows)
private def box35120_3_gram20_run8 : Option (Grid 11) := box35120_3_gram20_run8Rows.map Grid.ofRows
private theorem box35120_3_gram20_run8_eq : (box35120_3_gram20_run0.bind (run row35120Orientation.signs 2 0x53606397)) = box35120_3_gram20_run8 := by decide +kernel

private theorem box35120_3_gram20_run : box35120_3_gram19_left.bind (run row35120Orientation.signs 10 0x5360639760979783908380736072763232706320) = box35120_3_gram20_run8 :=
  run_from_eq row35120Orientation.signs 8 2 0x5360639760979783908380736072763232706320 box35120_3_gram20_run0_eq (box35120_3_gram20_run8_eq)

def box35120_3_gram20 : Tree 11 := .close 10 0x5360639760979783908380736072763232706320
private theorem box35120_3_gram20_checked : box35120_3_gram20.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram20_run (by decide +kernel)

private def box35120_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram19_right.bind (run row35120Orientation.signs 8 0x70626097763263988653637296509783908395738073765363723270))).map Grid.toRows)
private def box35120_3_gram21_run0 : Option (Grid 11) := box35120_3_gram21_run0Rows.map Grid.ofRows
private theorem box35120_3_gram21_run0_eq : (box35120_3_gram19_right.bind (run row35120Orientation.signs 8 0x70626097763263988653637296509783908395738073765363723270)) = box35120_3_gram21_run0 := by decide +kernel

private def box35120_3_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram21_run0.bind (run row35120Orientation.signs 6 0x706260977632639886536372))).map Grid.toRows)
private def box35120_3_gram21_run8 : Option (Grid 11) := box35120_3_gram21_run8Rows.map Grid.ofRows
private theorem box35120_3_gram21_run8_eq : (box35120_3_gram21_run0.bind (run row35120Orientation.signs 6 0x706260977632639886536372)) = box35120_3_gram21_run8 := by decide +kernel

private theorem box35120_3_gram21_run : box35120_3_gram19_right.bind (run row35120Orientation.signs 14 0x70626097763263988653637296509783908395738073765363723270) = box35120_3_gram21_run8 :=
  run_from_eq row35120Orientation.signs 8 6 0x70626097763263988653637296509783908395738073765363723270 box35120_3_gram21_run0_eq (box35120_3_gram21_run8_eq)

def box35120_3_gram21 : Tree 11 := .close 14 0x70626097763263988653637296509783908395738073765363723270
private theorem box35120_3_gram21_checked : box35120_3_gram21.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box35120_3_gram21_run (by decide +kernel)

def box35120_3_gram19 : Tree 11 := .split 20 0x63988653607296506320957376536372607275815081719096709083917380737653637271903270 3 7 (75381822307949) box35120_3_gram20 box35120_3_gram21
private theorem box35120_3_gram19_checked : box35120_3_gram19.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram19_run box35120_3_gram19_left_eq box35120_3_gram19_right_eq box35120_3_gram20_checked box35120_3_gram21_checked

def box35120_3_gram17 : Tree 11 := .split 12 0x765363206072765363206072978390838073765363723270 0 7 (170209619367749) box35120_3_gram18 box35120_3_gram19
private theorem box35120_3_gram17_checked : box35120_3_gram17.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram17_run box35120_3_gram17_left_eq box35120_3_gram17_right_eq box35120_3_gram18_checked box35120_3_gram19_checked

def box35120_3_gram15 : Tree 11 := .split 5 0x60723270765373817190 3 7 (54400823801837) box35120_3_gram16 box35120_3_gram17
private theorem box35120_3_gram15_checked : box35120_3_gram15.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram15_run box35120_3_gram15_left_eq box35120_3_gram15_right_eq box35120_3_gram16_checked box35120_3_gram17_checked

def box35120_3_gram9 : Tree 11 := .split 1 0x7583 0 7 (144482044541165) box35120_3_gram10 box35120_3_gram15
private theorem box35120_3_gram9_checked : box35120_3_gram9.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box35120_3_gram9_run box35120_3_gram9_left_eq box35120_3_gram9_right_eq box35120_3_gram10_checked box35120_3_gram15_checked

private theorem box35120_3_gram22_run : box35120_3_gram8_right.bind (run row35120Orientation.signs 0 0x0) = box35120_3_gram8_right :=
  run_from_zero row35120Orientation.signs 0 box35120_3_gram8_right

private def box35120_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram8_right 0 0 0 7 (144482044541165) false).map Grid.toRows)
private def box35120_3_gram22_left : Option (Grid 11) := box35120_3_gram22_leftRows.map Grid.ofRows
private theorem box35120_3_gram22_left_eq : splitChild? row35120Orientation.signs box35120_3_gram8_right 0 0 0 7 (144482044541165) false = box35120_3_gram22_left := by decide +kernel

private def box35120_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram8_right 0 0 0 7 (144482044541165) true).map Grid.toRows)
private def box35120_3_gram22_right : Option (Grid 11) := box35120_3_gram22_rightRows.map Grid.ofRows
private theorem box35120_3_gram22_right_eq : splitChild? row35120Orientation.signs box35120_3_gram8_right 0 0 0 7 (144482044541165) true = box35120_3_gram22_right := by decide +kernel

private def box35120_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram22_left.bind (run row35120Orientation.signs 2 0x92838270))).map Grid.toRows)
private def box35120_3_gram23_run0 : Option (Grid 11) := box35120_3_gram23_run0Rows.map Grid.ofRows
private theorem box35120_3_gram23_run0_eq : (box35120_3_gram22_left.bind (run row35120Orientation.signs 2 0x92838270)) = box35120_3_gram23_run0 := by decide +kernel

private theorem box35120_3_gram23_run : box35120_3_gram22_left.bind (run row35120Orientation.signs 2 0x92838270) = box35120_3_gram23_run0 :=
  box35120_3_gram23_run0_eq

private def box35120_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram23_run0 0 0 3 7 (146150007504197) false).map Grid.toRows)
private def box35120_3_gram23_left : Option (Grid 11) := box35120_3_gram23_leftRows.map Grid.ofRows
private theorem box35120_3_gram23_left_eq : splitChild? row35120Orientation.signs box35120_3_gram23_run0 0 0 3 7 (146150007504197) false = box35120_3_gram23_left := by decide +kernel

private def box35120_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram23_run0 0 0 3 7 (146150007504197) true).map Grid.toRows)
private def box35120_3_gram23_right : Option (Grid 11) := box35120_3_gram23_rightRows.map Grid.ofRows
private theorem box35120_3_gram23_right_eq : splitChild? row35120Orientation.signs box35120_3_gram23_run0 0 0 3 7 (146150007504197) true = box35120_3_gram23_right := by decide +kernel

private def box35120_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram23_left.bind (run row35120Orientation.signs 3 0x632097833270))).map Grid.toRows)
private def box35120_3_gram24_run0 : Option (Grid 11) := box35120_3_gram24_run0Rows.map Grid.ofRows
private theorem box35120_3_gram24_run0_eq : (box35120_3_gram23_left.bind (run row35120Orientation.signs 3 0x632097833270)) = box35120_3_gram24_run0 := by decide +kernel

private theorem box35120_3_gram24_run : box35120_3_gram23_left.bind (run row35120Orientation.signs 3 0x632097833270) = box35120_3_gram24_run0 :=
  box35120_3_gram24_run0_eq

private def box35120_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram24_run0 0 0 0 7 (118754469714581) false).map Grid.toRows)
private def box35120_3_gram24_left : Option (Grid 11) := box35120_3_gram24_leftRows.map Grid.ofRows
private theorem box35120_3_gram24_left_eq : splitChild? row35120Orientation.signs box35120_3_gram24_run0 0 0 0 7 (118754469714581) false = box35120_3_gram24_left := by decide +kernel

private def box35120_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram24_run0 0 0 0 7 (118754469714581) true).map Grid.toRows)
private def box35120_3_gram24_right : Option (Grid 11) := box35120_3_gram24_rightRows.map Grid.ofRows
private theorem box35120_3_gram24_right_eq : splitChild? row35120Orientation.signs box35120_3_gram24_run0 0 0 0 7 (118754469714581) true = box35120_3_gram24_right := by decide +kernel

private def box35120_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram24_left.bind (run row35120Orientation.signs 8 0x1093907292a6a274a791428191802180967084708270a19480737653758194707130))).map Grid.toRows)
private def box35120_3_gram25_run0 : Option (Grid 11) := box35120_3_gram25_run0Rows.map Grid.ofRows
private theorem box35120_3_gram25_run0_eq : (box35120_3_gram24_left.bind (run row35120Orientation.signs 8 0x1093907292a6a274a791428191802180967084708270a19480737653758194707130)) = box35120_3_gram25_run0 := by decide +kernel

private def box35120_3_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram25_run0.bind (run row35120Orientation.signs 8 0x1093907292a6a274a7914281918021809670))).map Grid.toRows)
private def box35120_3_gram25_run8 : Option (Grid 11) := box35120_3_gram25_run8Rows.map Grid.ofRows
private theorem box35120_3_gram25_run8_eq : (box35120_3_gram25_run0.bind (run row35120Orientation.signs 8 0x1093907292a6a274a7914281918021809670)) = box35120_3_gram25_run8 := by decide +kernel

private def box35120_3_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram25_run8.bind (run row35120Orientation.signs 1 0x1093))).map Grid.toRows)
private def box35120_3_gram25_run16 : Option (Grid 11) := box35120_3_gram25_run16Rows.map Grid.ofRows
private theorem box35120_3_gram25_run16_eq : (box35120_3_gram25_run8.bind (run row35120Orientation.signs 1 0x1093)) = box35120_3_gram25_run16 := by decide +kernel

private theorem box35120_3_gram25_run : box35120_3_gram24_left.bind (run row35120Orientation.signs 17 0x1093907292a6a274a791428191802180967084708270a19480737653758194707130) = box35120_3_gram25_run16 :=
  run_from_eq row35120Orientation.signs 8 9 0x1093907292a6a274a791428191802180967084708270a19480737653758194707130 box35120_3_gram25_run0_eq (run_from_eq row35120Orientation.signs 8 1 0x1093907292a6a274a7914281918021809670 box35120_3_gram25_run8_eq (box35120_3_gram25_run16_eq))

def box35120_3_gram25 : Tree 11 := .close 17 0x1093907292a6a274a791428191802180967084708270a19480737653758194707130
private theorem box35120_3_gram25_checked : box35120_3_gram25.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram25_run (by decide +kernel)

private def box35120_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram24_right.bind (run row35120Orientation.signs 1 0x6072))).map Grid.toRows)
private def box35120_3_gram26_run0 : Option (Grid 11) := box35120_3_gram26_run0Rows.map Grid.ofRows
private theorem box35120_3_gram26_run0_eq : (box35120_3_gram24_right.bind (run row35120Orientation.signs 1 0x6072)) = box35120_3_gram26_run0 := by decide +kernel

private theorem box35120_3_gram26_run : box35120_3_gram24_right.bind (run row35120Orientation.signs 1 0x6072) = box35120_3_gram26_run0 :=
  box35120_3_gram26_run0_eq

private def box35120_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram26_run0 0 0 3 7 (121256414159129) false).map Grid.toRows)
private def box35120_3_gram26_left : Option (Grid 11) := box35120_3_gram26_leftRows.map Grid.ofRows
private theorem box35120_3_gram26_left_eq : splitChild? row35120Orientation.signs box35120_3_gram26_run0 0 0 3 7 (121256414159129) false = box35120_3_gram26_left := by decide +kernel

private def box35120_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram26_run0 0 0 3 7 (121256414159129) true).map Grid.toRows)
private def box35120_3_gram26_right : Option (Grid 11) := box35120_3_gram26_rightRows.map Grid.ofRows
private theorem box35120_3_gram26_right_eq : splitChild? row35120Orientation.signs box35120_3_gram26_run0 0 0 3 7 (121256414159129) true = box35120_3_gram26_right := by decide +kernel

private def box35120_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram26_left.bind (run row35120Orientation.signs 8 0xa976a76464724281769021809670762060979783827390738073765363727581847132707130))).map Grid.toRows)
private def box35120_3_gram27_run0 : Option (Grid 11) := box35120_3_gram27_run0Rows.map Grid.ofRows
private theorem box35120_3_gram27_run0_eq : (box35120_3_gram26_left.bind (run row35120Orientation.signs 8 0xa976a76464724281769021809670762060979783827390738073765363727581847132707130)) = box35120_3_gram27_run0 := by decide +kernel

private def box35120_3_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram27_run0.bind (run row35120Orientation.signs 8 0xa976a764647242817690218096707620609797838273))).map Grid.toRows)
private def box35120_3_gram27_run8 : Option (Grid 11) := box35120_3_gram27_run8Rows.map Grid.ofRows
private theorem box35120_3_gram27_run8_eq : (box35120_3_gram27_run0.bind (run row35120Orientation.signs 8 0xa976a764647242817690218096707620609797838273)) = box35120_3_gram27_run8 := by decide +kernel

private def box35120_3_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram27_run8.bind (run row35120Orientation.signs 3 0xa976a7646472))).map Grid.toRows)
private def box35120_3_gram27_run16 : Option (Grid 11) := box35120_3_gram27_run16Rows.map Grid.ofRows
private theorem box35120_3_gram27_run16_eq : (box35120_3_gram27_run8.bind (run row35120Orientation.signs 3 0xa976a7646472)) = box35120_3_gram27_run16 := by decide +kernel

private theorem box35120_3_gram27_run : box35120_3_gram26_left.bind (run row35120Orientation.signs 19 0xa976a76464724281769021809670762060979783827390738073765363727581847132707130) = box35120_3_gram27_run16 :=
  run_from_eq row35120Orientation.signs 8 11 0xa976a76464724281769021809670762060979783827390738073765363727581847132707130 box35120_3_gram27_run0_eq (run_from_eq row35120Orientation.signs 8 3 0xa976a764647242817690218096707620609797838273 box35120_3_gram27_run8_eq (box35120_3_gram27_run16_eq))

def box35120_3_gram27 : Tree 11 := .close 19 0xa976a76464724281769021809670762060979783827390738073765363727581847132707130
private theorem box35120_3_gram27_checked : box35120_3_gram27.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram27_run (by decide +kernel)

private def box35120_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram26_right.bind (run row35120Orientation.signs 8 0x92a6a274a791428182719180218096709270978380737653758184717130))).map Grid.toRows)
private def box35120_3_gram28_run0 : Option (Grid 11) := box35120_3_gram28_run0Rows.map Grid.ofRows
private theorem box35120_3_gram28_run0_eq : (box35120_3_gram26_right.bind (run row35120Orientation.signs 8 0x92a6a274a791428182719180218096709270978380737653758184717130)) = box35120_3_gram28_run0 := by decide +kernel

private def box35120_3_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram28_run0.bind (run row35120Orientation.signs 7 0x92a6a274a7914281827191802180))).map Grid.toRows)
private def box35120_3_gram28_run8 : Option (Grid 11) := box35120_3_gram28_run8Rows.map Grid.ofRows
private theorem box35120_3_gram28_run8_eq : (box35120_3_gram28_run0.bind (run row35120Orientation.signs 7 0x92a6a274a7914281827191802180)) = box35120_3_gram28_run8 := by decide +kernel

private theorem box35120_3_gram28_run : box35120_3_gram26_right.bind (run row35120Orientation.signs 15 0x92a6a274a791428182719180218096709270978380737653758184717130) = box35120_3_gram28_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x92a6a274a791428182719180218096709270978380737653758184717130 box35120_3_gram28_run0_eq (box35120_3_gram28_run8_eq)

def box35120_3_gram28 : Tree 11 := .close 15 0x92a6a274a791428182719180218096709270978380737653758184717130
private theorem box35120_3_gram28_checked : box35120_3_gram28.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box35120_3_gram28_run (by decide +kernel)

def box35120_3_gram26 : Tree 11 := .split 1 0x6072 3 7 (121256414159129) box35120_3_gram27 box35120_3_gram28
private theorem box35120_3_gram26_checked : box35120_3_gram26.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram26_run box35120_3_gram26_left_eq box35120_3_gram26_right_eq box35120_3_gram27_checked box35120_3_gram28_checked

def box35120_3_gram24 : Tree 11 := .split 3 0x632097833270 0 7 (118754469714581) box35120_3_gram25 box35120_3_gram26
private theorem box35120_3_gram24_checked : box35120_3_gram24.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram23_left = true :=
  Tree.checkToFrom_split_eq box35120_3_gram24_run box35120_3_gram24_left_eq box35120_3_gram24_right_eq box35120_3_gram25_checked box35120_3_gram26_checked

private def box35120_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram23_right.bind (run row35120Orientation.signs 8 0x60216120321021808471827191802130718380733270))).map Grid.toRows)
private def box35120_3_gram29_run0 : Option (Grid 11) := box35120_3_gram29_run0Rows.map Grid.ofRows
private theorem box35120_3_gram29_run0_eq : (box35120_3_gram23_right.bind (run row35120Orientation.signs 8 0x60216120321021808471827191802130718380733270)) = box35120_3_gram29_run0 := by decide +kernel

private def box35120_3_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram29_run0.bind (run row35120Orientation.signs 3 0x602161203210))).map Grid.toRows)
private def box35120_3_gram29_run8 : Option (Grid 11) := box35120_3_gram29_run8Rows.map Grid.ofRows
private theorem box35120_3_gram29_run8_eq : (box35120_3_gram29_run0.bind (run row35120Orientation.signs 3 0x602161203210)) = box35120_3_gram29_run8 := by decide +kernel

private theorem box35120_3_gram29_run : box35120_3_gram23_right.bind (run row35120Orientation.signs 11 0x60216120321021808471827191802130718380733270) = box35120_3_gram29_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x60216120321021808471827191802130718380733270 box35120_3_gram29_run0_eq (box35120_3_gram29_run8_eq)

private def box35120_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram29_run8 0 0 0 7 (118754469714581) false).map Grid.toRows)
private def box35120_3_gram29_left : Option (Grid 11) := box35120_3_gram29_leftRows.map Grid.ofRows
private theorem box35120_3_gram29_left_eq : splitChild? row35120Orientation.signs box35120_3_gram29_run8 0 0 0 7 (118754469714581) false = box35120_3_gram29_left := by decide +kernel

private def box35120_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram29_run8 0 0 0 7 (118754469714581) true).map Grid.toRows)
private def box35120_3_gram29_right : Option (Grid 11) := box35120_3_gram29_rightRows.map Grid.ofRows
private theorem box35120_3_gram29_right_eq : splitChild? row35120Orientation.signs box35120_3_gram29_run8 0 0 0 7 (118754469714581) true = box35120_3_gram29_right := by decide +kernel

private def box35120_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram29_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a7914281847171809670327091707620))).map Grid.toRows)
private def box35120_3_gram30_run0 : Option (Grid 11) := box35120_3_gram30_run0Rows.map Grid.ofRows
private theorem box35120_3_gram30_run0_eq : (box35120_3_gram29_left.bind (run row35120Orientation.signs 8 0x92a6a2749283a7914281847171809670327091707620)) = box35120_3_gram30_run0 := by decide +kernel

private def box35120_3_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram30_run0.bind (run row35120Orientation.signs 3 0x92a6a2749283))).map Grid.toRows)
private def box35120_3_gram30_run8 : Option (Grid 11) := box35120_3_gram30_run8Rows.map Grid.ofRows
private theorem box35120_3_gram30_run8_eq : (box35120_3_gram30_run0.bind (run row35120Orientation.signs 3 0x92a6a2749283)) = box35120_3_gram30_run8 := by decide +kernel

private theorem box35120_3_gram30_run : box35120_3_gram29_left.bind (run row35120Orientation.signs 11 0x92a6a2749283a7914281847171809670327091707620) = box35120_3_gram30_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x92a6a2749283a7914281847171809670327091707620 box35120_3_gram30_run0_eq (box35120_3_gram30_run8_eq)

def box35120_3_gram30 : Tree 11 := .close 11 0x92a6a2749283a7914281847171809670327091707620
private theorem box35120_3_gram30_checked : box35120_3_gram30.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram30_run (by decide +kernel)

private def box35120_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram29_right.bind (run row35120Orientation.signs 8 0x92818271713021307320329892a6a274a791428182719670847071307620))).map Grid.toRows)
private def box35120_3_gram31_run0 : Option (Grid 11) := box35120_3_gram31_run0Rows.map Grid.ofRows
private theorem box35120_3_gram31_run0_eq : (box35120_3_gram29_right.bind (run row35120Orientation.signs 8 0x92818271713021307320329892a6a274a791428182719670847071307620)) = box35120_3_gram31_run0 := by decide +kernel

private def box35120_3_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram31_run0.bind (run row35120Orientation.signs 7 0x92818271713021307320329892a6))).map Grid.toRows)
private def box35120_3_gram31_run8 : Option (Grid 11) := box35120_3_gram31_run8Rows.map Grid.ofRows
private theorem box35120_3_gram31_run8_eq : (box35120_3_gram31_run0.bind (run row35120Orientation.signs 7 0x92818271713021307320329892a6)) = box35120_3_gram31_run8 := by decide +kernel

private theorem box35120_3_gram31_run : box35120_3_gram29_right.bind (run row35120Orientation.signs 15 0x92818271713021307320329892a6a274a791428182719670847071307620) = box35120_3_gram31_run8 :=
  run_from_eq row35120Orientation.signs 8 7 0x92818271713021307320329892a6a274a791428182719670847071307620 box35120_3_gram31_run0_eq (box35120_3_gram31_run8_eq)

def box35120_3_gram31 : Tree 11 := .close 15 0x92818271713021307320329892a6a274a791428182719670847071307620
private theorem box35120_3_gram31_checked : box35120_3_gram31.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box35120_3_gram31_run (by decide +kernel)

def box35120_3_gram29 : Tree 11 := .split 11 0x60216120321021808471827191802130718380733270 0 7 (118754469714581) box35120_3_gram30 box35120_3_gram31
private theorem box35120_3_gram29_checked : box35120_3_gram29.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram29_run box35120_3_gram29_left_eq box35120_3_gram29_right_eq box35120_3_gram30_checked box35120_3_gram31_checked

def box35120_3_gram23 : Tree 11 := .split 2 0x92838270 3 7 (146150007504197) box35120_3_gram24 box35120_3_gram29
private theorem box35120_3_gram23_checked : box35120_3_gram23.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box35120_3_gram23_run box35120_3_gram23_left_eq box35120_3_gram23_right_eq box35120_3_gram24_checked box35120_3_gram29_checked

private theorem box35120_3_gram32_run : box35120_3_gram22_right.bind (run row35120Orientation.signs 0 0x0) = box35120_3_gram22_right :=
  run_from_zero row35120Orientation.signs 0 box35120_3_gram22_right

private def box35120_3_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram22_right 0 0 3 7 (146150007504197) false).map Grid.toRows)
private def box35120_3_gram32_left : Option (Grid 11) := box35120_3_gram32_leftRows.map Grid.ofRows
private theorem box35120_3_gram32_left_eq : splitChild? row35120Orientation.signs box35120_3_gram22_right 0 0 3 7 (146150007504197) false = box35120_3_gram32_left := by decide +kernel

private def box35120_3_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram22_right 0 0 3 7 (146150007504197) true).map Grid.toRows)
private def box35120_3_gram32_right : Option (Grid 11) := box35120_3_gram32_rightRows.map Grid.ofRows
private theorem box35120_3_gram32_right_eq : splitChild? row35120Orientation.signs box35120_3_gram22_right 0 0 3 7 (146150007504197) true = box35120_3_gram32_right := by decide +kernel

private theorem box35120_3_gram33_run : box35120_3_gram32_left.bind (run row35120Orientation.signs 0 0x0) = box35120_3_gram32_left :=
  run_from_zero row35120Orientation.signs 0 box35120_3_gram32_left

private def box35120_3_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram32_left 0 0 0 7 (170209619367749) false).map Grid.toRows)
private def box35120_3_gram33_left : Option (Grid 11) := box35120_3_gram33_leftRows.map Grid.ofRows
private theorem box35120_3_gram33_left_eq : splitChild? row35120Orientation.signs box35120_3_gram32_left 0 0 0 7 (170209619367749) false = box35120_3_gram33_left := by decide +kernel

private def box35120_3_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram32_left 0 0 0 7 (170209619367749) true).map Grid.toRows)
private def box35120_3_gram33_right : Option (Grid 11) := box35120_3_gram33_rightRows.map Grid.ofRows
private theorem box35120_3_gram33_right_eq : splitChild? row35120Orientation.signs box35120_3_gram32_left 0 0 0 7 (170209619367749) true = box35120_3_gram33_right := by decide +kernel

private def box35120_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram33_left.bind (run row35120Orientation.signs 8 0x60727653632060727653213063206072758132707130))).map Grid.toRows)
private def box35120_3_gram34_run0 : Option (Grid 11) := box35120_3_gram34_run0Rows.map Grid.ofRows
private theorem box35120_3_gram34_run0_eq : (box35120_3_gram33_left.bind (run row35120Orientation.signs 8 0x60727653632060727653213063206072758132707130)) = box35120_3_gram34_run0 := by decide +kernel

private def box35120_3_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram34_run0.bind (run row35120Orientation.signs 3 0x607276536320))).map Grid.toRows)
private def box35120_3_gram34_run8 : Option (Grid 11) := box35120_3_gram34_run8Rows.map Grid.ofRows
private theorem box35120_3_gram34_run8_eq : (box35120_3_gram34_run0.bind (run row35120Orientation.signs 3 0x607276536320)) = box35120_3_gram34_run8 := by decide +kernel

private theorem box35120_3_gram34_run : box35120_3_gram33_left.bind (run row35120Orientation.signs 11 0x60727653632060727653213063206072758132707130) = box35120_3_gram34_run8 :=
  run_from_eq row35120Orientation.signs 8 3 0x60727653632060727653213063206072758132707130 box35120_3_gram34_run0_eq (box35120_3_gram34_run8_eq)

private def box35120_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram34_run8 0 0 3 7 (121256414159129) false).map Grid.toRows)
private def box35120_3_gram34_left : Option (Grid 11) := box35120_3_gram34_leftRows.map Grid.ofRows
private theorem box35120_3_gram34_left_eq : splitChild? row35120Orientation.signs box35120_3_gram34_run8 0 0 3 7 (121256414159129) false = box35120_3_gram34_left := by decide +kernel

private def box35120_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram34_run8 0 0 3 7 (121256414159129) true).map Grid.toRows)
private def box35120_3_gram34_right : Option (Grid 11) := box35120_3_gram34_rightRows.map Grid.ofRows
private theorem box35120_3_gram34_right_eq : splitChild? row35120Orientation.signs box35120_3_gram34_run8 0 0 3 7 (121256414159129) true = box35120_3_gram34_right := by decide +kernel

private def box35120_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram34_left.bind (run row35120Orientation.signs 8 0x907660727690762060979783908380737653758163707130))).map Grid.toRows)
private def box35120_3_gram35_run0 : Option (Grid 11) := box35120_3_gram35_run0Rows.map Grid.ofRows
private theorem box35120_3_gram35_run0_eq : (box35120_3_gram34_left.bind (run row35120Orientation.signs 8 0x907660727690762060979783908380737653758163707130)) = box35120_3_gram35_run0 := by decide +kernel

private def box35120_3_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram35_run0.bind (run row35120Orientation.signs 4 0x9076607276907620))).map Grid.toRows)
private def box35120_3_gram35_run8 : Option (Grid 11) := box35120_3_gram35_run8Rows.map Grid.ofRows
private theorem box35120_3_gram35_run8_eq : (box35120_3_gram35_run0.bind (run row35120Orientation.signs 4 0x9076607276907620)) = box35120_3_gram35_run8 := by decide +kernel

private theorem box35120_3_gram35_run : box35120_3_gram34_left.bind (run row35120Orientation.signs 12 0x907660727690762060979783908380737653758163707130) = box35120_3_gram35_run8 :=
  run_from_eq row35120Orientation.signs 8 4 0x907660727690762060979783908380737653758163707130 box35120_3_gram35_run0_eq (box35120_3_gram35_run8_eq)

def box35120_3_gram35 : Tree 11 := .close 12 0x907660727690762060979783908380737653758163707130
private theorem box35120_3_gram35_checked : box35120_3_gram35.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram35_run (by decide +kernel)

private def box35120_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram34_right.bind (run row35120Orientation.signs 8 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097a59690766072862176219670762061209073607252814281827160219180218097838073765375818471827171306320))).map Grid.toRows)
private def box35120_3_gram36_run0 : Option (Grid 11) := box35120_3_gram36_run0Rows.map Grid.ofRows
private theorem box35120_3_gram36_run0_eq : (box35120_3_gram34_right.bind (run row35120Orientation.signs 8 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097a59690766072862176219670762061209073607252814281827160219180218097838073765375818471827171306320)) = box35120_3_gram36_run0 := by decide +kernel

private def box35120_3_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram36_run0.bind (run row35120Orientation.signs 8 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097a596907660728621762196707620612090736072528142818271602191802180))).map Grid.toRows)
private def box35120_3_gram36_run8 : Option (Grid 11) := box35120_3_gram36_run8Rows.map Grid.ofRows
private theorem box35120_3_gram36_run8_eq : (box35120_3_gram36_run0.bind (run row35120Orientation.signs 8 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097a596907660728621762196707620612090736072528142818271602191802180)) = box35120_3_gram36_run8 := by decide +kernel

private def box35120_3_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram36_run8.bind (run row35120Orientation.signs 8 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097a5969076607286217621967076206120))).map Grid.toRows)
private def box35120_3_gram36_run16 : Option (Grid 11) := box35120_3_gram36_run16Rows.map Grid.ofRows
private theorem box35120_3_gram36_run16_eq : (box35120_3_gram36_run8.bind (run row35120Orientation.signs 8 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097a5969076607286217621967076206120)) = box35120_3_gram36_run16 := by decide +kernel

private def box35120_3_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram36_run16.bind (run row35120Orientation.signs 8 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097))).map Grid.toRows)
private def box35120_3_gram36_run24 : Option (Grid 11) := box35120_3_gram36_run24Rows.map Grid.ofRows
private theorem box35120_3_gram36_run24_eq : (box35120_3_gram36_run16.bind (run row35120Orientation.signs 8 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097)) = box35120_3_gram36_run24 := by decide +kernel

private def box35120_3_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram36_run24.bind (run row35120Orientation.signs 8 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a391509195319031))).map Grid.toRows)
private def box35120_3_gram36_run32 : Option (Grid 11) := box35120_3_gram36_run32Rows.map Grid.ofRows
private theorem box35120_3_gram36_run32_eq : (box35120_3_gram36_run24.bind (run row35120Orientation.signs 8 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a391509195319031)) = box35120_3_gram36_run32 := by decide +kernel

private def box35120_3_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram36_run32.bind (run row35120Orientation.signs 8 0x20a5a295a09592a4a274a59350939283a5635263a072))).map Grid.toRows)
private def box35120_3_gram36_run40 : Option (Grid 11) := box35120_3_gram36_run40Rows.map Grid.ofRows
private theorem box35120_3_gram36_run40_eq : (box35120_3_gram36_run32.bind (run row35120Orientation.signs 8 0x20a5a295a09592a4a274a59350939283a5635263a072)) = box35120_3_gram36_run40 := by decide +kernel

private def box35120_3_gram36_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram36_run40.bind (run row35120Orientation.signs 3 0x20a5a295a095))).map Grid.toRows)
private def box35120_3_gram36_run48 : Option (Grid 11) := box35120_3_gram36_run48Rows.map Grid.ofRows
private theorem box35120_3_gram36_run48_eq : (box35120_3_gram36_run40.bind (run row35120Orientation.signs 3 0x20a5a295a095)) = box35120_3_gram36_run48 := by decide +kernel

private theorem box35120_3_gram36_run : box35120_3_gram34_right.bind (run row35120Orientation.signs 51 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097a59690766072862176219670762061209073607252814281827160219180218097838073765375818471827171306320) = box35120_3_gram36_run48 :=
  run_from_eq row35120Orientation.signs 8 43 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097a59690766072862176219670762061209073607252814281827160219180218097838073765375818471827171306320 box35120_3_gram36_run0_eq (run_from_eq row35120Orientation.signs 8 35 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097a596907660728621762196707620612090736072528142818271602191802180 box35120_3_gram36_run8_eq (run_from_eq row35120Orientation.signs 8 27 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097a5969076607286217621967076206120 box35120_3_gram36_run16_eq (run_from_eq row35120Orientation.signs 8 19 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097 box35120_3_gram36_run24_eq (run_from_eq row35120Orientation.signs 8 11 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a391509195319031 box35120_3_gram36_run32_eq (run_from_eq row35120Orientation.signs 8 3 0x20a5a295a09592a4a274a59350939283a5635263a072 box35120_3_gram36_run40_eq (box35120_3_gram36_run48_eq))))))

def box35120_3_gram36 : Tree 11 := .close 51 0x20a5a295a09592a4a274a59350939283a5635263a072a7627062a352a791a39150919531903176909480637097609130762063986097a59690766072862176219670762061209073607252814281827160219180218097838073765375818471827171306320
private theorem box35120_3_gram36_checked : box35120_3_gram36.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box35120_3_gram36_run (by decide +kernel)

def box35120_3_gram34 : Tree 11 := .split 11 0x60727653632060727653213063206072758132707130 3 7 (121256414159129) box35120_3_gram35 box35120_3_gram36
private theorem box35120_3_gram34_checked : box35120_3_gram34.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram33_left = true :=
  Tree.checkToFrom_split_eq box35120_3_gram34_run box35120_3_gram34_left_eq box35120_3_gram34_right_eq box35120_3_gram35_checked box35120_3_gram36_checked

private def box35120_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram33_right.bind (run row35120Orientation.signs 2 0x75817130))).map Grid.toRows)
private def box35120_3_gram37_run0 : Option (Grid 11) := box35120_3_gram37_run0Rows.map Grid.ofRows
private theorem box35120_3_gram37_run0_eq : (box35120_3_gram33_right.bind (run row35120Orientation.signs 2 0x75817130)) = box35120_3_gram37_run0 := by decide +kernel

private theorem box35120_3_gram37_run : box35120_3_gram33_right.bind (run row35120Orientation.signs 2 0x75817130) = box35120_3_gram37_run0 :=
  box35120_3_gram37_run0_eq

private def box35120_3_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram37_run0 0 0 3 7 (121256414159129) false).map Grid.toRows)
private def box35120_3_gram37_left : Option (Grid 11) := box35120_3_gram37_leftRows.map Grid.ofRows
private theorem box35120_3_gram37_left_eq : splitChild? row35120Orientation.signs box35120_3_gram37_run0 0 0 3 7 (121256414159129) false = box35120_3_gram37_left := by decide +kernel

private def box35120_3_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram37_run0 0 0 3 7 (121256414159129) true).map Grid.toRows)
private def box35120_3_gram37_right : Option (Grid 11) := box35120_3_gram37_rightRows.map Grid.ofRows
private theorem box35120_3_gram37_right_eq : splitChild? row35120Orientation.signs box35120_3_gram37_run0 0 0 3 7 (121256414159129) true = box35120_3_gram37_right := by decide +kernel

private def box35120_3_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram37_left.bind (run row35120Orientation.signs 8 0x7653632060727653632060727653632060727653632060727653632097833270))).map Grid.toRows)
private def box35120_3_gram38_run0 : Option (Grid 11) := box35120_3_gram38_run0Rows.map Grid.ofRows
private theorem box35120_3_gram38_run0_eq : (box35120_3_gram37_left.bind (run row35120Orientation.signs 8 0x7653632060727653632060727653632060727653632060727653632097833270)) = box35120_3_gram38_run0 := by decide +kernel

private def box35120_3_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram38_run0.bind (run row35120Orientation.signs 8 0x76536320607276536320607276536320))).map Grid.toRows)
private def box35120_3_gram38_run8 : Option (Grid 11) := box35120_3_gram38_run8Rows.map Grid.ofRows
private theorem box35120_3_gram38_run8_eq : (box35120_3_gram38_run0.bind (run row35120Orientation.signs 8 0x76536320607276536320607276536320)) = box35120_3_gram38_run8 := by decide +kernel

private theorem box35120_3_gram38_run : box35120_3_gram37_left.bind (run row35120Orientation.signs 16 0x7653632060727653632060727653632060727653632060727653632097833270) = box35120_3_gram38_run8 :=
  run_from_eq row35120Orientation.signs 8 8 0x7653632060727653632060727653632060727653632060727653632097833270 box35120_3_gram38_run0_eq (box35120_3_gram38_run8_eq)

private def box35120_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram38_run8 0 0 0 7 (183073406781041) false).map Grid.toRows)
private def box35120_3_gram38_left : Option (Grid 11) := box35120_3_gram38_leftRows.map Grid.ofRows
private theorem box35120_3_gram38_left_eq : splitChild? row35120Orientation.signs box35120_3_gram38_run8 0 0 0 7 (183073406781041) false = box35120_3_gram38_left := by decide +kernel

private def box35120_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram38_run8 0 0 0 7 (183073406781041) true).map Grid.toRows)
private def box35120_3_gram38_right : Option (Grid 11) := box35120_3_gram38_rightRows.map Grid.ofRows
private theorem box35120_3_gram38_right_eq : splitChild? row35120Orientation.signs box35120_3_gram38_run8 0 0 0 7 (183073406781041) true = box35120_3_gram38_right := by decide +kernel

private def box35120_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram38_left.bind (run row35120Orientation.signs 8 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a89376536072a35296706370a596928376536372607252818271218096709083957382738073765363726072758132707130))).map Grid.toRows)
private def box35120_3_gram39_run0 : Option (Grid 11) := box35120_3_gram39_run0Rows.map Grid.ofRows
private theorem box35120_3_gram39_run0_eq : (box35120_3_gram38_left.bind (run row35120Orientation.signs 8 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a89376536072a35296706370a596928376536372607252818271218096709083957382738073765363726072758132707130)) = box35120_3_gram39_run0 := by decide +kernel

private def box35120_3_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram39_run0.bind (run row35120Orientation.signs 8 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a89376536072a35296706370a5969283765363726072528182712180967090839573))).map Grid.toRows)
private def box35120_3_gram39_run8 : Option (Grid 11) := box35120_3_gram39_run8Rows.map Grid.ofRows
private theorem box35120_3_gram39_run8_eq : (box35120_3_gram39_run0.bind (run row35120Orientation.signs 8 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a89376536072a35296706370a5969283765363726072528182712180967090839573)) = box35120_3_gram39_run8 := by decide +kernel

private def box35120_3_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram39_run8.bind (run row35120Orientation.signs 8 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a89376536072a35296706370a59692837653))).map Grid.toRows)
private def box35120_3_gram39_run16 : Option (Grid 11) := box35120_3_gram39_run16Rows.map Grid.ofRows
private theorem box35120_3_gram39_run16_eq : (box35120_3_gram39_run8.bind (run row35120Orientation.signs 8 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a89376536072a35296706370a59692837653)) = box35120_3_gram39_run16 := by decide +kernel

private def box35120_3_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram39_run16.bind (run row35120Orientation.signs 8 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a893))).map Grid.toRows)
private def box35120_3_gram39_run24 : Option (Grid 11) := box35120_3_gram39_run24Rows.map Grid.ofRows
private theorem box35120_3_gram39_run24_eq : (box35120_3_gram39_run16.bind (run row35120Orientation.signs 8 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a893)) = box35120_3_gram39_run24 := by decide +kernel

private def box35120_3_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram39_run24.bind (run row35120Orientation.signs 7 0x926595a352a3a593a56352636372))).map Grid.toRows)
private def box35120_3_gram39_run32 : Option (Grid 11) := box35120_3_gram39_run32Rows.map Grid.ofRows
private theorem box35120_3_gram39_run32_eq : (box35120_3_gram39_run24.bind (run row35120Orientation.signs 7 0x926595a352a3a593a56352636372)) = box35120_3_gram39_run32 := by decide +kernel

private theorem box35120_3_gram39_run : box35120_3_gram38_left.bind (run row35120Orientation.signs 39 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a89376536072a35296706370a596928376536372607252818271218096709083957382738073765363726072758132707130) = box35120_3_gram39_run32 :=
  run_from_eq row35120Orientation.signs 8 31 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a89376536072a35296706370a596928376536372607252818271218096709083957382738073765363726072758132707130 box35120_3_gram39_run0_eq (run_from_eq row35120Orientation.signs 8 23 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a89376536072a35296706370a5969283765363726072528182712180967090839573 box35120_3_gram39_run8_eq (run_from_eq row35120Orientation.signs 8 15 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a89376536072a35296706370a59692837653 box35120_3_gram39_run16_eq (run_from_eq row35120Orientation.signs 8 7 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a893 box35120_3_gram39_run24_eq (box35120_3_gram39_run32_eq))))

def box35120_3_gram39 : Tree 11 := .close 39 0x926595a352a3a593a56352636372a3627632a281637063a9a398a596a89376536072a35296706370a596928376536372607252818271218096709083957382738073765363726072758132707130
private theorem box35120_3_gram39_checked : box35120_3_gram39.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram39_run (by decide +kernel)

private def box35120_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram38_right.bind (run row35120Orientation.signs 8 0x92a6a253a5969640648592838653947182712130632052839083957391738073758154818471967032707130))).map Grid.toRows)
private def box35120_3_gram40_run0 : Option (Grid 11) := box35120_3_gram40_run0Rows.map Grid.ofRows
private theorem box35120_3_gram40_run0_eq : (box35120_3_gram38_right.bind (run row35120Orientation.signs 8 0x92a6a253a5969640648592838653947182712130632052839083957391738073758154818471967032707130)) = box35120_3_gram40_run0 := by decide +kernel

private def box35120_3_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram40_run0.bind (run row35120Orientation.signs 8 0x92a6a253a59696406485928386539471827121306320528390839573))).map Grid.toRows)
private def box35120_3_gram40_run8 : Option (Grid 11) := box35120_3_gram40_run8Rows.map Grid.ofRows
private theorem box35120_3_gram40_run8_eq : (box35120_3_gram40_run0.bind (run row35120Orientation.signs 8 0x92a6a253a59696406485928386539471827121306320528390839573)) = box35120_3_gram40_run8 := by decide +kernel

private def box35120_3_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram40_run8.bind (run row35120Orientation.signs 6 0x92a6a253a596964064859283))).map Grid.toRows)
private def box35120_3_gram40_run16 : Option (Grid 11) := box35120_3_gram40_run16Rows.map Grid.ofRows
private theorem box35120_3_gram40_run16_eq : (box35120_3_gram40_run8.bind (run row35120Orientation.signs 6 0x92a6a253a596964064859283)) = box35120_3_gram40_run16 := by decide +kernel

private theorem box35120_3_gram40_run : box35120_3_gram38_right.bind (run row35120Orientation.signs 22 0x92a6a253a5969640648592838653947182712130632052839083957391738073758154818471967032707130) = box35120_3_gram40_run16 :=
  run_from_eq row35120Orientation.signs 8 14 0x92a6a253a5969640648592838653947182712130632052839083957391738073758154818471967032707130 box35120_3_gram40_run0_eq (run_from_eq row35120Orientation.signs 8 6 0x92a6a253a59696406485928386539471827121306320528390839573 box35120_3_gram40_run8_eq (box35120_3_gram40_run16_eq))

def box35120_3_gram40 : Tree 11 := .close 22 0x92a6a253a5969640648592838653947182712130632052839083957391738073758154818471967032707130
private theorem box35120_3_gram40_checked : box35120_3_gram40.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box35120_3_gram40_run (by decide +kernel)

def box35120_3_gram38 : Tree 11 := .split 16 0x7653632060727653632060727653632060727653632060727653632097833270 0 7 (183073406781041) box35120_3_gram39 box35120_3_gram40
private theorem box35120_3_gram38_checked : box35120_3_gram38.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram37_left = true :=
  Tree.checkToFrom_split_eq box35120_3_gram38_run box35120_3_gram38_left_eq box35120_3_gram38_right_eq box35120_3_gram39_checked box35120_3_gram40_checked

private def box35120_3_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram37_right.bind (run row35120Orientation.signs 8 0x60727653632060722130978380733270))).map Grid.toRows)
private def box35120_3_gram41_run0 : Option (Grid 11) := box35120_3_gram41_run0Rows.map Grid.ofRows
private theorem box35120_3_gram41_run0_eq : (box35120_3_gram37_right.bind (run row35120Orientation.signs 8 0x60727653632060722130978380733270)) = box35120_3_gram41_run0 := by decide +kernel

private theorem box35120_3_gram41_run : box35120_3_gram37_right.bind (run row35120Orientation.signs 8 0x60727653632060722130978380733270) = box35120_3_gram41_run0 :=
  box35120_3_gram41_run0_eq

private def box35120_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram41_run0 0 0 0 7 (183073406781041) false).map Grid.toRows)
private def box35120_3_gram41_left : Option (Grid 11) := box35120_3_gram41_leftRows.map Grid.ofRows
private theorem box35120_3_gram41_left_eq : splitChild? row35120Orientation.signs box35120_3_gram41_run0 0 0 0 7 (183073406781041) false = box35120_3_gram41_left := by decide +kernel

private def box35120_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram41_run0 0 0 0 7 (183073406781041) true).map Grid.toRows)
private def box35120_3_gram41_right : Option (Grid 11) := box35120_3_gram41_rightRows.map Grid.ofRows
private theorem box35120_3_gram41_right_eq : splitChild? row35120Orientation.signs box35120_3_gram41_run0 0 0 0 7 (183073406781041) true = box35120_3_gram41_right := by decide +kernel

private def box35120_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram41_left.bind (run row35120Orientation.signs 8 0x9863867263728271769096706310619760976072762161207653607221806320908391738073765375818271327071306320))).map Grid.toRows)
private def box35120_3_gram42_run0 : Option (Grid 11) := box35120_3_gram42_run0Rows.map Grid.ofRows
private theorem box35120_3_gram42_run0_eq : (box35120_3_gram41_left.bind (run row35120Orientation.signs 8 0x9863867263728271769096706310619760976072762161207653607221806320908391738073765375818271327071306320)) = box35120_3_gram42_run0 := by decide +kernel

private def box35120_3_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram42_run0.bind (run row35120Orientation.signs 8 0x98638672637282717690967063106197609760727621612076536072218063209083))).map Grid.toRows)
private def box35120_3_gram42_run8 : Option (Grid 11) := box35120_3_gram42_run8Rows.map Grid.ofRows
private theorem box35120_3_gram42_run8_eq : (box35120_3_gram42_run0.bind (run row35120Orientation.signs 8 0x98638672637282717690967063106197609760727621612076536072218063209083)) = box35120_3_gram42_run8 := by decide +kernel

private def box35120_3_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram42_run8.bind (run row35120Orientation.signs 8 0x986386726372827176909670631061976097))).map Grid.toRows)
private def box35120_3_gram42_run16 : Option (Grid 11) := box35120_3_gram42_run16Rows.map Grid.ofRows
private theorem box35120_3_gram42_run16_eq : (box35120_3_gram42_run8.bind (run row35120Orientation.signs 8 0x986386726372827176909670631061976097)) = box35120_3_gram42_run16 := by decide +kernel

private def box35120_3_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram42_run16.bind (run row35120Orientation.signs 1 0x9863))).map Grid.toRows)
private def box35120_3_gram42_run24 : Option (Grid 11) := box35120_3_gram42_run24Rows.map Grid.ofRows
private theorem box35120_3_gram42_run24_eq : (box35120_3_gram42_run16.bind (run row35120Orientation.signs 1 0x9863)) = box35120_3_gram42_run24 := by decide +kernel

private theorem box35120_3_gram42_run : box35120_3_gram41_left.bind (run row35120Orientation.signs 25 0x9863867263728271769096706310619760976072762161207653607221806320908391738073765375818271327071306320) = box35120_3_gram42_run24 :=
  run_from_eq row35120Orientation.signs 8 17 0x9863867263728271769096706310619760976072762161207653607221806320908391738073765375818271327071306320 box35120_3_gram42_run0_eq (run_from_eq row35120Orientation.signs 8 9 0x98638672637282717690967063106197609760727621612076536072218063209083 box35120_3_gram42_run8_eq (run_from_eq row35120Orientation.signs 8 1 0x986386726372827176909670631061976097 box35120_3_gram42_run16_eq (box35120_3_gram42_run24_eq)))

def box35120_3_gram42 : Tree 11 := .close 25 0x9863867263728271769096706310619760976072762161207653607221806320908391738073765375818271327071306320
private theorem box35120_3_gram42_checked : box35120_3_gram42.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram41_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram42_run (by decide +kernel)

private def box35120_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram41_right.bind (run row35120Orientation.signs 8 0x92a69283a2818271a84121809640408764859083865354818471827180719670327071306320))).map Grid.toRows)
private def box35120_3_gram43_run0 : Option (Grid 11) := box35120_3_gram43_run0Rows.map Grid.ofRows
private theorem box35120_3_gram43_run0_eq : (box35120_3_gram41_right.bind (run row35120Orientation.signs 8 0x92a69283a2818271a84121809640408764859083865354818471827180719670327071306320)) = box35120_3_gram43_run0 := by decide +kernel

private def box35120_3_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram43_run0.bind (run row35120Orientation.signs 8 0x92a69283a2818271a841218096404087648590838653))).map Grid.toRows)
private def box35120_3_gram43_run8 : Option (Grid 11) := box35120_3_gram43_run8Rows.map Grid.ofRows
private theorem box35120_3_gram43_run8_eq : (box35120_3_gram43_run0.bind (run row35120Orientation.signs 8 0x92a69283a2818271a841218096404087648590838653)) = box35120_3_gram43_run8 := by decide +kernel

private def box35120_3_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram43_run8.bind (run row35120Orientation.signs 3 0x92a69283a281))).map Grid.toRows)
private def box35120_3_gram43_run16 : Option (Grid 11) := box35120_3_gram43_run16Rows.map Grid.ofRows
private theorem box35120_3_gram43_run16_eq : (box35120_3_gram43_run8.bind (run row35120Orientation.signs 3 0x92a69283a281)) = box35120_3_gram43_run16 := by decide +kernel

private theorem box35120_3_gram43_run : box35120_3_gram41_right.bind (run row35120Orientation.signs 19 0x92a69283a2818271a84121809640408764859083865354818471827180719670327071306320) = box35120_3_gram43_run16 :=
  run_from_eq row35120Orientation.signs 8 11 0x92a69283a2818271a84121809640408764859083865354818471827180719670327071306320 box35120_3_gram43_run0_eq (run_from_eq row35120Orientation.signs 8 3 0x92a69283a2818271a841218096404087648590838653 box35120_3_gram43_run8_eq (box35120_3_gram43_run16_eq))

def box35120_3_gram43 : Tree 11 := .close 19 0x92a69283a2818271a84121809640408764859083865354818471827180719670327071306320
private theorem box35120_3_gram43_checked : box35120_3_gram43.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram41_right = true :=
  Tree.checkToFrom_close_eq box35120_3_gram43_run (by decide +kernel)

def box35120_3_gram41 : Tree 11 := .split 8 0x60727653632060722130978380733270 0 7 (183073406781041) box35120_3_gram42 box35120_3_gram43
private theorem box35120_3_gram41_checked : box35120_3_gram41.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram37_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram41_run box35120_3_gram41_left_eq box35120_3_gram41_right_eq box35120_3_gram42_checked box35120_3_gram43_checked

def box35120_3_gram37 : Tree 11 := .split 2 0x75817130 3 7 (121256414159129) box35120_3_gram38 box35120_3_gram41
private theorem box35120_3_gram37_checked : box35120_3_gram37.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram33_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram37_run box35120_3_gram37_left_eq box35120_3_gram37_right_eq box35120_3_gram38_checked box35120_3_gram41_checked

def box35120_3_gram33 : Tree 11 := .split 0 0x0 0 7 (170209619367749) box35120_3_gram34 box35120_3_gram37
private theorem box35120_3_gram33_checked : box35120_3_gram33.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram32_left = true :=
  Tree.checkToFrom_split_eq box35120_3_gram33_run box35120_3_gram33_left_eq box35120_3_gram33_right_eq box35120_3_gram34_checked box35120_3_gram37_checked

private def box35120_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram32_right.bind (run row35120Orientation.signs 6 0x928382712130328780737130))).map Grid.toRows)
private def box35120_3_gram44_run0 : Option (Grid 11) := box35120_3_gram44_run0Rows.map Grid.ofRows
private theorem box35120_3_gram44_run0_eq : (box35120_3_gram32_right.bind (run row35120Orientation.signs 6 0x928382712130328780737130)) = box35120_3_gram44_run0 := by decide +kernel

private theorem box35120_3_gram44_run : box35120_3_gram32_right.bind (run row35120Orientation.signs 6 0x928382712130328780737130) = box35120_3_gram44_run0 :=
  box35120_3_gram44_run0_eq

private def box35120_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram44_run0 0 0 0 7 (170209619367749) false).map Grid.toRows)
private def box35120_3_gram44_left : Option (Grid 11) := box35120_3_gram44_leftRows.map Grid.ofRows
private theorem box35120_3_gram44_left_eq : splitChild? row35120Orientation.signs box35120_3_gram44_run0 0 0 0 7 (170209619367749) false = box35120_3_gram44_left := by decide +kernel

private def box35120_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35120Orientation.signs box35120_3_gram44_run0 0 0 0 7 (170209619367749) true).map Grid.toRows)
private def box35120_3_gram44_right : Option (Grid 11) := box35120_3_gram44_rightRows.map Grid.ofRows
private theorem box35120_3_gram44_right_eq : splitChild? row35120Orientation.signs box35120_3_gram44_run0 0 0 0 7 (170209619367749) true = box35120_3_gram44_right := by decide +kernel

private def box35120_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram44_left.bind (run row35120Orientation.signs 8 0x92a6a27676909670927060977621612060727681862161206072768186216120607276818621612060727681862161206072768186216120607276818621612060728271218080737130))).map Grid.toRows)
private def box35120_3_gram45_run0 : Option (Grid 11) := box35120_3_gram45_run0Rows.map Grid.ofRows
private theorem box35120_3_gram45_run0_eq : (box35120_3_gram44_left.bind (run row35120Orientation.signs 8 0x92a6a27676909670927060977621612060727681862161206072768186216120607276818621612060727681862161206072768186216120607276818621612060728271218080737130)) = box35120_3_gram45_run0 := by decide +kernel

private def box35120_3_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram45_run0.bind (run row35120Orientation.signs 8 0x92a6a276769096709270609776216120607276818621612060727681862161206072768186216120607276818621612060727681862161206072))).map Grid.toRows)
private def box35120_3_gram45_run8 : Option (Grid 11) := box35120_3_gram45_run8Rows.map Grid.ofRows
private theorem box35120_3_gram45_run8_eq : (box35120_3_gram45_run0.bind (run row35120Orientation.signs 8 0x92a6a276769096709270609776216120607276818621612060727681862161206072768186216120607276818621612060727681862161206072)) = box35120_3_gram45_run8 := by decide +kernel

private def box35120_3_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram45_run8.bind (run row35120Orientation.signs 8 0x92a6a2767690967092706097762161206072768186216120607276818621612060727681862161206072))).map Grid.toRows)
private def box35120_3_gram45_run16 : Option (Grid 11) := box35120_3_gram45_run16Rows.map Grid.ofRows
private theorem box35120_3_gram45_run16_eq : (box35120_3_gram45_run8.bind (run row35120Orientation.signs 8 0x92a6a2767690967092706097762161206072768186216120607276818621612060727681862161206072)) = box35120_3_gram45_run16 := by decide +kernel

private def box35120_3_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram45_run16.bind (run row35120Orientation.signs 8 0x92a6a27676909670927060977621612060727681862161206072))).map Grid.toRows)
private def box35120_3_gram45_run24 : Option (Grid 11) := box35120_3_gram45_run24Rows.map Grid.ofRows
private theorem box35120_3_gram45_run24_eq : (box35120_3_gram45_run16.bind (run row35120Orientation.signs 8 0x92a6a27676909670927060977621612060727681862161206072)) = box35120_3_gram45_run24 := by decide +kernel

private def box35120_3_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram45_run24.bind (run row35120Orientation.signs 5 0x92a6a276769096709270))).map Grid.toRows)
private def box35120_3_gram45_run32 : Option (Grid 11) := box35120_3_gram45_run32Rows.map Grid.ofRows
private theorem box35120_3_gram45_run32_eq : (box35120_3_gram45_run24.bind (run row35120Orientation.signs 5 0x92a6a276769096709270)) = box35120_3_gram45_run32 := by decide +kernel

private theorem box35120_3_gram45_run : box35120_3_gram44_left.bind (run row35120Orientation.signs 37 0x92a6a27676909670927060977621612060727681862161206072768186216120607276818621612060727681862161206072768186216120607276818621612060728271218080737130) = box35120_3_gram45_run32 :=
  run_from_eq row35120Orientation.signs 8 29 0x92a6a27676909670927060977621612060727681862161206072768186216120607276818621612060727681862161206072768186216120607276818621612060728271218080737130 box35120_3_gram45_run0_eq (run_from_eq row35120Orientation.signs 8 21 0x92a6a276769096709270609776216120607276818621612060727681862161206072768186216120607276818621612060727681862161206072 box35120_3_gram45_run8_eq (run_from_eq row35120Orientation.signs 8 13 0x92a6a2767690967092706097762161206072768186216120607276818621612060727681862161206072 box35120_3_gram45_run16_eq (run_from_eq row35120Orientation.signs 8 5 0x92a6a27676909670927060977621612060727681862161206072 box35120_3_gram45_run24_eq (box35120_3_gram45_run32_eq))))

def box35120_3_gram45 : Tree 11 := .close 37 0x92a6a27676909670927060977621612060727681862161206072768186216120607276818621612060727681862161206072768186216120607276818621612060728271218080737130
private theorem box35120_3_gram45_checked : box35120_3_gram45.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box35120_3_gram45_run (by decide +kernel)

private def box35120_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram44_right.bind (run row35120Orientation.signs 8 0x209792a69083a2538072528196406485607286219670612076826072862161207682607286216120768260728621612076826072862161207653607276516320612090836072a28182717651a84160212130a54380727581548184714371827132707130))).map Grid.toRows)
private def box35120_3_gram46_run0 : Option (Grid 11) := box35120_3_gram46_run0Rows.map Grid.ofRows
private theorem box35120_3_gram46_run0_eq : (box35120_3_gram44_right.bind (run row35120Orientation.signs 8 0x209792a69083a2538072528196406485607286219670612076826072862161207682607286216120768260728621612076826072862161207653607276516320612090836072a28182717651a84160212130a54380727581548184714371827132707130)) = box35120_3_gram46_run0 := by decide +kernel

private def box35120_3_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram46_run0.bind (run row35120Orientation.signs 8 0x209792a69083a2538072528196406485607286219670612076826072862161207682607286216120768260728621612076826072862161207653607276516320612090836072a28182717651a84160212130a543))).map Grid.toRows)
private def box35120_3_gram46_run8 : Option (Grid 11) := box35120_3_gram46_run8Rows.map Grid.ofRows
private theorem box35120_3_gram46_run8_eq : (box35120_3_gram46_run0.bind (run row35120Orientation.signs 8 0x209792a69083a2538072528196406485607286219670612076826072862161207682607286216120768260728621612076826072862161207653607276516320612090836072a28182717651a84160212130a543)) = box35120_3_gram46_run8 := by decide +kernel

private def box35120_3_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram46_run8.bind (run row35120Orientation.signs 8 0x209792a69083a253807252819640648560728621967061207682607286216120768260728621612076826072862161207682607286216120765360727651632061209083))).map Grid.toRows)
private def box35120_3_gram46_run16 : Option (Grid 11) := box35120_3_gram46_run16Rows.map Grid.ofRows
private theorem box35120_3_gram46_run16_eq : (box35120_3_gram46_run8.bind (run row35120Orientation.signs 8 0x209792a69083a253807252819640648560728621967061207682607286216120768260728621612076826072862161207682607286216120765360727651632061209083)) = box35120_3_gram46_run16 := by decide +kernel

private def box35120_3_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram46_run16.bind (run row35120Orientation.signs 8 0x209792a69083a2538072528196406485607286219670612076826072862161207682607286216120768260728621612076826072))).map Grid.toRows)
private def box35120_3_gram46_run24 : Option (Grid 11) := box35120_3_gram46_run24Rows.map Grid.ofRows
private theorem box35120_3_gram46_run24_eq : (box35120_3_gram46_run16.bind (run row35120Orientation.signs 8 0x209792a69083a2538072528196406485607286219670612076826072862161207682607286216120768260728621612076826072)) = box35120_3_gram46_run24 := by decide +kernel

private def box35120_3_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram46_run24.bind (run row35120Orientation.signs 8 0x209792a69083a25380725281964064856072862196706120768260728621612076826072))).map Grid.toRows)
private def box35120_3_gram46_run32 : Option (Grid 11) := box35120_3_gram46_run32Rows.map Grid.ofRows
private theorem box35120_3_gram46_run32_eq : (box35120_3_gram46_run24.bind (run row35120Orientation.signs 8 0x209792a69083a25380725281964064856072862196706120768260728621612076826072)) = box35120_3_gram46_run32 := by decide +kernel

private def box35120_3_gram46_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram46_run32.bind (run row35120Orientation.signs 8 0x209792a69083a253807252819640648560728621))).map Grid.toRows)
private def box35120_3_gram46_run40 : Option (Grid 11) := box35120_3_gram46_run40Rows.map Grid.ofRows
private theorem box35120_3_gram46_run40_eq : (box35120_3_gram46_run32.bind (run row35120Orientation.signs 8 0x209792a69083a253807252819640648560728621)) = box35120_3_gram46_run40 := by decide +kernel

private def box35120_3_gram46_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35120_3_gram46_run40.bind (run row35120Orientation.signs 2 0x209792a6))).map Grid.toRows)
private def box35120_3_gram46_run48 : Option (Grid 11) := box35120_3_gram46_run48Rows.map Grid.ofRows
private theorem box35120_3_gram46_run48_eq : (box35120_3_gram46_run40.bind (run row35120Orientation.signs 2 0x209792a6)) = box35120_3_gram46_run48 := by decide +kernel

private theorem box35120_3_gram46_run : box35120_3_gram44_right.bind (run row35120Orientation.signs 50 0x209792a69083a2538072528196406485607286219670612076826072862161207682607286216120768260728621612076826072862161207653607276516320612090836072a28182717651a84160212130a54380727581548184714371827132707130) = box35120_3_gram46_run48 :=
  run_from_eq row35120Orientation.signs 8 42 0x209792a69083a2538072528196406485607286219670612076826072862161207682607286216120768260728621612076826072862161207653607276516320612090836072a28182717651a84160212130a54380727581548184714371827132707130 box35120_3_gram46_run0_eq (run_from_eq row35120Orientation.signs 8 34 0x209792a69083a2538072528196406485607286219670612076826072862161207682607286216120768260728621612076826072862161207653607276516320612090836072a28182717651a84160212130a543 box35120_3_gram46_run8_eq (run_from_eq row35120Orientation.signs 8 26 0x209792a69083a253807252819640648560728621967061207682607286216120768260728621612076826072862161207682607286216120765360727651632061209083 box35120_3_gram46_run16_eq (run_from_eq row35120Orientation.signs 8 18 0x209792a69083a2538072528196406485607286219670612076826072862161207682607286216120768260728621612076826072 box35120_3_gram46_run24_eq (run_from_eq row35120Orientation.signs 8 10 0x209792a69083a25380725281964064856072862196706120768260728621612076826072 box35120_3_gram46_run32_eq (run_from_eq row35120Orientation.signs 8 2 0x209792a69083a253807252819640648560728621 box35120_3_gram46_run40_eq (box35120_3_gram46_run48_eq))))))

def box35120_3_gram46 : Tree 11 := .close 50 0x209792a69083a2538072528196406485607286219670612076826072862161207682607286216120768260728621612076826072862161207653607276516320612090836072a28182717651a84160212130a54380727581548184714371827132707130
private theorem box35120_3_gram46_checked : box35120_3_gram46.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box35120_3_gram46_run (by decide +kernel)

def box35120_3_gram44 : Tree 11 := .split 6 0x928382712130328780737130 0 7 (170209619367749) box35120_3_gram45 box35120_3_gram46
private theorem box35120_3_gram44_checked : box35120_3_gram44.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram44_run box35120_3_gram44_left_eq box35120_3_gram44_right_eq box35120_3_gram45_checked box35120_3_gram46_checked

def box35120_3_gram32 : Tree 11 := .split 0 0x0 3 7 (146150007504197) box35120_3_gram33 box35120_3_gram44
private theorem box35120_3_gram32_checked : box35120_3_gram32.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram32_run box35120_3_gram32_left_eq box35120_3_gram32_right_eq box35120_3_gram33_checked box35120_3_gram44_checked

def box35120_3_gram22 : Tree 11 := .split 0 0x0 0 7 (144482044541165) box35120_3_gram23 box35120_3_gram32
private theorem box35120_3_gram22_checked : box35120_3_gram22.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram22_run box35120_3_gram22_left_eq box35120_3_gram22_right_eq box35120_3_gram23_checked box35120_3_gram32_checked

def box35120_3_gram8 : Tree 11 := .split 1 0x6072 3 7 (96362820814061) box35120_3_gram9 box35120_3_gram22
private theorem box35120_3_gram8_checked : box35120_3_gram8.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box35120_3_gram8_run box35120_3_gram8_left_eq box35120_3_gram8_right_eq box35120_3_gram9_checked box35120_3_gram22_checked

def box35120_3_gram0 : Tree 11 := .split 10 0x6320321063856185958391835481803150312130 0 7 (93026894887998) box35120_3_gram1 box35120_3_gram8
private theorem box35120_3_gram0_checked : box35120_3_gram0.checkToFrom row35120Orientation.signs (fun _ => false) box35120_3_start = true :=
  Tree.checkToFrom_split_eq box35120_3_gram0_run box35120_3_gram0_left_eq box35120_3_gram0_right_eq box35120_3_gram1_checked box35120_3_gram8_checked

def box35120_3 : CoherenceTree 11 := .box box35120_3_gram0

theorem box35120_3_checked : box35120_3.withAngles row35120Pattern row35120Orientation.signs row35120Cuts
    (fun _ _ => false) (195507329128337, 195937194194333) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35120Pattern) (s := row35120Orientation.signs) (cuts := row35120Cuts)
    (finish := (fun _ _ => false)) (b := (195507329128337, 195937194194333)) (t := box35120_3_gram0)
    box35120_3_start_eq box35120_3_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
