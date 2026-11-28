module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box26356_6_start : Option (Grid 12) := box26356_6_startRows.map Grid.ofRows
private theorem box26356_6_start_eq : (some (angleStart row26356Pattern row26356Cuts (206004498580110, 206373934487043))) = box26356_6_start := by decide +kernel

private def box26356_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_start.bind (run row26356Orientation.signs 8 0x86b4549350939153b043904352618531))).map Grid.toRows)
private def box26356_6_gram0_run0 : Option (Grid 12) := box26356_6_gram0_run0Rows.map Grid.ofRows
private theorem box26356_6_gram0_run0_eq : (box26356_6_start.bind (run row26356Orientation.signs 8 0x86b4549350939153b043904352618531)) = box26356_6_gram0_run0 := by decide +kernel

private theorem box26356_6_gram0_run : box26356_6_start.bind (run row26356Orientation.signs 8 0x86b4549350939153b043904352618531) = box26356_6_gram0_run0 :=
  box26356_6_gram0_run0_eq

private def box26356_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram0_run0 0 0 0 7 (113219021286510) false).map Grid.toRows)
private def box26356_6_gram0_left : Option (Grid 12) := box26356_6_gram0_leftRows.map Grid.ofRows
private theorem box26356_6_gram0_left_eq : splitChild? row26356Orientation.signs box26356_6_gram0_run0 0 0 0 7 (113219021286510) false = box26356_6_gram0_left := by decide +kernel

private def box26356_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram0_run0 0 0 0 7 (113219021286510) true).map Grid.toRows)
private def box26356_6_gram0_right : Option (Grid 12) := box26356_6_gram0_rightRows.map Grid.ofRows
private theorem box26356_6_gram0_right_eq : splitChild? row26356Orientation.signs box26356_6_gram0_run0 0 0 0 7 (113219021286510) true = box26356_6_gram0_right := by decide +kernel

private theorem box26356_6_gram1_run : box26356_6_gram0_left.bind (run row26356Orientation.signs 0 0x0) = box26356_6_gram0_left :=
  run_from_zero row26356Orientation.signs 0 box26356_6_gram0_left

private def box26356_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram0_left 0 0 4 7 (-115447380884958) false).map Grid.toRows)
private def box26356_6_gram1_left : Option (Grid 12) := box26356_6_gram1_leftRows.map Grid.ofRows
private theorem box26356_6_gram1_left_eq : splitChild? row26356Orientation.signs box26356_6_gram0_left 0 0 4 7 (-115447380884958) false = box26356_6_gram1_left := by decide +kernel

private def box26356_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram0_left 0 0 4 7 (-115447380884958) true).map Grid.toRows)
private def box26356_6_gram1_right : Option (Grid 12) := box26356_6_gram1_rightRows.map Grid.ofRows
private theorem box26356_6_gram1_right_eq : splitChild? row26356Orientation.signs box26356_6_gram0_left 0 0 4 7 (-115447380884958) true = box26356_6_gram1_right := by decide +kernel

private def box26356_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram1_left.bind (run row26356Orientation.signs 20 0x70b880b7b097b0877094b7848074b054905450735041749073407430541070949053543050737340))).map Grid.toRows)
private def box26356_6_gram2_run0 : Option (Grid 12) := box26356_6_gram2_run0Rows.map Grid.ofRows
private theorem box26356_6_gram2_run0_eq : (box26356_6_gram1_left.bind (run row26356Orientation.signs 20 0x70b880b7b097b0877094b7848074b054905450735041749073407430541070949053543050737340)) = box26356_6_gram2_run0 := by decide +kernel

private theorem box26356_6_gram2_run : box26356_6_gram1_left.bind (run row26356Orientation.signs 20 0x70b880b7b097b0877094b7848074b054905450735041749073407430541070949053543050737340) = box26356_6_gram2_run0 :=
  box26356_6_gram2_run0_eq

def box26356_6_gram2 : Tree 12 := .close 20 0x70b880b7b097b0877094b7848074b054905450735041749073407430541070949053543050737340
private theorem box26356_6_gram2_checked : box26356_6_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_6_gram2_run (by decide +kernel)

private def box26356_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470))).map Grid.toRows)
private def box26356_6_gram3_run0 : Option (Grid 12) := box26356_6_gram3_run0Rows.map Grid.ofRows
private theorem box26356_6_gram3_run0_eq : (box26356_6_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470)) = box26356_6_gram3_run0 := by decide +kernel

private theorem box26356_6_gram3_run : box26356_6_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470) = box26356_6_gram3_run0 :=
  box26356_6_gram3_run0_eq

def box26356_6_gram3 : Tree 12 := .close 3 0x507450415470
private theorem box26356_6_gram3_checked : box26356_6_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box26356_6_gram3_run (by decide +kernel)

def box26356_6_gram1 : Tree 12 := .split 0 0x0 4 7 (-115447380884958) box26356_6_gram2 box26356_6_gram3
private theorem box26356_6_gram1_checked : box26356_6_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_6_gram1_run box26356_6_gram1_left_eq box26356_6_gram1_right_eq box26356_6_gram2_checked box26356_6_gram3_checked

private theorem box26356_6_gram4_run : box26356_6_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_6_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_6_gram0_right

private def box26356_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram0_right 0 0 4 7 (-115447380884958) false).map Grid.toRows)
private def box26356_6_gram4_left : Option (Grid 12) := box26356_6_gram4_leftRows.map Grid.ofRows
private theorem box26356_6_gram4_left_eq : splitChild? row26356Orientation.signs box26356_6_gram0_right 0 0 4 7 (-115447380884958) false = box26356_6_gram4_left := by decide +kernel

private def box26356_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram0_right 0 0 4 7 (-115447380884958) true).map Grid.toRows)
private def box26356_6_gram4_right : Option (Grid 12) := box26356_6_gram4_rightRows.map Grid.ofRows
private theorem box26356_6_gram4_right_eq : splitChild? row26356Orientation.signs box26356_6_gram0_right 0 0 4 7 (-115447380884958) true = box26356_6_gram4_right := by decide +kernel

private def box26356_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram4_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_6_gram5_run0 : Option (Grid 12) := box26356_6_gram5_run0Rows.map Grid.ofRows
private theorem box26356_6_gram5_run0_eq : (box26356_6_gram4_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_6_gram5_run0 := by decide +kernel

private theorem box26356_6_gram5_run : box26356_6_gram4_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_6_gram5_run0 :=
  box26356_6_gram5_run0_eq

private def box26356_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram5_run0 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box26356_6_gram5_left : Option (Grid 12) := box26356_6_gram5_leftRows.map Grid.ofRows
private theorem box26356_6_gram5_left_eq : splitChild? row26356Orientation.signs box26356_6_gram5_run0 0 0 0 7 (159796477886776) false = box26356_6_gram5_left := by decide +kernel

private def box26356_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram5_run0 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box26356_6_gram5_right : Option (Grid 12) := box26356_6_gram5_rightRows.map Grid.ofRows
private theorem box26356_6_gram5_right_eq : splitChild? row26356Orientation.signs box26356_6_gram5_run0 0 0 0 7 (159796477886776) true = box26356_6_gram5_right := by decide +kernel

private def box26356_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340))).map Grid.toRows)
private def box26356_6_gram6_run0 : Option (Grid 12) := box26356_6_gram6_run0Rows.map Grid.ofRows
private theorem box26356_6_gram6_run0_eq : (box26356_6_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340)) = box26356_6_gram6_run0 := by decide +kernel

private theorem box26356_6_gram6_run : box26356_6_gram5_left.bind (run row26356Orientation.signs 3 0x527332707340) = box26356_6_gram6_run0 :=
  box26356_6_gram6_run0_eq

private def box26356_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram6_run0 0 0 4 7 (-160910657686001) false).map Grid.toRows)
private def box26356_6_gram6_left : Option (Grid 12) := box26356_6_gram6_leftRows.map Grid.ofRows
private theorem box26356_6_gram6_left_eq : splitChild? row26356Orientation.signs box26356_6_gram6_run0 0 0 4 7 (-160910657686001) false = box26356_6_gram6_left := by decide +kernel

private def box26356_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram6_run0 0 0 4 7 (-160910657686001) true).map Grid.toRows)
private def box26356_6_gram6_right : Option (Grid 12) := box26356_6_gram6_rightRows.map Grid.ofRows
private theorem box26356_6_gram6_right_eq : splitChild? row26356Orientation.signs box26356_6_gram6_run0 0 0 4 7 (-160910657686001) true = box26356_6_gram6_right := by decide +kernel

private def box26356_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram6_left.bind (run row26356Orientation.signs 32 0xb083804384b1b341b041b140b187b195b0848073b0439140b587b39585738473907390729273854132907364907263409273607276947364964063406310b587548771946072913285417694b57396402130b087b784b384718485738473927392536072327076407340))).map Grid.toRows)
private def box26356_6_gram7_run0 : Option (Grid 12) := box26356_6_gram7_run0Rows.map Grid.ofRows
private theorem box26356_6_gram7_run0_eq : (box26356_6_gram6_left.bind (run row26356Orientation.signs 32 0xb083804384b1b341b041b140b187b195b0848073b0439140b587b39585738473907390729273854132907364907263409273607276947364964063406310b587548771946072913285417694b57396402130b087b784b384718485738473927392536072327076407340)) = box26356_6_gram7_run0 := by decide +kernel

private def box26356_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram7_run0.bind (run row26356Orientation.signs 21 0xb083804384b1b341b041b140b187b195b0848073b0439140b587b3958573847390739072927385413290))).map Grid.toRows)
private def box26356_6_gram7_run32 : Option (Grid 12) := box26356_6_gram7_run32Rows.map Grid.ofRows
private theorem box26356_6_gram7_run32_eq : (box26356_6_gram7_run0.bind (run row26356Orientation.signs 21 0xb083804384b1b341b041b140b187b195b0848073b0439140b587b3958573847390739072927385413290)) = box26356_6_gram7_run32 := by decide +kernel

private theorem box26356_6_gram7_run : box26356_6_gram6_left.bind (run row26356Orientation.signs 53 0xb083804384b1b341b041b140b187b195b0848073b0439140b587b39585738473907390729273854132907364907263409273607276947364964063406310b587548771946072913285417694b57396402130b087b784b384718485738473927392536072327076407340) = box26356_6_gram7_run32 :=
  run_from_eq row26356Orientation.signs 32 21 0xb083804384b1b341b041b140b187b195b0848073b0439140b587b39585738473907390729273854132907364907263409273607276947364964063406310b587548771946072913285417694b57396402130b087b784b384718485738473927392536072327076407340 box26356_6_gram7_run0_eq (box26356_6_gram7_run32_eq)

def box26356_6_gram7 : Tree 12 := .close 53 0xb083804384b1b341b041b140b187b195b0848073b0439140b587b39585738473907390729273854132907364907263409273607276947364964063406310b587548771946072913285417694b57396402130b087b784b384718485738473927392536072327076407340
private theorem box26356_6_gram7_checked : box26356_6_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box26356_6_gram7_run (by decide +kernel)

private def box26356_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram6_right.bind (run row26356Orientation.signs 1 0x7194))).map Grid.toRows)
private def box26356_6_gram8_run0 : Option (Grid 12) := box26356_6_gram8_run0Rows.map Grid.ofRows
private theorem box26356_6_gram8_run0_eq : (box26356_6_gram6_right.bind (run row26356Orientation.signs 1 0x7194)) = box26356_6_gram8_run0 := by decide +kernel

private theorem box26356_6_gram8_run : box26356_6_gram6_right.bind (run row26356Orientation.signs 1 0x7194) = box26356_6_gram8_run0 :=
  box26356_6_gram8_run0_eq

private def box26356_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram8_run0 0 0 0 7 (136507749586643) false).map Grid.toRows)
private def box26356_6_gram8_left : Option (Grid 12) := box26356_6_gram8_leftRows.map Grid.ofRows
private theorem box26356_6_gram8_left_eq : splitChild? row26356Orientation.signs box26356_6_gram8_run0 0 0 0 7 (136507749586643) false = box26356_6_gram8_left := by decide +kernel

private def box26356_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram8_run0 0 0 0 7 (136507749586643) true).map Grid.toRows)
private def box26356_6_gram8_right : Option (Grid 12) := box26356_6_gram8_rightRows.map Grid.ofRows
private theorem box26356_6_gram8_right_eq : splitChild? row26356Orientation.signs box26356_6_gram8_run0 0 0 0 7 (136507749586643) true = box26356_6_gram8_right := by decide +kernel

private def box26356_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130))).map Grid.toRows)
private def box26356_6_gram9_run0 : Option (Grid 12) := box26356_6_gram9_run0Rows.map Grid.ofRows
private theorem box26356_6_gram9_run0_eq : (box26356_6_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130)) = box26356_6_gram9_run0 := by decide +kernel

private theorem box26356_6_gram9_run : box26356_6_gram8_left.bind (run row26356Orientation.signs 9 0x709490749054547154305073734071407130) = box26356_6_gram9_run0 :=
  box26356_6_gram9_run0_eq

def box26356_6_gram9 : Tree 12 := .close 9 0x709490749054547154305073734071407130
private theorem box26356_6_gram9_checked : box26356_6_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box26356_6_gram9_run (by decide +kernel)

private def box26356_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram8_right.bind (run row26356Orientation.signs 9 0x719491329273925321305273327073407130))).map Grid.toRows)
private def box26356_6_gram10_run0 : Option (Grid 12) := box26356_6_gram10_run0Rows.map Grid.ofRows
private theorem box26356_6_gram10_run0_eq : (box26356_6_gram8_right.bind (run row26356Orientation.signs 9 0x719491329273925321305273327073407130)) = box26356_6_gram10_run0 := by decide +kernel

private theorem box26356_6_gram10_run : box26356_6_gram8_right.bind (run row26356Orientation.signs 9 0x719491329273925321305273327073407130) = box26356_6_gram10_run0 :=
  box26356_6_gram10_run0_eq

private def box26356_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram10_run0 0 0 4 7 (-138179019285480) false).map Grid.toRows)
private def box26356_6_gram10_left : Option (Grid 12) := box26356_6_gram10_leftRows.map Grid.ofRows
private theorem box26356_6_gram10_left_eq : splitChild? row26356Orientation.signs box26356_6_gram10_run0 0 0 4 7 (-138179019285480) false = box26356_6_gram10_left := by decide +kernel

private def box26356_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram10_run0 0 0 4 7 (-138179019285480) true).map Grid.toRows)
private def box26356_6_gram10_right : Option (Grid 12) := box26356_6_gram10_rightRows.map Grid.ofRows
private theorem box26356_6_gram10_right_eq : splitChild? row26356Orientation.signs box26356_6_gram10_run0 0 0 4 7 (-138179019285480) true = box26356_6_gram10_right := by decide +kernel

private def box26356_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram10_left.bind (run row26356Orientation.signs 24 0x71b8b195b574b75475935493b78154717490739093407140b187b19571947094b5749174907490545043547173407140))).map Grid.toRows)
private def box26356_6_gram11_run0 : Option (Grid 12) := box26356_6_gram11_run0Rows.map Grid.ofRows
private theorem box26356_6_gram11_run0_eq : (box26356_6_gram10_left.bind (run row26356Orientation.signs 24 0x71b8b195b574b75475935493b78154717490739093407140b187b19571947094b5749174907490545043547173407140)) = box26356_6_gram11_run0 := by decide +kernel

private theorem box26356_6_gram11_run : box26356_6_gram10_left.bind (run row26356Orientation.signs 24 0x71b8b195b574b75475935493b78154717490739093407140b187b19571947094b5749174907490545043547173407140) = box26356_6_gram11_run0 :=
  box26356_6_gram11_run0_eq

def box26356_6_gram11 : Tree 12 := .close 24 0x71b8b195b574b75475935493b78154717490739093407140b187b19571947094b5749174907490545043547173407140
private theorem box26356_6_gram11_checked : box26356_6_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box26356_6_gram11_run (by decide +kernel)

private def box26356_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram10_right.bind (run row26356Orientation.signs 5 0x40979074905454717140))).map Grid.toRows)
private def box26356_6_gram12_run0 : Option (Grid 12) := box26356_6_gram12_run0Rows.map Grid.ofRows
private theorem box26356_6_gram12_run0_eq : (box26356_6_gram10_right.bind (run row26356Orientation.signs 5 0x40979074905454717140)) = box26356_6_gram12_run0 := by decide +kernel

private theorem box26356_6_gram12_run : box26356_6_gram10_right.bind (run row26356Orientation.signs 5 0x40979074905454717140) = box26356_6_gram12_run0 :=
  box26356_6_gram12_run0_eq

def box26356_6_gram12 : Tree 12 := .close 5 0x40979074905454717140
private theorem box26356_6_gram12_checked : box26356_6_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box26356_6_gram12_run (by decide +kernel)

def box26356_6_gram10 : Tree 12 := .split 9 0x719491329273925321305273327073407130 4 7 (-138179019285480) box26356_6_gram11 box26356_6_gram12
private theorem box26356_6_gram10_checked : box26356_6_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box26356_6_gram10_run box26356_6_gram10_left_eq box26356_6_gram10_right_eq box26356_6_gram11_checked box26356_6_gram12_checked

def box26356_6_gram8 : Tree 12 := .split 1 0x7194 0 7 (136507749586643) box26356_6_gram9 box26356_6_gram10
private theorem box26356_6_gram8_checked : box26356_6_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box26356_6_gram8_run box26356_6_gram8_left_eq box26356_6_gram8_right_eq box26356_6_gram9_checked box26356_6_gram10_checked

def box26356_6_gram6 : Tree 12 := .split 3 0x527332707340 4 7 (-160910657686001) box26356_6_gram7 box26356_6_gram8
private theorem box26356_6_gram6_checked : box26356_6_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box26356_6_gram6_run box26356_6_gram6_left_eq box26356_6_gram6_right_eq box26356_6_gram7_checked box26356_6_gram8_checked

private def box26356_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram5_right.bind (run row26356Orientation.signs 3 0xb08780747320))).map Grid.toRows)
private def box26356_6_gram13_run0 : Option (Grid 12) := box26356_6_gram13_run0Rows.map Grid.ofRows
private theorem box26356_6_gram13_run0_eq : (box26356_6_gram5_right.bind (run row26356Orientation.signs 3 0xb08780747320)) = box26356_6_gram13_run0 := by decide +kernel

private theorem box26356_6_gram13_run : box26356_6_gram5_right.bind (run row26356Orientation.signs 3 0xb08780747320) = box26356_6_gram13_run0 :=
  box26356_6_gram13_run0_eq

private def box26356_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram13_run0 0 0 4 7 (-160910657686001) false).map Grid.toRows)
private def box26356_6_gram13_left : Option (Grid 12) := box26356_6_gram13_leftRows.map Grid.ofRows
private theorem box26356_6_gram13_left_eq : splitChild? row26356Orientation.signs box26356_6_gram13_run0 0 0 4 7 (-160910657686001) false = box26356_6_gram13_left := by decide +kernel

private def box26356_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram13_run0 0 0 4 7 (-160910657686001) true).map Grid.toRows)
private def box26356_6_gram13_right : Option (Grid 12) := box26356_6_gram13_rightRows.map Grid.ofRows
private theorem box26356_6_gram13_right_eq : splitChild? row26356Orientation.signs box26356_6_gram13_run0 0 0 4 7 (-160910657686001) true = box26356_6_gram13_right := by decide +kernel

private def box26356_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram13_left.bind (run row26356Orientation.signs 32 0xb051b5415041546065ba50b9b58754879087b19591b4b684b184b08470849874b5736072703250818571984185417480b180864073408430813071307620b784b3847184b0848074847360727032327076407340))).map Grid.toRows)
private def box26356_6_gram14_run0 : Option (Grid 12) := box26356_6_gram14_run0Rows.map Grid.ofRows
private theorem box26356_6_gram14_run0_eq : (box26356_6_gram13_left.bind (run row26356Orientation.signs 32 0xb051b5415041546065ba50b9b58754879087b19591b4b684b184b08470849874b5736072703250818571984185417480b180864073408430813071307620b784b3847184b0848074847360727032327076407340)) = box26356_6_gram14_run0 := by decide +kernel

private def box26356_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram14_run0.bind (run row26356Orientation.signs 10 0xb051b5415041546065ba50b9b58754879087b195))).map Grid.toRows)
private def box26356_6_gram14_run32 : Option (Grid 12) := box26356_6_gram14_run32Rows.map Grid.ofRows
private theorem box26356_6_gram14_run32_eq : (box26356_6_gram14_run0.bind (run row26356Orientation.signs 10 0xb051b5415041546065ba50b9b58754879087b195)) = box26356_6_gram14_run32 := by decide +kernel

private theorem box26356_6_gram14_run : box26356_6_gram13_left.bind (run row26356Orientation.signs 42 0xb051b5415041546065ba50b9b58754879087b19591b4b684b184b08470849874b5736072703250818571984185417480b180864073408430813071307620b784b3847184b0848074847360727032327076407340) = box26356_6_gram14_run32 :=
  run_from_eq row26356Orientation.signs 32 10 0xb051b5415041546065ba50b9b58754879087b19591b4b684b184b08470849874b5736072703250818571984185417480b180864073408430813071307620b784b3847184b0848074847360727032327076407340 box26356_6_gram14_run0_eq (box26356_6_gram14_run32_eq)

def box26356_6_gram14 : Tree 12 := .close 42 0xb051b5415041546065ba50b9b58754879087b19591b4b684b184b08470849874b5736072703250818571984185417480b180864073408430813071307620b784b3847184b0848074847360727032327076407340
private theorem box26356_6_gram14_checked : box26356_6_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box26356_6_gram14_run (by decide +kernel)

private theorem box26356_6_gram15_run : box26356_6_gram13_right.bind (run row26356Orientation.signs 0 0x0) = box26356_6_gram13_right :=
  run_from_zero row26356Orientation.signs 0 box26356_6_gram13_right

private def box26356_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram13_right 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box26356_6_gram15_left : Option (Grid 12) := box26356_6_gram15_leftRows.map Grid.ofRows
private theorem box26356_6_gram15_left_eq : splitChild? row26356Orientation.signs box26356_6_gram13_right 0 0 0 7 (183085206186909) false = box26356_6_gram15_left := by decide +kernel

private def box26356_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram13_right 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box26356_6_gram15_right : Option (Grid 12) := box26356_6_gram15_rightRows.map Grid.ofRows
private theorem box26356_6_gram15_right_eq : splitChild? row26356Orientation.signs box26356_6_gram13_right 0 0 0 7 (183085206186909) true = box26356_6_gram15_right := by decide +kernel

private def box26356_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram15_left.bind (run row26356Orientation.signs 5 0x92537130527332707340))).map Grid.toRows)
private def box26356_6_gram16_run0 : Option (Grid 12) := box26356_6_gram16_run0Rows.map Grid.ofRows
private theorem box26356_6_gram16_run0_eq : (box26356_6_gram15_left.bind (run row26356Orientation.signs 5 0x92537130527332707340)) = box26356_6_gram16_run0 := by decide +kernel

private theorem box26356_6_gram16_run : box26356_6_gram15_left.bind (run row26356Orientation.signs 5 0x92537130527332707340) = box26356_6_gram16_run0 :=
  box26356_6_gram16_run0_eq

private def box26356_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram16_run0 0 0 4 7 (-138179019285480) false).map Grid.toRows)
private def box26356_6_gram16_left : Option (Grid 12) := box26356_6_gram16_leftRows.map Grid.ofRows
private theorem box26356_6_gram16_left_eq : splitChild? row26356Orientation.signs box26356_6_gram16_run0 0 0 4 7 (-138179019285480) false = box26356_6_gram16_left := by decide +kernel

private def box26356_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram16_run0 0 0 4 7 (-138179019285480) true).map Grid.toRows)
private def box26356_6_gram16_right : Option (Grid 12) := box26356_6_gram16_rightRows.map Grid.ofRows
private theorem box26356_6_gram16_right_eq : splitChild? row26356Orientation.signs box26356_6_gram16_run0 0 0 4 7 (-138179019285480) true = box26356_6_gram16_right := by decide +kernel

private def box26356_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram16_left.bind (run row26356Orientation.signs 32 0x804384b1b481847171b8b19580b4b084b5718471b04171b8b195b541b195b573b384b1847364847163407620b1877194b143607291327130213076206310b784b38492738073607284713270764073407140))).map Grid.toRows)
private def box26356_6_gram17_run0 : Option (Grid 12) := box26356_6_gram17_run0Rows.map Grid.ofRows
private theorem box26356_6_gram17_run0_eq : (box26356_6_gram16_left.bind (run row26356Orientation.signs 32 0x804384b1b481847171b8b19580b4b084b5718471b04171b8b195b541b195b573b384b1847364847163407620b1877194b143607291327130213076206310b784b38492738073607284713270764073407140)) = box26356_6_gram17_run0 := by decide +kernel

private def box26356_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram17_run0.bind (run row26356Orientation.signs 9 0x804384b1b481847171b8b19580b4b084b571))).map Grid.toRows)
private def box26356_6_gram17_run32 : Option (Grid 12) := box26356_6_gram17_run32Rows.map Grid.ofRows
private theorem box26356_6_gram17_run32_eq : (box26356_6_gram17_run0.bind (run row26356Orientation.signs 9 0x804384b1b481847171b8b19580b4b084b571)) = box26356_6_gram17_run32 := by decide +kernel

private theorem box26356_6_gram17_run : box26356_6_gram16_left.bind (run row26356Orientation.signs 41 0x804384b1b481847171b8b19580b4b084b5718471b04171b8b195b541b195b573b384b1847364847163407620b1877194b143607291327130213076206310b784b38492738073607284713270764073407140) = box26356_6_gram17_run32 :=
  run_from_eq row26356Orientation.signs 32 9 0x804384b1b481847171b8b19580b4b084b5718471b04171b8b195b541b195b573b384b1847364847163407620b1877194b143607291327130213076206310b784b38492738073607284713270764073407140 box26356_6_gram17_run0_eq (box26356_6_gram17_run32_eq)

def box26356_6_gram17 : Tree 12 := .close 41 0x804384b1b481847171b8b19580b4b084b5718471b04171b8b195b541b195b573b384b1847364847163407620b1877194b143607291327130213076206310b784b38492738073607284713270764073407140
private theorem box26356_6_gram17_checked : box26356_6_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box26356_6_gram17_run (by decide +kernel)

private def box26356_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram16_right.bind (run row26356Orientation.signs 17 0xb0838073804384b18471b341b04173b8b187b395b1957194b574b754915454717140))).map Grid.toRows)
private def box26356_6_gram18_run0 : Option (Grid 12) := box26356_6_gram18_run0Rows.map Grid.ofRows
private theorem box26356_6_gram18_run0_eq : (box26356_6_gram16_right.bind (run row26356Orientation.signs 17 0xb0838073804384b18471b341b04173b8b187b395b1957194b574b754915454717140)) = box26356_6_gram18_run0 := by decide +kernel

private theorem box26356_6_gram18_run : box26356_6_gram16_right.bind (run row26356Orientation.signs 17 0xb0838073804384b18471b341b04173b8b187b395b1957194b574b754915454717140) = box26356_6_gram18_run0 :=
  box26356_6_gram18_run0_eq

def box26356_6_gram18 : Tree 12 := .close 17 0xb0838073804384b18471b341b04173b8b187b395b1957194b574b754915454717140
private theorem box26356_6_gram18_checked : box26356_6_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box26356_6_gram18_run (by decide +kernel)

def box26356_6_gram16 : Tree 12 := .split 5 0x92537130527332707340 4 7 (-138179019285480) box26356_6_gram17 box26356_6_gram18
private theorem box26356_6_gram16_checked : box26356_6_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box26356_6_gram16_run box26356_6_gram16_left_eq box26356_6_gram16_right_eq box26356_6_gram17_checked box26356_6_gram18_checked

private def box26356_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram15_right.bind (run row26356Orientation.signs 13 0x927392536072713021307620b087527360723270764073407320))).map Grid.toRows)
private def box26356_6_gram19_run0 : Option (Grid 12) := box26356_6_gram19_run0Rows.map Grid.ofRows
private theorem box26356_6_gram19_run0_eq : (box26356_6_gram15_right.bind (run row26356Orientation.signs 13 0x927392536072713021307620b087527360723270764073407320)) = box26356_6_gram19_run0 := by decide +kernel

private theorem box26356_6_gram19_run : box26356_6_gram15_right.bind (run row26356Orientation.signs 13 0x927392536072713021307620b087527360723270764073407320) = box26356_6_gram19_run0 :=
  box26356_6_gram19_run0_eq

private def box26356_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram19_run0 0 0 4 7 (-138179019285480) false).map Grid.toRows)
private def box26356_6_gram19_left : Option (Grid 12) := box26356_6_gram19_leftRows.map Grid.ofRows
private theorem box26356_6_gram19_left_eq : splitChild? row26356Orientation.signs box26356_6_gram19_run0 0 0 4 7 (-138179019285480) false = box26356_6_gram19_left := by decide +kernel

private def box26356_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram19_run0 0 0 4 7 (-138179019285480) true).map Grid.toRows)
private def box26356_6_gram19_right : Option (Grid 12) := box26356_6_gram19_rightRows.map Grid.ofRows
private theorem box26356_6_gram19_right_eq : splitChild? row26356Orientation.signs box26356_6_gram19_run0 0 0 4 7 (-138179019285480) true = box26356_6_gram19_right := by decide +kernel

private def box26356_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram19_left.bind (run row26356Orientation.signs 32 0x8541546065ba85b950b9b5879087b08498749873b5738573607270325371984150413270b64073408430813071307620b784b384b0848074847354739173507371436072913270323270764073407620))).map Grid.toRows)
private def box26356_6_gram20_run0 : Option (Grid 12) := box26356_6_gram20_run0Rows.map Grid.ofRows
private theorem box26356_6_gram20_run0_eq : (box26356_6_gram19_left.bind (run row26356Orientation.signs 32 0x8541546065ba85b950b9b5879087b08498749873b5738573607270325371984150413270b64073408430813071307620b784b384b0848074847354739173507371436072913270323270764073407620)) = box26356_6_gram20_run0 := by decide +kernel

private def box26356_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram20_run0.bind (run row26356Orientation.signs 8 0x8541546065ba85b950b9b5879087b084))).map Grid.toRows)
private def box26356_6_gram20_run32 : Option (Grid 12) := box26356_6_gram20_run32Rows.map Grid.ofRows
private theorem box26356_6_gram20_run32_eq : (box26356_6_gram20_run0.bind (run row26356Orientation.signs 8 0x8541546065ba85b950b9b5879087b084)) = box26356_6_gram20_run32 := by decide +kernel

private theorem box26356_6_gram20_run : box26356_6_gram19_left.bind (run row26356Orientation.signs 40 0x8541546065ba85b950b9b5879087b08498749873b5738573607270325371984150413270b64073408430813071307620b784b384b0848074847354739173507371436072913270323270764073407620) = box26356_6_gram20_run32 :=
  run_from_eq row26356Orientation.signs 32 8 0x8541546065ba85b950b9b5879087b08498749873b5738573607270325371984150413270b64073408430813071307620b784b384b0848074847354739173507371436072913270323270764073407620 box26356_6_gram20_run0_eq (box26356_6_gram20_run32_eq)

def box26356_6_gram20 : Tree 12 := .close 40 0x8541546065ba85b950b9b5879087b08498749873b5738573607270325371984150413270b64073408430813071307620b784b384b0848074847354739173507371436072913270323270764073407620
private theorem box26356_6_gram20_checked : box26356_6_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box26356_6_gram20_run (by decide +kernel)

private def box26356_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram19_right.bind (run row26356Orientation.signs 5 0xb3846072847171407620))).map Grid.toRows)
private def box26356_6_gram21_run0 : Option (Grid 12) := box26356_6_gram21_run0Rows.map Grid.ofRows
private theorem box26356_6_gram21_run0_eq : (box26356_6_gram19_right.bind (run row26356Orientation.signs 5 0xb3846072847171407620)) = box26356_6_gram21_run0 := by decide +kernel

private theorem box26356_6_gram21_run : box26356_6_gram19_right.bind (run row26356Orientation.signs 5 0xb3846072847171407620) = box26356_6_gram21_run0 :=
  box26356_6_gram21_run0_eq

private def box26356_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram21_run0 0 0 0 7 (194729570336976) false).map Grid.toRows)
private def box26356_6_gram21_left : Option (Grid 12) := box26356_6_gram21_leftRows.map Grid.ofRows
private theorem box26356_6_gram21_left_eq : splitChild? row26356Orientation.signs box26356_6_gram21_run0 0 0 0 7 (194729570336976) false = box26356_6_gram21_left := by decide +kernel

private def box26356_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram21_run0 0 0 0 7 (194729570336976) true).map Grid.toRows)
private def box26356_6_gram21_right : Option (Grid 12) := box26356_6_gram21_rightRows.map Grid.ofRows
private theorem box26356_6_gram21_right_eq : splitChild? row26356Orientation.signs box26356_6_gram21_run0 0 0 0 7 (194729570336976) true = box26356_6_gram21_right := by decide +kernel

private def box26356_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram21_left.bind (run row26356Orientation.signs 19 0xb083804384b18471b341b04171b8b195b571b187b195b384b574b75491548471547171407130))).map Grid.toRows)
private def box26356_6_gram22_run0 : Option (Grid 12) := box26356_6_gram22_run0Rows.map Grid.ofRows
private theorem box26356_6_gram22_run0_eq : (box26356_6_gram21_left.bind (run row26356Orientation.signs 19 0xb083804384b18471b341b04171b8b195b571b187b195b384b574b75491548471547171407130)) = box26356_6_gram22_run0 := by decide +kernel

private theorem box26356_6_gram22_run : box26356_6_gram21_left.bind (run row26356Orientation.signs 19 0xb083804384b18471b341b04171b8b195b571b187b195b384b574b75491548471547171407130) = box26356_6_gram22_run0 :=
  box26356_6_gram22_run0_eq

def box26356_6_gram22 : Tree 12 := .close 19 0xb083804384b18471b341b04171b8b195b571b187b195b384b574b75491548471547171407130
private theorem box26356_6_gram22_checked : box26356_6_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box26356_6_gram22_run (by decide +kernel)

private def box26356_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram21_right.bind (run row26356Orientation.signs 32 0xb185b175817585b4b574b754b7838573845375815481b3415460b34065ba85b950b9b5879087b195b184b0849873b573857360729832547153718271b04150417621b640614084307130213085b9b187b195b384b084917490745493b5735473927380735073607298329132847153718271327076407340713076207320))).map Grid.toRows)
private def box26356_6_gram23_run0 : Option (Grid 12) := box26356_6_gram23_run0Rows.map Grid.ofRows
private theorem box26356_6_gram23_run0_eq : (box26356_6_gram21_right.bind (run row26356Orientation.signs 32 0xb185b175817585b4b574b754b7838573845375815481b3415460b34065ba85b950b9b5879087b195b184b0849873b573857360729832547153718271b04150417621b640614084307130213085b9b187b195b384b084917490745493b5735473927380735073607298329132847153718271327076407340713076207320)) = box26356_6_gram23_run0 := by decide +kernel

private def box26356_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram23_run0.bind (run row26356Orientation.signs 31 0xb185b175817585b4b574b754b7838573845375815481b3415460b34065ba85b950b9b5879087b195b184b0849873b573857360729832547153718271b041))).map Grid.toRows)
private def box26356_6_gram23_run32 : Option (Grid 12) := box26356_6_gram23_run32Rows.map Grid.ofRows
private theorem box26356_6_gram23_run32_eq : (box26356_6_gram23_run0.bind (run row26356Orientation.signs 31 0xb185b175817585b4b574b754b7838573845375815481b3415460b34065ba85b950b9b5879087b195b184b0849873b573857360729832547153718271b041)) = box26356_6_gram23_run32 := by decide +kernel

private theorem box26356_6_gram23_run : box26356_6_gram21_right.bind (run row26356Orientation.signs 63 0xb185b175817585b4b574b754b7838573845375815481b3415460b34065ba85b950b9b5879087b195b184b0849873b573857360729832547153718271b04150417621b640614084307130213085b9b187b195b384b084917490745493b5735473927380735073607298329132847153718271327076407340713076207320) = box26356_6_gram23_run32 :=
  run_from_eq row26356Orientation.signs 32 31 0xb185b175817585b4b574b754b7838573845375815481b3415460b34065ba85b950b9b5879087b195b184b0849873b573857360729832547153718271b04150417621b640614084307130213085b9b187b195b384b084917490745493b5735473927380735073607298329132847153718271327076407340713076207320 box26356_6_gram23_run0_eq (box26356_6_gram23_run32_eq)

def box26356_6_gram23 : Tree 12 := .close 63 0xb185b175817585b4b574b754b7838573845375815481b3415460b34065ba85b950b9b5879087b195b184b0849873b573857360729832547153718271b04150417621b640614084307130213085b9b187b195b384b084917490745493b5735473927380735073607298329132847153718271327076407340713076207320
private theorem box26356_6_gram23_checked : box26356_6_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box26356_6_gram23_run (by decide +kernel)

def box26356_6_gram21 : Tree 12 := .split 5 0xb3846072847171407620 0 7 (194729570336976) box26356_6_gram22 box26356_6_gram23
private theorem box26356_6_gram21_checked : box26356_6_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box26356_6_gram21_run box26356_6_gram21_left_eq box26356_6_gram21_right_eq box26356_6_gram22_checked box26356_6_gram23_checked

def box26356_6_gram19 : Tree 12 := .split 13 0x927392536072713021307620b087527360723270764073407320 4 7 (-138179019285480) box26356_6_gram20 box26356_6_gram21
private theorem box26356_6_gram19_checked : box26356_6_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box26356_6_gram19_run box26356_6_gram19_left_eq box26356_6_gram19_right_eq box26356_6_gram20_checked box26356_6_gram21_checked

def box26356_6_gram15 : Tree 12 := .split 0 0x0 0 7 (183085206186909) box26356_6_gram16 box26356_6_gram19
private theorem box26356_6_gram15_checked : box26356_6_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box26356_6_gram15_run box26356_6_gram15_left_eq box26356_6_gram15_right_eq box26356_6_gram16_checked box26356_6_gram19_checked

def box26356_6_gram13 : Tree 12 := .split 3 0xb08780747320 4 7 (-160910657686001) box26356_6_gram14 box26356_6_gram15
private theorem box26356_6_gram13_checked : box26356_6_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box26356_6_gram13_run box26356_6_gram13_left_eq box26356_6_gram13_right_eq box26356_6_gram14_checked box26356_6_gram15_checked

def box26356_6_gram5 : Tree 12 := .split 1 0xb784 0 7 (159796477886776) box26356_6_gram6 box26356_6_gram13
private theorem box26356_6_gram5_checked : box26356_6_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box26356_6_gram5_run box26356_6_gram5_left_eq box26356_6_gram5_right_eq box26356_6_gram6_checked box26356_6_gram13_checked

private theorem box26356_6_gram24_run : box26356_6_gram4_right.bind (run row26356Orientation.signs 0 0x0) = box26356_6_gram4_right :=
  run_from_zero row26356Orientation.signs 0 box26356_6_gram4_right

private def box26356_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram4_right 0 0 0 7 (159796477886776) false).map Grid.toRows)
private def box26356_6_gram24_left : Option (Grid 12) := box26356_6_gram24_leftRows.map Grid.ofRows
private theorem box26356_6_gram24_left_eq : splitChild? row26356Orientation.signs box26356_6_gram4_right 0 0 0 7 (159796477886776) false = box26356_6_gram24_left := by decide +kernel

private def box26356_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram4_right 0 0 0 7 (159796477886776) true).map Grid.toRows)
private def box26356_6_gram24_right : Option (Grid 12) := box26356_6_gram24_rightRows.map Grid.ofRows
private theorem box26356_6_gram24_right_eq : splitChild? row26356Orientation.signs box26356_6_gram4_right 0 0 0 7 (159796477886776) true = box26356_6_gram24_right := by decide +kernel

private def box26356_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram24_left.bind (run row26356Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26356_6_gram25_run0 : Option (Grid 12) := box26356_6_gram25_run0Rows.map Grid.ofRows
private theorem box26356_6_gram25_run0_eq : (box26356_6_gram24_left.bind (run row26356Orientation.signs 2 0x71307340)) = box26356_6_gram25_run0 := by decide +kernel

private theorem box26356_6_gram25_run : box26356_6_gram24_left.bind (run row26356Orientation.signs 2 0x71307340) = box26356_6_gram25_run0 :=
  box26356_6_gram25_run0_eq

private def box26356_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram25_run0 0 0 4 7 (-69984104083916) false).map Grid.toRows)
private def box26356_6_gram25_left : Option (Grid 12) := box26356_6_gram25_leftRows.map Grid.ofRows
private theorem box26356_6_gram25_left_eq : splitChild? row26356Orientation.signs box26356_6_gram25_run0 0 0 4 7 (-69984104083916) false = box26356_6_gram25_left := by decide +kernel

private def box26356_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram25_run0 0 0 4 7 (-69984104083916) true).map Grid.toRows)
private def box26356_6_gram25_right : Option (Grid 12) := box26356_6_gram25_rightRows.map Grid.ofRows
private theorem box26356_6_gram25_right_eq : splitChild? row26356Orientation.signs box26356_6_gram25_run0 0 0 4 7 (-69984104083916) true = box26356_6_gram25_right := by decide +kernel

private def box26356_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram25_left.bind (run row26356Orientation.signs 17 0x7431749073b871b8b387b395b1957194b5749074b754735491549054504354717140))).map Grid.toRows)
private def box26356_6_gram26_run0 : Option (Grid 12) := box26356_6_gram26_run0Rows.map Grid.ofRows
private theorem box26356_6_gram26_run0_eq : (box26356_6_gram25_left.bind (run row26356Orientation.signs 17 0x7431749073b871b8b387b395b1957194b5749074b754735491549054504354717140)) = box26356_6_gram26_run0 := by decide +kernel

private theorem box26356_6_gram26_run : box26356_6_gram25_left.bind (run row26356Orientation.signs 17 0x7431749073b871b8b387b395b1957194b5749074b754735491549054504354717140) = box26356_6_gram26_run0 :=
  box26356_6_gram26_run0_eq

def box26356_6_gram26 : Tree 12 := .close 17 0x7431749073b871b8b387b395b1957194b5749074b754735491549054504354717140
private theorem box26356_6_gram26_checked : box26356_6_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box26356_6_gram26_run (by decide +kernel)

private def box26356_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram25_right.bind (run row26356Orientation.signs 4 0x5094507454717140))).map Grid.toRows)
private def box26356_6_gram27_run0 : Option (Grid 12) := box26356_6_gram27_run0Rows.map Grid.ofRows
private theorem box26356_6_gram27_run0_eq : (box26356_6_gram25_right.bind (run row26356Orientation.signs 4 0x5094507454717140)) = box26356_6_gram27_run0 := by decide +kernel

private theorem box26356_6_gram27_run : box26356_6_gram25_right.bind (run row26356Orientation.signs 4 0x5094507454717140) = box26356_6_gram27_run0 :=
  box26356_6_gram27_run0_eq

def box26356_6_gram27 : Tree 12 := .close 4 0x5094507454717140
private theorem box26356_6_gram27_checked : box26356_6_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box26356_6_gram27_run (by decide +kernel)

def box26356_6_gram25 : Tree 12 := .split 2 0x71307340 4 7 (-69984104083916) box26356_6_gram26 box26356_6_gram27
private theorem box26356_6_gram25_checked : box26356_6_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram24_left = true :=
  Tree.checkToFrom_split_eq box26356_6_gram25_run box26356_6_gram25_left_eq box26356_6_gram25_right_eq box26356_6_gram26_checked box26356_6_gram27_checked

private def box26356_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram24_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_6_gram28_run0 : Option (Grid 12) := box26356_6_gram28_run0Rows.map Grid.ofRows
private theorem box26356_6_gram28_run0_eq : (box26356_6_gram24_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_6_gram28_run0 := by decide +kernel

private theorem box26356_6_gram28_run : box26356_6_gram24_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_6_gram28_run0 :=
  box26356_6_gram28_run0_eq

private def box26356_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram28_run0 0 0 4 7 (-69984104083916) false).map Grid.toRows)
private def box26356_6_gram28_left : Option (Grid 12) := box26356_6_gram28_leftRows.map Grid.ofRows
private theorem box26356_6_gram28_left_eq : splitChild? row26356Orientation.signs box26356_6_gram28_run0 0 0 4 7 (-69984104083916) false = box26356_6_gram28_left := by decide +kernel

private def box26356_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram28_run0 0 0 4 7 (-69984104083916) true).map Grid.toRows)
private def box26356_6_gram28_right : Option (Grid 12) := box26356_6_gram28_rightRows.map Grid.ofRows
private theorem box26356_6_gram28_right_eq : splitChild? row26356Orientation.signs box26356_6_gram28_run0 0 0 4 7 (-69984104083916) true = box26356_6_gram28_right := by decide +kernel

private def box26356_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram28_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_6_gram29_run0 : Option (Grid 12) := box26356_6_gram29_run0Rows.map Grid.ofRows
private theorem box26356_6_gram29_run0_eq : (box26356_6_gram28_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_6_gram29_run0 := by decide +kernel

private theorem box26356_6_gram29_run : box26356_6_gram28_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_6_gram29_run0 :=
  box26356_6_gram29_run0_eq

private def box26356_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram29_run0 0 0 0 7 (183085206186909) false).map Grid.toRows)
private def box26356_6_gram29_left : Option (Grid 12) := box26356_6_gram29_leftRows.map Grid.ofRows
private theorem box26356_6_gram29_left_eq : splitChild? row26356Orientation.signs box26356_6_gram29_run0 0 0 0 7 (183085206186909) false = box26356_6_gram29_left := by decide +kernel

private def box26356_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram29_run0 0 0 0 7 (183085206186909) true).map Grid.toRows)
private def box26356_6_gram29_right : Option (Grid 12) := box26356_6_gram29_rightRows.map Grid.ofRows
private theorem box26356_6_gram29_right_eq : splitChild? row26356Orientation.signs box26356_6_gram29_run0 0 0 0 7 (183085206186909) true = box26356_6_gram29_right := by decide +kernel

private def box26356_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram29_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130))).map Grid.toRows)
private def box26356_6_gram30_run0 : Option (Grid 12) := box26356_6_gram30_run0Rows.map Grid.ofRows
private theorem box26356_6_gram30_run0_eq : (box26356_6_gram29_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130)) = box26356_6_gram30_run0 := by decide +kernel

private theorem box26356_6_gram30_run : box26356_6_gram29_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b187b195b574b7549154547171407130) = box26356_6_gram30_run0 :=
  box26356_6_gram30_run0_eq

def box26356_6_gram30 : Tree 12 := .close 11 0xb781b74171b8b187b195b574b7549154547171407130
private theorem box26356_6_gram30_checked : box26356_6_gram30.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box26356_6_gram30_run (by decide +kernel)

private def box26356_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram29_right.bind (run row26356Orientation.signs 2 0x71307320))).map Grid.toRows)
private def box26356_6_gram31_run0 : Option (Grid 12) := box26356_6_gram31_run0Rows.map Grid.ofRows
private theorem box26356_6_gram31_run0_eq : (box26356_6_gram29_right.bind (run row26356Orientation.signs 2 0x71307320)) = box26356_6_gram31_run0 := by decide +kernel

private theorem box26356_6_gram31_run : box26356_6_gram29_right.bind (run row26356Orientation.signs 2 0x71307320) = box26356_6_gram31_run0 :=
  box26356_6_gram31_run0_eq

private def box26356_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram31_run0 0 0 4 7 (-92715742484437) false).map Grid.toRows)
private def box26356_6_gram31_left : Option (Grid 12) := box26356_6_gram31_leftRows.map Grid.ofRows
private theorem box26356_6_gram31_left_eq : splitChild? row26356Orientation.signs box26356_6_gram31_run0 0 0 4 7 (-92715742484437) false = box26356_6_gram31_left := by decide +kernel

private def box26356_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_6_gram31_run0 0 0 4 7 (-92715742484437) true).map Grid.toRows)
private def box26356_6_gram31_right : Option (Grid 12) := box26356_6_gram31_rightRows.map Grid.ofRows
private theorem box26356_6_gram31_right_eq : splitChild? row26356Orientation.signs box26356_6_gram31_run0 0 0 4 7 (-92715742484437) true = box26356_6_gram31_right := by decide +kernel

private def box26356_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram31_left.bind (run row26356Orientation.signs 12 0xb781b74171b8b187b195b574b75491545471714071307340))).map Grid.toRows)
private def box26356_6_gram32_run0 : Option (Grid 12) := box26356_6_gram32_run0Rows.map Grid.ofRows
private theorem box26356_6_gram32_run0_eq : (box26356_6_gram31_left.bind (run row26356Orientation.signs 12 0xb781b74171b8b187b195b574b75491545471714071307340)) = box26356_6_gram32_run0 := by decide +kernel

private theorem box26356_6_gram32_run : box26356_6_gram31_left.bind (run row26356Orientation.signs 12 0xb781b74171b8b187b195b574b75491545471714071307340) = box26356_6_gram32_run0 :=
  box26356_6_gram32_run0_eq

def box26356_6_gram32 : Tree 12 := .close 12 0xb781b74171b8b187b195b574b75491545471714071307340
private theorem box26356_6_gram32_checked : box26356_6_gram32.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box26356_6_gram32_run (by decide +kernel)

private def box26356_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram31_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140))).map Grid.toRows)
private def box26356_6_gram33_run0 : Option (Grid 12) := box26356_6_gram33_run0Rows.map Grid.ofRows
private theorem box26356_6_gram33_run0_eq : (box26356_6_gram31_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140)) = box26356_6_gram33_run0 := by decide +kernel

private theorem box26356_6_gram33_run : box26356_6_gram31_right.bind (run row26356Orientation.signs 7 0x71b8b195b574b754915454717140) = box26356_6_gram33_run0 :=
  box26356_6_gram33_run0_eq

def box26356_6_gram33 : Tree 12 := .close 7 0x71b8b195b574b754915454717140
private theorem box26356_6_gram33_checked : box26356_6_gram33.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box26356_6_gram33_run (by decide +kernel)

def box26356_6_gram31 : Tree 12 := .split 2 0x71307320 4 7 (-92715742484437) box26356_6_gram32 box26356_6_gram33
private theorem box26356_6_gram31_checked : box26356_6_gram31.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box26356_6_gram31_run box26356_6_gram31_left_eq box26356_6_gram31_right_eq box26356_6_gram32_checked box26356_6_gram33_checked

def box26356_6_gram29 : Tree 12 := .split 1 0x7340 0 7 (183085206186909) box26356_6_gram30 box26356_6_gram31
private theorem box26356_6_gram29_checked : box26356_6_gram29.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram28_left = true :=
  Tree.checkToFrom_split_eq box26356_6_gram29_run box26356_6_gram29_left_eq box26356_6_gram29_right_eq box26356_6_gram30_checked box26356_6_gram31_checked

private def box26356_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_6_gram28_right.bind (run row26356Orientation.signs 5 0x75405410507450415497))).map Grid.toRows)
private def box26356_6_gram34_run0 : Option (Grid 12) := box26356_6_gram34_run0Rows.map Grid.ofRows
private theorem box26356_6_gram34_run0_eq : (box26356_6_gram28_right.bind (run row26356Orientation.signs 5 0x75405410507450415497)) = box26356_6_gram34_run0 := by decide +kernel

private theorem box26356_6_gram34_run : box26356_6_gram28_right.bind (run row26356Orientation.signs 5 0x75405410507450415497) = box26356_6_gram34_run0 :=
  box26356_6_gram34_run0_eq

def box26356_6_gram34 : Tree 12 := .close 5 0x75405410507450415497
private theorem box26356_6_gram34_checked : box26356_6_gram34.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram28_right = true :=
  Tree.checkToFrom_close_eq box26356_6_gram34_run (by decide +kernel)

def box26356_6_gram28 : Tree 12 := .split 1 0x7320 4 7 (-69984104083916) box26356_6_gram29 box26356_6_gram34
private theorem box26356_6_gram28_checked : box26356_6_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box26356_6_gram28_run box26356_6_gram28_left_eq box26356_6_gram28_right_eq box26356_6_gram29_checked box26356_6_gram34_checked

def box26356_6_gram24 : Tree 12 := .split 0 0x0 0 7 (159796477886776) box26356_6_gram25 box26356_6_gram28
private theorem box26356_6_gram24_checked : box26356_6_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box26356_6_gram24_run box26356_6_gram24_left_eq box26356_6_gram24_right_eq box26356_6_gram25_checked box26356_6_gram28_checked

def box26356_6_gram4 : Tree 12 := .split 0 0x0 4 7 (-115447380884958) box26356_6_gram5 box26356_6_gram24
private theorem box26356_6_gram4_checked : box26356_6_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_6_gram4_run box26356_6_gram4_left_eq box26356_6_gram4_right_eq box26356_6_gram5_checked box26356_6_gram24_checked

def box26356_6_gram0 : Tree 12 := .split 8 0x86b4549350939153b043904352618531 0 7 (113219021286510) box26356_6_gram1 box26356_6_gram4
private theorem box26356_6_gram0_checked : box26356_6_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_6_start = true :=
  Tree.checkToFrom_split_eq box26356_6_gram0_run box26356_6_gram0_left_eq box26356_6_gram0_right_eq box26356_6_gram1_checked box26356_6_gram4_checked

def box26356_6 : CoherenceTree 12 := .box box26356_6_gram0

theorem box26356_6_checked : box26356_6.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box26356_6_gram0)
    box26356_6_start_eq box26356_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
