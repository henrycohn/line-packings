module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21980Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21980 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21980_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21980Pattern row21980Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box21980_2_start : Option (Grid 12) := box21980_2_startRows.map Grid.ofRows
private theorem box21980_2_start_eq : (some (angleStart row21980Pattern row21980Cuts (205635062673177, 206004498580110))) = box21980_2_start := by decide +kernel

private def box21980_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_2_start.bind (run row21980Orientation.signs 2 0x73856185))).map Grid.toRows)
private def box21980_2_gram0_run0 : Option (Grid 12) := box21980_2_gram0_run0Rows.map Grid.ofRows
private theorem box21980_2_gram0_run0_eq : (box21980_2_start.bind (run row21980Orientation.signs 2 0x73856185)) = box21980_2_gram0_run0 := by decide +kernel

private theorem box21980_2_gram0_run : box21980_2_start.bind (run row21980Orientation.signs 2 0x73856185) = box21980_2_gram0_run0 :=
  box21980_2_gram0_run0_eq

private def box21980_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_2_gram0_run0 0 0 1 6 (-98881207050356) false).map Grid.toRows)
private def box21980_2_gram0_left : Option (Grid 12) := box21980_2_gram0_leftRows.map Grid.ofRows
private theorem box21980_2_gram0_left_eq : splitChild? row21980Orientation.signs box21980_2_gram0_run0 0 0 1 6 (-98881207050356) false = box21980_2_gram0_left := by decide +kernel

private def box21980_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_2_gram0_run0 0 0 1 6 (-98881207050356) true).map Grid.toRows)
private def box21980_2_gram0_right : Option (Grid 12) := box21980_2_gram0_rightRows.map Grid.ofRows
private theorem box21980_2_gram0_right_eq : splitChild? row21980Orientation.signs box21980_2_gram0_run0 0 0 1 6 (-98881207050356) true = box21980_2_gram0_right := by decide +kernel

private def box21980_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_2_gram0_left.bind (run row21980Orientation.signs 15 0x213032102153213032102153637221303210215321303210215321303210))).map Grid.toRows)
private def box21980_2_gram1_run0 : Option (Grid 12) := box21980_2_gram1_run0Rows.map Grid.ofRows
private theorem box21980_2_gram1_run0_eq : (box21980_2_gram0_left.bind (run row21980Orientation.signs 15 0x213032102153213032102153637221303210215321303210215321303210)) = box21980_2_gram1_run0 := by decide +kernel

private theorem box21980_2_gram1_run : box21980_2_gram0_left.bind (run row21980Orientation.signs 15 0x213032102153213032102153637221303210215321303210215321303210) = box21980_2_gram1_run0 :=
  box21980_2_gram1_run0_eq

private def box21980_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_2_gram1_run0 0 0 1 6 (-138830033456691) false).map Grid.toRows)
private def box21980_2_gram1_left : Option (Grid 12) := box21980_2_gram1_leftRows.map Grid.ofRows
private theorem box21980_2_gram1_left_eq : splitChild? row21980Orientation.signs box21980_2_gram1_run0 0 0 1 6 (-138830033456691) false = box21980_2_gram1_left := by decide +kernel

private def box21980_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_2_gram1_run0 0 0 1 6 (-138830033456691) true).map Grid.toRows)
private def box21980_2_gram1_right : Option (Grid 12) := box21980_2_gram1_rightRows.map Grid.ofRows
private theorem box21980_2_gram1_right_eq : splitChild? row21980Orientation.signs box21980_2_gram1_run0 0 0 1 6 (-138830033456691) true = box21980_2_gram1_right := by decide +kernel

private def box21980_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_2_gram1_left.bind (run row21980Orientation.signs 17 0x63b9b352b641b2403210b096b1a5a165a1642164b052658150616351b641b2412160))).map Grid.toRows)
private def box21980_2_gram2_run0 : Option (Grid 12) := box21980_2_gram2_run0Rows.map Grid.ofRows
private theorem box21980_2_gram2_run0_eq : (box21980_2_gram1_left.bind (run row21980Orientation.signs 17 0x63b9b352b641b2403210b096b1a5a165a1642164b052658150616351b641b2412160)) = box21980_2_gram2_run0 := by decide +kernel

private theorem box21980_2_gram2_run : box21980_2_gram1_left.bind (run row21980Orientation.signs 17 0x63b9b352b641b2403210b096b1a5a165a1642164b052658150616351b641b2412160) = box21980_2_gram2_run0 :=
  box21980_2_gram2_run0_eq

def box21980_2_gram2 : Tree 12 := .close 17 0x63b9b352b641b2403210b096b1a5a165a1642164b052658150616351b641b2412160
private theorem box21980_2_gram2_checked : box21980_2_gram2.checkToFrom row21980Orientation.signs (fun _ => false) box21980_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box21980_2_gram2_run (by decide +kernel)

private def box21980_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_2_gram1_right.bind (run row21980Orientation.signs 4 0x543243214361b641))).map Grid.toRows)
private def box21980_2_gram3_run0 : Option (Grid 12) := box21980_2_gram3_run0Rows.map Grid.ofRows
private theorem box21980_2_gram3_run0_eq : (box21980_2_gram1_right.bind (run row21980Orientation.signs 4 0x543243214361b641)) = box21980_2_gram3_run0 := by decide +kernel

private theorem box21980_2_gram3_run : box21980_2_gram1_right.bind (run row21980Orientation.signs 4 0x543243214361b641) = box21980_2_gram3_run0 :=
  box21980_2_gram3_run0_eq

private def box21980_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_2_gram3_run0 0 0 1 2 (80429427485063) false).map Grid.toRows)
private def box21980_2_gram3_left : Option (Grid 12) := box21980_2_gram3_leftRows.map Grid.ofRows
private theorem box21980_2_gram3_left_eq : splitChild? row21980Orientation.signs box21980_2_gram3_run0 0 0 1 2 (80429427485063) false = box21980_2_gram3_left := by decide +kernel

private def box21980_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_2_gram3_run0 0 0 1 2 (80429427485063) true).map Grid.toRows)
private def box21980_2_gram3_right : Option (Grid 12) := box21980_2_gram3_rightRows.map Grid.ofRows
private theorem box21980_2_gram3_right_eq : splitChild? row21980Orientation.signs box21980_2_gram3_run0 0 0 1 2 (80429427485063) true = box21980_2_gram3_right := by decide +kernel

private def box21980_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_2_gram3_left.bind (run row21980Orientation.signs 18 0x61b991b6b1a5b69391636372b352a152b641321063b9b1a521a5b352a152a1423251b241))).map Grid.toRows)
private def box21980_2_gram4_run0 : Option (Grid 12) := box21980_2_gram4_run0Rows.map Grid.ofRows
private theorem box21980_2_gram4_run0_eq : (box21980_2_gram3_left.bind (run row21980Orientation.signs 18 0x61b991b6b1a5b69391636372b352a152b641321063b9b1a521a5b352a152a1423251b241)) = box21980_2_gram4_run0 := by decide +kernel

private theorem box21980_2_gram4_run : box21980_2_gram3_left.bind (run row21980Orientation.signs 18 0x61b991b6b1a5b69391636372b352a152b641321063b9b1a521a5b352a152a1423251b241) = box21980_2_gram4_run0 :=
  box21980_2_gram4_run0_eq

def box21980_2_gram4 : Tree 12 := .close 18 0x61b991b6b1a5b69391636372b352a152b641321063b9b1a521a5b352a152a1423251b241
private theorem box21980_2_gram4_checked : box21980_2_gram4.checkToFrom row21980Orientation.signs (fun _ => false) box21980_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box21980_2_gram4_run (by decide +kernel)

private def box21980_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_2_gram3_right.bind (run row21980Orientation.signs 32 0xa382a34242314360321063b940b9b065b6938273904363727362b35265325321432194604360b640b2402130321063b9b096b352b0524051b24154214321502121303210))).map Grid.toRows)
private def box21980_2_gram5_run0 : Option (Grid 12) := box21980_2_gram5_run0Rows.map Grid.ofRows
private theorem box21980_2_gram5_run0_eq : (box21980_2_gram3_right.bind (run row21980Orientation.signs 32 0xa382a34242314360321063b940b9b065b6938273904363727362b35265325321432194604360b640b2402130321063b9b096b352b0524051b24154214321502121303210)) = box21980_2_gram5_run0 := by decide +kernel

private def box21980_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_2_gram5_run0.bind (run row21980Orientation.signs 2 0xa382a342))).map Grid.toRows)
private def box21980_2_gram5_run32 : Option (Grid 12) := box21980_2_gram5_run32Rows.map Grid.ofRows
private theorem box21980_2_gram5_run32_eq : (box21980_2_gram5_run0.bind (run row21980Orientation.signs 2 0xa382a342)) = box21980_2_gram5_run32 := by decide +kernel

private theorem box21980_2_gram5_run : box21980_2_gram3_right.bind (run row21980Orientation.signs 34 0xa382a34242314360321063b940b9b065b6938273904363727362b35265325321432194604360b640b2402130321063b9b096b352b0524051b24154214321502121303210) = box21980_2_gram5_run32 :=
  run_from_eq row21980Orientation.signs 32 2 0xa382a34242314360321063b940b9b065b6938273904363727362b35265325321432194604360b640b2402130321063b9b096b352b0524051b24154214321502121303210 box21980_2_gram5_run0_eq (box21980_2_gram5_run32_eq)

def box21980_2_gram5 : Tree 12 := .close 34 0xa382a34242314360321063b940b9b065b6938273904363727362b35265325321432194604360b640b2402130321063b9b096b352b0524051b24154214321502121303210
private theorem box21980_2_gram5_checked : box21980_2_gram5.checkToFrom row21980Orientation.signs (fun _ => false) box21980_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box21980_2_gram5_run (by decide +kernel)

def box21980_2_gram3 : Tree 12 := .split 4 0x543243214361b641 1 2 (80429427485063) box21980_2_gram4 box21980_2_gram5
private theorem box21980_2_gram3_checked : box21980_2_gram3.checkToFrom row21980Orientation.signs (fun _ => false) box21980_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box21980_2_gram3_run box21980_2_gram3_left_eq box21980_2_gram3_right_eq box21980_2_gram4_checked box21980_2_gram5_checked

def box21980_2_gram1 : Tree 12 := .split 15 0x213032102153213032102153637221303210215321303210215321303210 1 6 (-138830033456691) box21980_2_gram2 box21980_2_gram3
private theorem box21980_2_gram1_checked : box21980_2_gram1.checkToFrom row21980Orientation.signs (fun _ => false) box21980_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box21980_2_gram1_run box21980_2_gram1_left_eq box21980_2_gram1_right_eq box21980_2_gram2_checked box21980_2_gram3_checked

private def box21980_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_2_gram0_right.bind (run row21980Orientation.signs 11 0x21532130321021532130321021533210215321303210))).map Grid.toRows)
private def box21980_2_gram6_run0 : Option (Grid 12) := box21980_2_gram6_run0Rows.map Grid.ofRows
private theorem box21980_2_gram6_run0_eq : (box21980_2_gram0_right.bind (run row21980Orientation.signs 11 0x21532130321021532130321021533210215321303210)) = box21980_2_gram6_run0 := by decide +kernel

private theorem box21980_2_gram6_run : box21980_2_gram0_right.bind (run row21980Orientation.signs 11 0x21532130321021532130321021533210215321303210) = box21980_2_gram6_run0 :=
  box21980_2_gram6_run0_eq

private def box21980_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_2_gram6_run0 0 0 1 6 (-58932380644021) false).map Grid.toRows)
private def box21980_2_gram6_left : Option (Grid 12) := box21980_2_gram6_leftRows.map Grid.ofRows
private theorem box21980_2_gram6_left_eq : splitChild? row21980Orientation.signs box21980_2_gram6_run0 0 0 1 6 (-58932380644021) false = box21980_2_gram6_left := by decide +kernel

private def box21980_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_2_gram6_run0 0 0 1 6 (-58932380644021) true).map Grid.toRows)
private def box21980_2_gram6_right : Option (Grid 12) := box21980_2_gram6_rightRows.map Grid.ofRows
private theorem box21980_2_gram6_right_eq : splitChild? row21980Orientation.signs box21980_2_gram6_run0 0 0 1 6 (-58932380644021) true = box21980_2_gram6_right := by decide +kernel

private def box21980_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_2_gram6_left.bind (run row21980Orientation.signs 2 0x43616310))).map Grid.toRows)
private def box21980_2_gram7_run0 : Option (Grid 12) := box21980_2_gram7_run0Rows.map Grid.ofRows
private theorem box21980_2_gram7_run0_eq : (box21980_2_gram6_left.bind (run row21980Orientation.signs 2 0x43616310)) = box21980_2_gram7_run0 := by decide +kernel

private theorem box21980_2_gram7_run : box21980_2_gram6_left.bind (run row21980Orientation.signs 2 0x43616310) = box21980_2_gram7_run0 :=
  box21980_2_gram7_run0_eq

private def box21980_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_2_gram7_run0 0 0 1 2 (80429427485063) false).map Grid.toRows)
private def box21980_2_gram7_left : Option (Grid 12) := box21980_2_gram7_leftRows.map Grid.ofRows
private theorem box21980_2_gram7_left_eq : splitChild? row21980Orientation.signs box21980_2_gram7_run0 0 0 1 2 (80429427485063) false = box21980_2_gram7_left := by decide +kernel

private def box21980_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21980Orientation.signs box21980_2_gram7_run0 0 0 1 2 (80429427485063) true).map Grid.toRows)
private def box21980_2_gram7_right : Option (Grid 12) := box21980_2_gram7_rightRows.map Grid.ofRows
private theorem box21980_2_gram7_right_eq : splitChild? row21980Orientation.signs box21980_2_gram7_run0 0 0 1 2 (80429427485063) true = box21980_2_gram7_right := by decide +kernel

private def box21980_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_2_gram7_left.bind (run row21980Orientation.signs 10 0x4032436132613251634142314031632143213210))).map Grid.toRows)
private def box21980_2_gram8_run0 : Option (Grid 12) := box21980_2_gram8_run0Rows.map Grid.ofRows
private theorem box21980_2_gram8_run0_eq : (box21980_2_gram7_left.bind (run row21980Orientation.signs 10 0x4032436132613251634142314031632143213210)) = box21980_2_gram8_run0 := by decide +kernel

private theorem box21980_2_gram8_run : box21980_2_gram7_left.bind (run row21980Orientation.signs 10 0x4032436132613251634142314031632143213210) = box21980_2_gram8_run0 :=
  box21980_2_gram8_run0_eq

def box21980_2_gram8 : Tree 12 := .close 10 0x4032436132613251634142314031632143213210
private theorem box21980_2_gram8_checked : box21980_2_gram8.checkToFrom row21980Orientation.signs (fun _ => false) box21980_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box21980_2_gram8_run (by decide +kernel)

private def box21980_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_2_gram7_right.bind (run row21980Orientation.signs 19 0x40b99043b061432194b0b690946021303210b693b352b0526341b24140314321502121303210))).map Grid.toRows)
private def box21980_2_gram9_run0 : Option (Grid 12) := box21980_2_gram9_run0Rows.map Grid.ofRows
private theorem box21980_2_gram9_run0_eq : (box21980_2_gram7_right.bind (run row21980Orientation.signs 19 0x40b99043b061432194b0b690946021303210b693b352b0526341b24140314321502121303210)) = box21980_2_gram9_run0 := by decide +kernel

private theorem box21980_2_gram9_run : box21980_2_gram7_right.bind (run row21980Orientation.signs 19 0x40b99043b061432194b0b690946021303210b693b352b0526341b24140314321502121303210) = box21980_2_gram9_run0 :=
  box21980_2_gram9_run0_eq

def box21980_2_gram9 : Tree 12 := .close 19 0x40b99043b061432194b0b690946021303210b693b352b0526341b24140314321502121303210
private theorem box21980_2_gram9_checked : box21980_2_gram9.checkToFrom row21980Orientation.signs (fun _ => false) box21980_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box21980_2_gram9_run (by decide +kernel)

def box21980_2_gram7 : Tree 12 := .split 2 0x43616310 1 2 (80429427485063) box21980_2_gram8 box21980_2_gram9
private theorem box21980_2_gram7_checked : box21980_2_gram7.checkToFrom row21980Orientation.signs (fun _ => false) box21980_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box21980_2_gram7_run box21980_2_gram7_left_eq box21980_2_gram7_right_eq box21980_2_gram8_checked box21980_2_gram9_checked

private def box21980_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21980_2_gram6_right.bind (run row21980Orientation.signs 4 0x6287826186316310))).map Grid.toRows)
private def box21980_2_gram10_run0 : Option (Grid 12) := box21980_2_gram10_run0Rows.map Grid.ofRows
private theorem box21980_2_gram10_run0_eq : (box21980_2_gram6_right.bind (run row21980Orientation.signs 4 0x6287826186316310)) = box21980_2_gram10_run0 := by decide +kernel

private theorem box21980_2_gram10_run : box21980_2_gram6_right.bind (run row21980Orientation.signs 4 0x6287826186316310) = box21980_2_gram10_run0 :=
  box21980_2_gram10_run0_eq

def box21980_2_gram10 : Tree 12 := .close 4 0x6287826186316310
private theorem box21980_2_gram10_checked : box21980_2_gram10.checkToFrom row21980Orientation.signs (fun _ => false) box21980_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box21980_2_gram10_run (by decide +kernel)

def box21980_2_gram6 : Tree 12 := .split 11 0x21532130321021532130321021533210215321303210 1 6 (-58932380644021) box21980_2_gram7 box21980_2_gram10
private theorem box21980_2_gram6_checked : box21980_2_gram6.checkToFrom row21980Orientation.signs (fun _ => false) box21980_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21980_2_gram6_run box21980_2_gram6_left_eq box21980_2_gram6_right_eq box21980_2_gram7_checked box21980_2_gram10_checked

def box21980_2_gram0 : Tree 12 := .split 2 0x73856185 1 6 (-98881207050356) box21980_2_gram1 box21980_2_gram6
private theorem box21980_2_gram0_checked : box21980_2_gram0.checkToFrom row21980Orientation.signs (fun _ => false) box21980_2_start = true :=
  Tree.checkToFrom_split_eq box21980_2_gram0_run box21980_2_gram0_left_eq box21980_2_gram0_right_eq box21980_2_gram1_checked box21980_2_gram6_checked

def box21980_2 : CoherenceTree 12 := .box box21980_2_gram0

theorem box21980_2_checked : box21980_2.withAngles row21980Pattern row21980Orientation.signs row21980Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21980Pattern) (s := row21980Orientation.signs) (cuts := row21980Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box21980_2_gram0)
    box21980_2_start_eq box21980_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
