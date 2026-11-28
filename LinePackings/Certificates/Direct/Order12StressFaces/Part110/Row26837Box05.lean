module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26837 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26837_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26837Pattern row26837Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box26837_5_start : Option (Grid 12) := box26837_5_startRows.map Grid.ofRows
private theorem box26837_5_start_eq : (some (angleStart row26837Pattern row26837Cuts (206004498580110, 206373934487043))) = box26837_5_start := by decide +kernel

private def box26837_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_5_start.bind (run row26837Orientation.signs 20 0x925382303210213032102130321050412130321054919031213032109154b0839043804354918041))).map Grid.toRows)
private def box26837_5_gram0_run0 : Option (Grid 12) := box26837_5_gram0_run0Rows.map Grid.ofRows
private theorem box26837_5_gram0_run0_eq : (box26837_5_start.bind (run row26837Orientation.signs 20 0x925382303210213032102130321050412130321054919031213032109154b0839043804354918041)) = box26837_5_gram0_run0 := by decide +kernel

private theorem box26837_5_gram0_run : box26837_5_start.bind (run row26837Orientation.signs 20 0x925382303210213032102130321050412130321054919031213032109154b0839043804354918041) = box26837_5_gram0_run0 :=
  box26837_5_gram0_run0_eq

private def box26837_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_5_gram0_run0 0 0 0 6 (113219021286510) false).map Grid.toRows)
private def box26837_5_gram0_left : Option (Grid 12) := box26837_5_gram0_leftRows.map Grid.ofRows
private theorem box26837_5_gram0_left_eq : splitChild? row26837Orientation.signs box26837_5_gram0_run0 0 0 0 6 (113219021286510) false = box26837_5_gram0_left := by decide +kernel

private def box26837_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_5_gram0_run0 0 0 0 6 (113219021286510) true).map Grid.toRows)
private def box26837_5_gram0_right : Option (Grid 12) := box26837_5_gram0_rightRows.map Grid.ofRows
private theorem box26837_5_gram0_right_eq : splitChild? row26837Orientation.signs box26837_5_gram0_run0 0 0 0 6 (113219021286510) true = box26837_5_gram0_right := by decide +kernel

private def box26837_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_5_gram0_left.bind (run row26837Orientation.signs 14 0x905390625061618060b8b083b384b480864086106410b06261806140))).map Grid.toRows)
private def box26837_5_gram1_run0 : Option (Grid 12) := box26837_5_gram1_run0Rows.map Grid.ofRows
private theorem box26837_5_gram1_run0_eq : (box26837_5_gram0_left.bind (run row26837Orientation.signs 14 0x905390625061618060b8b083b384b480864086106410b06261806140)) = box26837_5_gram1_run0 := by decide +kernel

private theorem box26837_5_gram1_run : box26837_5_gram0_left.bind (run row26837Orientation.signs 14 0x905390625061618060b8b083b384b480864086106410b06261806140) = box26837_5_gram1_run0 :=
  box26837_5_gram1_run0_eq

def box26837_5_gram1 : Tree 12 := .close 14 0x905390625061618060b8b083b384b480864086106410b06261806140
private theorem box26837_5_gram1_checked : box26837_5_gram1.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box26837_5_gram1_run (by decide +kernel)

private theorem box26837_5_gram2_run : box26837_5_gram0_right.bind (run row26837Orientation.signs 0 0x0) = box26837_5_gram0_right :=
  run_from_zero row26837Orientation.signs 0 box26837_5_gram0_right

private def box26837_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_5_gram0_right 0 0 4 6 (-113219021286511) false).map Grid.toRows)
private def box26837_5_gram2_left : Option (Grid 12) := box26837_5_gram2_leftRows.map Grid.ofRows
private theorem box26837_5_gram2_left_eq : splitChild? row26837Orientation.signs box26837_5_gram0_right 0 0 4 6 (-113219021286511) false = box26837_5_gram2_left := by decide +kernel

private def box26837_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_5_gram0_right 0 0 4 6 (-113219021286511) true).map Grid.toRows)
private def box26837_5_gram2_right : Option (Grid 12) := box26837_5_gram2_rightRows.map Grid.ofRows
private theorem box26837_5_gram2_right_eq : splitChild? row26837Orientation.signs box26837_5_gram0_right 0 0 4 6 (-113219021286511) true = box26837_5_gram2_right := by decide +kernel

private def box26837_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_5_gram2_left.bind (run row26837Orientation.signs 1 0x6184))).map Grid.toRows)
private def box26837_5_gram3_run0 : Option (Grid 12) := box26837_5_gram3_run0Rows.map Grid.ofRows
private theorem box26837_5_gram3_run0_eq : (box26837_5_gram2_left.bind (run row26837Orientation.signs 1 0x6184)) = box26837_5_gram3_run0 := by decide +kernel

private theorem box26837_5_gram3_run : box26837_5_gram2_left.bind (run row26837Orientation.signs 1 0x6184) = box26837_5_gram3_run0 :=
  box26837_5_gram3_run0_eq

private def box26837_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_5_gram3_run0 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box26837_5_gram3_left : Option (Grid 12) := box26837_5_gram3_leftRows.map Grid.ofRows
private theorem box26837_5_gram3_left_eq : splitChild? row26837Orientation.signs box26837_5_gram3_run0 0 0 0 6 (159796477886776) false = box26837_5_gram3_left := by decide +kernel

private def box26837_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_5_gram3_run0 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box26837_5_gram3_right : Option (Grid 12) := box26837_5_gram3_rightRows.map Grid.ofRows
private theorem box26837_5_gram3_right_eq : splitChild? row26837Orientation.signs box26837_5_gram3_run0 0 0 0 6 (159796477886776) true = box26837_5_gram3_right := by decide +kernel

private def box26837_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_5_gram3_left.bind (run row26837Orientation.signs 9 0x9580984095408510541085b6509390628610))).map Grid.toRows)
private def box26837_5_gram4_run0 : Option (Grid 12) := box26837_5_gram4_run0Rows.map Grid.ofRows
private theorem box26837_5_gram4_run0_eq : (box26837_5_gram3_left.bind (run row26837Orientation.signs 9 0x9580984095408510541085b6509390628610)) = box26837_5_gram4_run0 := by decide +kernel

private theorem box26837_5_gram4_run : box26837_5_gram3_left.bind (run row26837Orientation.signs 9 0x9580984095408510541085b6509390628610) = box26837_5_gram4_run0 :=
  box26837_5_gram4_run0_eq

def box26837_5_gram4 : Tree 12 := .close 9 0x9580984095408510541085b6509390628610
private theorem box26837_5_gram4_checked : box26837_5_gram4.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box26837_5_gram4_run (by decide +kernel)

private def box26837_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_5_gram3_right.bind (run row26837Orientation.signs 27 0x954054105098906292809840851082968594925390819841918052609840541050939062984192535260823032105064216061406120))).map Grid.toRows)
private def box26837_5_gram5_run0 : Option (Grid 12) := box26837_5_gram5_run0Rows.map Grid.ofRows
private theorem box26837_5_gram5_run0_eq : (box26837_5_gram3_right.bind (run row26837Orientation.signs 27 0x954054105098906292809840851082968594925390819841918052609840541050939062984192535260823032105064216061406120)) = box26837_5_gram5_run0 := by decide +kernel

private theorem box26837_5_gram5_run : box26837_5_gram3_right.bind (run row26837Orientation.signs 27 0x954054105098906292809840851082968594925390819841918052609840541050939062984192535260823032105064216061406120) = box26837_5_gram5_run0 :=
  box26837_5_gram5_run0_eq

def box26837_5_gram5 : Tree 12 := .close 27 0x954054105098906292809840851082968594925390819841918052609840541050939062984192535260823032105064216061406120
private theorem box26837_5_gram5_checked : box26837_5_gram5.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box26837_5_gram5_run (by decide +kernel)

def box26837_5_gram3 : Tree 12 := .split 1 0x6184 0 6 (159796477886776) box26837_5_gram4 box26837_5_gram5
private theorem box26837_5_gram3_checked : box26837_5_gram3.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box26837_5_gram3_run box26837_5_gram3_left_eq box26837_5_gram3_right_eq box26837_5_gram4_checked box26837_5_gram5_checked

private theorem box26837_5_gram6_run : box26837_5_gram2_right.bind (run row26837Orientation.signs 0 0x0) = box26837_5_gram2_right :=
  run_from_zero row26837Orientation.signs 0 box26837_5_gram2_right

private def box26837_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_5_gram2_right 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box26837_5_gram6_left : Option (Grid 12) := box26837_5_gram6_leftRows.map Grid.ofRows
private theorem box26837_5_gram6_left_eq : splitChild? row26837Orientation.signs box26837_5_gram2_right 0 0 0 6 (159796477886776) false = box26837_5_gram6_left := by decide +kernel

private def box26837_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_5_gram2_right 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box26837_5_gram6_right : Option (Grid 12) := box26837_5_gram6_rightRows.map Grid.ofRows
private theorem box26837_5_gram6_right_eq : splitChild? row26837Orientation.signs box26837_5_gram2_right 0 0 0 6 (159796477886776) true = box26837_5_gram6_right := by decide +kernel

private def box26837_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_5_gram6_left.bind (run row26837Orientation.signs 7 0x9540541090849864509390628640))).map Grid.toRows)
private def box26837_5_gram7_run0 : Option (Grid 12) := box26837_5_gram7_run0Rows.map Grid.ofRows
private theorem box26837_5_gram7_run0_eq : (box26837_5_gram6_left.bind (run row26837Orientation.signs 7 0x9540541090849864509390628640)) = box26837_5_gram7_run0 := by decide +kernel

private theorem box26837_5_gram7_run : box26837_5_gram6_left.bind (run row26837Orientation.signs 7 0x9540541090849864509390628640) = box26837_5_gram7_run0 :=
  box26837_5_gram7_run0_eq

def box26837_5_gram7 : Tree 12 := .close 7 0x9540541090849864509390628640
private theorem box26837_5_gram7_checked : box26837_5_gram7.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box26837_5_gram7_run (by decide +kernel)

private def box26837_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_5_gram6_right.bind (run row26837Orientation.signs 2 0x92535260))).map Grid.toRows)
private def box26837_5_gram8_run0 : Option (Grid 12) := box26837_5_gram8_run0Rows.map Grid.ofRows
private theorem box26837_5_gram8_run0_eq : (box26837_5_gram6_right.bind (run row26837Orientation.signs 2 0x92535260)) = box26837_5_gram8_run0 := by decide +kernel

private theorem box26837_5_gram8_run : box26837_5_gram6_right.bind (run row26837Orientation.signs 2 0x92535260) = box26837_5_gram8_run0 :=
  box26837_5_gram8_run0_eq

private def box26837_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_5_gram8_run0 0 0 4 6 (-66641564686245) false).map Grid.toRows)
private def box26837_5_gram8_left : Option (Grid 12) := box26837_5_gram8_leftRows.map Grid.ofRows
private theorem box26837_5_gram8_left_eq : splitChild? row26837Orientation.signs box26837_5_gram8_run0 0 0 4 6 (-66641564686245) false = box26837_5_gram8_left := by decide +kernel

private def box26837_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_5_gram8_run0 0 0 4 6 (-66641564686245) true).map Grid.toRows)
private def box26837_5_gram8_right : Option (Grid 12) := box26837_5_gram8_rightRows.map Grid.ofRows
private theorem box26837_5_gram8_right_eq : splitChild? row26837Orientation.signs box26837_5_gram8_run0 0 0 4 6 (-66641564686245) true = box26837_5_gram8_right := by decide +kernel

private theorem box26837_5_gram9_run : box26837_5_gram8_left.bind (run row26837Orientation.signs 0 0x0) = box26837_5_gram8_left :=
  run_from_zero row26837Orientation.signs 0 box26837_5_gram8_left

private def box26837_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_5_gram8_left 0 0 0 6 (183085206186909) false).map Grid.toRows)
private def box26837_5_gram9_left : Option (Grid 12) := box26837_5_gram9_leftRows.map Grid.ofRows
private theorem box26837_5_gram9_left_eq : splitChild? row26837Orientation.signs box26837_5_gram8_left 0 0 0 6 (183085206186909) false = box26837_5_gram9_left := by decide +kernel

private def box26837_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_5_gram8_left 0 0 0 6 (183085206186909) true).map Grid.toRows)
private def box26837_5_gram9_right : Option (Grid 12) := box26837_5_gram9_rightRows.map Grid.ofRows
private theorem box26837_5_gram9_right_eq : splitChild? row26837Orientation.signs box26837_5_gram8_left 0 0 0 6 (183085206186909) true = box26837_5_gram9_right := by decide +kernel

private def box26837_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_5_gram9_left.bind (run row26837Orientation.signs 5 0x60949084986490628640))).map Grid.toRows)
private def box26837_5_gram10_run0 : Option (Grid 12) := box26837_5_gram10_run0Rows.map Grid.ofRows
private theorem box26837_5_gram10_run0_eq : (box26837_5_gram9_left.bind (run row26837Orientation.signs 5 0x60949084986490628640)) = box26837_5_gram10_run0 := by decide +kernel

private theorem box26837_5_gram10_run : box26837_5_gram9_left.bind (run row26837Orientation.signs 5 0x60949084986490628640) = box26837_5_gram10_run0 :=
  box26837_5_gram10_run0_eq

def box26837_5_gram10 : Tree 12 := .close 5 0x60949084986490628640
private theorem box26837_5_gram10_checked : box26837_5_gram10.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box26837_5_gram10_run (by decide +kernel)

private def box26837_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_5_gram9_right.bind (run row26837Orientation.signs 15 0x328182413241423132808240823042103210429692535260216061406120))).map Grid.toRows)
private def box26837_5_gram11_run0 : Option (Grid 12) := box26837_5_gram11_run0Rows.map Grid.ofRows
private theorem box26837_5_gram11_run0_eq : (box26837_5_gram9_right.bind (run row26837Orientation.signs 15 0x328182413241423132808240823042103210429692535260216061406120)) = box26837_5_gram11_run0 := by decide +kernel

private theorem box26837_5_gram11_run : box26837_5_gram9_right.bind (run row26837Orientation.signs 15 0x328182413241423132808240823042103210429692535260216061406120) = box26837_5_gram11_run0 :=
  box26837_5_gram11_run0_eq

def box26837_5_gram11 : Tree 12 := .close 15 0x328182413241423132808240823042103210429692535260216061406120
private theorem box26837_5_gram11_checked : box26837_5_gram11.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box26837_5_gram11_run (by decide +kernel)

def box26837_5_gram9 : Tree 12 := .split 0 0x0 0 6 (183085206186909) box26837_5_gram10 box26837_5_gram11
private theorem box26837_5_gram9_checked : box26837_5_gram9.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box26837_5_gram9_run box26837_5_gram9_left_eq box26837_5_gram9_right_eq box26837_5_gram10_checked box26837_5_gram11_checked

private def box26837_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_5_gram8_right.bind (run row26837Orientation.signs 8 0x90629231218082969184908498648640))).map Grid.toRows)
private def box26837_5_gram12_run0 : Option (Grid 12) := box26837_5_gram12_run0Rows.map Grid.ofRows
private theorem box26837_5_gram12_run0_eq : (box26837_5_gram8_right.bind (run row26837Orientation.signs 8 0x90629231218082969184908498648640)) = box26837_5_gram12_run0 := by decide +kernel

private theorem box26837_5_gram12_run : box26837_5_gram8_right.bind (run row26837Orientation.signs 8 0x90629231218082969184908498648640) = box26837_5_gram12_run0 :=
  box26837_5_gram12_run0_eq

def box26837_5_gram12 : Tree 12 := .close 8 0x90629231218082969184908498648640
private theorem box26837_5_gram12_checked : box26837_5_gram12.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box26837_5_gram12_run (by decide +kernel)

def box26837_5_gram8 : Tree 12 := .split 2 0x92535260 4 6 (-66641564686245) box26837_5_gram9 box26837_5_gram12
private theorem box26837_5_gram8_checked : box26837_5_gram8.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box26837_5_gram8_run box26837_5_gram8_left_eq box26837_5_gram8_right_eq box26837_5_gram9_checked box26837_5_gram12_checked

def box26837_5_gram6 : Tree 12 := .split 0 0x0 0 6 (159796477886776) box26837_5_gram7 box26837_5_gram8
private theorem box26837_5_gram6_checked : box26837_5_gram6.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box26837_5_gram6_run box26837_5_gram6_left_eq box26837_5_gram6_right_eq box26837_5_gram7_checked box26837_5_gram8_checked

def box26837_5_gram2 : Tree 12 := .split 0 0x0 4 6 (-113219021286511) box26837_5_gram3 box26837_5_gram6
private theorem box26837_5_gram2_checked : box26837_5_gram2.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box26837_5_gram2_run box26837_5_gram2_left_eq box26837_5_gram2_right_eq box26837_5_gram3_checked box26837_5_gram6_checked

def box26837_5_gram0 : Tree 12 := .split 20 0x925382303210213032102130321050412130321054919031213032109154b0839043804354918041 0 6 (113219021286510) box26837_5_gram1 box26837_5_gram2
private theorem box26837_5_gram0_checked : box26837_5_gram0.checkToFrom row26837Orientation.signs (fun _ => false) box26837_5_start = true :=
  Tree.checkToFrom_split_eq box26837_5_gram0_run box26837_5_gram0_left_eq box26837_5_gram0_right_eq box26837_5_gram1_checked box26837_5_gram2_checked

def box26837_5 : CoherenceTree 12 := .box box26837_5_gram0

theorem box26837_5_checked : box26837_5.withAngles row26837Pattern row26837Orientation.signs row26837Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26837Pattern) (s := row26837Orientation.signs) (cuts := row26837Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box26837_5_gram0)
    box26837_5_start_eq box26837_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
