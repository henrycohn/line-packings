module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26837 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26837_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26837Pattern row26837Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box26837_14_start : Option (Grid 12) := box26837_14_startRows.map Grid.ofRows
private theorem box26837_14_start_eq : (some (angleStart row26837Pattern row26837Cuts (209329421742506, 209698857649439))) = box26837_14_start := by decide +kernel

private def box26837_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_start.bind (run row26837Orientation.signs 12 0x321050412130321054912130927591549043804380418531))).map Grid.toRows)
private def box26837_14_gram0_run0 : Option (Grid 12) := box26837_14_gram0_run0Rows.map Grid.ofRows
private theorem box26837_14_gram0_run0_eq : (box26837_14_start.bind (run row26837Orientation.signs 12 0x321050412130321054912130927591549043804380418531)) = box26837_14_gram0_run0 := by decide +kernel

private theorem box26837_14_gram0_run : box26837_14_start.bind (run row26837Orientation.signs 12 0x321050412130321054912130927591549043804380418531) = box26837_14_gram0_run0 :=
  box26837_14_gram0_run0_eq

private def box26837_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram0_run0 0 0 0 6 (119787614801520) false).map Grid.toRows)
private def box26837_14_gram0_left : Option (Grid 12) := box26837_14_gram0_leftRows.map Grid.ofRows
private theorem box26837_14_gram0_left_eq : splitChild? row26837Orientation.signs box26837_14_gram0_run0 0 0 0 6 (119787614801520) false = box26837_14_gram0_left := by decide +kernel

private def box26837_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram0_run0 0 0 0 6 (119787614801520) true).map Grid.toRows)
private def box26837_14_gram0_right : Option (Grid 12) := box26837_14_gram0_rightRows.map Grid.ofRows
private theorem box26837_14_gram0_right_eq : splitChild? row26837Orientation.signs box26837_14_gram0_run0 0 0 0 6 (119787614801520) true = box26837_14_gram0_right := by decide +kernel

private def box26837_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram0_left.bind (run row26837Orientation.signs 4 0x8610641061806140))).map Grid.toRows)
private def box26837_14_gram1_run0 : Option (Grid 12) := box26837_14_gram1_run0Rows.map Grid.ofRows
private theorem box26837_14_gram1_run0_eq : (box26837_14_gram0_left.bind (run row26837Orientation.signs 4 0x8610641061806140)) = box26837_14_gram1_run0 := by decide +kernel

private theorem box26837_14_gram1_run : box26837_14_gram0_left.bind (run row26837Orientation.signs 4 0x8610641061806140) = box26837_14_gram1_run0 :=
  box26837_14_gram1_run0_eq

private def box26837_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram1_run0 0 0 4 6 (-104742832020190) false).map Grid.toRows)
private def box26837_14_gram1_left : Option (Grid 12) := box26837_14_gram1_leftRows.map Grid.ofRows
private theorem box26837_14_gram1_left_eq : splitChild? row26837Orientation.signs box26837_14_gram1_run0 0 0 4 6 (-104742832020190) false = box26837_14_gram1_left := by decide +kernel

private def box26837_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram1_run0 0 0 4 6 (-104742832020190) true).map Grid.toRows)
private def box26837_14_gram1_right : Option (Grid 12) := box26837_14_gram1_rightRows.map Grid.ofRows
private theorem box26837_14_gram1_right_eq : splitChild? row26837Orientation.signs box26837_14_gram1_run0 0 0 4 6 (-104742832020190) true = box26837_14_gram1_right := by decide +kernel

private def box26837_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram1_left.bind (run row26837Orientation.signs 3 0x604164808640))).map Grid.toRows)
private def box26837_14_gram2_run0 : Option (Grid 12) := box26837_14_gram2_run0Rows.map Grid.ofRows
private theorem box26837_14_gram2_run0_eq : (box26837_14_gram1_left.bind (run row26837Orientation.signs 3 0x604164808640)) = box26837_14_gram2_run0 := by decide +kernel

private theorem box26837_14_gram2_run : box26837_14_gram1_left.bind (run row26837Orientation.signs 3 0x604164808640) = box26837_14_gram2_run0 :=
  box26837_14_gram2_run0_eq

def box26837_14_gram2 : Tree 12 := .close 3 0x604164808640
private theorem box26837_14_gram2_checked : box26837_14_gram2.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box26837_14_gram2_run (by decide +kernel)

private def box26837_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram1_right.bind (run row26837Orientation.signs 6 0x906260949084986464808640))).map Grid.toRows)
private def box26837_14_gram3_run0 : Option (Grid 12) := box26837_14_gram3_run0Rows.map Grid.ofRows
private theorem box26837_14_gram3_run0_eq : (box26837_14_gram1_right.bind (run row26837Orientation.signs 6 0x906260949084986464808640)) = box26837_14_gram3_run0 := by decide +kernel

private theorem box26837_14_gram3_run : box26837_14_gram1_right.bind (run row26837Orientation.signs 6 0x906260949084986464808640) = box26837_14_gram3_run0 :=
  box26837_14_gram3_run0_eq

def box26837_14_gram3 : Tree 12 := .close 6 0x906260949084986464808640
private theorem box26837_14_gram3_checked : box26837_14_gram3.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box26837_14_gram3_run (by decide +kernel)

def box26837_14_gram1 : Tree 12 := .split 4 0x8610641061806140 4 6 (-104742832020190) box26837_14_gram2 box26837_14_gram3
private theorem box26837_14_gram1_checked : box26837_14_gram1.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box26837_14_gram1_run box26837_14_gram1_left_eq box26837_14_gram1_right_eq box26837_14_gram2_checked box26837_14_gram3_checked

private theorem box26837_14_gram4_run : box26837_14_gram0_right.bind (run row26837Orientation.signs 0 0x0) = box26837_14_gram0_right :=
  run_from_zero row26837Orientation.signs 0 box26837_14_gram0_right

private def box26837_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram0_right 0 0 4 6 (-119787614801521) false).map Grid.toRows)
private def box26837_14_gram4_left : Option (Grid 12) := box26837_14_gram4_leftRows.map Grid.ofRows
private theorem box26837_14_gram4_left_eq : splitChild? row26837Orientation.signs box26837_14_gram0_right 0 0 4 6 (-119787614801521) false = box26837_14_gram4_left := by decide +kernel

private def box26837_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram0_right 0 0 4 6 (-119787614801521) true).map Grid.toRows)
private def box26837_14_gram4_right : Option (Grid 12) := box26837_14_gram4_rightRows.map Grid.ofRows
private theorem box26837_14_gram4_right_eq : splitChild? row26837Orientation.signs box26837_14_gram0_right 0 0 4 6 (-119787614801521) true = box26837_14_gram4_right := by decide +kernel

private def box26837_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram4_left.bind (run row26837Orientation.signs 3 0x903191545496))).map Grid.toRows)
private def box26837_14_gram5_run0 : Option (Grid 12) := box26837_14_gram5_run0Rows.map Grid.ofRows
private theorem box26837_14_gram5_run0_eq : (box26837_14_gram4_left.bind (run row26837Orientation.signs 3 0x903191545496)) = box26837_14_gram5_run0 := by decide +kernel

private theorem box26837_14_gram5_run : box26837_14_gram4_left.bind (run row26837Orientation.signs 3 0x903191545496) = box26837_14_gram5_run0 :=
  box26837_14_gram5_run0_eq

private def box26837_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram5_run0 0 0 0 6 (164743236225479) false).map Grid.toRows)
private def box26837_14_gram5_left : Option (Grid 12) := box26837_14_gram5_leftRows.map Grid.ofRows
private theorem box26837_14_gram5_left_eq : splitChild? row26837Orientation.signs box26837_14_gram5_run0 0 0 0 6 (164743236225479) false = box26837_14_gram5_left := by decide +kernel

private def box26837_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram5_run0 0 0 0 6 (164743236225479) true).map Grid.toRows)
private def box26837_14_gram5_right : Option (Grid 12) := box26837_14_gram5_rightRows.map Grid.ofRows
private theorem box26837_14_gram5_right_eq : splitChild? row26837Orientation.signs box26837_14_gram5_run0 0 0 0 6 (164743236225479) true = box26837_14_gram5_right := by decide +kernel

private def box26837_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram5_left.bind (run row26837Orientation.signs 21 0x95b885b6b596b98698545491954185909180984090849854906292318610851032105093906221606140))).map Grid.toRows)
private def box26837_14_gram6_run0 : Option (Grid 12) := box26837_14_gram6_run0Rows.map Grid.ofRows
private theorem box26837_14_gram6_run0_eq : (box26837_14_gram5_left.bind (run row26837Orientation.signs 21 0x95b885b6b596b98698545491954185909180984090849854906292318610851032105093906221606140)) = box26837_14_gram6_run0 := by decide +kernel

private theorem box26837_14_gram6_run : box26837_14_gram5_left.bind (run row26837Orientation.signs 21 0x95b885b6b596b98698545491954185909180984090849854906292318610851032105093906221606140) = box26837_14_gram6_run0 :=
  box26837_14_gram6_run0_eq

def box26837_14_gram6 : Tree 12 := .close 21 0x95b885b6b596b98698545491954185909180984090849854906292318610851032105093906221606140
private theorem box26837_14_gram6_checked : box26837_14_gram6.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box26837_14_gram6_run (by decide +kernel)

private def box26837_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram5_right.bind (run row26837Orientation.signs 12 0x985486549253526082308510541032105064216061406120))).map Grid.toRows)
private def box26837_14_gram7_run0 : Option (Grid 12) := box26837_14_gram7_run0Rows.map Grid.ofRows
private theorem box26837_14_gram7_run0_eq : (box26837_14_gram5_right.bind (run row26837Orientation.signs 12 0x985486549253526082308510541032105064216061406120)) = box26837_14_gram7_run0 := by decide +kernel

private theorem box26837_14_gram7_run : box26837_14_gram5_right.bind (run row26837Orientation.signs 12 0x985486549253526082308510541032105064216061406120) = box26837_14_gram7_run0 :=
  box26837_14_gram7_run0_eq

private def box26837_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram7_run0 0 0 4 6 (-160894776898601) false).map Grid.toRows)
private def box26837_14_gram7_left : Option (Grid 12) := box26837_14_gram7_leftRows.map Grid.ofRows
private theorem box26837_14_gram7_left_eq : splitChild? row26837Orientation.signs box26837_14_gram7_run0 0 0 4 6 (-160894776898601) false = box26837_14_gram7_left := by decide +kernel

private def box26837_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram7_run0 0 0 4 6 (-160894776898601) true).map Grid.toRows)
private def box26837_14_gram7_right : Option (Grid 12) := box26837_14_gram7_rightRows.map Grid.ofRows
private theorem box26837_14_gram7_right_eq : splitChild? row26837Orientation.signs box26837_14_gram7_run0 0 0 4 6 (-160894776898601) true = box26837_14_gram7_right := by decide +kernel

private def box26837_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram7_left.bind (run row26837Orientation.signs 4 0x6054648186415460))).map Grid.toRows)
private def box26837_14_gram8_run0 : Option (Grid 12) := box26837_14_gram8_run0Rows.map Grid.ofRows
private theorem box26837_14_gram8_run0_eq : (box26837_14_gram7_left.bind (run row26837Orientation.signs 4 0x6054648186415460)) = box26837_14_gram8_run0 := by decide +kernel

private theorem box26837_14_gram8_run : box26837_14_gram7_left.bind (run row26837Orientation.signs 4 0x6054648186415460) = box26837_14_gram8_run0 :=
  box26837_14_gram8_run0_eq

def box26837_14_gram8 : Tree 12 := .close 4 0x6054648186415460
private theorem box26837_14_gram8_checked : box26837_14_gram8.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box26837_14_gram8_run (by decide +kernel)

private def box26837_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram7_right.bind (run row26837Orientation.signs 18 0x324032103241214042312140429692534231218082303210526442612180829642969864))).map Grid.toRows)
private def box26837_14_gram9_run0 : Option (Grid 12) := box26837_14_gram9_run0Rows.map Grid.ofRows
private theorem box26837_14_gram9_run0_eq : (box26837_14_gram7_right.bind (run row26837Orientation.signs 18 0x324032103241214042312140429692534231218082303210526442612180829642969864)) = box26837_14_gram9_run0 := by decide +kernel

private theorem box26837_14_gram9_run : box26837_14_gram7_right.bind (run row26837Orientation.signs 18 0x324032103241214042312140429692534231218082303210526442612180829642969864) = box26837_14_gram9_run0 :=
  box26837_14_gram9_run0_eq

def box26837_14_gram9 : Tree 12 := .close 18 0x324032103241214042312140429692534231218082303210526442612180829642969864
private theorem box26837_14_gram9_checked : box26837_14_gram9.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box26837_14_gram9_run (by decide +kernel)

def box26837_14_gram7 : Tree 12 := .split 12 0x985486549253526082308510541032105064216061406120 4 6 (-160894776898601) box26837_14_gram8 box26837_14_gram9
private theorem box26837_14_gram7_checked : box26837_14_gram7.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box26837_14_gram7_run box26837_14_gram7_left_eq box26837_14_gram7_right_eq box26837_14_gram8_checked box26837_14_gram9_checked

def box26837_14_gram5 : Tree 12 := .split 3 0x903191545496 0 6 (164743236225479) box26837_14_gram6 box26837_14_gram7
private theorem box26837_14_gram5_checked : box26837_14_gram5.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box26837_14_gram5_run box26837_14_gram5_left_eq box26837_14_gram5_right_eq box26837_14_gram6_checked box26837_14_gram7_checked

private theorem box26837_14_gram10_run : box26837_14_gram4_right.bind (run row26837Orientation.signs 0 0x0) = box26837_14_gram4_right :=
  run_from_zero row26837Orientation.signs 0 box26837_14_gram4_right

private def box26837_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram4_right 0 0 0 6 (164743236225479) false).map Grid.toRows)
private def box26837_14_gram10_left : Option (Grid 12) := box26837_14_gram10_leftRows.map Grid.ofRows
private theorem box26837_14_gram10_left_eq : splitChild? row26837Orientation.signs box26837_14_gram4_right 0 0 0 6 (164743236225479) false = box26837_14_gram10_left := by decide +kernel

private def box26837_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram4_right 0 0 0 6 (164743236225479) true).map Grid.toRows)
private def box26837_14_gram10_right : Option (Grid 12) := box26837_14_gram10_rightRows.map Grid.ofRows
private theorem box26837_14_gram10_right_eq : splitChild? row26837Orientation.signs box26837_14_gram4_right 0 0 0 6 (164743236225479) true = box26837_14_gram10_right := by decide +kernel

private def box26837_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram10_left.bind (run row26837Orientation.signs 12 0x85b6b596b986869495418590918098409084986490628640))).map Grid.toRows)
private def box26837_14_gram11_run0 : Option (Grid 12) := box26837_14_gram11_run0Rows.map Grid.ofRows
private theorem box26837_14_gram11_run0_eq : (box26837_14_gram10_left.bind (run row26837Orientation.signs 12 0x85b6b596b986869495418590918098409084986490628640)) = box26837_14_gram11_run0 := by decide +kernel

private theorem box26837_14_gram11_run : box26837_14_gram10_left.bind (run row26837Orientation.signs 12 0x85b6b596b986869495418590918098409084986490628640) = box26837_14_gram11_run0 :=
  box26837_14_gram11_run0_eq

def box26837_14_gram11 : Tree 12 := .close 12 0x85b6b596b986869495418590918098409084986490628640
private theorem box26837_14_gram11_checked : box26837_14_gram11.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box26837_14_gram11_run (by decide +kernel)

private def box26837_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram10_right.bind (run row26837Orientation.signs 1 0x6120))).map Grid.toRows)
private def box26837_14_gram12_run0 : Option (Grid 12) := box26837_14_gram12_run0Rows.map Grid.ofRows
private theorem box26837_14_gram12_run0_eq : (box26837_14_gram10_right.bind (run row26837Orientation.signs 1 0x6120)) = box26837_14_gram12_run0 := by decide +kernel

private theorem box26837_14_gram12_run : box26837_14_gram10_right.bind (run row26837Orientation.signs 1 0x6120) = box26837_14_gram12_run0 :=
  box26837_14_gram12_run0_eq

private def box26837_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram12_run0 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box26837_14_gram12_left : Option (Grid 12) := box26837_14_gram12_leftRows.map Grid.ofRows
private theorem box26837_14_gram12_left_eq : splitChild? row26837Orientation.signs box26837_14_gram12_run0 0 0 4 6 (-74831993377562) false = box26837_14_gram12_left := by decide +kernel

private def box26837_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram12_run0 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box26837_14_gram12_right : Option (Grid 12) := box26837_14_gram12_rightRows.map Grid.ofRows
private theorem box26837_14_gram12_right_eq : splitChild? row26837Orientation.signs box26837_14_gram12_run0 0 0 4 6 (-74831993377562) true = box26837_14_gram12_right := by decide +kernel

private theorem box26837_14_gram13_run : box26837_14_gram12_left.bind (run row26837Orientation.signs 0 0x0) = box26837_14_gram12_left :=
  run_from_zero row26837Orientation.signs 0 box26837_14_gram12_left

private def box26837_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram12_left 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box26837_14_gram13_left : Option (Grid 12) := box26837_14_gram13_leftRows.map Grid.ofRows
private theorem box26837_14_gram13_left_eq : splitChild? row26837Orientation.signs box26837_14_gram12_left 0 0 0 6 (187221046937459) false = box26837_14_gram13_left := by decide +kernel

private def box26837_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram12_left 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box26837_14_gram13_right : Option (Grid 12) := box26837_14_gram13_rightRows.map Grid.ofRows
private theorem box26837_14_gram13_right_eq : splitChild? row26837Orientation.signs box26837_14_gram12_left 0 0 0 6 (187221046937459) true = box26837_14_gram13_right := by decide +kernel

private def box26837_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram13_left.bind (run row26837Orientation.signs 9 0x624064204296925342314210321021606140))).map Grid.toRows)
private def box26837_14_gram14_run0 : Option (Grid 12) := box26837_14_gram14_run0Rows.map Grid.ofRows
private theorem box26837_14_gram14_run0_eq : (box26837_14_gram13_left.bind (run row26837Orientation.signs 9 0x624064204296925342314210321021606140)) = box26837_14_gram14_run0 := by decide +kernel

private theorem box26837_14_gram14_run : box26837_14_gram13_left.bind (run row26837Orientation.signs 9 0x624064204296925342314210321021606140) = box26837_14_gram14_run0 :=
  box26837_14_gram14_run0_eq

def box26837_14_gram14 : Tree 12 := .close 9 0x624064204296925342314210321021606140
private theorem box26837_14_gram14_checked : box26837_14_gram14.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box26837_14_gram14_run (by decide +kernel)

private def box26837_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram13_right.bind (run row26837Orientation.signs 23 0xb165b543b482b382b182b16282414231542121408230429692533241423142103210429692535260216061406120))).map Grid.toRows)
private def box26837_14_gram15_run0 : Option (Grid 12) := box26837_14_gram15_run0Rows.map Grid.ofRows
private theorem box26837_14_gram15_run0_eq : (box26837_14_gram13_right.bind (run row26837Orientation.signs 23 0xb165b543b482b382b182b16282414231542121408230429692533241423142103210429692535260216061406120)) = box26837_14_gram15_run0 := by decide +kernel

private theorem box26837_14_gram15_run : box26837_14_gram13_right.bind (run row26837Orientation.signs 23 0xb165b543b482b382b182b16282414231542121408230429692533241423142103210429692535260216061406120) = box26837_14_gram15_run0 :=
  box26837_14_gram15_run0_eq

def box26837_14_gram15 : Tree 12 := .close 23 0xb165b543b482b382b182b16282414231542121408230429692533241423142103210429692535260216061406120
private theorem box26837_14_gram15_checked : box26837_14_gram15.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box26837_14_gram15_run (by decide +kernel)

def box26837_14_gram13 : Tree 12 := .split 0 0x0 0 6 (187221046937459) box26837_14_gram14 box26837_14_gram15
private theorem box26837_14_gram13_checked : box26837_14_gram13.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box26837_14_gram13_run box26837_14_gram13_left_eq box26837_14_gram13_right_eq box26837_14_gram14_checked box26837_14_gram15_checked

private def box26837_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram12_right.bind (run row26837Orientation.signs 5 0x50919184908498648640))).map Grid.toRows)
private def box26837_14_gram16_run0 : Option (Grid 12) := box26837_14_gram16_run0Rows.map Grid.ofRows
private theorem box26837_14_gram16_run0_eq : (box26837_14_gram12_right.bind (run row26837Orientation.signs 5 0x50919184908498648640)) = box26837_14_gram16_run0 := by decide +kernel

private theorem box26837_14_gram16_run : box26837_14_gram12_right.bind (run row26837Orientation.signs 5 0x50919184908498648640) = box26837_14_gram16_run0 :=
  box26837_14_gram16_run0_eq

private def box26837_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram16_run0 0 0 0 6 (187221046937459) false).map Grid.toRows)
private def box26837_14_gram16_left : Option (Grid 12) := box26837_14_gram16_leftRows.map Grid.ofRows
private theorem box26837_14_gram16_left_eq : splitChild? row26837Orientation.signs box26837_14_gram16_run0 0 0 0 6 (187221046937459) false = box26837_14_gram16_left := by decide +kernel

private def box26837_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_14_gram16_run0 0 0 0 6 (187221046937459) true).map Grid.toRows)
private def box26837_14_gram16_right : Option (Grid 12) := box26837_14_gram16_rightRows.map Grid.ofRows
private theorem box26837_14_gram16_right_eq : splitChild? row26837Orientation.signs box26837_14_gram16_run0 0 0 0 6 (187221046937459) true = box26837_14_gram16_right := by decide +kernel

private def box26837_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram16_left.bind (run row26837Orientation.signs 3 0x209692535260))).map Grid.toRows)
private def box26837_14_gram17_run0 : Option (Grid 12) := box26837_14_gram17_run0Rows.map Grid.ofRows
private theorem box26837_14_gram17_run0_eq : (box26837_14_gram16_left.bind (run row26837Orientation.signs 3 0x209692535260)) = box26837_14_gram17_run0 := by decide +kernel

private theorem box26837_14_gram17_run : box26837_14_gram16_left.bind (run row26837Orientation.signs 3 0x209692535260) = box26837_14_gram17_run0 :=
  box26837_14_gram17_run0_eq

def box26837_14_gram17 : Tree 12 := .close 3 0x209692535260
private theorem box26837_14_gram17_checked : box26837_14_gram17.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box26837_14_gram17_run (by decide +kernel)

private def box26837_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_14_gram16_right.bind (run row26837Orientation.signs 9 0x629092609253906292315260216061406120))).map Grid.toRows)
private def box26837_14_gram18_run0 : Option (Grid 12) := box26837_14_gram18_run0Rows.map Grid.ofRows
private theorem box26837_14_gram18_run0_eq : (box26837_14_gram16_right.bind (run row26837Orientation.signs 9 0x629092609253906292315260216061406120)) = box26837_14_gram18_run0 := by decide +kernel

private theorem box26837_14_gram18_run : box26837_14_gram16_right.bind (run row26837Orientation.signs 9 0x629092609253906292315260216061406120) = box26837_14_gram18_run0 :=
  box26837_14_gram18_run0_eq

def box26837_14_gram18 : Tree 12 := .close 9 0x629092609253906292315260216061406120
private theorem box26837_14_gram18_checked : box26837_14_gram18.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box26837_14_gram18_run (by decide +kernel)

def box26837_14_gram16 : Tree 12 := .split 5 0x50919184908498648640 0 6 (187221046937459) box26837_14_gram17 box26837_14_gram18
private theorem box26837_14_gram16_checked : box26837_14_gram16.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box26837_14_gram16_run box26837_14_gram16_left_eq box26837_14_gram16_right_eq box26837_14_gram17_checked box26837_14_gram18_checked

def box26837_14_gram12 : Tree 12 := .split 1 0x6120 4 6 (-74831993377562) box26837_14_gram13 box26837_14_gram16
private theorem box26837_14_gram12_checked : box26837_14_gram12.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box26837_14_gram12_run box26837_14_gram12_left_eq box26837_14_gram12_right_eq box26837_14_gram13_checked box26837_14_gram16_checked

def box26837_14_gram10 : Tree 12 := .split 0 0x0 0 6 (164743236225479) box26837_14_gram11 box26837_14_gram12
private theorem box26837_14_gram10_checked : box26837_14_gram10.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box26837_14_gram10_run box26837_14_gram10_left_eq box26837_14_gram10_right_eq box26837_14_gram11_checked box26837_14_gram12_checked

def box26837_14_gram4 : Tree 12 := .split 0 0x0 4 6 (-119787614801521) box26837_14_gram5 box26837_14_gram10
private theorem box26837_14_gram4_checked : box26837_14_gram4.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box26837_14_gram4_run box26837_14_gram4_left_eq box26837_14_gram4_right_eq box26837_14_gram5_checked box26837_14_gram10_checked

def box26837_14_gram0 : Tree 12 := .split 12 0x321050412130321054912130927591549043804380418531 0 6 (119787614801520) box26837_14_gram1 box26837_14_gram4
private theorem box26837_14_gram0_checked : box26837_14_gram0.checkToFrom row26837Orientation.signs (fun _ => false) box26837_14_start = true :=
  Tree.checkToFrom_split_eq box26837_14_gram0_run box26837_14_gram0_left_eq box26837_14_gram0_right_eq box26837_14_gram1_checked box26837_14_gram4_checked

def box26837_14 : CoherenceTree 12 := .box box26837_14_gram0

theorem box26837_14_checked : box26837_14.withAngles row26837Pattern row26837Orientation.signs row26837Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26837Pattern) (s := row26837Orientation.signs) (cuts := row26837Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26837_14_gram0)
    box26837_14_start_eq box26837_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
