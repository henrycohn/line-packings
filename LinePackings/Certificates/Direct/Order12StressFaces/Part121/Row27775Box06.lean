module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27775 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27775_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27775Pattern row27775Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27775_6_start : Option (Grid 12) := box27775_6_startRows.map Grid.ofRows
private theorem box27775_6_start_eq : (some (angleStart row27775Pattern row27775Cuts (207482242207841, 207851678114774))) = box27775_6_start := by decide +kernel

private def box27775_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_start.bind (run row27775Orientation.signs 1 0x4381))).map Grid.toRows)
private def box27775_6_gram0_run0 : Option (Grid 12) := box27775_6_gram0_run0Rows.map Grid.ofRows
private theorem box27775_6_gram0_run0_eq : (box27775_6_start.bind (run row27775Orientation.signs 1 0x4381)) = box27775_6_gram0_run0 := by decide +kernel

private theorem box27775_6_gram0_run : box27775_6_start.bind (run row27775Orientation.signs 1 0x4381) = box27775_6_gram0_run0 :=
  box27775_6_gram0_run0_eq

private def box27775_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_6_gram0_run0 0 0 3 4 (130641247215582) false).map Grid.toRows)
private def box27775_6_gram0_left : Option (Grid 12) := box27775_6_gram0_leftRows.map Grid.ofRows
private theorem box27775_6_gram0_left_eq : splitChild? row27775Orientation.signs box27775_6_gram0_run0 0 0 3 4 (130641247215582) false = box27775_6_gram0_left := by decide +kernel

private def box27775_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_6_gram0_run0 0 0 3 4 (130641247215582) true).map Grid.toRows)
private def box27775_6_gram0_right : Option (Grid 12) := box27775_6_gram0_rightRows.map Grid.ofRows
private theorem box27775_6_gram0_right_eq : splitChild? row27775Orientation.signs box27775_6_gram0_run0 0 0 3 4 (130641247215582) true = box27775_6_gram0_right := by decide +kernel

private def box27775_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_gram0_left.bind (run row27775Orientation.signs 2 0x75848541))).map Grid.toRows)
private def box27775_6_gram1_run0 : Option (Grid 12) := box27775_6_gram1_run0Rows.map Grid.ofRows
private theorem box27775_6_gram1_run0_eq : (box27775_6_gram0_left.bind (run row27775Orientation.signs 2 0x75848541)) = box27775_6_gram1_run0 := by decide +kernel

private theorem box27775_6_gram1_run : box27775_6_gram0_left.bind (run row27775Orientation.signs 2 0x75848541) = box27775_6_gram1_run0 :=
  box27775_6_gram1_run0_eq

private def box27775_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_6_gram1_run0 0 0 3 4 (92036031765986) false).map Grid.toRows)
private def box27775_6_gram1_left : Option (Grid 12) := box27775_6_gram1_leftRows.map Grid.ofRows
private theorem box27775_6_gram1_left_eq : splitChild? row27775Orientation.signs box27775_6_gram1_run0 0 0 3 4 (92036031765986) false = box27775_6_gram1_left := by decide +kernel

private def box27775_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_6_gram1_run0 0 0 3 4 (92036031765986) true).map Grid.toRows)
private def box27775_6_gram1_right : Option (Grid 12) := box27775_6_gram1_rightRows.map Grid.ofRows
private theorem box27775_6_gram1_right_eq : splitChild? row27775Orientation.signs box27775_6_gram1_run0 0 0 3 4 (92036031765986) true = box27775_6_gram1_right := by decide +kernel

private def box27775_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_gram1_left.bind (run row27775Orientation.signs 32 0x956050969065609465b364b35063b45395436072706276815341504161946094b38471847084b4536453914387a143814081849065b3819391439043804353414031))).map Grid.toRows)
private def box27775_6_gram2_run0 : Option (Grid 12) := box27775_6_gram2_run0Rows.map Grid.ofRows
private theorem box27775_6_gram2_run0_eq : (box27775_6_gram1_left.bind (run row27775Orientation.signs 32 0x956050969065609465b364b35063b45395436072706276815341504161946094b38471847084b4536453914387a143814081849065b3819391439043804353414031)) = box27775_6_gram2_run0 := by decide +kernel

private def box27775_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_gram2_run0.bind (run row27775Orientation.signs 1 0x9560))).map Grid.toRows)
private def box27775_6_gram2_run32 : Option (Grid 12) := box27775_6_gram2_run32Rows.map Grid.ofRows
private theorem box27775_6_gram2_run32_eq : (box27775_6_gram2_run0.bind (run row27775Orientation.signs 1 0x9560)) = box27775_6_gram2_run32 := by decide +kernel

private theorem box27775_6_gram2_run : box27775_6_gram1_left.bind (run row27775Orientation.signs 33 0x956050969065609465b364b35063b45395436072706276815341504161946094b38471847084b4536453914387a143814081849065b3819391439043804353414031) = box27775_6_gram2_run32 :=
  run_from_eq row27775Orientation.signs 32 1 0x956050969065609465b364b35063b45395436072706276815341504161946094b38471847084b4536453914387a143814081849065b3819391439043804353414031 box27775_6_gram2_run0_eq (box27775_6_gram2_run32_eq)

def box27775_6_gram2 : Tree 12 := .close 33 0x956050969065609465b364b35063b45395436072706276815341504161946094b38471847084b4536453914387a143814081849065b3819391439043804353414031
private theorem box27775_6_gram2_checked : box27775_6_gram2.checkToFrom row27775Orientation.signs (fun _ => false) box27775_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27775_6_gram2_run (by decide +kernel)

private def box27775_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_gram1_right.bind (run row27775Orientation.signs 32 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a95063605360727062a67161407620a6957184708476b365b3b763506364536072706287a1762073b461946094b784b3847184708476b365b3b763b453645360727062762073b4b784b38476b365b3b763b45360727062762073b46094b784b384738476b3b763b45364536072706287a176207184708476b365b36072706287a176a1a69573b461946094b784b38473847184708465b3b453645387a18490a6b5b7a5ba857584b384735465b3859384938193b453914380435043734153414031))).map Grid.toRows)
private def box27775_6_gram3_run0 : Option (Grid 12) := box27775_6_gram3_run0Rows.map Grid.ofRows
private theorem box27775_6_gram3_run0_eq : (box27775_6_gram1_right.bind (run row27775Orientation.signs 32 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a95063605360727062a67161407620a6957184708476b365b3b763506364536072706287a1762073b461946094b784b3847184708476b365b3b763b453645360727062762073b4b784b38476b365b3b763b45360727062762073b46094b784b384738476b3b763b45364536072706287a176207184708476b365b36072706287a176a1a69573b461946094b784b38473847184708465b3b453645387a18490a6b5b7a5ba857584b384735465b3859384938193b453914380435043734153414031)) = box27775_6_gram3_run0 := by decide +kernel

private def box27775_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_gram3_run0.bind (run row27775Orientation.signs 32 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a95063605360727062a67161407620a6957184708476b365b3b763506364536072706287a1762073b461946094b784b3847184708476b365b3b763b453645360727062762073b4b784b38476b365b3b763b45360727062762073b46094b784b384738476b3b763b45364536072706287a176207184708476b365b36072706287a1))).map Grid.toRows)
private def box27775_6_gram3_run32 : Option (Grid 12) := box27775_6_gram3_run32Rows.map Grid.ofRows
private theorem box27775_6_gram3_run32_eq : (box27775_6_gram3_run0.bind (run row27775Orientation.signs 32 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a95063605360727062a67161407620a6957184708476b365b3b763506364536072706287a1762073b461946094b784b3847184708476b365b3b763b453645360727062762073b4b784b38476b365b3b763b45360727062762073b46094b784b384738476b3b763b45364536072706287a176207184708476b365b36072706287a1)) = box27775_6_gram3_run32 := by decide +kernel

private def box27775_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_gram3_run32.bind (run row27775Orientation.signs 32 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a95063605360727062a67161407620a6957184708476b365b3b763506364536072706287a1762073b461946094b784b3847184708476b365b3b763b45364536072))).map Grid.toRows)
private def box27775_6_gram3_run64 : Option (Grid 12) := box27775_6_gram3_run64Rows.map Grid.ofRows
private theorem box27775_6_gram3_run64_eq : (box27775_6_gram3_run32.bind (run row27775Orientation.signs 32 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a95063605360727062a67161407620a6957184708476b365b3b763506364536072706287a1762073b461946094b784b3847184708476b365b3b763b45364536072)) = box27775_6_gram3_run64 := by decide +kernel

private def box27775_6_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_gram3_run64.bind (run row27775Orientation.signs 22 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a9))).map Grid.toRows)
private def box27775_6_gram3_run96 : Option (Grid 12) := box27775_6_gram3_run96Rows.map Grid.ofRows
private theorem box27775_6_gram3_run96_eq : (box27775_6_gram3_run64.bind (run row27775Orientation.signs 22 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a9)) = box27775_6_gram3_run96 := by decide +kernel

private theorem box27775_6_gram3_run : box27775_6_gram1_right.bind (run row27775Orientation.signs 118 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a95063605360727062a67161407620a6957184708476b365b3b763506364536072706287a1762073b461946094b784b3847184708476b365b3b763b453645360727062762073b4b784b38476b365b3b763b45360727062762073b46094b784b384738476b3b763b45364536072706287a176207184708476b365b36072706287a176a1a69573b461946094b784b38473847184708465b3b453645387a18490a6b5b7a5ba857584b384735465b3859384938193b453914380435043734153414031) = box27775_6_gram3_run96 :=
  run_from_eq row27775Orientation.signs 32 86 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a95063605360727062a67161407620a6957184708476b365b3b763506364536072706287a1762073b461946094b784b3847184708476b365b3b763b453645360727062762073b4b784b38476b365b3b763b45360727062762073b46094b784b384738476b3b763b45364536072706287a176207184708476b365b36072706287a176a1a69573b461946094b784b38473847184708465b3b453645387a18490a6b5b7a5ba857584b384735465b3859384938193b453914380435043734153414031 box27775_6_gram3_run0_eq (run_from_eq row27775Orientation.signs 32 54 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a95063605360727062a67161407620a6957184708476b365b3b763506364536072706287a1762073b461946094b784b3847184708476b365b3b763b453645360727062762073b4b784b38476b365b3b763b45360727062762073b46094b784b384738476b3b763b45364536072706287a176207184708476b365b36072706287a1 box27775_6_gram3_run32_eq (run_from_eq row27775Orientation.signs 32 22 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a95063605360727062a67161407620a6957184708476b365b3b763506364536072706287a1762073b461946094b784b3847184708476b365b3b763b45364536072 box27775_6_gram3_run64_eq (box27775_6_gram3_run96_eq)))

def box27775_6_gram3 : Tree 12 := .close 118 0x40636453607276818671643165906130762061a95096609490536072706276a1a671956061506430762061a95063605360727062a67161407620a6957184708476b365b3b763506364536072706287a1762073b461946094b784b3847184708476b365b3b763b453645360727062762073b4b784b38476b365b3b763b45360727062762073b46094b784b384738476b3b763b45364536072706287a176207184708476b365b36072706287a176a1a69573b461946094b784b38473847184708465b3b453645387a18490a6b5b7a5ba857584b384735465b3859384938193b453914380435043734153414031
private theorem box27775_6_gram3_checked : box27775_6_gram3.checkToFrom row27775Orientation.signs (fun _ => false) box27775_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box27775_6_gram3_run (by decide +kernel)

def box27775_6_gram1 : Tree 12 := .split 2 0x75848541 3 4 (92036031765986) box27775_6_gram2 box27775_6_gram3
private theorem box27775_6_gram1_checked : box27775_6_gram1.checkToFrom row27775Orientation.signs (fun _ => false) box27775_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27775_6_gram1_run box27775_6_gram1_left_eq box27775_6_gram1_right_eq box27775_6_gram2_checked box27775_6_gram3_checked

private theorem box27775_6_gram4_run : box27775_6_gram0_right.bind (run row27775Orientation.signs 0 0x0) = box27775_6_gram0_right :=
  run_from_zero row27775Orientation.signs 0 box27775_6_gram0_right

private def box27775_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_6_gram0_right 0 0 3 4 (169246462665178) false).map Grid.toRows)
private def box27775_6_gram4_left : Option (Grid 12) := box27775_6_gram4_leftRows.map Grid.ofRows
private theorem box27775_6_gram4_left_eq : splitChild? row27775Orientation.signs box27775_6_gram0_right 0 0 3 4 (169246462665178) false = box27775_6_gram4_left := by decide +kernel

private def box27775_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_6_gram0_right 0 0 3 4 (169246462665178) true).map Grid.toRows)
private def box27775_6_gram4_right : Option (Grid 12) := box27775_6_gram4_rightRows.map Grid.ofRows
private theorem box27775_6_gram4_right_eq : splitChild? row27775Orientation.signs box27775_6_gram0_right 0 0 3 4 (169246462665178) true = box27775_6_gram4_right := by decide +kernel

private def box27775_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_gram4_left.bind (run row27775Orientation.signs 8 0x87a1a6b5ba8565b38593504353414031))).map Grid.toRows)
private def box27775_6_gram5_run0 : Option (Grid 12) := box27775_6_gram5_run0Rows.map Grid.ofRows
private theorem box27775_6_gram5_run0_eq : (box27775_6_gram4_left.bind (run row27775Orientation.signs 8 0x87a1a6b5ba8565b38593504353414031)) = box27775_6_gram5_run0 := by decide +kernel

private theorem box27775_6_gram5_run : box27775_6_gram4_left.bind (run row27775Orientation.signs 8 0x87a1a6b5ba8565b38593504353414031) = box27775_6_gram5_run0 :=
  box27775_6_gram5_run0_eq

private def box27775_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_6_gram5_run0 0 0 3 4 (149943854940380) false).map Grid.toRows)
private def box27775_6_gram5_left : Option (Grid 12) := box27775_6_gram5_leftRows.map Grid.ofRows
private theorem box27775_6_gram5_left_eq : splitChild? row27775Orientation.signs box27775_6_gram5_run0 0 0 3 4 (149943854940380) false = box27775_6_gram5_left := by decide +kernel

private def box27775_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_6_gram5_run0 0 0 3 4 (149943854940380) true).map Grid.toRows)
private def box27775_6_gram5_right : Option (Grid 12) := box27775_6_gram5_rightRows.map Grid.ofRows
private theorem box27775_6_gram5_right_eq : splitChild? row27775Orientation.signs box27775_6_gram5_run0 0 0 3 4 (149943854940380) true = box27775_6_gram5_right := by decide +kernel

private def box27775_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_gram5_left.bind (run row27775Orientation.signs 13 0x706276a1a695708465b384936153605395438043504353414031))).map Grid.toRows)
private def box27775_6_gram6_run0 : Option (Grid 12) := box27775_6_gram6_run0Rows.map Grid.ofRows
private theorem box27775_6_gram6_run0_eq : (box27775_6_gram5_left.bind (run row27775Orientation.signs 13 0x706276a1a695708465b384936153605395438043504353414031)) = box27775_6_gram6_run0 := by decide +kernel

private theorem box27775_6_gram6_run : box27775_6_gram5_left.bind (run row27775Orientation.signs 13 0x706276a1a695708465b384936153605395438043504353414031) = box27775_6_gram6_run0 :=
  box27775_6_gram6_run0_eq

def box27775_6_gram6 : Tree 12 := .close 13 0x706276a1a695708465b384936153605395438043504353414031
private theorem box27775_6_gram6_checked : box27775_6_gram6.checkToFrom row27775Orientation.signs (fun _ => false) box27775_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27775_6_gram6_run (by decide +kernel)

private def box27775_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_gram5_right.bind (run row27775Orientation.signs 19 0x706276a1a6717620a69561947094708484938093645361539053605395439143534150414031))).map Grid.toRows)
private def box27775_6_gram7_run0 : Option (Grid 12) := box27775_6_gram7_run0Rows.map Grid.ofRows
private theorem box27775_6_gram7_run0_eq : (box27775_6_gram5_right.bind (run row27775Orientation.signs 19 0x706276a1a6717620a69561947094708484938093645361539053605395439143534150414031)) = box27775_6_gram7_run0 := by decide +kernel

private theorem box27775_6_gram7_run : box27775_6_gram5_right.bind (run row27775Orientation.signs 19 0x706276a1a6717620a69561947094708484938093645361539053605395439143534150414031) = box27775_6_gram7_run0 :=
  box27775_6_gram7_run0_eq

def box27775_6_gram7 : Tree 12 := .close 19 0x706276a1a6717620a69561947094708484938093645361539053605395439143534150414031
private theorem box27775_6_gram7_checked : box27775_6_gram7.checkToFrom row27775Orientation.signs (fun _ => false) box27775_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27775_6_gram7_run (by decide +kernel)

def box27775_6_gram5 : Tree 12 := .split 8 0x87a1a6b5ba8565b38593504353414031 3 4 (149943854940380) box27775_6_gram6 box27775_6_gram7
private theorem box27775_6_gram5_checked : box27775_6_gram5.checkToFrom row27775Orientation.signs (fun _ => false) box27775_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27775_6_gram5_run box27775_6_gram5_left_eq box27775_6_gram5_right_eq box27775_6_gram6_checked box27775_6_gram7_checked

private def box27775_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_gram4_right.bind (run row27775Orientation.signs 32 0x706276a1a6717620a695a19561956095705465b3756376539540762073a8b398a6b5a39563956095ba8573948593b953905397a1b9506150954091407094b08470548093b063905360535031758465b3859384939143504353414031))).map Grid.toRows)
private def box27775_6_gram8_run0 : Option (Grid 12) := box27775_6_gram8_run0Rows.map Grid.ofRows
private theorem box27775_6_gram8_run0_eq : (box27775_6_gram4_right.bind (run row27775Orientation.signs 32 0x706276a1a6717620a695a19561956095705465b3756376539540762073a8b398a6b5a39563956095ba8573948593b953905397a1b9506150954091407094b08470548093b063905360535031758465b3859384939143504353414031)) = box27775_6_gram8_run0 := by decide +kernel

private def box27775_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_6_gram8_run0.bind (run row27775Orientation.signs 14 0x706276a1a6717620a695a19561956095705465b37563765395407620))).map Grid.toRows)
private def box27775_6_gram8_run32 : Option (Grid 12) := box27775_6_gram8_run32Rows.map Grid.ofRows
private theorem box27775_6_gram8_run32_eq : (box27775_6_gram8_run0.bind (run row27775Orientation.signs 14 0x706276a1a6717620a695a19561956095705465b37563765395407620)) = box27775_6_gram8_run32 := by decide +kernel

private theorem box27775_6_gram8_run : box27775_6_gram4_right.bind (run row27775Orientation.signs 46 0x706276a1a6717620a695a19561956095705465b3756376539540762073a8b398a6b5a39563956095ba8573948593b953905397a1b9506150954091407094b08470548093b063905360535031758465b3859384939143504353414031) = box27775_6_gram8_run32 :=
  run_from_eq row27775Orientation.signs 32 14 0x706276a1a6717620a695a19561956095705465b3756376539540762073a8b398a6b5a39563956095ba8573948593b953905397a1b9506150954091407094b08470548093b063905360535031758465b3859384939143504353414031 box27775_6_gram8_run0_eq (box27775_6_gram8_run32_eq)

def box27775_6_gram8 : Tree 12 := .close 46 0x706276a1a6717620a695a19561956095705465b3756376539540762073a8b398a6b5a39563956095ba8573948593b953905397a1b9506150954091407094b08470548093b063905360535031758465b3859384939143504353414031
private theorem box27775_6_gram8_checked : box27775_6_gram8.checkToFrom row27775Orientation.signs (fun _ => false) box27775_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27775_6_gram8_run (by decide +kernel)

def box27775_6_gram4 : Tree 12 := .split 0 0x0 3 4 (169246462665178) box27775_6_gram5 box27775_6_gram8
private theorem box27775_6_gram4_checked : box27775_6_gram4.checkToFrom row27775Orientation.signs (fun _ => false) box27775_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27775_6_gram4_run box27775_6_gram4_left_eq box27775_6_gram4_right_eq box27775_6_gram5_checked box27775_6_gram8_checked

def box27775_6_gram0 : Tree 12 := .split 1 0x4381 3 4 (130641247215582) box27775_6_gram1 box27775_6_gram4
private theorem box27775_6_gram0_checked : box27775_6_gram0.checkToFrom row27775Orientation.signs (fun _ => false) box27775_6_start = true :=
  Tree.checkToFrom_split_eq box27775_6_gram0_run box27775_6_gram0_left_eq box27775_6_gram0_right_eq box27775_6_gram1_checked box27775_6_gram4_checked

def box27775_6 : CoherenceTree 12 := .box box27775_6_gram0

theorem box27775_6_checked : box27775_6.withAngles row27775Pattern row27775Orientation.signs row27775Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27775Pattern) (s := row27775Orientation.signs) (cuts := row27775Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27775_6_gram0)
    box27775_6_start_eq box27775_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
