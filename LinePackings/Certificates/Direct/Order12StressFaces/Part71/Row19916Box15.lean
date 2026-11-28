module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part71.Row19916Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19916 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19916_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19916Pattern row19916Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box19916_15_start : Option (Grid 12) := box19916_15_startRows.map Grid.ofRows
private theorem box19916_15_start_eq : (some (angleStart row19916Pattern row19916Cuts (209329421742506, 209698857649439))) = box19916_15_start := by decide +kernel

private def box19916_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_start.bind (run row19916Orientation.signs 11 0x215321303210b17564a38763a0638153215321303210))).map Grid.toRows)
private def box19916_15_gram0_run0 : Option (Grid 12) := box19916_15_gram0_run0Rows.map Grid.ofRows
private theorem box19916_15_gram0_run0_eq : (box19916_15_start.bind (run row19916Orientation.signs 11 0x215321303210b17564a38763a0638153215321303210)) = box19916_15_gram0_run0 := by decide +kernel

private theorem box19916_15_gram0_run : box19916_15_start.bind (run row19916Orientation.signs 11 0x215321303210b17564a38763a0638153215321303210) = box19916_15_gram0_run0 :=
  box19916_15_gram0_run0_eq

private def box19916_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram0_run0 0 0 1 9 (119787614801520) false).map Grid.toRows)
private def box19916_15_gram0_left : Option (Grid 12) := box19916_15_gram0_leftRows.map Grid.ofRows
private theorem box19916_15_gram0_left_eq : splitChild? row19916Orientation.signs box19916_15_gram0_run0 0 0 1 9 (119787614801520) false = box19916_15_gram0_left := by decide +kernel

private def box19916_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram0_run0 0 0 1 9 (119787614801520) true).map Grid.toRows)
private def box19916_15_gram0_right : Option (Grid 12) := box19916_15_gram0_rightRows.map Grid.ofRows
private theorem box19916_15_gram0_right_eq : splitChild? row19916Orientation.signs box19916_15_gram0_run0 0 0 1 9 (119787614801520) true = box19916_15_gram0_right := by decide +kernel

private def box19916_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram0_left.bind (run row19916Orientation.signs 6 0x21b921b5b192b29121303210))).map Grid.toRows)
private def box19916_15_gram1_run0 : Option (Grid 12) := box19916_15_gram1_run0Rows.map Grid.ofRows
private theorem box19916_15_gram1_run0_eq : (box19916_15_gram0_left.bind (run row19916Orientation.signs 6 0x21b921b5b192b29121303210)) = box19916_15_gram1_run0 := by decide +kernel

private theorem box19916_15_gram1_run : box19916_15_gram0_left.bind (run row19916Orientation.signs 6 0x21b921b5b192b29121303210) = box19916_15_gram1_run0 :=
  box19916_15_gram1_run0_eq

def box19916_15_gram1 : Tree 12 := .close 6 0x21b921b5b192b29121303210
private theorem box19916_15_gram1_checked : box19916_15_gram1.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box19916_15_gram1_run (by decide +kernel)

private def box19916_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram0_right.bind (run row19916Orientation.signs 24 0x612050212130321021536032321021303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19916_15_gram2_run0 : Option (Grid 12) := box19916_15_gram2_run0Rows.map Grid.ofRows
private theorem box19916_15_gram2_run0_eq : (box19916_15_gram0_right.bind (run row19916Orientation.signs 24 0x612050212130321021536032321021303210215321303210215321303210215321303210215321303210215321303210)) = box19916_15_gram2_run0 := by decide +kernel

private theorem box19916_15_gram2_run : box19916_15_gram0_right.bind (run row19916Orientation.signs 24 0x612050212130321021536032321021303210215321303210215321303210215321303210215321303210215321303210) = box19916_15_gram2_run0 :=
  box19916_15_gram2_run0_eq

private def box19916_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram2_run0 0 0 1 8 (117282897398217) false).map Grid.toRows)
private def box19916_15_gram2_left : Option (Grid 12) := box19916_15_gram2_leftRows.map Grid.ofRows
private theorem box19916_15_gram2_left_eq : splitChild? row19916Orientation.signs box19916_15_gram2_run0 0 0 1 8 (117282897398217) false = box19916_15_gram2_left := by decide +kernel

private def box19916_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram2_run0 0 0 1 8 (117282897398217) true).map Grid.toRows)
private def box19916_15_gram2_right : Option (Grid 12) := box19916_15_gram2_rightRows.map Grid.ofRows
private theorem box19916_15_gram2_right_eq : splitChild? row19916Orientation.signs box19916_15_gram2_run0 0 0 1 8 (117282897398217) true = box19916_15_gram2_right := by decide +kernel

private theorem box19916_15_gram3_run : box19916_15_gram2_left.bind (run row19916Orientation.signs 0 0x0) = box19916_15_gram2_left :=
  run_from_zero row19916Orientation.signs 0 box19916_15_gram2_left

private def box19916_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram2_left 0 0 1 9 (164743236225479) false).map Grid.toRows)
private def box19916_15_gram3_left : Option (Grid 12) := box19916_15_gram3_leftRows.map Grid.ofRows
private theorem box19916_15_gram3_left_eq : splitChild? row19916Orientation.signs box19916_15_gram2_left 0 0 1 9 (164743236225479) false = box19916_15_gram3_left := by decide +kernel

private def box19916_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram2_left 0 0 1 9 (164743236225479) true).map Grid.toRows)
private def box19916_15_gram3_right : Option (Grid 12) := box19916_15_gram3_rightRows.map Grid.ofRows
private theorem box19916_15_gram3_right_eq : splitChild? row19916Orientation.signs box19916_15_gram2_left 0 0 1 9 (164743236225479) true = box19916_15_gram3_right := by decide +kernel

private def box19916_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram3_left.bind (run row19916Orientation.signs 19 0x3120216332612150506160316120619881a36532a361603165206120a1636031612060316198))).map Grid.toRows)
private def box19916_15_gram4_run0 : Option (Grid 12) := box19916_15_gram4_run0Rows.map Grid.ofRows
private theorem box19916_15_gram4_run0_eq : (box19916_15_gram3_left.bind (run row19916Orientation.signs 19 0x3120216332612150506160316120619881a36532a361603165206120a1636031612060316198)) = box19916_15_gram4_run0 := by decide +kernel

private theorem box19916_15_gram4_run : box19916_15_gram3_left.bind (run row19916Orientation.signs 19 0x3120216332612150506160316120619881a36532a361603165206120a1636031612060316198) = box19916_15_gram4_run0 :=
  box19916_15_gram4_run0_eq

def box19916_15_gram4 : Tree 12 := .close 19 0x3120216332612150506160316120619881a36532a361603165206120a1636031612060316198
private theorem box19916_15_gram4_checked : box19916_15_gram4.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box19916_15_gram4_run (by decide +kernel)

private def box19916_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram3_right.bind (run row19916Orientation.signs 2 0x90319381))).map Grid.toRows)
private def box19916_15_gram5_run0 : Option (Grid 12) := box19916_15_gram5_run0Rows.map Grid.ofRows
private theorem box19916_15_gram5_run0_eq : (box19916_15_gram3_right.bind (run row19916Orientation.signs 2 0x90319381)) = box19916_15_gram5_run0 := by decide +kernel

private theorem box19916_15_gram5_run : box19916_15_gram3_right.bind (run row19916Orientation.signs 2 0x90319381) = box19916_15_gram5_run0 :=
  box19916_15_gram5_run0_eq

private def box19916_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram5_run0 0 0 1 8 (75518390487554) false).map Grid.toRows)
private def box19916_15_gram5_left : Option (Grid 12) := box19916_15_gram5_leftRows.map Grid.ofRows
private theorem box19916_15_gram5_left_eq : splitChild? row19916Orientation.signs box19916_15_gram5_run0 0 0 1 8 (75518390487554) false = box19916_15_gram5_left := by decide +kernel

private def box19916_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram5_run0 0 0 1 8 (75518390487554) true).map Grid.toRows)
private def box19916_15_gram5_right : Option (Grid 12) := box19916_15_gram5_rightRows.map Grid.ofRows
private theorem box19916_15_gram5_right_eq : splitChild? row19916Orientation.signs box19916_15_gram5_run0 0 0 1 8 (75518390487554) true = box19916_15_gram5_right := by decide +kernel

private def box19916_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram5_left.bind (run row19916Orientation.signs 18 0x216021306120321021636031612060326031612063986098618380739381908170818731))).map Grid.toRows)
private def box19916_15_gram6_run0 : Option (Grid 12) := box19916_15_gram6_run0Rows.map Grid.ofRows
private theorem box19916_15_gram6_run0_eq : (box19916_15_gram5_left.bind (run row19916Orientation.signs 18 0x216021306120321021636031612060326031612063986098618380739381908170818731)) = box19916_15_gram6_run0 := by decide +kernel

private theorem box19916_15_gram6_run : box19916_15_gram5_left.bind (run row19916Orientation.signs 18 0x216021306120321021636031612060326031612063986098618380739381908170818731) = box19916_15_gram6_run0 :=
  box19916_15_gram6_run0_eq

def box19916_15_gram6 : Tree 12 := .close 18 0x216021306120321021636031612060326031612063986098618380739381908170818731
private theorem box19916_15_gram6_checked : box19916_15_gram6.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box19916_15_gram6_run (by decide +kernel)

private def box19916_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram5_right.bind (run row19916Orientation.signs 6 0x653265206098938190818031))).map Grid.toRows)
private def box19916_15_gram7_run0 : Option (Grid 12) := box19916_15_gram7_run0Rows.map Grid.ofRows
private theorem box19916_15_gram7_run0_eq : (box19916_15_gram5_right.bind (run row19916Orientation.signs 6 0x653265206098938190818031)) = box19916_15_gram7_run0 := by decide +kernel

private theorem box19916_15_gram7_run : box19916_15_gram5_right.bind (run row19916Orientation.signs 6 0x653265206098938190818031) = box19916_15_gram7_run0 :=
  box19916_15_gram7_run0_eq

private def box19916_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram7_run0 0 0 1 9 (187221046937459) false).map Grid.toRows)
private def box19916_15_gram7_left : Option (Grid 12) := box19916_15_gram7_leftRows.map Grid.ofRows
private theorem box19916_15_gram7_left_eq : splitChild? row19916Orientation.signs box19916_15_gram7_run0 0 0 1 9 (187221046937459) false = box19916_15_gram7_left := by decide +kernel

private def box19916_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram7_run0 0 0 1 9 (187221046937459) true).map Grid.toRows)
private def box19916_15_gram7_right : Option (Grid 12) := box19916_15_gram7_rightRows.map Grid.ofRows
private theorem box19916_15_gram7_right_eq : splitChild? row19916Orientation.signs box19916_15_gram7_run0 0 0 1 9 (187221046937459) true = box19916_15_gram7_right := by decide +kernel

private def box19916_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram7_left.bind (run row19916Orientation.signs 16 0x5021216021502130612032102153603253613261506160316120619860989031))).map Grid.toRows)
private def box19916_15_gram8_run0 : Option (Grid 12) := box19916_15_gram8_run0Rows.map Grid.ofRows
private theorem box19916_15_gram8_run0_eq : (box19916_15_gram7_left.bind (run row19916Orientation.signs 16 0x5021216021502130612032102153603253613261506160316120619860989031)) = box19916_15_gram8_run0 := by decide +kernel

private theorem box19916_15_gram8_run : box19916_15_gram7_left.bind (run row19916Orientation.signs 16 0x5021216021502130612032102153603253613261506160316120619860989031) = box19916_15_gram8_run0 :=
  box19916_15_gram8_run0_eq

def box19916_15_gram8 : Tree 12 := .close 16 0x5021216021502130612032102153603253613261506160316120619860989031
private theorem box19916_15_gram8_checked : box19916_15_gram8.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box19916_15_gram8_run (by decide +kernel)

private def box19916_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram7_right.bind (run row19916Orientation.signs 32 0x21602130612061a4a194a964216360323261a941603121306120321064a9649821a6a29661a4a194a981a9416031849061206498a89661a4a1949052a981a941954160318490a89661a4a1945463a9814081a9419031a980612064986098a184a0848491439193819031))).map Grid.toRows)
private def box19916_15_gram9_run0 : Option (Grid 12) := box19916_15_gram9_run0Rows.map Grid.ofRows
private theorem box19916_15_gram9_run0_eq : (box19916_15_gram7_right.bind (run row19916Orientation.signs 32 0x21602130612061a4a194a964216360323261a941603121306120321064a9649821a6a29661a4a194a981a9416031849061206498a89661a4a1949052a981a941954160318490a89661a4a1945463a9814081a9419031a980612064986098a184a0848491439193819031)) = box19916_15_gram9_run0 := by decide +kernel

private def box19916_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram9_run0.bind (run row19916Orientation.signs 21 0x21602130612061a4a194a964216360323261a941603121306120321064a9649821a6a29661a4a194a981))).map Grid.toRows)
private def box19916_15_gram9_run32 : Option (Grid 12) := box19916_15_gram9_run32Rows.map Grid.ofRows
private theorem box19916_15_gram9_run32_eq : (box19916_15_gram9_run0.bind (run row19916Orientation.signs 21 0x21602130612061a4a194a964216360323261a941603121306120321064a9649821a6a29661a4a194a981)) = box19916_15_gram9_run32 := by decide +kernel

private theorem box19916_15_gram9_run : box19916_15_gram7_right.bind (run row19916Orientation.signs 53 0x21602130612061a4a194a964216360323261a941603121306120321064a9649821a6a29661a4a194a981a9416031849061206498a89661a4a1949052a981a941954160318490a89661a4a1945463a9814081a9419031a980612064986098a184a0848491439193819031) = box19916_15_gram9_run32 :=
  run_from_eq row19916Orientation.signs 32 21 0x21602130612061a4a194a964216360323261a941603121306120321064a9649821a6a29661a4a194a981a9416031849061206498a89661a4a1949052a981a941954160318490a89661a4a1945463a9814081a9419031a980612064986098a184a0848491439193819031 box19916_15_gram9_run0_eq (box19916_15_gram9_run32_eq)

def box19916_15_gram9 : Tree 12 := .close 53 0x21602130612061a4a194a964216360323261a941603121306120321064a9649821a6a29661a4a194a981a9416031849061206498a89661a4a1949052a981a941954160318490a89661a4a1945463a9814081a9419031a980612064986098a184a0848491439193819031
private theorem box19916_15_gram9_checked : box19916_15_gram9.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box19916_15_gram9_run (by decide +kernel)

def box19916_15_gram7 : Tree 12 := .split 6 0x653265206098938190818031 1 9 (187221046937459) box19916_15_gram8 box19916_15_gram9
private theorem box19916_15_gram7_checked : box19916_15_gram7.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box19916_15_gram7_run box19916_15_gram7_left_eq box19916_15_gram7_right_eq box19916_15_gram8_checked box19916_15_gram9_checked

def box19916_15_gram5 : Tree 12 := .split 2 0x90319381 1 8 (75518390487554) box19916_15_gram6 box19916_15_gram7
private theorem box19916_15_gram5_checked : box19916_15_gram5.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box19916_15_gram5_run box19916_15_gram5_left_eq box19916_15_gram5_right_eq box19916_15_gram6_checked box19916_15_gram7_checked

def box19916_15_gram3 : Tree 12 := .split 0 0x0 1 9 (164743236225479) box19916_15_gram4 box19916_15_gram5
private theorem box19916_15_gram3_checked : box19916_15_gram3.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box19916_15_gram3_run box19916_15_gram3_left_eq box19916_15_gram3_right_eq box19916_15_gram4_checked box19916_15_gram5_checked

private def box19916_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram2_right.bind (run row19916Orientation.signs 1 0xa174))).map Grid.toRows)
private def box19916_15_gram10_run0 : Option (Grid 12) := box19916_15_gram10_run0Rows.map Grid.ofRows
private theorem box19916_15_gram10_run0_eq : (box19916_15_gram2_right.bind (run row19916Orientation.signs 1 0xa174)) = box19916_15_gram10_run0 := by decide +kernel

private theorem box19916_15_gram10_run : box19916_15_gram2_right.bind (run row19916Orientation.signs 1 0xa174) = box19916_15_gram10_run0 :=
  box19916_15_gram10_run0_eq

private def box19916_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram10_run0 0 0 1 9 (164743236225479) false).map Grid.toRows)
private def box19916_15_gram10_left : Option (Grid 12) := box19916_15_gram10_leftRows.map Grid.ofRows
private theorem box19916_15_gram10_left_eq : splitChild? row19916Orientation.signs box19916_15_gram10_run0 0 0 1 9 (164743236225479) false = box19916_15_gram10_left := by decide +kernel

private def box19916_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram10_run0 0 0 1 9 (164743236225479) true).map Grid.toRows)
private def box19916_15_gram10_right : Option (Grid 12) := box19916_15_gram10_rightRows.map Grid.ofRows
private theorem box19916_15_gram10_right_eq : splitChild? row19916Orientation.signs box19916_15_gram10_run0 0 0 1 9 (164743236225479) true = box19916_15_gram10_right := by decide +kernel

private def box19916_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram10_left.bind (run row19916Orientation.signs 2 0x61989541))).map Grid.toRows)
private def box19916_15_gram11_run0 : Option (Grid 12) := box19916_15_gram11_run0Rows.map Grid.ofRows
private theorem box19916_15_gram11_run0_eq : (box19916_15_gram10_left.bind (run row19916Orientation.signs 2 0x61989541)) = box19916_15_gram11_run0 := by decide +kernel

private theorem box19916_15_gram11_run : box19916_15_gram10_left.bind (run row19916Orientation.signs 2 0x61989541) = box19916_15_gram11_run0 :=
  box19916_15_gram11_run0_eq

private def box19916_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram11_run0 0 0 1 8 (159047404308879) false).map Grid.toRows)
private def box19916_15_gram11_left : Option (Grid 12) := box19916_15_gram11_leftRows.map Grid.ofRows
private theorem box19916_15_gram11_left_eq : splitChild? row19916Orientation.signs box19916_15_gram11_run0 0 0 1 8 (159047404308879) false = box19916_15_gram11_left := by decide +kernel

private def box19916_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram11_run0 0 0 1 8 (159047404308879) true).map Grid.toRows)
private def box19916_15_gram11_right : Option (Grid 12) := box19916_15_gram11_rightRows.map Grid.ofRows
private theorem box19916_15_gram11_right_eq : splitChild? row19916Orientation.signs box19916_15_gram11_run0 0 0 1 8 (159047404308879) true = box19916_15_gram11_right := by decide +kernel

private def box19916_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram11_left.bind (run row19916Orientation.signs 9 0x923193219352954195315431923143919381))).map Grid.toRows)
private def box19916_15_gram12_run0 : Option (Grid 12) := box19916_15_gram12_run0Rows.map Grid.ofRows
private theorem box19916_15_gram12_run0_eq : (box19916_15_gram11_left.bind (run row19916Orientation.signs 9 0x923193219352954195315431923143919381)) = box19916_15_gram12_run0 := by decide +kernel

private theorem box19916_15_gram12_run : box19916_15_gram11_left.bind (run row19916Orientation.signs 9 0x923193219352954195315431923143919381) = box19916_15_gram12_run0 :=
  box19916_15_gram12_run0_eq

def box19916_15_gram12 : Tree 12 := .close 9 0x923193219352954195315431923143919381
private theorem box19916_15_gram12_checked : box19916_15_gram12.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box19916_15_gram12_run (by decide +kernel)

private def box19916_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram11_right.bind (run row19916Orientation.signs 8 0x7186619376837183935287b195819381))).map Grid.toRows)
private def box19916_15_gram13_run0 : Option (Grid 12) := box19916_15_gram13_run0Rows.map Grid.ofRows
private theorem box19916_15_gram13_run0_eq : (box19916_15_gram11_right.bind (run row19916Orientation.signs 8 0x7186619376837183935287b195819381)) = box19916_15_gram13_run0 := by decide +kernel

private theorem box19916_15_gram13_run : box19916_15_gram11_right.bind (run row19916Orientation.signs 8 0x7186619376837183935287b195819381) = box19916_15_gram13_run0 :=
  box19916_15_gram13_run0_eq

def box19916_15_gram13 : Tree 12 := .close 8 0x7186619376837183935287b195819381
private theorem box19916_15_gram13_checked : box19916_15_gram13.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box19916_15_gram13_run (by decide +kernel)

def box19916_15_gram11 : Tree 12 := .split 2 0x61989541 1 8 (159047404308879) box19916_15_gram12 box19916_15_gram13
private theorem box19916_15_gram11_checked : box19916_15_gram11.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box19916_15_gram11_run box19916_15_gram11_left_eq box19916_15_gram11_right_eq box19916_15_gram12_checked box19916_15_gram13_checked

private def box19916_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram10_right.bind (run row19916Orientation.signs 1 0x9341))).map Grid.toRows)
private def box19916_15_gram14_run0 : Option (Grid 12) := box19916_15_gram14_run0Rows.map Grid.ofRows
private theorem box19916_15_gram14_run0_eq : (box19916_15_gram10_right.bind (run row19916Orientation.signs 1 0x9341)) = box19916_15_gram14_run0 := by decide +kernel

private theorem box19916_15_gram14_run : box19916_15_gram10_right.bind (run row19916Orientation.signs 1 0x9341) = box19916_15_gram14_run0 :=
  box19916_15_gram14_run0_eq

private def box19916_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram14_run0 0 0 1 8 (159047404308879) false).map Grid.toRows)
private def box19916_15_gram14_left : Option (Grid 12) := box19916_15_gram14_leftRows.map Grid.ofRows
private theorem box19916_15_gram14_left_eq : splitChild? row19916Orientation.signs box19916_15_gram14_run0 0 0 1 8 (159047404308879) false = box19916_15_gram14_left := by decide +kernel

private def box19916_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram14_run0 0 0 1 8 (159047404308879) true).map Grid.toRows)
private def box19916_15_gram14_right : Option (Grid 12) := box19916_15_gram14_rightRows.map Grid.ofRows
private theorem box19916_15_gram14_right_eq : splitChild? row19916Orientation.signs box19916_15_gram14_run0 0 0 1 8 (159047404308879) true = box19916_15_gram14_right := by decide +kernel

private def box19916_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram14_left.bind (run row19916Orientation.signs 8 0x5431438190819031a184849193818031))).map Grid.toRows)
private def box19916_15_gram15_run0 : Option (Grid 12) := box19916_15_gram15_run0Rows.map Grid.ofRows
private theorem box19916_15_gram15_run0_eq : (box19916_15_gram14_left.bind (run row19916Orientation.signs 8 0x5431438190819031a184849193818031)) = box19916_15_gram15_run0 := by decide +kernel

private theorem box19916_15_gram15_run : box19916_15_gram14_left.bind (run row19916Orientation.signs 8 0x5431438190819031a184849193818031) = box19916_15_gram15_run0 :=
  box19916_15_gram15_run0_eq

private def box19916_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram15_run0 0 0 1 9 (187221046937459) false).map Grid.toRows)
private def box19916_15_gram15_left : Option (Grid 12) := box19916_15_gram15_leftRows.map Grid.ofRows
private theorem box19916_15_gram15_left_eq : splitChild? row19916Orientation.signs box19916_15_gram15_run0 0 0 1 9 (187221046937459) false = box19916_15_gram15_left := by decide +kernel

private def box19916_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19916Orientation.signs box19916_15_gram15_run0 0 0 1 9 (187221046937459) true).map Grid.toRows)
private def box19916_15_gram15_right : Option (Grid 12) := box19916_15_gram15_rightRows.map Grid.ofRows
private theorem box19916_15_gram15_right_eq : splitChild? row19916Orientation.signs box19916_15_gram15_run0 0 0 1 9 (187221046937459) true = box19916_15_gram15_right := by decide +kernel

private def box19916_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram15_left.bind (run row19916Orientation.signs 7 0xa8418490a1949052a98190819541))).map Grid.toRows)
private def box19916_15_gram16_run0 : Option (Grid 12) := box19916_15_gram16_run0Rows.map Grid.ofRows
private theorem box19916_15_gram16_run0_eq : (box19916_15_gram15_left.bind (run row19916Orientation.signs 7 0xa8418490a1949052a98190819541)) = box19916_15_gram16_run0 := by decide +kernel

private theorem box19916_15_gram16_run : box19916_15_gram15_left.bind (run row19916Orientation.signs 7 0xa8418490a1949052a98190819541) = box19916_15_gram16_run0 :=
  box19916_15_gram16_run0_eq

def box19916_15_gram16 : Tree 12 := .close 7 0xa8418490a1949052a98190819541
private theorem box19916_15_gram16_checked : box19916_15_gram16.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box19916_15_gram16_run (by decide +kernel)

private def box19916_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram15_right.bind (run row19916Orientation.signs 22 0xa18661a4a194a981a941a8418490a1949052a981a941954154319031a9806498a184a0848491439193419041))).map Grid.toRows)
private def box19916_15_gram17_run0 : Option (Grid 12) := box19916_15_gram17_run0Rows.map Grid.ofRows
private theorem box19916_15_gram17_run0_eq : (box19916_15_gram15_right.bind (run row19916Orientation.signs 22 0xa18661a4a194a981a941a8418490a1949052a981a941954154319031a9806498a184a0848491439193419041)) = box19916_15_gram17_run0 := by decide +kernel

private theorem box19916_15_gram17_run : box19916_15_gram15_right.bind (run row19916Orientation.signs 22 0xa18661a4a194a981a941a8418490a1949052a981a941954154319031a9806498a184a0848491439193419041) = box19916_15_gram17_run0 :=
  box19916_15_gram17_run0_eq

def box19916_15_gram17 : Tree 12 := .close 22 0xa18661a4a194a981a941a8418490a1949052a981a941954154319031a9806498a184a0848491439193419041
private theorem box19916_15_gram17_checked : box19916_15_gram17.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box19916_15_gram17_run (by decide +kernel)

def box19916_15_gram15 : Tree 12 := .split 8 0x5431438190819031a184849193818031 1 9 (187221046937459) box19916_15_gram16 box19916_15_gram17
private theorem box19916_15_gram15_checked : box19916_15_gram15.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box19916_15_gram15_run box19916_15_gram15_left_eq box19916_15_gram15_right_eq box19916_15_gram16_checked box19916_15_gram17_checked

private def box19916_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19916_15_gram14_right.bind (run row19916Orientation.signs 13 0x6194649191b864a8649861986187a8767683718387b184918431))).map Grid.toRows)
private def box19916_15_gram18_run0 : Option (Grid 12) := box19916_15_gram18_run0Rows.map Grid.ofRows
private theorem box19916_15_gram18_run0_eq : (box19916_15_gram14_right.bind (run row19916Orientation.signs 13 0x6194649191b864a8649861986187a8767683718387b184918431)) = box19916_15_gram18_run0 := by decide +kernel

private theorem box19916_15_gram18_run : box19916_15_gram14_right.bind (run row19916Orientation.signs 13 0x6194649191b864a8649861986187a8767683718387b184918431) = box19916_15_gram18_run0 :=
  box19916_15_gram18_run0_eq

def box19916_15_gram18 : Tree 12 := .close 13 0x6194649191b864a8649861986187a8767683718387b184918431
private theorem box19916_15_gram18_checked : box19916_15_gram18.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box19916_15_gram18_run (by decide +kernel)

def box19916_15_gram14 : Tree 12 := .split 1 0x9341 1 8 (159047404308879) box19916_15_gram15 box19916_15_gram18
private theorem box19916_15_gram14_checked : box19916_15_gram14.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box19916_15_gram14_run box19916_15_gram14_left_eq box19916_15_gram14_right_eq box19916_15_gram15_checked box19916_15_gram18_checked

def box19916_15_gram10 : Tree 12 := .split 1 0xa174 1 9 (164743236225479) box19916_15_gram11 box19916_15_gram14
private theorem box19916_15_gram10_checked : box19916_15_gram10.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box19916_15_gram10_run box19916_15_gram10_left_eq box19916_15_gram10_right_eq box19916_15_gram11_checked box19916_15_gram14_checked

def box19916_15_gram2 : Tree 12 := .split 24 0x612050212130321021536032321021303210215321303210215321303210215321303210215321303210215321303210 1 8 (117282897398217) box19916_15_gram3 box19916_15_gram10
private theorem box19916_15_gram2_checked : box19916_15_gram2.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box19916_15_gram2_run box19916_15_gram2_left_eq box19916_15_gram2_right_eq box19916_15_gram3_checked box19916_15_gram10_checked

def box19916_15_gram0 : Tree 12 := .split 11 0x215321303210b17564a38763a0638153215321303210 1 9 (119787614801520) box19916_15_gram1 box19916_15_gram2
private theorem box19916_15_gram0_checked : box19916_15_gram0.checkToFrom row19916Orientation.signs (fun _ => false) box19916_15_start = true :=
  Tree.checkToFrom_split_eq box19916_15_gram0_run box19916_15_gram0_left_eq box19916_15_gram0_right_eq box19916_15_gram1_checked box19916_15_gram2_checked

def box19916_15 : CoherenceTree 12 := .box box19916_15_gram0

theorem box19916_15_checked : box19916_15.withAngles row19916Pattern row19916Orientation.signs row19916Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19916Pattern) (s := row19916Orientation.signs) (cuts := row19916Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box19916_15_gram0)
    box19916_15_start_eq box19916_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
