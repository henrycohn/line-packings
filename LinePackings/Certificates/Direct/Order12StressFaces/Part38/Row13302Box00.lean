module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13302 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13302_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13302Pattern row13302Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box13302_0_start : Option (Grid 12) := box13302_0_startRows.map Grid.ofRows
private theorem box13302_0_start_eq : (some (angleStart row13302Pattern row13302Cuts (203787883138514, 204157319045446))) = box13302_0_start := by decide +kernel

private def box13302_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_0_start.bind (run row13302Orientation.signs 15 0x605221303210506260522130321050626052213076b984a9428561a45062))).map Grid.toRows)
private def box13302_0_gram0_run0 : Option (Grid 12) := box13302_0_gram0_run0Rows.map Grid.ofRows
private theorem box13302_0_gram0_run0_eq : (box13302_0_start.bind (run row13302Orientation.signs 15 0x605221303210506260522130321050626052213076b984a9428561a45062)) = box13302_0_gram0_run0 := by decide +kernel

private theorem box13302_0_gram0_run : box13302_0_start.bind (run row13302Orientation.signs 15 0x605221303210506260522130321050626052213076b984a9428561a45062) = box13302_0_gram0_run0 :=
  box13302_0_gram0_run0_eq

private def box13302_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_0_gram0_run0 0 0 3 10 (-108883598559678) false).map Grid.toRows)
private def box13302_0_gram0_left : Option (Grid 12) := box13302_0_gram0_leftRows.map Grid.ofRows
private theorem box13302_0_gram0_left_eq : splitChild? row13302Orientation.signs box13302_0_gram0_run0 0 0 3 10 (-108883598559678) false = box13302_0_gram0_left := by decide +kernel

private def box13302_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_0_gram0_run0 0 0 3 10 (-108883598559678) true).map Grid.toRows)
private def box13302_0_gram0_right : Option (Grid 12) := box13302_0_gram0_rightRows.map Grid.ofRows
private theorem box13302_0_gram0_right_eq : splitChild? row13302Orientation.signs box13302_0_gram0_run0 0 0 3 10 (-108883598559678) true = box13302_0_gram0_right := by decide +kernel

private def box13302_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_0_gram0_left.bind (run row13302Orientation.signs 32 0x60436052607143614061638061708640763061306310706470635062605276a1403163808640613063a743a774b6a3946084506276a17461403163808640613076b996b763a743a7608476a174614031613076b963a743a776a19671746163808640613076b963a7605276a1967163808640613076b996a75062605276a16380864061205062605250626084403184a963a743a1a831))).map Grid.toRows)
private def box13302_0_gram1_run0 : Option (Grid 12) := box13302_0_gram1_run0Rows.map Grid.ofRows
private theorem box13302_0_gram1_run0_eq : (box13302_0_gram0_left.bind (run row13302Orientation.signs 32 0x60436052607143614061638061708640763061306310706470635062605276a1403163808640613063a743a774b6a3946084506276a17461403163808640613076b996b763a743a7608476a174614031613076b963a743a776a19671746163808640613076b963a7605276a1967163808640613076b996a75062605276a16380864061205062605250626084403184a963a743a1a831)) = box13302_0_gram1_run0 := by decide +kernel

private def box13302_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_0_gram1_run0.bind (run row13302Orientation.signs 32 0x60436052607143614061638061708640763061306310706470635062605276a1403163808640613063a743a774b6a3946084506276a17461403163808640613076b996b763a743a7608476a174614031613076b963a7))).map Grid.toRows)
private def box13302_0_gram1_run32 : Option (Grid 12) := box13302_0_gram1_run32Rows.map Grid.ofRows
private theorem box13302_0_gram1_run32_eq : (box13302_0_gram1_run0.bind (run row13302Orientation.signs 32 0x60436052607143614061638061708640763061306310706470635062605276a1403163808640613063a743a774b6a3946084506276a17461403163808640613076b996b763a743a7608476a174614031613076b963a7)) = box13302_0_gram1_run32 := by decide +kernel

private def box13302_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_0_gram1_run32.bind (run row13302Orientation.signs 11 0x60436052607143614061638061708640763061306310))).map Grid.toRows)
private def box13302_0_gram1_run64 : Option (Grid 12) := box13302_0_gram1_run64Rows.map Grid.ofRows
private theorem box13302_0_gram1_run64_eq : (box13302_0_gram1_run32.bind (run row13302Orientation.signs 11 0x60436052607143614061638061708640763061306310)) = box13302_0_gram1_run64 := by decide +kernel

private theorem box13302_0_gram1_run : box13302_0_gram0_left.bind (run row13302Orientation.signs 75 0x60436052607143614061638061708640763061306310706470635062605276a1403163808640613063a743a774b6a3946084506276a17461403163808640613076b996b763a743a7608476a174614031613076b963a743a776a19671746163808640613076b963a7605276a1967163808640613076b996a75062605276a16380864061205062605250626084403184a963a743a1a831) = box13302_0_gram1_run64 :=
  run_from_eq row13302Orientation.signs 32 43 0x60436052607143614061638061708640763061306310706470635062605276a1403163808640613063a743a774b6a3946084506276a17461403163808640613076b996b763a743a7608476a174614031613076b963a743a776a19671746163808640613076b963a7605276a1967163808640613076b996a75062605276a16380864061205062605250626084403184a963a743a1a831 box13302_0_gram1_run0_eq (run_from_eq row13302Orientation.signs 32 11 0x60436052607143614061638061708640763061306310706470635062605276a1403163808640613063a743a774b6a3946084506276a17461403163808640613076b996b763a743a7608476a174614031613076b963a7 box13302_0_gram1_run32_eq (box13302_0_gram1_run64_eq))

def box13302_0_gram1 : Tree 12 := .close 75 0x60436052607143614061638061708640763061306310706470635062605276a1403163808640613063a743a774b6a3946084506276a17461403163808640613076b996b763a743a7608476a174614031613076b963a743a776a19671746163808640613076b963a7605276a1967163808640613076b996a75062605276a16380864061205062605250626084403184a963a743a1a831
private theorem box13302_0_gram1_checked : box13302_0_gram1.checkToFrom row13302Orientation.signs (fun _ => false) box13302_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box13302_0_gram1_run (by decide +kernel)

private theorem box13302_0_gram2_run : box13302_0_gram0_right.bind (run row13302Orientation.signs 0 0x0) = box13302_0_gram0_right :=
  run_from_zero row13302Orientation.signs 0 box13302_0_gram0_right

private def box13302_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_0_gram0_right 0 0 3 4 (104655974848984) false).map Grid.toRows)
private def box13302_0_gram2_left : Option (Grid 12) := box13302_0_gram2_leftRows.map Grid.ofRows
private theorem box13302_0_gram2_left_eq : splitChild? row13302Orientation.signs box13302_0_gram0_right 0 0 3 4 (104655974848984) false = box13302_0_gram2_left := by decide +kernel

private def box13302_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_0_gram0_right 0 0 3 4 (104655974848984) true).map Grid.toRows)
private def box13302_0_gram2_right : Option (Grid 12) := box13302_0_gram2_rightRows.map Grid.ofRows
private theorem box13302_0_gram2_right_eq : splitChild? row13302Orientation.signs box13302_0_gram0_right 0 0 3 4 (104655974848984) true = box13302_0_gram2_right := by decide +kernel

private theorem box13302_0_gram3_run : box13302_0_gram2_left.bind (run row13302Orientation.signs 0 0x0) = box13302_0_gram2_left :=
  run_from_zero row13302Orientation.signs 0 box13302_0_gram2_left

private def box13302_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_0_gram2_left 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box13302_0_gram3_left : Option (Grid 12) := box13302_0_gram3_leftRows.map Grid.ofRows
private theorem box13302_0_gram3_left_eq : splitChild? row13302Orientation.signs box13302_0_gram2_left 0 0 3 10 (-61246738316794) false = box13302_0_gram3_left := by decide +kernel

private def box13302_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_0_gram2_left 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box13302_0_gram3_right : Option (Grid 12) := box13302_0_gram3_rightRows.map Grid.ofRows
private theorem box13302_0_gram3_right_eq : splitChild? row13302Orientation.signs box13302_0_gram2_left 0 0 3 10 (-61246738316794) true = box13302_0_gram3_right := by decide +kernel

private def box13302_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_0_gram3_left.bind (run row13302Orientation.signs 3 0x84a963a7a831))).map Grid.toRows)
private def box13302_0_gram4_run0 : Option (Grid 12) := box13302_0_gram4_run0Rows.map Grid.ofRows
private theorem box13302_0_gram4_run0_eq : (box13302_0_gram3_left.bind (run row13302Orientation.signs 3 0x84a963a7a831)) = box13302_0_gram4_run0 := by decide +kernel

private theorem box13302_0_gram4_run : box13302_0_gram3_left.bind (run row13302Orientation.signs 3 0x84a963a7a831) = box13302_0_gram4_run0 :=
  box13302_0_gram4_run0_eq

private def box13302_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_0_gram4_run0 0 0 3 4 (59132926461447) false).map Grid.toRows)
private def box13302_0_gram4_left : Option (Grid 12) := box13302_0_gram4_leftRows.map Grid.ofRows
private theorem box13302_0_gram4_left_eq : splitChild? row13302Orientation.signs box13302_0_gram4_run0 0 0 3 4 (59132926461447) false = box13302_0_gram4_left := by decide +kernel

private def box13302_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_0_gram4_run0 0 0 3 4 (59132926461447) true).map Grid.toRows)
private def box13302_0_gram4_right : Option (Grid 12) := box13302_0_gram4_rightRows.map Grid.ofRows
private theorem box13302_0_gram4_right_eq : splitChild? row13302Orientation.signs box13302_0_gram4_run0 0 0 3 4 (59132926461447) true = box13302_0_gram4_right := by decide +kernel

private def box13302_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_0_gram4_left.bind (run row13302Orientation.signs 9 0x806550626052608550626043638086404031))).map Grid.toRows)
private def box13302_0_gram5_run0 : Option (Grid 12) := box13302_0_gram5_run0Rows.map Grid.ofRows
private theorem box13302_0_gram5_run0_eq : (box13302_0_gram4_left.bind (run row13302Orientation.signs 9 0x806550626052608550626043638086404031)) = box13302_0_gram5_run0 := by decide +kernel

private theorem box13302_0_gram5_run : box13302_0_gram4_left.bind (run row13302Orientation.signs 9 0x806550626052608550626043638086404031) = box13302_0_gram5_run0 :=
  box13302_0_gram5_run0_eq

def box13302_0_gram5 : Tree 12 := .close 9 0x806550626052608550626043638086404031
private theorem box13302_0_gram5_checked : box13302_0_gram5.checkToFrom row13302Orientation.signs (fun _ => false) box13302_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box13302_0_gram5_run (by decide +kernel)

private def box13302_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_0_gram4_right.bind (run row13302Orientation.signs 8 0x6380864063408420421063a460844031))).map Grid.toRows)
private def box13302_0_gram6_run0 : Option (Grid 12) := box13302_0_gram6_run0Rows.map Grid.ofRows
private theorem box13302_0_gram6_run0_eq : (box13302_0_gram4_right.bind (run row13302Orientation.signs 8 0x6380864063408420421063a460844031)) = box13302_0_gram6_run0 := by decide +kernel

private theorem box13302_0_gram6_run : box13302_0_gram4_right.bind (run row13302Orientation.signs 8 0x6380864063408420421063a460844031) = box13302_0_gram6_run0 :=
  box13302_0_gram6_run0_eq

def box13302_0_gram6 : Tree 12 := .close 8 0x6380864063408420421063a460844031
private theorem box13302_0_gram6_checked : box13302_0_gram6.checkToFrom row13302Orientation.signs (fun _ => false) box13302_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box13302_0_gram6_run (by decide +kernel)

def box13302_0_gram4 : Tree 12 := .split 3 0x84a963a7a831 3 4 (59132926461447) box13302_0_gram5 box13302_0_gram6
private theorem box13302_0_gram4_checked : box13302_0_gram4.checkToFrom row13302Orientation.signs (fun _ => false) box13302_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box13302_0_gram4_run box13302_0_gram4_left_eq box13302_0_gram4_right_eq box13302_0_gram5_checked box13302_0_gram6_checked

private theorem box13302_0_gram7_run : box13302_0_gram3_right.bind (run row13302Orientation.signs 0 0x0) = box13302_0_gram3_right :=
  run_from_zero row13302Orientation.signs 0 box13302_0_gram3_right

private def box13302_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_0_gram3_right 0 0 3 4 (59132926461447) false).map Grid.toRows)
private def box13302_0_gram7_left : Option (Grid 12) := box13302_0_gram7_leftRows.map Grid.ofRows
private theorem box13302_0_gram7_left_eq : splitChild? row13302Orientation.signs box13302_0_gram3_right 0 0 3 4 (59132926461447) false = box13302_0_gram7_left := by decide +kernel

private def box13302_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_0_gram3_right 0 0 3 4 (59132926461447) true).map Grid.toRows)
private def box13302_0_gram7_right : Option (Grid 12) := box13302_0_gram7_rightRows.map Grid.ofRows
private theorem box13302_0_gram7_right_eq : splitChild? row13302Orientation.signs box13302_0_gram3_right 0 0 3 4 (59132926461447) true = box13302_0_gram7_right := by decide +kernel

private def box13302_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_0_gram7_left.bind (run row13302Orientation.signs 19 0x813232a1a2612130812061203210a26521a3a562605250a6a265a562a230a0318143a0414031))).map Grid.toRows)
private def box13302_0_gram8_run0 : Option (Grid 12) := box13302_0_gram8_run0Rows.map Grid.ofRows
private theorem box13302_0_gram8_run0_eq : (box13302_0_gram7_left.bind (run row13302Orientation.signs 19 0x813232a1a2612130812061203210a26521a3a562605250a6a265a562a230a0318143a0414031)) = box13302_0_gram8_run0 := by decide +kernel

private theorem box13302_0_gram8_run : box13302_0_gram7_left.bind (run row13302Orientation.signs 19 0x813232a1a2612130812061203210a26521a3a562605250a6a265a562a230a0318143a0414031) = box13302_0_gram8_run0 :=
  box13302_0_gram8_run0_eq

def box13302_0_gram8 : Tree 12 := .close 19 0x813232a1a2612130812061203210a26521a3a562605250a6a265a562a230a0318143a0414031
private theorem box13302_0_gram8_checked : box13302_0_gram8.checkToFrom row13302Orientation.signs (fun _ => false) box13302_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box13302_0_gram8_run (by decide +kernel)

private def box13302_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_0_gram7_right.bind (run row13302Orientation.signs 17 0x312032a821a8a265a8948143a562a231849032408420421090b4b064b04390414031))).map Grid.toRows)
private def box13302_0_gram9_run0 : Option (Grid 12) := box13302_0_gram9_run0Rows.map Grid.ofRows
private theorem box13302_0_gram9_run0_eq : (box13302_0_gram7_right.bind (run row13302Orientation.signs 17 0x312032a821a8a265a8948143a562a231849032408420421090b4b064b04390414031)) = box13302_0_gram9_run0 := by decide +kernel

private theorem box13302_0_gram9_run : box13302_0_gram7_right.bind (run row13302Orientation.signs 17 0x312032a821a8a265a8948143a562a231849032408420421090b4b064b04390414031) = box13302_0_gram9_run0 :=
  box13302_0_gram9_run0_eq

def box13302_0_gram9 : Tree 12 := .close 17 0x312032a821a8a265a8948143a562a231849032408420421090b4b064b04390414031
private theorem box13302_0_gram9_checked : box13302_0_gram9.checkToFrom row13302Orientation.signs (fun _ => false) box13302_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box13302_0_gram9_run (by decide +kernel)

def box13302_0_gram7 : Tree 12 := .split 0 0x0 3 4 (59132926461447) box13302_0_gram8 box13302_0_gram9
private theorem box13302_0_gram7_checked : box13302_0_gram7.checkToFrom row13302Orientation.signs (fun _ => false) box13302_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box13302_0_gram7_run box13302_0_gram7_left_eq box13302_0_gram7_right_eq box13302_0_gram8_checked box13302_0_gram9_checked

def box13302_0_gram3 : Tree 12 := .split 0 0x0 3 10 (-61246738316794) box13302_0_gram4 box13302_0_gram7
private theorem box13302_0_gram3_checked : box13302_0_gram3.checkToFrom row13302Orientation.signs (fun _ => false) box13302_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box13302_0_gram3_run box13302_0_gram3_left_eq box13302_0_gram3_right_eq box13302_0_gram4_checked box13302_0_gram7_checked

private def box13302_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_0_gram2_right.bind (run row13302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13302_0_gram10_run0 : Option (Grid 12) := box13302_0_gram10_run0Rows.map Grid.ofRows
private theorem box13302_0_gram10_run0_eq : (box13302_0_gram2_right.bind (run row13302Orientation.signs 1 0x3041)) = box13302_0_gram10_run0 := by decide +kernel

private theorem box13302_0_gram10_run : box13302_0_gram2_right.bind (run row13302Orientation.signs 1 0x3041) = box13302_0_gram10_run0 :=
  box13302_0_gram10_run0_eq

def box13302_0_gram10 : Tree 12 := .close 1 0x3041
private theorem box13302_0_gram10_checked : box13302_0_gram10.checkToFrom row13302Orientation.signs (fun _ => false) box13302_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box13302_0_gram10_run (by decide +kernel)

def box13302_0_gram2 : Tree 12 := .split 0 0x0 3 4 (104655974848984) box13302_0_gram3 box13302_0_gram10
private theorem box13302_0_gram2_checked : box13302_0_gram2.checkToFrom row13302Orientation.signs (fun _ => false) box13302_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box13302_0_gram2_run box13302_0_gram2_left_eq box13302_0_gram2_right_eq box13302_0_gram3_checked box13302_0_gram10_checked

def box13302_0_gram0 : Tree 12 := .split 15 0x605221303210506260522130321050626052213076b984a9428561a45062 3 10 (-108883598559678) box13302_0_gram1 box13302_0_gram2
private theorem box13302_0_gram0_checked : box13302_0_gram0.checkToFrom row13302Orientation.signs (fun _ => false) box13302_0_start = true :=
  Tree.checkToFrom_split_eq box13302_0_gram0_run box13302_0_gram0_left_eq box13302_0_gram0_right_eq box13302_0_gram1_checked box13302_0_gram2_checked

def box13302_0 : CoherenceTree 12 := .box box13302_0_gram0

theorem box13302_0_checked : box13302_0.withAngles row13302Pattern row13302Orientation.signs row13302Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13302Pattern) (s := row13302Orientation.signs) (cuts := row13302Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box13302_0_gram0)
    box13302_0_start_eq box13302_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
