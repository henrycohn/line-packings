module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (208959985835573, 209698857649439)))).map Grid.toRows)
private def box12717_14_start : Option (Grid 12) := box12717_14_startRows.map Grid.ofRows
private theorem box12717_14_start_eq : (some (angleStart row12717Pattern row12717Cuts (208959985835573, 209698857649439))) = box12717_14_start := by decide +kernel

private def box12717_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_14_start.bind (run row12717Orientation.signs 32 0x75a974a9539850988795a395ba94b3847084b493849395438143b0439043b4987498b398539875a48794b3849084a95487439543403174a953984398a954b493a9439843954353984398b3849384a354b4938493b083984395437498b398539843985394b3849843954343819031))).map Grid.toRows)
private def box12717_14_gram0_run0 : Option (Grid 12) := box12717_14_gram0_run0Rows.map Grid.ofRows
private theorem box12717_14_gram0_run0_eq : (box12717_14_start.bind (run row12717Orientation.signs 32 0x75a974a9539850988795a395ba94b3847084b493849395438143b0439043b4987498b398539875a48794b3849084a95487439543403174a953984398a954b493a9439843954353984398b3849384a354b4938493b083984395437498b398539843985394b3849843954343819031)) = box12717_14_gram0_run0 := by decide +kernel

private def box12717_14_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_14_gram0_run0.bind (run row12717Orientation.signs 23 0x75a974a9539850988795a395ba94b3847084b493849395438143b0439043b4987498b398539875a48794b3849084))).map Grid.toRows)
private def box12717_14_gram0_run32 : Option (Grid 12) := box12717_14_gram0_run32Rows.map Grid.ofRows
private theorem box12717_14_gram0_run32_eq : (box12717_14_gram0_run0.bind (run row12717Orientation.signs 23 0x75a974a9539850988795a395ba94b3847084b493849395438143b0439043b4987498b398539875a48794b3849084)) = box12717_14_gram0_run32 := by decide +kernel

private theorem box12717_14_gram0_run : box12717_14_start.bind (run row12717Orientation.signs 55 0x75a974a9539850988795a395ba94b3847084b493849395438143b0439043b4987498b398539875a48794b3849084a95487439543403174a953984398a954b493a9439843954353984398b3849384a354b4938493b083984395437498b398539843985394b3849843954343819031) = box12717_14_gram0_run32 :=
  run_from_eq row12717Orientation.signs 32 23 0x75a974a9539850988795a395ba94b3847084b493849395438143b0439043b4987498b398539875a48794b3849084a95487439543403174a953984398a954b493a9439843954353984398b3849384a354b4938493b083984395437498b398539843985394b3849843954343819031 box12717_14_gram0_run0_eq (box12717_14_gram0_run32_eq)

private def box12717_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_14_gram0_run32 0 0 3 10 (-151275737520620) false).map Grid.toRows)
private def box12717_14_gram0_left : Option (Grid 12) := box12717_14_gram0_leftRows.map Grid.ofRows
private theorem box12717_14_gram0_left_eq : splitChild? row12717Orientation.signs box12717_14_gram0_run32 0 0 3 10 (-151275737520620) false = box12717_14_gram0_left := by decide +kernel

private def box12717_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_14_gram0_run32 0 0 3 10 (-151275737520620) true).map Grid.toRows)
private def box12717_14_gram0_right : Option (Grid 12) := box12717_14_gram0_rightRows.map Grid.ofRows
private theorem box12717_14_gram0_right_eq : splitChild? row12717Orientation.signs box12717_14_gram0_run32 0 0 3 10 (-151275737520620) true = box12717_14_gram0_right := by decide +kernel

private def box12717_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_14_gram0_left.bind (run row12717Orientation.signs 2 0x7084a054))).map Grid.toRows)
private def box12717_14_gram1_run0 : Option (Grid 12) := box12717_14_gram1_run0Rows.map Grid.ofRows
private theorem box12717_14_gram1_run0_eq : (box12717_14_gram0_left.bind (run row12717Orientation.signs 2 0x7084a054)) = box12717_14_gram1_run0 := by decide +kernel

private theorem box12717_14_gram1_run : box12717_14_gram0_left.bind (run row12717Orientation.signs 2 0x7084a054) = box12717_14_gram1_run0 :=
  box12717_14_gram1_run0_eq

private def box12717_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_14_gram1_run0 0 0 3 10 (-172922069905688) false).map Grid.toRows)
private def box12717_14_gram1_left : Option (Grid 12) := box12717_14_gram1_leftRows.map Grid.ofRows
private theorem box12717_14_gram1_left_eq : splitChild? row12717Orientation.signs box12717_14_gram1_run0 0 0 3 10 (-172922069905688) false = box12717_14_gram1_left := by decide +kernel

private def box12717_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_14_gram1_run0 0 0 3 10 (-172922069905688) true).map Grid.toRows)
private def box12717_14_gram1_right : Option (Grid 12) := box12717_14_gram1_rightRows.map Grid.ofRows
private theorem box12717_14_gram1_right_eq : splitChild? row12717Orientation.signs box12717_14_gram1_run0 0 0 3 10 (-172922069905688) true = box12717_14_gram1_right := by decide +kernel

private def box12717_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_14_gram1_left.bind (run row12717Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12717_14_gram2_run0 : Option (Grid 12) := box12717_14_gram2_run0Rows.map Grid.ofRows
private theorem box12717_14_gram2_run0_eq : (box12717_14_gram1_left.bind (run row12717Orientation.signs 1 0xa031)) = box12717_14_gram2_run0 := by decide +kernel

private theorem box12717_14_gram2_run : box12717_14_gram1_left.bind (run row12717Orientation.signs 1 0xa031) = box12717_14_gram2_run0 :=
  box12717_14_gram2_run0_eq

def box12717_14_gram2 : Tree 12 := .close 1 0xa031
private theorem box12717_14_gram2_checked : box12717_14_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box12717_14_gram2_run (by decide +kernel)

private def box12717_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_14_gram1_right.bind (run row12717Orientation.signs 22 0x643064b963a7604396a163a1a671647161a0612021a660a1612064b961a796b37183914360a221a087a3a073))).map Grid.toRows)
private def box12717_14_gram3_run0 : Option (Grid 12) := box12717_14_gram3_run0Rows.map Grid.ofRows
private theorem box12717_14_gram3_run0_eq : (box12717_14_gram1_right.bind (run row12717Orientation.signs 22 0x643064b963a7604396a163a1a671647161a0612021a660a1612064b961a796b37183914360a221a087a3a073)) = box12717_14_gram3_run0 := by decide +kernel

private theorem box12717_14_gram3_run : box12717_14_gram1_right.bind (run row12717Orientation.signs 22 0x643064b963a7604396a163a1a671647161a0612021a660a1612064b961a796b37183914360a221a087a3a073) = box12717_14_gram3_run0 :=
  box12717_14_gram3_run0_eq

def box12717_14_gram3 : Tree 12 := .close 22 0x643064b963a7604396a163a1a671647161a0612021a660a1612064b961a796b37183914360a221a087a3a073
private theorem box12717_14_gram3_checked : box12717_14_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box12717_14_gram3_run (by decide +kernel)

def box12717_14_gram1 : Tree 12 := .split 2 0x7084a054 3 10 (-172922069905688) box12717_14_gram2 box12717_14_gram3
private theorem box12717_14_gram1_checked : box12717_14_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_14_gram1_run box12717_14_gram1_left_eq box12717_14_gram1_right_eq box12717_14_gram2_checked box12717_14_gram3_checked

private def box12717_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_14_gram0_right.bind (run row12717Orientation.signs 32 0x653161a0634064b965975194a0545173a0734063604360a296a1647161a0613060ba64b963b9b498509893a761a7b076a39596b3b79384937183a07360739143904360a293a763a78795a3957084a054a0735073))).map Grid.toRows)
private def box12717_14_gram4_run0 : Option (Grid 12) := box12717_14_gram4_run0Rows.map Grid.ofRows
private theorem box12717_14_gram4_run0_eq : (box12717_14_gram0_right.bind (run row12717Orientation.signs 32 0x653161a0634064b965975194a0545173a0734063604360a296a1647161a0613060ba64b963b9b498509893a761a7b076a39596b3b79384937183a07360739143904360a293a763a78795a3957084a054a0735073)) = box12717_14_gram4_run0 := by decide +kernel

private def box12717_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_14_gram4_run0.bind (run row12717Orientation.signs 10 0x653161a0634064b965975194a0545173a0734063))).map Grid.toRows)
private def box12717_14_gram4_run32 : Option (Grid 12) := box12717_14_gram4_run32Rows.map Grid.ofRows
private theorem box12717_14_gram4_run32_eq : (box12717_14_gram4_run0.bind (run row12717Orientation.signs 10 0x653161a0634064b965975194a0545173a0734063)) = box12717_14_gram4_run32 := by decide +kernel

private theorem box12717_14_gram4_run : box12717_14_gram0_right.bind (run row12717Orientation.signs 42 0x653161a0634064b965975194a0545173a0734063604360a296a1647161a0613060ba64b963b9b498509893a761a7b076a39596b3b79384937183a07360739143904360a293a763a78795a3957084a054a0735073) = box12717_14_gram4_run32 :=
  run_from_eq row12717Orientation.signs 32 10 0x653161a0634064b965975194a0545173a0734063604360a296a1647161a0613060ba64b963b9b498509893a761a7b076a39596b3b79384937183a07360739143904360a293a763a78795a3957084a054a0735073 box12717_14_gram4_run0_eq (box12717_14_gram4_run32_eq)

def box12717_14_gram4 : Tree 12 := .close 42 0x653161a0634064b965975194a0545173a0734063604360a296a1647161a0613060ba64b963b9b498509893a761a7b076a39596b3b79384937183a07360739143904360a293a763a78795a3957084a054a0735073
private theorem box12717_14_gram4_checked : box12717_14_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box12717_14_gram4_run (by decide +kernel)

def box12717_14_gram0 : Tree 12 := .split 55 0x75a974a9539850988795a395ba94b3847084b493849395438143b0439043b4987498b398539875a48794b3849084a95487439543403174a953984398a954b493a9439843954353984398b3849384a354b4938493b083984395437498b398539843985394b3849843954343819031 3 10 (-151275737520620) box12717_14_gram1 box12717_14_gram4
private theorem box12717_14_gram0_checked : box12717_14_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_14_start = true :=
  Tree.checkToFrom_split_eq box12717_14_gram0_run box12717_14_gram0_left_eq box12717_14_gram0_right_eq box12717_14_gram1_checked box12717_14_gram4_checked

def box12717_14 : CoherenceTree 12 := .box box12717_14_gram0

theorem box12717_14_checked : box12717_14.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (208959985835573, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209698857649439)) (t := box12717_14_gram0)
    box12717_14_start_eq box12717_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
