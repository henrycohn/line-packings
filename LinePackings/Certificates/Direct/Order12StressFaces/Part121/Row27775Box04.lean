module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27775Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27775 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27775_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27775Pattern row27775Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27775_4_start : Option (Grid 12) := box27775_4_startRows.map Grid.ofRows
private theorem box27775_4_start_eq : (some (angleStart row27775Pattern row27775Cuts (206743370393976, 207112806300908))) = box27775_4_start := by decide +kernel

private def box27775_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_4_start.bind (run row27775Orientation.signs 6 0xb05173a8a395b18487a14381))).map Grid.toRows)
private def box27775_4_gram0_run0 : Option (Grid 12) := box27775_4_gram0_run0Rows.map Grid.ofRows
private theorem box27775_4_gram0_run0_eq : (box27775_4_start.bind (run row27775Orientation.signs 6 0xb05173a8a395b18487a14381)) = box27775_4_gram0_run0 := by decide +kernel

private theorem box27775_4_gram0_run : box27775_4_start.bind (run row27775Orientation.signs 6 0xb05173a8a395b18487a14381) = box27775_4_gram0_run0 :=
  box27775_4_gram0_run0_eq

private def box27775_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_4_gram0_run0 0 0 3 4 (129366020148848) false).map Grid.toRows)
private def box27775_4_gram0_left : Option (Grid 12) := box27775_4_gram0_leftRows.map Grid.ofRows
private theorem box27775_4_gram0_left_eq : splitChild? row27775Orientation.signs box27775_4_gram0_run0 0 0 3 4 (129366020148848) false = box27775_4_gram0_left := by decide +kernel

private def box27775_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_4_gram0_run0 0 0 3 4 (129366020148848) true).map Grid.toRows)
private def box27775_4_gram0_right : Option (Grid 12) := box27775_4_gram0_rightRows.map Grid.ofRows
private theorem box27775_4_gram0_right_eq : splitChild? row27775Orientation.signs box27775_4_gram0_run0 0 0 3 4 (129366020148848) true = box27775_4_gram0_right := by decide +kernel

private def box27775_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_4_gram0_left.bind (run row27775Orientation.signs 8 0x84904081849040818490408164b38043))).map Grid.toRows)
private def box27775_4_gram1_run0 : Option (Grid 12) := box27775_4_gram1_run0Rows.map Grid.ofRows
private theorem box27775_4_gram1_run0_eq : (box27775_4_gram0_left.bind (run row27775Orientation.signs 8 0x84904081849040818490408164b38043)) = box27775_4_gram1_run0 := by decide +kernel

private theorem box27775_4_gram1_run : box27775_4_gram0_left.bind (run row27775Orientation.signs 8 0x84904081849040818490408164b38043) = box27775_4_gram1_run0 :=
  box27775_4_gram1_run0_eq

private def box27775_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_4_gram1_run0 0 0 3 4 (90492627072818) false).map Grid.toRows)
private def box27775_4_gram1_left : Option (Grid 12) := box27775_4_gram1_leftRows.map Grid.ofRows
private theorem box27775_4_gram1_left_eq : splitChild? row27775Orientation.signs box27775_4_gram1_run0 0 0 3 4 (90492627072818) false = box27775_4_gram1_left := by decide +kernel

private def box27775_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_4_gram1_run0 0 0 3 4 (90492627072818) true).map Grid.toRows)
private def box27775_4_gram1_right : Option (Grid 12) := box27775_4_gram1_rightRows.map Grid.ofRows
private theorem box27775_4_gram1_right_eq : splitChild? row27775Orientation.signs box27775_4_gram1_run0 0 0 3 4 (90492627072818) true = box27775_4_gram1_right := by decide +kernel

private def box27775_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_4_gram1_left.bind (run row27775Orientation.signs 26 0x7680762060947084645380436072706287a17681438170814081849060986194718465b364b38193b45386439143904380435341))).map Grid.toRows)
private def box27775_4_gram2_run0 : Option (Grid 12) := box27775_4_gram2_run0Rows.map Grid.ofRows
private theorem box27775_4_gram2_run0_eq : (box27775_4_gram1_left.bind (run row27775Orientation.signs 26 0x7680762060947084645380436072706287a17681438170814081849060986194718465b364b38193b45386439143904380435341)) = box27775_4_gram2_run0 := by decide +kernel

private theorem box27775_4_gram2_run : box27775_4_gram1_left.bind (run row27775Orientation.signs 26 0x7680762060947084645380436072706287a17681438170814081849060986194718465b364b38193b45386439143904380435341) = box27775_4_gram2_run0 :=
  box27775_4_gram2_run0_eq

def box27775_4_gram2 : Tree 12 := .close 26 0x7680762060947084645380436072706287a17681438170814081849060986194718465b364b38193b45386439143904380435341
private theorem box27775_4_gram2_checked : box27775_4_gram2.checkToFrom row27775Orientation.signs (fun _ => false) box27775_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box27775_4_gram2_run (by decide +kernel)

private def box27775_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_4_gram1_right.bind (run row27775Orientation.signs 24 0x40966072706276a1a695619460947184708465b3645387a1a6b56395ba85b38465b3859384938193b453914353414031))).map Grid.toRows)
private def box27775_4_gram3_run0 : Option (Grid 12) := box27775_4_gram3_run0Rows.map Grid.ofRows
private theorem box27775_4_gram3_run0_eq : (box27775_4_gram1_right.bind (run row27775Orientation.signs 24 0x40966072706276a1a695619460947184708465b3645387a1a6b56395ba85b38465b3859384938193b453914353414031)) = box27775_4_gram3_run0 := by decide +kernel

private theorem box27775_4_gram3_run : box27775_4_gram1_right.bind (run row27775Orientation.signs 24 0x40966072706276a1a695619460947184708465b3645387a1a6b56395ba85b38465b3859384938193b453914353414031) = box27775_4_gram3_run0 :=
  box27775_4_gram3_run0_eq

def box27775_4_gram3 : Tree 12 := .close 24 0x40966072706276a1a695619460947184708465b3645387a1a6b56395ba85b38465b3859384938193b453914353414031
private theorem box27775_4_gram3_checked : box27775_4_gram3.checkToFrom row27775Orientation.signs (fun _ => false) box27775_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box27775_4_gram3_run (by decide +kernel)

def box27775_4_gram1 : Tree 12 := .split 8 0x84904081849040818490408164b38043 3 4 (90492627072818) box27775_4_gram2 box27775_4_gram3
private theorem box27775_4_gram1_checked : box27775_4_gram1.checkToFrom row27775Orientation.signs (fun _ => false) box27775_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box27775_4_gram1_run box27775_4_gram1_left_eq box27775_4_gram1_right_eq box27775_4_gram2_checked box27775_4_gram3_checked

private theorem box27775_4_gram4_run : box27775_4_gram0_right.bind (run row27775Orientation.signs 0 0x0) = box27775_4_gram0_right :=
  run_from_zero row27775Orientation.signs 0 box27775_4_gram0_right

private def box27775_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_4_gram0_right 0 0 3 4 (168239413224878) false).map Grid.toRows)
private def box27775_4_gram4_left : Option (Grid 12) := box27775_4_gram4_leftRows.map Grid.ofRows
private theorem box27775_4_gram4_left_eq : splitChild? row27775Orientation.signs box27775_4_gram0_right 0 0 3 4 (168239413224878) false = box27775_4_gram4_left := by decide +kernel

private def box27775_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27775Orientation.signs box27775_4_gram0_right 0 0 3 4 (168239413224878) true).map Grid.toRows)
private def box27775_4_gram4_right : Option (Grid 12) := box27775_4_gram4_rightRows.map Grid.ofRows
private theorem box27775_4_gram4_right_eq : splitChild? row27775Orientation.signs box27775_4_gram0_right 0 0 3 4 (168239413224878) true = box27775_4_gram4_right := by decide +kernel

private def box27775_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_4_gram4_left.bind (run row27775Orientation.signs 32 0x84908410408790657084807450636072706287a176a1a69561947184708464536153605387a1a6b5ba85718465b38593849381939153914380435043534150414031))).map Grid.toRows)
private def box27775_4_gram5_run0 : Option (Grid 12) := box27775_4_gram5_run0Rows.map Grid.ofRows
private theorem box27775_4_gram5_run0_eq : (box27775_4_gram4_left.bind (run row27775Orientation.signs 32 0x84908410408790657084807450636072706287a176a1a69561947184708464536153605387a1a6b5ba85718465b38593849381939153914380435043534150414031)) = box27775_4_gram5_run0 := by decide +kernel

private def box27775_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_4_gram5_run0.bind (run row27775Orientation.signs 1 0x8490))).map Grid.toRows)
private def box27775_4_gram5_run32 : Option (Grid 12) := box27775_4_gram5_run32Rows.map Grid.ofRows
private theorem box27775_4_gram5_run32_eq : (box27775_4_gram5_run0.bind (run row27775Orientation.signs 1 0x8490)) = box27775_4_gram5_run32 := by decide +kernel

private theorem box27775_4_gram5_run : box27775_4_gram4_left.bind (run row27775Orientation.signs 33 0x84908410408790657084807450636072706287a176a1a69561947184708464536153605387a1a6b5ba85718465b38593849381939153914380435043534150414031) = box27775_4_gram5_run32 :=
  run_from_eq row27775Orientation.signs 32 1 0x84908410408790657084807450636072706287a176a1a69561947184708464536153605387a1a6b5ba85718465b38593849381939153914380435043534150414031 box27775_4_gram5_run0_eq (box27775_4_gram5_run32_eq)

def box27775_4_gram5 : Tree 12 := .close 33 0x84908410408790657084807450636072706287a176a1a69561947184708464536153605387a1a6b5ba85718465b38593849381939153914380435043534150414031
private theorem box27775_4_gram5_checked : box27775_4_gram5.checkToFrom row27775Orientation.signs (fun _ => false) box27775_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box27775_4_gram5_run (by decide +kernel)

private def box27775_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_4_gram4_right.bind (run row27775Orientation.signs 32 0x762076a5a6956095705465b375637062a6717620b398a6b5a6956395a195619560957094b953915390536072706297a1b950615095409140705476536153b0539053605350317584b08465b385938493914350437341534180414031))).map Grid.toRows)
private def box27775_4_gram6_run0 : Option (Grid 12) := box27775_4_gram6_run0Rows.map Grid.ofRows
private theorem box27775_4_gram6_run0_eq : (box27775_4_gram4_right.bind (run row27775Orientation.signs 32 0x762076a5a6956095705465b375637062a6717620b398a6b5a6956395a195619560957094b953915390536072706297a1b950615095409140705476536153b0539053605350317584b08465b385938493914350437341534180414031)) = box27775_4_gram6_run0 := by decide +kernel

private def box27775_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27775_4_gram6_run0.bind (run row27775Orientation.signs 14 0x762076a5a6956095705465b375637062a6717620b398a6b5a6956395))).map Grid.toRows)
private def box27775_4_gram6_run32 : Option (Grid 12) := box27775_4_gram6_run32Rows.map Grid.ofRows
private theorem box27775_4_gram6_run32_eq : (box27775_4_gram6_run0.bind (run row27775Orientation.signs 14 0x762076a5a6956095705465b375637062a6717620b398a6b5a6956395)) = box27775_4_gram6_run32 := by decide +kernel

private theorem box27775_4_gram6_run : box27775_4_gram4_right.bind (run row27775Orientation.signs 46 0x762076a5a6956095705465b375637062a6717620b398a6b5a6956395a195619560957094b953915390536072706297a1b950615095409140705476536153b0539053605350317584b08465b385938493914350437341534180414031) = box27775_4_gram6_run32 :=
  run_from_eq row27775Orientation.signs 32 14 0x762076a5a6956095705465b375637062a6717620b398a6b5a6956395a195619560957094b953915390536072706297a1b950615095409140705476536153b0539053605350317584b08465b385938493914350437341534180414031 box27775_4_gram6_run0_eq (box27775_4_gram6_run32_eq)

def box27775_4_gram6 : Tree 12 := .close 46 0x762076a5a6956095705465b375637062a6717620b398a6b5a6956395a195619560957094b953915390536072706297a1b950615095409140705476536153b0539053605350317584b08465b385938493914350437341534180414031
private theorem box27775_4_gram6_checked : box27775_4_gram6.checkToFrom row27775Orientation.signs (fun _ => false) box27775_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box27775_4_gram6_run (by decide +kernel)

def box27775_4_gram4 : Tree 12 := .split 0 0x0 3 4 (168239413224878) box27775_4_gram5 box27775_4_gram6
private theorem box27775_4_gram4_checked : box27775_4_gram4.checkToFrom row27775Orientation.signs (fun _ => false) box27775_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27775_4_gram4_run box27775_4_gram4_left_eq box27775_4_gram4_right_eq box27775_4_gram5_checked box27775_4_gram6_checked

def box27775_4_gram0 : Tree 12 := .split 6 0xb05173a8a395b18487a14381 3 4 (129366020148848) box27775_4_gram1 box27775_4_gram4
private theorem box27775_4_gram0_checked : box27775_4_gram0.checkToFrom row27775Orientation.signs (fun _ => false) box27775_4_start = true :=
  Tree.checkToFrom_split_eq box27775_4_gram0_run box27775_4_gram0_left_eq box27775_4_gram0_right_eq box27775_4_gram1_checked box27775_4_gram4_checked

def box27775_4 : CoherenceTree 12 := .box box27775_4_gram0

theorem box27775_4_checked : box27775_4.withAngles row27775Pattern row27775Orientation.signs row27775Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27775Pattern) (s := row27775Orientation.signs) (cuts := row27775Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27775_4_gram0)
    box27775_4_start_eq box27775_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
