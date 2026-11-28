module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box15.Bounds

/-! # Gram checks for row 5498 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5498_15_gram2_run : box5498_15_gram1_left.bind (run row5498Orientation.signs 0 0x0) = box5498_15_gram1_left :=
  run_from_zero row5498Orientation.signs 0 box5498_15_gram1_left

private def box5498_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram1_left 0 0 2 8 (-164743236225480) false).map Grid.toRows)
private def box5498_15_gram2_left : Option (Grid 12) := box5498_15_gram2_leftRows.map Grid.ofRows
private theorem box5498_15_gram2_left_eq : splitChild? row5498Orientation.signs box5498_15_gram1_left 0 0 2 8 (-164743236225480) false = box5498_15_gram2_left := by decide +kernel

private def box5498_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram1_left 0 0 2 8 (-164743236225480) true).map Grid.toRows)
private def box5498_15_gram2_right : Option (Grid 12) := box5498_15_gram2_rightRows.map Grid.ofRows
private theorem box5498_15_gram2_right_eq : splitChild? row5498Orientation.signs box5498_15_gram1_left 0 0 2 8 (-164743236225480) true = box5498_15_gram2_right := by decide +kernel

private theorem box5498_15_gram3_run : box5498_15_gram2_left.bind (run row5498Orientation.signs 0 0x0) = box5498_15_gram2_left :=
  run_from_zero row5498Orientation.signs 0 box5498_15_gram2_left

private def box5498_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram2_left 0 0 3 8 (72610256770087) false).map Grid.toRows)
private def box5498_15_gram3_left : Option (Grid 12) := box5498_15_gram3_leftRows.map Grid.ofRows
private theorem box5498_15_gram3_left_eq : splitChild? row5498Orientation.signs box5498_15_gram2_left 0 0 3 8 (72610256770087) false = box5498_15_gram3_left := by decide +kernel

private def box5498_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram2_left 0 0 3 8 (72610256770087) true).map Grid.toRows)
private def box5498_15_gram3_right : Option (Grid 12) := box5498_15_gram3_rightRows.map Grid.ofRows
private theorem box5498_15_gram3_right_eq : splitChild? row5498Orientation.signs box5498_15_gram2_left 0 0 3 8 (72610256770087) true = box5498_15_gram3_right := by decide +kernel

private def box5498_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram3_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_15_gram4_run0 : Option (Grid 12) := box5498_15_gram4_run0Rows.map Grid.ofRows
private theorem box5498_15_gram4_run0_eq : (box5498_15_gram3_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_15_gram4_run0 := by decide +kernel

private theorem box5498_15_gram4_run : box5498_15_gram3_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_15_gram4_run0 :=
  box5498_15_gram4_run0_eq

private def box5498_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram4_run0 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5498_15_gram4_left : Option (Grid 12) := box5498_15_gram4_leftRows.map Grid.ofRows
private theorem box5498_15_gram4_left_eq : splitChild? row5498Orientation.signs box5498_15_gram4_run0 0 0 2 3 (88202709844687) false = box5498_15_gram4_left := by decide +kernel

private def box5498_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram4_run0 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5498_15_gram4_right : Option (Grid 12) := box5498_15_gram4_rightRows.map Grid.ofRows
private theorem box5498_15_gram4_right_eq : splitChild? row5498Orientation.signs box5498_15_gram4_run0 0 0 2 3 (88202709844687) true = box5498_15_gram4_right := by decide +kernel

private def box5498_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram4_left.bind (run row5498Orientation.signs 6 0x613060323261613021306032))).map Grid.toRows)
private def box5498_15_gram5_run0 : Option (Grid 12) := box5498_15_gram5_run0Rows.map Grid.ofRows
private theorem box5498_15_gram5_run0_eq : (box5498_15_gram4_left.bind (run row5498Orientation.signs 6 0x613060323261613021306032)) = box5498_15_gram5_run0 := by decide +kernel

private theorem box5498_15_gram5_run : box5498_15_gram4_left.bind (run row5498Orientation.signs 6 0x613060323261613021306032) = box5498_15_gram5_run0 :=
  box5498_15_gram5_run0_eq

private def box5498_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram5_run0 0 0 2 8 (-187221046937460) false).map Grid.toRows)
private def box5498_15_gram5_left : Option (Grid 12) := box5498_15_gram5_leftRows.map Grid.ofRows
private theorem box5498_15_gram5_left_eq : splitChild? row5498Orientation.signs box5498_15_gram5_run0 0 0 2 8 (-187221046937460) false = box5498_15_gram5_left := by decide +kernel

private def box5498_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram5_run0 0 0 2 8 (-187221046937460) true).map Grid.toRows)
private def box5498_15_gram5_right : Option (Grid 12) := box5498_15_gram5_rightRows.map Grid.ofRows
private theorem box5498_15_gram5_right_eq : splitChild? row5498Orientation.signs box5498_15_gram5_run0 0 0 2 8 (-187221046937460) true = box5498_15_gram5_right := by decide +kernel

private def box5498_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652))).map Grid.toRows)
private def box5498_15_gram6_run0 : Option (Grid 12) := box5498_15_gram6_run0Rows.map Grid.ofRows
private theorem box5498_15_gram6_run0_eq : (box5498_15_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652)) = box5498_15_gram6_run0 := by decide +kernel

private theorem box5498_15_gram6_run : box5498_15_gram5_left.bind (run row5498Orientation.signs 3 0x536265828652) = box5498_15_gram6_run0 :=
  box5498_15_gram6_run0_eq

private def box5498_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram6_run0 0 0 3 8 (51243314361844) false).map Grid.toRows)
private def box5498_15_gram6_left : Option (Grid 12) := box5498_15_gram6_leftRows.map Grid.ofRows
private theorem box5498_15_gram6_left_eq : splitChild? row5498Orientation.signs box5498_15_gram6_run0 0 0 3 8 (51243314361844) false = box5498_15_gram6_left := by decide +kernel

private def box5498_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram6_run0 0 0 3 8 (51243314361844) true).map Grid.toRows)
private def box5498_15_gram6_right : Option (Grid 12) := box5498_15_gram6_rightRows.map Grid.ofRows
private theorem box5498_15_gram6_right_eq : splitChild? row5498Orientation.signs box5498_15_gram6_run0 0 0 3 8 (51243314361844) true = box5498_15_gram6_right := by decide +kernel

private def box5498_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram6_left.bind (run row5498Orientation.signs 6 0x728575835387718353828132))).map Grid.toRows)
private def box5498_15_gram7_run0 : Option (Grid 12) := box5498_15_gram7_run0Rows.map Grid.ofRows
private theorem box5498_15_gram7_run0_eq : (box5498_15_gram6_left.bind (run row5498Orientation.signs 6 0x728575835387718353828132)) = box5498_15_gram7_run0 := by decide +kernel

private theorem box5498_15_gram7_run : box5498_15_gram6_left.bind (run row5498Orientation.signs 6 0x728575835387718353828132) = box5498_15_gram7_run0 :=
  box5498_15_gram7_run0_eq

private def box5498_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram7_run0 0 0 2 3 (73048676676497) false).map Grid.toRows)
private def box5498_15_gram7_left : Option (Grid 12) := box5498_15_gram7_leftRows.map Grid.ofRows
private theorem box5498_15_gram7_left_eq : splitChild? row5498Orientation.signs box5498_15_gram7_run0 0 0 2 3 (73048676676497) false = box5498_15_gram7_left := by decide +kernel

private def box5498_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram7_run0 0 0 2 3 (73048676676497) true).map Grid.toRows)
private def box5498_15_gram7_right : Option (Grid 12) := box5498_15_gram7_rightRows.map Grid.ofRows
private theorem box5498_15_gram7_right_eq : splitChild? row5498Orientation.signs box5498_15_gram7_run0 0 0 2 3 (73048676676497) true = box5498_15_gram7_right := by decide +kernel

private def box5498_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram7_left.bind (run row5498Orientation.signs 4 0x2173216332612130))).map Grid.toRows)
private def box5498_15_gram8_run0 : Option (Grid 12) := box5498_15_gram8_run0Rows.map Grid.ofRows
private theorem box5498_15_gram8_run0_eq : (box5498_15_gram7_left.bind (run row5498Orientation.signs 4 0x2173216332612130)) = box5498_15_gram8_run0 := by decide +kernel

private theorem box5498_15_gram8_run : box5498_15_gram7_left.bind (run row5498Orientation.signs 4 0x2173216332612130) = box5498_15_gram8_run0 :=
  box5498_15_gram8_run0_eq

def box5498_15_gram8 : Tree 12 := .close 4 0x2173216332612130
private theorem box5498_15_gram8_checked : box5498_15_gram8.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram8_run (by decide +kernel)

private def box5498_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram7_right.bind (run row5498Orientation.signs 7 0x7132728575827231718381322130))).map Grid.toRows)
private def box5498_15_gram9_run0 : Option (Grid 12) := box5498_15_gram9_run0Rows.map Grid.ofRows
private theorem box5498_15_gram9_run0_eq : (box5498_15_gram7_right.bind (run row5498Orientation.signs 7 0x7132728575827231718381322130)) = box5498_15_gram9_run0 := by decide +kernel

private theorem box5498_15_gram9_run : box5498_15_gram7_right.bind (run row5498Orientation.signs 7 0x7132728575827231718381322130) = box5498_15_gram9_run0 :=
  box5498_15_gram9_run0_eq

def box5498_15_gram9 : Tree 12 := .close 7 0x7132728575827231718381322130
private theorem box5498_15_gram9_checked : box5498_15_gram9.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram9_run (by decide +kernel)

def box5498_15_gram7 : Tree 12 := .split 6 0x728575835387718353828132 2 3 (73048676676497) box5498_15_gram8 box5498_15_gram9
private theorem box5498_15_gram7_checked : box5498_15_gram7.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram7_run box5498_15_gram7_left_eq box5498_15_gram7_right_eq box5498_15_gram8_checked box5498_15_gram9_checked

private def box5498_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram6_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_15_gram10_run0 : Option (Grid 12) := box5498_15_gram10_run0Rows.map Grid.ofRows
private theorem box5498_15_gram10_run0_eq : (box5498_15_gram6_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_15_gram10_run0 := by decide +kernel

private theorem box5498_15_gram10_run : box5498_15_gram6_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_15_gram10_run0 :=
  box5498_15_gram10_run0_eq

def box5498_15_gram10 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_15_gram10_checked : box5498_15_gram10.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram10_run (by decide +kernel)

def box5498_15_gram6 : Tree 12 := .split 3 0x536265828652 3 8 (51243314361844) box5498_15_gram7 box5498_15_gram10
private theorem box5498_15_gram6_checked : box5498_15_gram6.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram6_run box5498_15_gram6_left_eq box5498_15_gram6_right_eq box5498_15_gram7_checked box5498_15_gram10_checked

private def box5498_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram5_right.bind (run row5498Orientation.signs 2 0x53626582))).map Grid.toRows)
private def box5498_15_gram11_run0 : Option (Grid 12) := box5498_15_gram11_run0Rows.map Grid.ofRows
private theorem box5498_15_gram11_run0_eq : (box5498_15_gram5_right.bind (run row5498Orientation.signs 2 0x53626582)) = box5498_15_gram11_run0 := by decide +kernel

private theorem box5498_15_gram11_run : box5498_15_gram5_right.bind (run row5498Orientation.signs 2 0x53626582) = box5498_15_gram11_run0 :=
  box5498_15_gram11_run0_eq

private def box5498_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram11_run0 0 0 3 8 (51243314361844) false).map Grid.toRows)
private def box5498_15_gram11_left : Option (Grid 12) := box5498_15_gram11_leftRows.map Grid.ofRows
private theorem box5498_15_gram11_left_eq : splitChild? row5498Orientation.signs box5498_15_gram11_run0 0 0 3 8 (51243314361844) false = box5498_15_gram11_left := by decide +kernel

private def box5498_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram11_run0 0 0 3 8 (51243314361844) true).map Grid.toRows)
private def box5498_15_gram11_right : Option (Grid 12) := box5498_15_gram11_rightRows.map Grid.ofRows
private theorem box5498_15_gram11_right_eq : splitChild? row5498Orientation.signs box5498_15_gram11_run0 0 0 3 8 (51243314361844) true = box5498_15_gram11_right := by decide +kernel

private def box5498_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram11_left.bind (run row5498Orientation.signs 8 0x713272312130728532857583718353828132))).map Grid.toRows)
private def box5498_15_gram12_run0 : Option (Grid 12) := box5498_15_gram12_run0Rows.map Grid.ofRows
private theorem box5498_15_gram12_run0_eq : (box5498_15_gram11_left.bind (run row5498Orientation.signs 8 0x713272312130728532857583718353828132)) = box5498_15_gram12_run0 := by decide +kernel

private def box5498_15_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram12_run0.bind (run row5498Orientation.signs 1 0x7132))).map Grid.toRows)
private def box5498_15_gram12_run8 : Option (Grid 12) := box5498_15_gram12_run8Rows.map Grid.ofRows
private theorem box5498_15_gram12_run8_eq : (box5498_15_gram12_run0.bind (run row5498Orientation.signs 1 0x7132)) = box5498_15_gram12_run8 := by decide +kernel

private theorem box5498_15_gram12_run : box5498_15_gram11_left.bind (run row5498Orientation.signs 9 0x713272312130728532857583718353828132) = box5498_15_gram12_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x713272312130728532857583718353828132 box5498_15_gram12_run0_eq (box5498_15_gram12_run8_eq)

def box5498_15_gram12 : Tree 12 := .close 9 0x713272312130728532857583718353828132
private theorem box5498_15_gram12_checked : box5498_15_gram12.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram12_run (by decide +kernel)

private def box5498_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram11_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_15_gram13_run0 : Option (Grid 12) := box5498_15_gram13_run0Rows.map Grid.ofRows
private theorem box5498_15_gram13_run0_eq : (box5498_15_gram11_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_15_gram13_run0 := by decide +kernel

private theorem box5498_15_gram13_run : box5498_15_gram11_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_15_gram13_run0 :=
  box5498_15_gram13_run0_eq

def box5498_15_gram13 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_15_gram13_checked : box5498_15_gram13.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram13_run (by decide +kernel)

def box5498_15_gram11 : Tree 12 := .split 2 0x53626582 3 8 (51243314361844) box5498_15_gram12 box5498_15_gram13
private theorem box5498_15_gram11_checked : box5498_15_gram11.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram11_run box5498_15_gram11_left_eq box5498_15_gram11_right_eq box5498_15_gram12_checked box5498_15_gram13_checked

def box5498_15_gram5 : Tree 12 := .split 6 0x613060323261613021306032 2 8 (-187221046937460) box5498_15_gram6 box5498_15_gram11
private theorem box5498_15_gram5_checked : box5498_15_gram5.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram5_run box5498_15_gram5_left_eq box5498_15_gram5_right_eq box5498_15_gram6_checked box5498_15_gram11_checked

private def box5498_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram4_right.bind (run row5498Orientation.signs 8 0x613232102130321021303210213032102130))).map Grid.toRows)
private def box5498_15_gram14_run0 : Option (Grid 12) := box5498_15_gram14_run0Rows.map Grid.ofRows
private theorem box5498_15_gram14_run0_eq : (box5498_15_gram4_right.bind (run row5498Orientation.signs 8 0x613232102130321021303210213032102130)) = box5498_15_gram14_run0 := by decide +kernel

private def box5498_15_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram14_run0.bind (run row5498Orientation.signs 1 0x6132))).map Grid.toRows)
private def box5498_15_gram14_run8 : Option (Grid 12) := box5498_15_gram14_run8Rows.map Grid.ofRows
private theorem box5498_15_gram14_run8_eq : (box5498_15_gram14_run0.bind (run row5498Orientation.signs 1 0x6132)) = box5498_15_gram14_run8 := by decide +kernel

private theorem box5498_15_gram14_run : box5498_15_gram4_right.bind (run row5498Orientation.signs 9 0x613232102130321021303210213032102130) = box5498_15_gram14_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x613232102130321021303210213032102130 box5498_15_gram14_run0_eq (box5498_15_gram14_run8_eq)

private def box5498_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram14_run8 0 0 2 8 (-187221046937460) false).map Grid.toRows)
private def box5498_15_gram14_left : Option (Grid 12) := box5498_15_gram14_leftRows.map Grid.ofRows
private theorem box5498_15_gram14_left_eq : splitChild? row5498Orientation.signs box5498_15_gram14_run8 0 0 2 8 (-187221046937460) false = box5498_15_gram14_left := by decide +kernel

private def box5498_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram14_run8 0 0 2 8 (-187221046937460) true).map Grid.toRows)
private def box5498_15_gram14_right : Option (Grid 12) := box5498_15_gram14_rightRows.map Grid.ofRows
private theorem box5498_15_gram14_right_eq : splitChild? row5498Orientation.signs box5498_15_gram14_run8 0 0 2 8 (-187221046937460) true = box5498_15_gram14_right := by decide +kernel

private def box5498_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram14_left.bind (run row5498Orientation.signs 8 0xb582b162b285b5825362b28542858162806286528632))).map Grid.toRows)
private def box5498_15_gram15_run0 : Option (Grid 12) := box5498_15_gram15_run0Rows.map Grid.ofRows
private theorem box5498_15_gram15_run0_eq : (box5498_15_gram14_left.bind (run row5498Orientation.signs 8 0xb582b162b285b5825362b28542858162806286528632)) = box5498_15_gram15_run0 := by decide +kernel

private def box5498_15_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram15_run0.bind (run row5498Orientation.signs 3 0xb582b162b285))).map Grid.toRows)
private def box5498_15_gram15_run8 : Option (Grid 12) := box5498_15_gram15_run8Rows.map Grid.ofRows
private theorem box5498_15_gram15_run8_eq : (box5498_15_gram15_run0.bind (run row5498Orientation.signs 3 0xb582b162b285)) = box5498_15_gram15_run8 := by decide +kernel

private theorem box5498_15_gram15_run : box5498_15_gram14_left.bind (run row5498Orientation.signs 11 0xb582b162b285b5825362b28542858162806286528632) = box5498_15_gram15_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0xb582b162b285b5825362b28542858162806286528632 box5498_15_gram15_run0_eq (box5498_15_gram15_run8_eq)

private def box5498_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram15_run8 0 0 3 8 (51243314361844) false).map Grid.toRows)
private def box5498_15_gram15_left : Option (Grid 12) := box5498_15_gram15_leftRows.map Grid.ofRows
private theorem box5498_15_gram15_left_eq : splitChild? row5498Orientation.signs box5498_15_gram15_run8 0 0 3 8 (51243314361844) false = box5498_15_gram15_left := by decide +kernel

private def box5498_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram15_run8 0 0 3 8 (51243314361844) true).map Grid.toRows)
private def box5498_15_gram15_right : Option (Grid 12) := box5498_15_gram15_rightRows.map Grid.ofRows
private theorem box5498_15_gram15_right_eq : splitChild? row5498Orientation.signs box5498_15_gram15_run8 0 0 3 8 (51243314361844) true = box5498_15_gram15_right := by decide +kernel

private def box5498_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram15_left.bind (run row5498Orientation.signs 8 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b1847583814353425142403143214230b49774834283403143214283432142b8b4977483658243815387718370838173807381328032))).map Grid.toRows)
private def box5498_15_gram16_run0 : Option (Grid 12) := box5498_15_gram16_run0Rows.map Grid.ofRows
private theorem box5498_15_gram16_run0_eq : (box5498_15_gram15_left.bind (run row5498Orientation.signs 8 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b1847583814353425142403143214230b49774834283403143214283432142b8b4977483658243815387718370838173807381328032)) = box5498_15_gram16_run0 := by decide +kernel

private def box5498_15_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram16_run0.bind (run row5498Orientation.signs 8 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b1847583814353425142403143214230b49774834283403143214283432142b8b49774836582))).map Grid.toRows)
private def box5498_15_gram16_run8 : Option (Grid 12) := box5498_15_gram16_run8Rows.map Grid.ofRows
private theorem box5498_15_gram16_run8_eq : (box5498_15_gram16_run0.bind (run row5498Orientation.signs 8 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b1847583814353425142403143214230b49774834283403143214283432142b8b49774836582)) = box5498_15_gram16_run8 := by decide +kernel

private def box5498_15_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram16_run8.bind (run row5498Orientation.signs 8 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b1847583814353425142403143214230b49774834283))).map Grid.toRows)
private def box5498_15_gram16_run16 : Option (Grid 12) := box5498_15_gram16_run16Rows.map Grid.ofRows
private theorem box5498_15_gram16_run16_eq : (box5498_15_gram16_run8.bind (run row5498Orientation.signs 8 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b1847583814353425142403143214230b49774834283)) = box5498_15_gram16_run16 := by decide +kernel

private def box5498_15_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram16_run16.bind (run row5498Orientation.signs 8 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b18475838143))).map Grid.toRows)
private def box5498_15_gram16_run24 : Option (Grid 12) := box5498_15_gram16_run24Rows.map Grid.ofRows
private theorem box5498_15_gram16_run24_eq : (box5498_15_gram16_run16.bind (run row5498Orientation.signs 8 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b18475838143)) = box5498_15_gram16_run24 := by decide +kernel

private def box5498_15_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram16_run24.bind (run row5498Orientation.signs 8 0xb572b56272b1b2617285b184b2638143b45175316521))).map Grid.toRows)
private def box5498_15_gram16_run32 : Option (Grid 12) := box5498_15_gram16_run32Rows.map Grid.ofRows
private theorem box5498_15_gram16_run32_eq : (box5498_15_gram16_run24.bind (run row5498Orientation.signs 8 0xb572b56272b1b2617285b184b2638143b45175316521)) = box5498_15_gram16_run32 := by decide +kernel

private def box5498_15_gram16_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram16_run32.bind (run row5498Orientation.signs 3 0xb572b56272b1))).map Grid.toRows)
private def box5498_15_gram16_run40 : Option (Grid 12) := box5498_15_gram16_run40Rows.map Grid.ofRows
private theorem box5498_15_gram16_run40_eq : (box5498_15_gram16_run32.bind (run row5498Orientation.signs 3 0xb572b56272b1)) = box5498_15_gram16_run40 := by decide +kernel

private theorem box5498_15_gram16_run : box5498_15_gram15_left.bind (run row5498Orientation.signs 43 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b1847583814353425142403143214230b49774834283403143214283432142b8b4977483658243815387718370838173807381328032) = box5498_15_gram16_run40 :=
  run_from_eq row5498Orientation.signs 8 35 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b1847583814353425142403143214230b49774834283403143214283432142b8b4977483658243815387718370838173807381328032 box5498_15_gram16_run0_eq (run_from_eq row5498Orientation.signs 8 27 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b1847583814353425142403143214230b49774834283403143214283432142b8b49774836582 box5498_15_gram16_run8_eq (run_from_eq row5498Orientation.signs 8 19 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b1847583814353425142403143214230b49774834283 box5498_15_gram16_run16_eq (run_from_eq row5498Orientation.signs 8 11 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b18475838143 box5498_15_gram16_run24_eq (run_from_eq row5498Orientation.signs 8 3 0xb572b56272b1b2617285b184b2638143b45175316521 box5498_15_gram16_run32_eq (box5498_15_gram16_run40_eq)))))

def box5498_15_gram16 : Tree 12 := .close 43 0xb572b56272b1b2617285b184b2638143b451753165214321423051205087b384b1847583814353425142403143214230b49774834283403143214283432142b8b4977483658243815387718370838173807381328032
private theorem box5498_15_gram16_checked : box5498_15_gram16.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram16_run (by decide +kernel)

private def box5498_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram15_right.bind (run row5498Orientation.signs 3 0x538753626582))).map Grid.toRows)
private def box5498_15_gram17_run0 : Option (Grid 12) := box5498_15_gram17_run0Rows.map Grid.ofRows
private theorem box5498_15_gram17_run0_eq : (box5498_15_gram15_right.bind (run row5498Orientation.signs 3 0x538753626582)) = box5498_15_gram17_run0 := by decide +kernel

private theorem box5498_15_gram17_run : box5498_15_gram15_right.bind (run row5498Orientation.signs 3 0x538753626582) = box5498_15_gram17_run0 :=
  box5498_15_gram17_run0_eq

private def box5498_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram17_run0 0 0 2 8 (-198459952293450) false).map Grid.toRows)
private def box5498_15_gram17_left : Option (Grid 12) := box5498_15_gram17_leftRows.map Grid.ofRows
private theorem box5498_15_gram17_left_eq : splitChild? row5498Orientation.signs box5498_15_gram17_run0 0 0 2 8 (-198459952293450) false = box5498_15_gram17_left := by decide +kernel

private def box5498_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram17_run0 0 0 2 8 (-198459952293450) true).map Grid.toRows)
private def box5498_15_gram17_right : Option (Grid 12) := box5498_15_gram17_rightRows.map Grid.ofRows
private theorem box5498_15_gram17_right_eq : splitChild? row5498Orientation.signs box5498_15_gram17_run0 0 0 2 8 (-198459952293450) true = box5498_15_gram17_right := by decide +kernel

private def box5498_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram17_left.bind (run row5498Orientation.signs 8 0x75b8b582b28543814285b5826582816286328132))).map Grid.toRows)
private def box5498_15_gram18_run0 : Option (Grid 12) := box5498_15_gram18_run0Rows.map Grid.ofRows
private theorem box5498_15_gram18_run0_eq : (box5498_15_gram17_left.bind (run row5498Orientation.signs 8 0x75b8b582b28543814285b5826582816286328132)) = box5498_15_gram18_run0 := by decide +kernel

private def box5498_15_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram18_run0.bind (run row5498Orientation.signs 2 0x75b8b582))).map Grid.toRows)
private def box5498_15_gram18_run8 : Option (Grid 12) := box5498_15_gram18_run8Rows.map Grid.ofRows
private theorem box5498_15_gram18_run8_eq : (box5498_15_gram18_run0.bind (run row5498Orientation.signs 2 0x75b8b582)) = box5498_15_gram18_run8 := by decide +kernel

private theorem box5498_15_gram18_run : box5498_15_gram17_left.bind (run row5498Orientation.signs 10 0x75b8b582b28543814285b5826582816286328132) = box5498_15_gram18_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x75b8b582b28543814285b5826582816286328132 box5498_15_gram18_run0_eq (box5498_15_gram18_run8_eq)

private def box5498_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram18_run8 0 0 3 8 (61926785565965) false).map Grid.toRows)
private def box5498_15_gram18_left : Option (Grid 12) := box5498_15_gram18_leftRows.map Grid.ofRows
private theorem box5498_15_gram18_left_eq : splitChild? row5498Orientation.signs box5498_15_gram18_run8 0 0 3 8 (61926785565965) false = box5498_15_gram18_left := by decide +kernel

private def box5498_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram18_run8 0 0 3 8 (61926785565965) true).map Grid.toRows)
private def box5498_15_gram18_right : Option (Grid 12) := box5498_15_gram18_rightRows.map Grid.ofRows
private theorem box5498_15_gram18_right_eq : splitChild? row5498Orientation.signs box5498_15_gram18_run8 0 0 3 8 (61926785565965) true = box5498_15_gram18_right := by decide +kernel

private def box5498_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram18_left.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_15_gram19_run0 : Option (Grid 12) := box5498_15_gram19_run0Rows.map Grid.ofRows
private theorem box5498_15_gram19_run0_eq : (box5498_15_gram18_left.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_15_gram19_run0 := by decide +kernel

private theorem box5498_15_gram19_run : box5498_15_gram18_left.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_15_gram19_run0 :=
  box5498_15_gram19_run0_eq

def box5498_15_gram19 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_15_gram19_checked : box5498_15_gram19.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram19_run (by decide +kernel)

private def box5498_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram18_right.bind (run row5498Orientation.signs 8 0x432143b842b8b465b36564534253b58265326431432164b842b8b49753877483b2835382))).map Grid.toRows)
private def box5498_15_gram20_run0 : Option (Grid 12) := box5498_15_gram20_run0Rows.map Grid.ofRows
private theorem box5498_15_gram20_run0_eq : (box5498_15_gram18_right.bind (run row5498Orientation.signs 8 0x432143b842b8b465b36564534253b58265326431432164b842b8b49753877483b2835382)) = box5498_15_gram20_run0 := by decide +kernel

private def box5498_15_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram20_run0.bind (run row5498Orientation.signs 8 0x432143b842b8b465b36564534253b58265326431))).map Grid.toRows)
private def box5498_15_gram20_run8 : Option (Grid 12) := box5498_15_gram20_run8Rows.map Grid.ofRows
private theorem box5498_15_gram20_run8_eq : (box5498_15_gram20_run0.bind (run row5498Orientation.signs 8 0x432143b842b8b465b36564534253b58265326431)) = box5498_15_gram20_run8 := by decide +kernel

private def box5498_15_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram20_run8.bind (run row5498Orientation.signs 2 0x432143b8))).map Grid.toRows)
private def box5498_15_gram20_run16 : Option (Grid 12) := box5498_15_gram20_run16Rows.map Grid.ofRows
private theorem box5498_15_gram20_run16_eq : (box5498_15_gram20_run8.bind (run row5498Orientation.signs 2 0x432143b8)) = box5498_15_gram20_run16 := by decide +kernel

private theorem box5498_15_gram20_run : box5498_15_gram18_right.bind (run row5498Orientation.signs 18 0x432143b842b8b465b36564534253b58265326431432164b842b8b49753877483b2835382) = box5498_15_gram20_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x432143b842b8b465b36564534253b58265326431432164b842b8b49753877483b2835382 box5498_15_gram20_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x432143b842b8b465b36564534253b58265326431 box5498_15_gram20_run8_eq (box5498_15_gram20_run16_eq))

def box5498_15_gram20 : Tree 12 := .close 18 0x432143b842b8b465b36564534253b58265326431432164b842b8b49753877483b2835382
private theorem box5498_15_gram20_checked : box5498_15_gram20.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram20_run (by decide +kernel)

def box5498_15_gram18 : Tree 12 := .split 10 0x75b8b582b28543814285b5826582816286328132 3 8 (61926785565965) box5498_15_gram19 box5498_15_gram20
private theorem box5498_15_gram18_checked : box5498_15_gram18.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram18_run box5498_15_gram18_left_eq box5498_15_gram18_right_eq box5498_15_gram19_checked box5498_15_gram20_checked

private def box5498_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram17_right.bind (run row5498Orientation.signs 4 0x8532538775835382))).map Grid.toRows)
private def box5498_15_gram21_run0 : Option (Grid 12) := box5498_15_gram21_run0Rows.map Grid.ofRows
private theorem box5498_15_gram21_run0_eq : (box5498_15_gram17_right.bind (run row5498Orientation.signs 4 0x8532538775835382)) = box5498_15_gram21_run0 := by decide +kernel

private theorem box5498_15_gram21_run : box5498_15_gram17_right.bind (run row5498Orientation.signs 4 0x8532538775835382) = box5498_15_gram21_run0 :=
  box5498_15_gram21_run0_eq

def box5498_15_gram21 : Tree 12 := .close 4 0x8532538775835382
private theorem box5498_15_gram21_checked : box5498_15_gram21.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram21_run (by decide +kernel)

def box5498_15_gram17 : Tree 12 := .split 3 0x538753626582 2 8 (-198459952293450) box5498_15_gram18 box5498_15_gram21
private theorem box5498_15_gram17_checked : box5498_15_gram17.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram17_run box5498_15_gram17_left_eq box5498_15_gram17_right_eq box5498_15_gram18_checked box5498_15_gram21_checked

def box5498_15_gram15 : Tree 12 := .split 11 0xb582b162b285b5825362b28542858162806286528632 3 8 (51243314361844) box5498_15_gram16 box5498_15_gram17
private theorem box5498_15_gram15_checked : box5498_15_gram15.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram15_run box5498_15_gram15_left_eq box5498_15_gram15_right_eq box5498_15_gram16_checked box5498_15_gram17_checked

private def box5498_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram14_right.bind (run row5498Orientation.signs 3 0x536265828062))).map Grid.toRows)
private def box5498_15_gram22_run0 : Option (Grid 12) := box5498_15_gram22_run0Rows.map Grid.ofRows
private theorem box5498_15_gram22_run0_eq : (box5498_15_gram14_right.bind (run row5498Orientation.signs 3 0x536265828062)) = box5498_15_gram22_run0 := by decide +kernel

private theorem box5498_15_gram22_run : box5498_15_gram14_right.bind (run row5498Orientation.signs 3 0x536265828062) = box5498_15_gram22_run0 :=
  box5498_15_gram22_run0_eq

private def box5498_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram22_run0 0 0 3 8 (51243314361844) false).map Grid.toRows)
private def box5498_15_gram22_left : Option (Grid 12) := box5498_15_gram22_leftRows.map Grid.ofRows
private theorem box5498_15_gram22_left_eq : splitChild? row5498Orientation.signs box5498_15_gram22_run0 0 0 3 8 (51243314361844) false = box5498_15_gram22_left := by decide +kernel

private def box5498_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram22_run0 0 0 3 8 (51243314361844) true).map Grid.toRows)
private def box5498_15_gram22_right : Option (Grid 12) := box5498_15_gram22_rightRows.map Grid.ofRows
private theorem box5498_15_gram22_right_eq : splitChild? row5498Orientation.signs box5498_15_gram22_run0 0 0 3 8 (51243314361844) true = box5498_15_gram22_right := by decide +kernel

private def box5498_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram22_left.bind (run row5498Orientation.signs 8 0x71327231328083207285758371838073538281328032))).map Grid.toRows)
private def box5498_15_gram23_run0 : Option (Grid 12) := box5498_15_gram23_run0Rows.map Grid.ofRows
private theorem box5498_15_gram23_run0_eq : (box5498_15_gram22_left.bind (run row5498Orientation.signs 8 0x71327231328083207285758371838073538281328032)) = box5498_15_gram23_run0 := by decide +kernel

private def box5498_15_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram23_run0.bind (run row5498Orientation.signs 3 0x713272313280))).map Grid.toRows)
private def box5498_15_gram23_run8 : Option (Grid 12) := box5498_15_gram23_run8Rows.map Grid.ofRows
private theorem box5498_15_gram23_run8_eq : (box5498_15_gram23_run0.bind (run row5498Orientation.signs 3 0x713272313280)) = box5498_15_gram23_run8 := by decide +kernel

private theorem box5498_15_gram23_run : box5498_15_gram22_left.bind (run row5498Orientation.signs 11 0x71327231328083207285758371838073538281328032) = box5498_15_gram23_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x71327231328083207285758371838073538281328032 box5498_15_gram23_run0_eq (box5498_15_gram23_run8_eq)

def box5498_15_gram23 : Tree 12 := .close 11 0x71327231328083207285758371838073538281328032
private theorem box5498_15_gram23_checked : box5498_15_gram23.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram23_run (by decide +kernel)

private def box5498_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram22_right.bind (run row5498Orientation.signs 7 0x8532538732857583538775835382))).map Grid.toRows)
private def box5498_15_gram24_run0 : Option (Grid 12) := box5498_15_gram24_run0Rows.map Grid.ofRows
private theorem box5498_15_gram24_run0_eq : (box5498_15_gram22_right.bind (run row5498Orientation.signs 7 0x8532538732857583538775835382)) = box5498_15_gram24_run0 := by decide +kernel

private theorem box5498_15_gram24_run : box5498_15_gram22_right.bind (run row5498Orientation.signs 7 0x8532538732857583538775835382) = box5498_15_gram24_run0 :=
  box5498_15_gram24_run0_eq

def box5498_15_gram24 : Tree 12 := .close 7 0x8532538732857583538775835382
private theorem box5498_15_gram24_checked : box5498_15_gram24.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram24_run (by decide +kernel)

def box5498_15_gram22 : Tree 12 := .split 3 0x536265828062 3 8 (51243314361844) box5498_15_gram23 box5498_15_gram24
private theorem box5498_15_gram22_checked : box5498_15_gram22.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram14_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram22_run box5498_15_gram22_left_eq box5498_15_gram22_right_eq box5498_15_gram23_checked box5498_15_gram24_checked

def box5498_15_gram14 : Tree 12 := .split 9 0x613232102130321021303210213032102130 2 8 (-187221046937460) box5498_15_gram15 box5498_15_gram22
private theorem box5498_15_gram14_checked : box5498_15_gram14.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram14_run box5498_15_gram14_left_eq box5498_15_gram14_right_eq box5498_15_gram15_checked box5498_15_gram22_checked

def box5498_15_gram4 : Tree 12 := .split 1 0x5387 2 3 (88202709844687) box5498_15_gram5 box5498_15_gram14
private theorem box5498_15_gram4_checked : box5498_15_gram4.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram4_run box5498_15_gram4_left_eq box5498_15_gram4_right_eq box5498_15_gram5_checked box5498_15_gram14_checked

private def box5498_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram3_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_15_gram25_run0 : Option (Grid 12) := box5498_15_gram25_run0Rows.map Grid.ofRows
private theorem box5498_15_gram25_run0_eq : (box5498_15_gram3_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_15_gram25_run0 := by decide +kernel

private theorem box5498_15_gram25_run : box5498_15_gram3_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_15_gram25_run0 :=
  box5498_15_gram25_run0_eq

private def box5498_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram25_run0 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5498_15_gram25_left : Option (Grid 12) := box5498_15_gram25_leftRows.map Grid.ofRows
private theorem box5498_15_gram25_left_eq : splitChild? row5498Orientation.signs box5498_15_gram25_run0 0 0 2 3 (88202709844687) false = box5498_15_gram25_left := by decide +kernel

private def box5498_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram25_run0 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5498_15_gram25_right : Option (Grid 12) := box5498_15_gram25_rightRows.map Grid.ofRows
private theorem box5498_15_gram25_right_eq : splitChild? row5498Orientation.signs box5498_15_gram25_run0 0 0 2 3 (88202709844687) true = box5498_15_gram25_right := by decide +kernel

private def box5498_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram25_left.bind (run row5498Orientation.signs 4 0x3261613021306032))).map Grid.toRows)
private def box5498_15_gram26_run0 : Option (Grid 12) := box5498_15_gram26_run0Rows.map Grid.ofRows
private theorem box5498_15_gram26_run0_eq : (box5498_15_gram25_left.bind (run row5498Orientation.signs 4 0x3261613021306032)) = box5498_15_gram26_run0 := by decide +kernel

private theorem box5498_15_gram26_run : box5498_15_gram25_left.bind (run row5498Orientation.signs 4 0x3261613021306032) = box5498_15_gram26_run0 :=
  box5498_15_gram26_run0_eq

private def box5498_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram26_run0 0 0 2 8 (-187221046937460) false).map Grid.toRows)
private def box5498_15_gram26_left : Option (Grid 12) := box5498_15_gram26_leftRows.map Grid.ofRows
private theorem box5498_15_gram26_left_eq : splitChild? row5498Orientation.signs box5498_15_gram26_run0 0 0 2 8 (-187221046937460) false = box5498_15_gram26_left := by decide +kernel

private def box5498_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram26_run0 0 0 2 8 (-187221046937460) true).map Grid.toRows)
private def box5498_15_gram26_right : Option (Grid 12) := box5498_15_gram26_rightRows.map Grid.ofRows
private theorem box5498_15_gram26_right_eq : splitChild? row5498Orientation.signs box5498_15_gram26_run0 0 0 2 8 (-187221046937460) true = box5498_15_gram26_right := by decide +kernel

private def box5498_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram26_left.bind (run row5498Orientation.signs 4 0x5362658286528632))).map Grid.toRows)
private def box5498_15_gram27_run0 : Option (Grid 12) := box5498_15_gram27_run0Rows.map Grid.ofRows
private theorem box5498_15_gram27_run0_eq : (box5498_15_gram26_left.bind (run row5498Orientation.signs 4 0x5362658286528632)) = box5498_15_gram27_run0 := by decide +kernel

private theorem box5498_15_gram27_run : box5498_15_gram26_left.bind (run row5498Orientation.signs 4 0x5362658286528632) = box5498_15_gram27_run0 :=
  box5498_15_gram27_run0_eq

private def box5498_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram27_run0 0 0 3 8 (93977199178329) false).map Grid.toRows)
private def box5498_15_gram27_left : Option (Grid 12) := box5498_15_gram27_leftRows.map Grid.ofRows
private theorem box5498_15_gram27_left_eq : splitChild? row5498Orientation.signs box5498_15_gram27_run0 0 0 3 8 (93977199178329) false = box5498_15_gram27_left := by decide +kernel

private def box5498_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram27_run0 0 0 3 8 (93977199178329) true).map Grid.toRows)
private def box5498_15_gram27_right : Option (Grid 12) := box5498_15_gram27_rightRows.map Grid.ofRows
private theorem box5498_15_gram27_right_eq : splitChild? row5498Orientation.signs box5498_15_gram27_run0 0 0 3 8 (93977199178329) true = box5498_15_gram27_right := by decide +kernel

private def box5498_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram27_left.bind (run row5498Orientation.signs 2 0x53825387))).map Grid.toRows)
private def box5498_15_gram28_run0 : Option (Grid 12) := box5498_15_gram28_run0Rows.map Grid.ofRows
private theorem box5498_15_gram28_run0_eq : (box5498_15_gram27_left.bind (run row5498Orientation.signs 2 0x53825387)) = box5498_15_gram28_run0 := by decide +kernel

private theorem box5498_15_gram28_run : box5498_15_gram27_left.bind (run row5498Orientation.signs 2 0x53825387) = box5498_15_gram28_run0 :=
  box5498_15_gram28_run0_eq

private def box5498_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram28_run0 0 0 2 3 (75028168697185) false).map Grid.toRows)
private def box5498_15_gram28_left : Option (Grid 12) := box5498_15_gram28_leftRows.map Grid.ofRows
private theorem box5498_15_gram28_left_eq : splitChild? row5498Orientation.signs box5498_15_gram28_run0 0 0 2 3 (75028168697185) false = box5498_15_gram28_left := by decide +kernel

private def box5498_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram28_run0 0 0 2 3 (75028168697185) true).map Grid.toRows)
private def box5498_15_gram28_right : Option (Grid 12) := box5498_15_gram28_rightRows.map Grid.ofRows
private theorem box5498_15_gram28_right_eq : splitChild? row5498Orientation.signs box5498_15_gram28_run0 0 0 2 3 (75028168697185) true = box5498_15_gram28_right := by decide +kernel

private def box5498_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram28_left.bind (run row5498Orientation.signs 1 0x8532))).map Grid.toRows)
private def box5498_15_gram29_run0 : Option (Grid 12) := box5498_15_gram29_run0Rows.map Grid.ofRows
private theorem box5498_15_gram29_run0_eq : (box5498_15_gram28_left.bind (run row5498Orientation.signs 1 0x8532)) = box5498_15_gram29_run0 := by decide +kernel

private theorem box5498_15_gram29_run : box5498_15_gram28_left.bind (run row5498Orientation.signs 1 0x8532) = box5498_15_gram29_run0 :=
  box5498_15_gram29_run0_eq

def box5498_15_gram29 : Tree 12 := .close 1 0x8532
private theorem box5498_15_gram29_checked : box5498_15_gram29.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram29_run (by decide +kernel)

private def box5498_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram28_right.bind (run row5498Orientation.signs 1 0xb283))).map Grid.toRows)
private def box5498_15_gram30_run0 : Option (Grid 12) := box5498_15_gram30_run0Rows.map Grid.ofRows
private theorem box5498_15_gram30_run0_eq : (box5498_15_gram28_right.bind (run row5498Orientation.signs 1 0xb283)) = box5498_15_gram30_run0 := by decide +kernel

private theorem box5498_15_gram30_run : box5498_15_gram28_right.bind (run row5498Orientation.signs 1 0xb283) = box5498_15_gram30_run0 :=
  box5498_15_gram30_run0_eq

private def box5498_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram30_run0 0 0 2 8 (-198459952293450) false).map Grid.toRows)
private def box5498_15_gram30_left : Option (Grid 12) := box5498_15_gram30_leftRows.map Grid.ofRows
private theorem box5498_15_gram30_left_eq : splitChild? row5498Orientation.signs box5498_15_gram30_run0 0 0 2 8 (-198459952293450) false = box5498_15_gram30_left := by decide +kernel

private def box5498_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram30_run0 0 0 2 8 (-198459952293450) true).map Grid.toRows)
private def box5498_15_gram30_right : Option (Grid 12) := box5498_15_gram30_rightRows.map Grid.ofRows
private theorem box5498_15_gram30_right_eq : splitChild? row5498Orientation.signs box5498_15_gram30_run0 0 0 2 8 (-198459952293450) true = box5498_15_gram30_right := by decide +kernel

private def box5498_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram30_left.bind (run row5498Orientation.signs 4 0x8532538775b8b582))).map Grid.toRows)
private def box5498_15_gram31_run0 : Option (Grid 12) := box5498_15_gram31_run0Rows.map Grid.ofRows
private theorem box5498_15_gram31_run0_eq : (box5498_15_gram30_left.bind (run row5498Orientation.signs 4 0x8532538775b8b582)) = box5498_15_gram31_run0 := by decide +kernel

private theorem box5498_15_gram31_run : box5498_15_gram30_left.bind (run row5498Orientation.signs 4 0x8532538775b8b582) = box5498_15_gram31_run0 :=
  box5498_15_gram31_run0_eq

def box5498_15_gram31 : Tree 12 := .close 4 0x8532538775b8b582
private theorem box5498_15_gram31_checked : box5498_15_gram31.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram31_run (by decide +kernel)

private def box5498_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram30_right.bind (run row5498Orientation.signs 1 0x8532))).map Grid.toRows)
private def box5498_15_gram32_run0 : Option (Grid 12) := box5498_15_gram32_run0Rows.map Grid.ofRows
private theorem box5498_15_gram32_run0_eq : (box5498_15_gram30_right.bind (run row5498Orientation.signs 1 0x8532)) = box5498_15_gram32_run0 := by decide +kernel

private theorem box5498_15_gram32_run : box5498_15_gram30_right.bind (run row5498Orientation.signs 1 0x8532) = box5498_15_gram32_run0 :=
  box5498_15_gram32_run0_eq

def box5498_15_gram32 : Tree 12 := .close 1 0x8532
private theorem box5498_15_gram32_checked : box5498_15_gram32.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram32_run (by decide +kernel)

def box5498_15_gram30 : Tree 12 := .split 1 0xb283 2 8 (-198459952293450) box5498_15_gram31 box5498_15_gram32
private theorem box5498_15_gram30_checked : box5498_15_gram30.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram30_run box5498_15_gram30_left_eq box5498_15_gram30_right_eq box5498_15_gram31_checked box5498_15_gram32_checked

def box5498_15_gram28 : Tree 12 := .split 2 0x53825387 2 3 (75028168697185) box5498_15_gram29 box5498_15_gram30
private theorem box5498_15_gram28_checked : box5498_15_gram28.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram28_run box5498_15_gram28_left_eq box5498_15_gram28_right_eq box5498_15_gram29_checked box5498_15_gram30_checked

private def box5498_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram27_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632))).map Grid.toRows)
private def box5498_15_gram33_run0 : Option (Grid 12) := box5498_15_gram33_run0Rows.map Grid.ofRows
private theorem box5498_15_gram33_run0_eq : (box5498_15_gram27_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632)) = box5498_15_gram33_run0 := by decide +kernel

private theorem box5498_15_gram33_run : box5498_15_gram27_right.bind (run row5498Orientation.signs 7 0x538775b8b5825362b28365828632) = box5498_15_gram33_run0 :=
  box5498_15_gram33_run0_eq

private def box5498_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram33_run0 0 0 2 3 (73048676676497) false).map Grid.toRows)
private def box5498_15_gram33_left : Option (Grid 12) := box5498_15_gram33_leftRows.map Grid.ofRows
private theorem box5498_15_gram33_left_eq : splitChild? row5498Orientation.signs box5498_15_gram33_run0 0 0 2 3 (73048676676497) false = box5498_15_gram33_left := by decide +kernel

private def box5498_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram33_run0 0 0 2 3 (73048676676497) true).map Grid.toRows)
private def box5498_15_gram33_right : Option (Grid 12) := box5498_15_gram33_rightRows.map Grid.ofRows
private theorem box5498_15_gram33_right_eq : splitChild? row5498Orientation.signs box5498_15_gram33_run0 0 0 2 3 (73048676676497) true = box5498_15_gram33_right := by decide +kernel

private def box5498_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram33_left.bind (run row5498Orientation.signs 2 0x32102163))).map Grid.toRows)
private def box5498_15_gram34_run0 : Option (Grid 12) := box5498_15_gram34_run0Rows.map Grid.ofRows
private theorem box5498_15_gram34_run0_eq : (box5498_15_gram33_left.bind (run row5498Orientation.signs 2 0x32102163)) = box5498_15_gram34_run0 := by decide +kernel

private theorem box5498_15_gram34_run : box5498_15_gram33_left.bind (run row5498Orientation.signs 2 0x32102163) = box5498_15_gram34_run0 :=
  box5498_15_gram34_run0_eq

def box5498_15_gram34 : Tree 12 := .close 2 0x32102163
private theorem box5498_15_gram34_checked : box5498_15_gram34.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram34_run (by decide +kernel)

private def box5498_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram33_right.bind (run row5498Orientation.signs 8 0x60525032538750635362653275b05387b5825362b062653275b0b2835362b062506265326032))).map Grid.toRows)
private def box5498_15_gram35_run0 : Option (Grid 12) := box5498_15_gram35_run0Rows.map Grid.ofRows
private theorem box5498_15_gram35_run0_eq : (box5498_15_gram33_right.bind (run row5498Orientation.signs 8 0x60525032538750635362653275b05387b5825362b062653275b0b2835362b062506265326032)) = box5498_15_gram35_run0 := by decide +kernel

private def box5498_15_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram35_run0.bind (run row5498Orientation.signs 8 0x60525032538750635362653275b05387b5825362b062))).map Grid.toRows)
private def box5498_15_gram35_run8 : Option (Grid 12) := box5498_15_gram35_run8Rows.map Grid.ofRows
private theorem box5498_15_gram35_run8_eq : (box5498_15_gram35_run0.bind (run row5498Orientation.signs 8 0x60525032538750635362653275b05387b5825362b062)) = box5498_15_gram35_run8 := by decide +kernel

private def box5498_15_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram35_run8.bind (run row5498Orientation.signs 3 0x605250325387))).map Grid.toRows)
private def box5498_15_gram35_run16 : Option (Grid 12) := box5498_15_gram35_run16Rows.map Grid.ofRows
private theorem box5498_15_gram35_run16_eq : (box5498_15_gram35_run8.bind (run row5498Orientation.signs 3 0x605250325387)) = box5498_15_gram35_run16 := by decide +kernel

private theorem box5498_15_gram35_run : box5498_15_gram33_right.bind (run row5498Orientation.signs 19 0x60525032538750635362653275b05387b5825362b062653275b0b2835362b062506265326032) = box5498_15_gram35_run16 :=
  run_from_eq row5498Orientation.signs 8 11 0x60525032538750635362653275b05387b5825362b062653275b0b2835362b062506265326032 box5498_15_gram35_run0_eq (run_from_eq row5498Orientation.signs 8 3 0x60525032538750635362653275b05387b5825362b062 box5498_15_gram35_run8_eq (box5498_15_gram35_run16_eq))

def box5498_15_gram35 : Tree 12 := .close 19 0x60525032538750635362653275b05387b5825362b062653275b0b2835362b062506265326032
private theorem box5498_15_gram35_checked : box5498_15_gram35.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram35_run (by decide +kernel)

def box5498_15_gram33 : Tree 12 := .split 7 0x538775b8b5825362b28365828632 2 3 (73048676676497) box5498_15_gram34 box5498_15_gram35
private theorem box5498_15_gram33_checked : box5498_15_gram33.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram33_run box5498_15_gram33_left_eq box5498_15_gram33_right_eq box5498_15_gram34_checked box5498_15_gram35_checked

def box5498_15_gram27 : Tree 12 := .split 4 0x5362658286528632 3 8 (93977199178329) box5498_15_gram28 box5498_15_gram33
private theorem box5498_15_gram27_checked : box5498_15_gram27.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram27_run box5498_15_gram27_left_eq box5498_15_gram27_right_eq box5498_15_gram28_checked box5498_15_gram33_checked

private def box5498_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram26_right.bind (run row5498Orientation.signs 3 0x536265828632))).map Grid.toRows)
private def box5498_15_gram36_run0 : Option (Grid 12) := box5498_15_gram36_run0Rows.map Grid.ofRows
private theorem box5498_15_gram36_run0_eq : (box5498_15_gram26_right.bind (run row5498Orientation.signs 3 0x536265828632)) = box5498_15_gram36_run0 := by decide +kernel

private theorem box5498_15_gram36_run : box5498_15_gram26_right.bind (run row5498Orientation.signs 3 0x536265828632) = box5498_15_gram36_run0 :=
  box5498_15_gram36_run0_eq

private def box5498_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram36_run0 0 0 3 8 (93977199178329) false).map Grid.toRows)
private def box5498_15_gram36_left : Option (Grid 12) := box5498_15_gram36_leftRows.map Grid.ofRows
private theorem box5498_15_gram36_left_eq : splitChild? row5498Orientation.signs box5498_15_gram36_run0 0 0 3 8 (93977199178329) false = box5498_15_gram36_left := by decide +kernel

private def box5498_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram36_run0 0 0 3 8 (93977199178329) true).map Grid.toRows)
private def box5498_15_gram36_right : Option (Grid 12) := box5498_15_gram36_rightRows.map Grid.ofRows
private theorem box5498_15_gram36_right_eq : splitChild? row5498Orientation.signs box5498_15_gram36_run0 0 0 3 8 (93977199178329) true = box5498_15_gram36_right := by decide +kernel

private def box5498_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram36_left.bind (run row5498Orientation.signs 3 0x853232855382))).map Grid.toRows)
private def box5498_15_gram37_run0 : Option (Grid 12) := box5498_15_gram37_run0Rows.map Grid.ofRows
private theorem box5498_15_gram37_run0_eq : (box5498_15_gram36_left.bind (run row5498Orientation.signs 3 0x853232855382)) = box5498_15_gram37_run0 := by decide +kernel

private theorem box5498_15_gram37_run : box5498_15_gram36_left.bind (run row5498Orientation.signs 3 0x853232855382) = box5498_15_gram37_run0 :=
  box5498_15_gram37_run0_eq

def box5498_15_gram37 : Tree 12 := .close 3 0x853232855382
private theorem box5498_15_gram37_checked : box5498_15_gram37.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram37_run (by decide +kernel)

private def box5498_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram36_right.bind (run row5498Orientation.signs 4 0x5362538765828632))).map Grid.toRows)
private def box5498_15_gram38_run0 : Option (Grid 12) := box5498_15_gram38_run0Rows.map Grid.ofRows
private theorem box5498_15_gram38_run0_eq : (box5498_15_gram36_right.bind (run row5498Orientation.signs 4 0x5362538765828632)) = box5498_15_gram38_run0 := by decide +kernel

private theorem box5498_15_gram38_run : box5498_15_gram36_right.bind (run row5498Orientation.signs 4 0x5362538765828632) = box5498_15_gram38_run0 :=
  box5498_15_gram38_run0_eq

private def box5498_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram38_run0 0 0 2 3 (73048676676497) false).map Grid.toRows)
private def box5498_15_gram38_left : Option (Grid 12) := box5498_15_gram38_leftRows.map Grid.ofRows
private theorem box5498_15_gram38_left_eq : splitChild? row5498Orientation.signs box5498_15_gram38_run0 0 0 2 3 (73048676676497) false = box5498_15_gram38_left := by decide +kernel

private def box5498_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram38_run0 0 0 2 3 (73048676676497) true).map Grid.toRows)
private def box5498_15_gram38_right : Option (Grid 12) := box5498_15_gram38_rightRows.map Grid.ofRows
private theorem box5498_15_gram38_right_eq : splitChild? row5498Orientation.signs box5498_15_gram38_run0 0 0 2 3 (73048676676497) true = box5498_15_gram38_right := by decide +kernel

private def box5498_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram38_left.bind (run row5498Orientation.signs 2 0x82535382))).map Grid.toRows)
private def box5498_15_gram39_run0 : Option (Grid 12) := box5498_15_gram39_run0Rows.map Grid.ofRows
private theorem box5498_15_gram39_run0_eq : (box5498_15_gram38_left.bind (run row5498Orientation.signs 2 0x82535382)) = box5498_15_gram39_run0 := by decide +kernel

private theorem box5498_15_gram39_run : box5498_15_gram38_left.bind (run row5498Orientation.signs 2 0x82535382) = box5498_15_gram39_run0 :=
  box5498_15_gram39_run0_eq

def box5498_15_gram39 : Tree 12 := .close 2 0x82535382
private theorem box5498_15_gram39_checked : box5498_15_gram39.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram39_run (by decide +kernel)

private def box5498_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram38_right.bind (run row5498Orientation.signs 2 0x85325382))).map Grid.toRows)
private def box5498_15_gram40_run0 : Option (Grid 12) := box5498_15_gram40_run0Rows.map Grid.ofRows
private theorem box5498_15_gram40_run0_eq : (box5498_15_gram38_right.bind (run row5498Orientation.signs 2 0x85325382)) = box5498_15_gram40_run0 := by decide +kernel

private theorem box5498_15_gram40_run : box5498_15_gram38_right.bind (run row5498Orientation.signs 2 0x85325382) = box5498_15_gram40_run0 :=
  box5498_15_gram40_run0_eq

def box5498_15_gram40 : Tree 12 := .close 2 0x85325382
private theorem box5498_15_gram40_checked : box5498_15_gram40.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram40_run (by decide +kernel)

def box5498_15_gram38 : Tree 12 := .split 4 0x5362538765828632 2 3 (73048676676497) box5498_15_gram39 box5498_15_gram40
private theorem box5498_15_gram38_checked : box5498_15_gram38.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram38_run box5498_15_gram38_left_eq box5498_15_gram38_right_eq box5498_15_gram39_checked box5498_15_gram40_checked

def box5498_15_gram36 : Tree 12 := .split 3 0x536265828632 3 8 (93977199178329) box5498_15_gram37 box5498_15_gram38
private theorem box5498_15_gram36_checked : box5498_15_gram36.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram36_run box5498_15_gram36_left_eq box5498_15_gram36_right_eq box5498_15_gram37_checked box5498_15_gram38_checked

def box5498_15_gram26 : Tree 12 := .split 4 0x3261613021306032 2 8 (-187221046937460) box5498_15_gram27 box5498_15_gram36
private theorem box5498_15_gram26_checked : box5498_15_gram26.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram26_run box5498_15_gram26_left_eq box5498_15_gram26_right_eq box5498_15_gram27_checked box5498_15_gram36_checked

private def box5498_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram25_right.bind (run row5498Orientation.signs 8 0x6132603232102130321021303210213032102130))).map Grid.toRows)
private def box5498_15_gram41_run0 : Option (Grid 12) := box5498_15_gram41_run0Rows.map Grid.ofRows
private theorem box5498_15_gram41_run0_eq : (box5498_15_gram25_right.bind (run row5498Orientation.signs 8 0x6132603232102130321021303210213032102130)) = box5498_15_gram41_run0 := by decide +kernel

private def box5498_15_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram41_run0.bind (run row5498Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box5498_15_gram41_run8 : Option (Grid 12) := box5498_15_gram41_run8Rows.map Grid.ofRows
private theorem box5498_15_gram41_run8_eq : (box5498_15_gram41_run0.bind (run row5498Orientation.signs 2 0x61326032)) = box5498_15_gram41_run8 := by decide +kernel

private theorem box5498_15_gram41_run : box5498_15_gram25_right.bind (run row5498Orientation.signs 10 0x6132603232102130321021303210213032102130) = box5498_15_gram41_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x6132603232102130321021303210213032102130 box5498_15_gram41_run0_eq (box5498_15_gram41_run8_eq)

private def box5498_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram41_run8 0 0 2 8 (-187221046937460) false).map Grid.toRows)
private def box5498_15_gram41_left : Option (Grid 12) := box5498_15_gram41_leftRows.map Grid.ofRows
private theorem box5498_15_gram41_left_eq : splitChild? row5498Orientation.signs box5498_15_gram41_run8 0 0 2 8 (-187221046937460) false = box5498_15_gram41_left := by decide +kernel

private def box5498_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram41_run8 0 0 2 8 (-187221046937460) true).map Grid.toRows)
private def box5498_15_gram41_right : Option (Grid 12) := box5498_15_gram41_rightRows.map Grid.ofRows
private theorem box5498_15_gram41_right_eq : splitChild? row5498Orientation.signs box5498_15_gram41_run8 0 0 2 8 (-187221046937460) true = box5498_15_gram41_right := by decide +kernel

private def box5498_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram41_left.bind (run row5498Orientation.signs 8 0x431075b8b582536240214285b2836582816286528632))).map Grid.toRows)
private def box5498_15_gram42_run0 : Option (Grid 12) := box5498_15_gram42_run0Rows.map Grid.ofRows
private theorem box5498_15_gram42_run0_eq : (box5498_15_gram41_left.bind (run row5498Orientation.signs 8 0x431075b8b582536240214285b2836582816286528632)) = box5498_15_gram42_run0 := by decide +kernel

private def box5498_15_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram42_run0.bind (run row5498Orientation.signs 3 0x431075b8b582))).map Grid.toRows)
private def box5498_15_gram42_run8 : Option (Grid 12) := box5498_15_gram42_run8Rows.map Grid.ofRows
private theorem box5498_15_gram42_run8_eq : (box5498_15_gram42_run0.bind (run row5498Orientation.signs 3 0x431075b8b582)) = box5498_15_gram42_run8 := by decide +kernel

private theorem box5498_15_gram42_run : box5498_15_gram41_left.bind (run row5498Orientation.signs 11 0x431075b8b582536240214285b2836582816286528632) = box5498_15_gram42_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x431075b8b582536240214285b2836582816286528632 box5498_15_gram42_run0_eq (box5498_15_gram42_run8_eq)

private def box5498_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram42_run8 0 0 3 8 (93977199178329) false).map Grid.toRows)
private def box5498_15_gram42_left : Option (Grid 12) := box5498_15_gram42_leftRows.map Grid.ofRows
private theorem box5498_15_gram42_left_eq : splitChild? row5498Orientation.signs box5498_15_gram42_run8 0 0 3 8 (93977199178329) false = box5498_15_gram42_left := by decide +kernel

private def box5498_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram42_run8 0 0 3 8 (93977199178329) true).map Grid.toRows)
private def box5498_15_gram42_right : Option (Grid 12) := box5498_15_gram42_rightRows.map Grid.ofRows
private theorem box5498_15_gram42_right_eq : splitChild? row5498Orientation.signs box5498_15_gram42_run8 0 0 3 8 (93977199178329) true = box5498_15_gram42_right := by decide +kernel

private def box5498_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram42_left.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_15_gram43_run0 : Option (Grid 12) := box5498_15_gram43_run0Rows.map Grid.ofRows
private theorem box5498_15_gram43_run0_eq : (box5498_15_gram42_left.bind (run row5498Orientation.signs 1 0x5387)) = box5498_15_gram43_run0 := by decide +kernel

private theorem box5498_15_gram43_run : box5498_15_gram42_left.bind (run row5498Orientation.signs 1 0x5387) = box5498_15_gram43_run0 :=
  box5498_15_gram43_run0_eq

private def box5498_15_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram43_run0 0 0 2 8 (-198459952293450) false).map Grid.toRows)
private def box5498_15_gram43_left : Option (Grid 12) := box5498_15_gram43_leftRows.map Grid.ofRows
private theorem box5498_15_gram43_left_eq : splitChild? row5498Orientation.signs box5498_15_gram43_run0 0 0 2 8 (-198459952293450) false = box5498_15_gram43_left := by decide +kernel

private def box5498_15_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram43_run0 0 0 2 8 (-198459952293450) true).map Grid.toRows)
private def box5498_15_gram43_right : Option (Grid 12) := box5498_15_gram43_rightRows.map Grid.ofRows
private theorem box5498_15_gram43_right_eq : splitChild? row5498Orientation.signs box5498_15_gram43_run0 0 0 2 8 (-198459952293450) true = box5498_15_gram43_right := by decide +kernel

private def box5498_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram43_left.bind (run row5498Orientation.signs 8 0x5432432142b85387b4534253435175b051205387b365b5825362b06250625142438175b842b84285b2835063b5826582816286528632))).map Grid.toRows)
private def box5498_15_gram44_run0 : Option (Grid 12) := box5498_15_gram44_run0Rows.map Grid.ofRows
private theorem box5498_15_gram44_run0_eq : (box5498_15_gram43_left.bind (run row5498Orientation.signs 8 0x5432432142b85387b4534253435175b051205387b365b5825362b06250625142438175b842b84285b2835063b5826582816286528632)) = box5498_15_gram44_run0 := by decide +kernel

private def box5498_15_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram44_run0.bind (run row5498Orientation.signs 8 0x5432432142b85387b4534253435175b051205387b365b5825362b06250625142438175b842b8))).map Grid.toRows)
private def box5498_15_gram44_run8 : Option (Grid 12) := box5498_15_gram44_run8Rows.map Grid.ofRows
private theorem box5498_15_gram44_run8_eq : (box5498_15_gram44_run0.bind (run row5498Orientation.signs 8 0x5432432142b85387b4534253435175b051205387b365b5825362b06250625142438175b842b8)) = box5498_15_gram44_run8 := by decide +kernel

private def box5498_15_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram44_run8.bind (run row5498Orientation.signs 8 0x5432432142b85387b4534253435175b051205387b365))).map Grid.toRows)
private def box5498_15_gram44_run16 : Option (Grid 12) := box5498_15_gram44_run16Rows.map Grid.ofRows
private theorem box5498_15_gram44_run16_eq : (box5498_15_gram44_run8.bind (run row5498Orientation.signs 8 0x5432432142b85387b4534253435175b051205387b365)) = box5498_15_gram44_run16 := by decide +kernel

private def box5498_15_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram44_run16.bind (run row5498Orientation.signs 3 0x5432432142b8))).map Grid.toRows)
private def box5498_15_gram44_run24 : Option (Grid 12) := box5498_15_gram44_run24Rows.map Grid.ofRows
private theorem box5498_15_gram44_run24_eq : (box5498_15_gram44_run16.bind (run row5498Orientation.signs 3 0x5432432142b8)) = box5498_15_gram44_run24 := by decide +kernel

private theorem box5498_15_gram44_run : box5498_15_gram43_left.bind (run row5498Orientation.signs 27 0x5432432142b85387b4534253435175b051205387b365b5825362b06250625142438175b842b84285b2835063b5826582816286528632) = box5498_15_gram44_run24 :=
  run_from_eq row5498Orientation.signs 8 19 0x5432432142b85387b4534253435175b051205387b365b5825362b06250625142438175b842b84285b2835063b5826582816286528632 box5498_15_gram44_run0_eq (run_from_eq row5498Orientation.signs 8 11 0x5432432142b85387b4534253435175b051205387b365b5825362b06250625142438175b842b8 box5498_15_gram44_run8_eq (run_from_eq row5498Orientation.signs 8 3 0x5432432142b85387b4534253435175b051205387b365 box5498_15_gram44_run16_eq (box5498_15_gram44_run24_eq)))

def box5498_15_gram44 : Tree 12 := .close 27 0x5432432142b85387b4534253435175b051205387b365b5825362b06250625142438175b842b84285b2835063b5826582816286528632
private theorem box5498_15_gram44_checked : box5498_15_gram44.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram43_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram44_run (by decide +kernel)

private def box5498_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram43_right.bind (run row5498Orientation.signs 8 0x5432432142b84283b453432142b85387b365438175b8b582658253828132))).map Grid.toRows)
private def box5498_15_gram45_run0 : Option (Grid 12) := box5498_15_gram45_run0Rows.map Grid.ofRows
private theorem box5498_15_gram45_run0_eq : (box5498_15_gram43_right.bind (run row5498Orientation.signs 8 0x5432432142b84283b453432142b85387b365438175b8b582658253828132)) = box5498_15_gram45_run0 := by decide +kernel

private def box5498_15_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram45_run0.bind (run row5498Orientation.signs 7 0x5432432142b84283b453432142b8))).map Grid.toRows)
private def box5498_15_gram45_run8 : Option (Grid 12) := box5498_15_gram45_run8Rows.map Grid.ofRows
private theorem box5498_15_gram45_run8_eq : (box5498_15_gram45_run0.bind (run row5498Orientation.signs 7 0x5432432142b84283b453432142b8)) = box5498_15_gram45_run8 := by decide +kernel

private theorem box5498_15_gram45_run : box5498_15_gram43_right.bind (run row5498Orientation.signs 15 0x5432432142b84283b453432142b85387b365438175b8b582658253828132) = box5498_15_gram45_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x5432432142b84283b453432142b85387b365438175b8b582658253828132 box5498_15_gram45_run0_eq (box5498_15_gram45_run8_eq)

def box5498_15_gram45 : Tree 12 := .close 15 0x5432432142b84283b453432142b85387b365438175b8b582658253828132
private theorem box5498_15_gram45_checked : box5498_15_gram45.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram43_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram45_run (by decide +kernel)

def box5498_15_gram43 : Tree 12 := .split 1 0x5387 2 8 (-198459952293450) box5498_15_gram44 box5498_15_gram45
private theorem box5498_15_gram43_checked : box5498_15_gram43.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram42_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram43_run box5498_15_gram43_left_eq box5498_15_gram43_right_eq box5498_15_gram44_checked box5498_15_gram45_checked

private def box5498_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram42_right.bind (run row5498Orientation.signs 8 0x4261642164b842b8b453425364514351532051205063645251426532425153205120506353626532538775b0b5825362b0625062514242b8b28365828632))).map Grid.toRows)
private def box5498_15_gram46_run0 : Option (Grid 12) := box5498_15_gram46_run0Rows.map Grid.ofRows
private theorem box5498_15_gram46_run0_eq : (box5498_15_gram42_right.bind (run row5498Orientation.signs 8 0x4261642164b842b8b453425364514351532051205063645251426532425153205120506353626532538775b0b5825362b0625062514242b8b28365828632)) = box5498_15_gram46_run0 := by decide +kernel

private def box5498_15_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram46_run0.bind (run row5498Orientation.signs 8 0x4261642164b842b8b453425364514351532051205063645251426532425153205120506353626532538775b0b582))).map Grid.toRows)
private def box5498_15_gram46_run8 : Option (Grid 12) := box5498_15_gram46_run8Rows.map Grid.ofRows
private theorem box5498_15_gram46_run8_eq : (box5498_15_gram46_run0.bind (run row5498Orientation.signs 8 0x4261642164b842b8b453425364514351532051205063645251426532425153205120506353626532538775b0b582)) = box5498_15_gram46_run8 := by decide +kernel

private def box5498_15_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram46_run8.bind (run row5498Orientation.signs 8 0x4261642164b842b8b4534253645143515320512050636452514265324251))).map Grid.toRows)
private def box5498_15_gram46_run16 : Option (Grid 12) := box5498_15_gram46_run16Rows.map Grid.ofRows
private theorem box5498_15_gram46_run16_eq : (box5498_15_gram46_run8.bind (run row5498Orientation.signs 8 0x4261642164b842b8b4534253645143515320512050636452514265324251)) = box5498_15_gram46_run16 := by decide +kernel

private def box5498_15_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram46_run16.bind (run row5498Orientation.signs 7 0x4261642164b842b8b45342536451))).map Grid.toRows)
private def box5498_15_gram46_run24 : Option (Grid 12) := box5498_15_gram46_run24Rows.map Grid.ofRows
private theorem box5498_15_gram46_run24_eq : (box5498_15_gram46_run16.bind (run row5498Orientation.signs 7 0x4261642164b842b8b45342536451)) = box5498_15_gram46_run24 := by decide +kernel

private theorem box5498_15_gram46_run : box5498_15_gram42_right.bind (run row5498Orientation.signs 31 0x4261642164b842b8b453425364514351532051205063645251426532425153205120506353626532538775b0b5825362b0625062514242b8b28365828632) = box5498_15_gram46_run24 :=
  run_from_eq row5498Orientation.signs 8 23 0x4261642164b842b8b453425364514351532051205063645251426532425153205120506353626532538775b0b5825362b0625062514242b8b28365828632 box5498_15_gram46_run0_eq (run_from_eq row5498Orientation.signs 8 15 0x4261642164b842b8b453425364514351532051205063645251426532425153205120506353626532538775b0b582 box5498_15_gram46_run8_eq (run_from_eq row5498Orientation.signs 8 7 0x4261642164b842b8b4534253645143515320512050636452514265324251 box5498_15_gram46_run16_eq (box5498_15_gram46_run24_eq)))

def box5498_15_gram46 : Tree 12 := .close 31 0x4261642164b842b8b453425364514351532051205063645251426532425153205120506353626532538775b0b5825362b0625062514242b8b28365828632
private theorem box5498_15_gram46_checked : box5498_15_gram46.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram46_run (by decide +kernel)

def box5498_15_gram42 : Tree 12 := .split 11 0x431075b8b582536240214285b2836582816286528632 3 8 (93977199178329) box5498_15_gram43 box5498_15_gram46
private theorem box5498_15_gram42_checked : box5498_15_gram42.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram42_run box5498_15_gram42_left_eq box5498_15_gram42_right_eq box5498_15_gram43_checked box5498_15_gram46_checked

private def box5498_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram41_right.bind (run row5498Orientation.signs 4 0x5362658281628632))).map Grid.toRows)
private def box5498_15_gram47_run0 : Option (Grid 12) := box5498_15_gram47_run0Rows.map Grid.ofRows
private theorem box5498_15_gram47_run0_eq : (box5498_15_gram41_right.bind (run row5498Orientation.signs 4 0x5362658281628632)) = box5498_15_gram47_run0 := by decide +kernel

private theorem box5498_15_gram47_run : box5498_15_gram41_right.bind (run row5498Orientation.signs 4 0x5362658281628632) = box5498_15_gram47_run0 :=
  box5498_15_gram47_run0_eq

private def box5498_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram47_run0 0 0 3 8 (93977199178329) false).map Grid.toRows)
private def box5498_15_gram47_left : Option (Grid 12) := box5498_15_gram47_leftRows.map Grid.ofRows
private theorem box5498_15_gram47_left_eq : splitChild? row5498Orientation.signs box5498_15_gram47_run0 0 0 3 8 (93977199178329) false = box5498_15_gram47_left := by decide +kernel

private def box5498_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram47_run0 0 0 3 8 (93977199178329) true).map Grid.toRows)
private def box5498_15_gram47_right : Option (Grid 12) := box5498_15_gram47_rightRows.map Grid.ofRows
private theorem box5498_15_gram47_right_eq : splitChild? row5498Orientation.signs box5498_15_gram47_run0 0 0 3 8 (93977199178329) true = box5498_15_gram47_right := by decide +kernel

private def box5498_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram47_left.bind (run row5498Orientation.signs 3 0x748343818132))).map Grid.toRows)
private def box5498_15_gram48_run0 : Option (Grid 12) := box5498_15_gram48_run0Rows.map Grid.ofRows
private theorem box5498_15_gram48_run0_eq : (box5498_15_gram47_left.bind (run row5498Orientation.signs 3 0x748343818132)) = box5498_15_gram48_run0 := by decide +kernel

private theorem box5498_15_gram48_run : box5498_15_gram47_left.bind (run row5498Orientation.signs 3 0x748343818132) = box5498_15_gram48_run0 :=
  box5498_15_gram48_run0_eq

private def box5498_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram48_run0 0 0 2 8 (-175982141581470) false).map Grid.toRows)
private def box5498_15_gram48_left : Option (Grid 12) := box5498_15_gram48_leftRows.map Grid.ofRows
private theorem box5498_15_gram48_left_eq : splitChild? row5498Orientation.signs box5498_15_gram48_run0 0 0 2 8 (-175982141581470) false = box5498_15_gram48_left := by decide +kernel

private def box5498_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram48_run0 0 0 2 8 (-175982141581470) true).map Grid.toRows)
private def box5498_15_gram48_right : Option (Grid 12) := box5498_15_gram48_rightRows.map Grid.ofRows
private theorem box5498_15_gram48_right_eq : splitChild? row5498Orientation.signs box5498_15_gram48_run0 0 0 2 8 (-175982141581470) true = box5498_15_gram48_right := by decide +kernel

private def box5498_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram48_left.bind (run row5498Orientation.signs 4 0x8532538775435382))).map Grid.toRows)
private def box5498_15_gram49_run0 : Option (Grid 12) := box5498_15_gram49_run0Rows.map Grid.ofRows
private theorem box5498_15_gram49_run0_eq : (box5498_15_gram48_left.bind (run row5498Orientation.signs 4 0x8532538775435382)) = box5498_15_gram49_run0 := by decide +kernel

private theorem box5498_15_gram49_run : box5498_15_gram48_left.bind (run row5498Orientation.signs 4 0x8532538775435382) = box5498_15_gram49_run0 :=
  box5498_15_gram49_run0_eq

def box5498_15_gram49 : Tree 12 := .close 4 0x8532538775435382
private theorem box5498_15_gram49_checked : box5498_15_gram49.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram49_run (by decide +kernel)

private def box5498_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram48_right.bind (run row5498Orientation.signs 3 0x853253875382))).map Grid.toRows)
private def box5498_15_gram50_run0 : Option (Grid 12) := box5498_15_gram50_run0Rows.map Grid.ofRows
private theorem box5498_15_gram50_run0_eq : (box5498_15_gram48_right.bind (run row5498Orientation.signs 3 0x853253875382)) = box5498_15_gram50_run0 := by decide +kernel

private theorem box5498_15_gram50_run : box5498_15_gram48_right.bind (run row5498Orientation.signs 3 0x853253875382) = box5498_15_gram50_run0 :=
  box5498_15_gram50_run0_eq

def box5498_15_gram50 : Tree 12 := .close 3 0x853253875382
private theorem box5498_15_gram50_checked : box5498_15_gram50.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram50_run (by decide +kernel)

def box5498_15_gram48 : Tree 12 := .split 3 0x748343818132 2 8 (-175982141581470) box5498_15_gram49 box5498_15_gram50
private theorem box5498_15_gram48_checked : box5498_15_gram48.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram48_run box5498_15_gram48_left_eq box5498_15_gram48_right_eq box5498_15_gram49_checked box5498_15_gram50_checked

private def box5498_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram47_right.bind (run row5498Orientation.signs 1 0xb283))).map Grid.toRows)
private def box5498_15_gram51_run0 : Option (Grid 12) := box5498_15_gram51_run0Rows.map Grid.ofRows
private theorem box5498_15_gram51_run0_eq : (box5498_15_gram47_right.bind (run row5498Orientation.signs 1 0xb283)) = box5498_15_gram51_run0 := by decide +kernel

private theorem box5498_15_gram51_run : box5498_15_gram47_right.bind (run row5498Orientation.signs 1 0xb283) = box5498_15_gram51_run0 :=
  box5498_15_gram51_run0_eq

private def box5498_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram51_run0 0 0 2 8 (-175982141581470) false).map Grid.toRows)
private def box5498_15_gram51_left : Option (Grid 12) := box5498_15_gram51_leftRows.map Grid.ofRows
private theorem box5498_15_gram51_left_eq : splitChild? row5498Orientation.signs box5498_15_gram51_run0 0 0 2 8 (-175982141581470) false = box5498_15_gram51_left := by decide +kernel

private def box5498_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram51_run0 0 0 2 8 (-175982141581470) true).map Grid.toRows)
private def box5498_15_gram51_right : Option (Grid 12) := box5498_15_gram51_rightRows.map Grid.ofRows
private theorem box5498_15_gram51_right_eq : splitChild? row5498Orientation.signs box5498_15_gram51_run0 0 0 2 8 (-175982141581470) true = box5498_15_gram51_right := by decide +kernel

private def box5498_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram51_left.bind (run row5498Orientation.signs 8 0x5432432142b8b46542836453643143215387438175b864b842b84285b283b5826582816286528632))).map Grid.toRows)
private def box5498_15_gram52_run0 : Option (Grid 12) := box5498_15_gram52_run0Rows.map Grid.ofRows
private theorem box5498_15_gram52_run0_eq : (box5498_15_gram51_left.bind (run row5498Orientation.signs 8 0x5432432142b8b46542836453643143215387438175b864b842b84285b283b5826582816286528632)) = box5498_15_gram52_run0 := by decide +kernel

private def box5498_15_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram52_run0.bind (run row5498Orientation.signs 8 0x5432432142b8b46542836453643143215387438175b864b8))).map Grid.toRows)
private def box5498_15_gram52_run8 : Option (Grid 12) := box5498_15_gram52_run8Rows.map Grid.ofRows
private theorem box5498_15_gram52_run8_eq : (box5498_15_gram52_run0.bind (run row5498Orientation.signs 8 0x5432432142b8b46542836453643143215387438175b864b8)) = box5498_15_gram52_run8 := by decide +kernel

private def box5498_15_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram52_run8.bind (run row5498Orientation.signs 4 0x5432432142b8b465))).map Grid.toRows)
private def box5498_15_gram52_run16 : Option (Grid 12) := box5498_15_gram52_run16Rows.map Grid.ofRows
private theorem box5498_15_gram52_run16_eq : (box5498_15_gram52_run8.bind (run row5498Orientation.signs 4 0x5432432142b8b465)) = box5498_15_gram52_run16 := by decide +kernel

private theorem box5498_15_gram52_run : box5498_15_gram51_left.bind (run row5498Orientation.signs 20 0x5432432142b8b46542836453643143215387438175b864b842b84285b283b5826582816286528632) = box5498_15_gram52_run16 :=
  run_from_eq row5498Orientation.signs 8 12 0x5432432142b8b46542836453643143215387438175b864b842b84285b283b5826582816286528632 box5498_15_gram52_run0_eq (run_from_eq row5498Orientation.signs 8 4 0x5432432142b8b46542836453643143215387438175b864b8 box5498_15_gram52_run8_eq (box5498_15_gram52_run16_eq))

def box5498_15_gram52 : Tree 12 := .close 20 0x5432432142b8b46542836453643143215387438175b864b842b84285b283b5826582816286528632
private theorem box5498_15_gram52_checked : box5498_15_gram52.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram51_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram52_run (by decide +kernel)

private def box5498_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram51_right.bind (run row5498Orientation.signs 8 0x543243214270423042b87285b46564537543653264314031432153877483538253624381723175b864b842b8b582658286328132))).map Grid.toRows)
private def box5498_15_gram53_run0 : Option (Grid 12) := box5498_15_gram53_run0Rows.map Grid.ofRows
private theorem box5498_15_gram53_run0_eq : (box5498_15_gram51_right.bind (run row5498Orientation.signs 8 0x543243214270423042b87285b46564537543653264314031432153877483538253624381723175b864b842b8b582658286328132)) = box5498_15_gram53_run0 := by decide +kernel

private def box5498_15_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram53_run0.bind (run row5498Orientation.signs 8 0x543243214270423042b87285b46564537543653264314031432153877483538253624381))).map Grid.toRows)
private def box5498_15_gram53_run8 : Option (Grid 12) := box5498_15_gram53_run8Rows.map Grid.ofRows
private theorem box5498_15_gram53_run8_eq : (box5498_15_gram53_run0.bind (run row5498Orientation.signs 8 0x543243214270423042b87285b46564537543653264314031432153877483538253624381)) = box5498_15_gram53_run8 := by decide +kernel

private def box5498_15_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram53_run8.bind (run row5498Orientation.signs 8 0x543243214270423042b87285b465645375436532))).map Grid.toRows)
private def box5498_15_gram53_run16 : Option (Grid 12) := box5498_15_gram53_run16Rows.map Grid.ofRows
private theorem box5498_15_gram53_run16_eq : (box5498_15_gram53_run8.bind (run row5498Orientation.signs 8 0x543243214270423042b87285b465645375436532)) = box5498_15_gram53_run16 := by decide +kernel

private def box5498_15_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram53_run16.bind (run row5498Orientation.signs 2 0x54324321))).map Grid.toRows)
private def box5498_15_gram53_run24 : Option (Grid 12) := box5498_15_gram53_run24Rows.map Grid.ofRows
private theorem box5498_15_gram53_run24_eq : (box5498_15_gram53_run16.bind (run row5498Orientation.signs 2 0x54324321)) = box5498_15_gram53_run24 := by decide +kernel

private theorem box5498_15_gram53_run : box5498_15_gram51_right.bind (run row5498Orientation.signs 26 0x543243214270423042b87285b46564537543653264314031432153877483538253624381723175b864b842b8b582658286328132) = box5498_15_gram53_run24 :=
  run_from_eq row5498Orientation.signs 8 18 0x543243214270423042b87285b46564537543653264314031432153877483538253624381723175b864b842b8b582658286328132 box5498_15_gram53_run0_eq (run_from_eq row5498Orientation.signs 8 10 0x543243214270423042b87285b46564537543653264314031432153877483538253624381 box5498_15_gram53_run8_eq (run_from_eq row5498Orientation.signs 8 2 0x543243214270423042b87285b465645375436532 box5498_15_gram53_run16_eq (box5498_15_gram53_run24_eq)))

def box5498_15_gram53 : Tree 12 := .close 26 0x543243214270423042b87285b46564537543653264314031432153877483538253624381723175b864b842b8b582658286328132
private theorem box5498_15_gram53_checked : box5498_15_gram53.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram51_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram53_run (by decide +kernel)

def box5498_15_gram51 : Tree 12 := .split 1 0xb283 2 8 (-175982141581470) box5498_15_gram52 box5498_15_gram53
private theorem box5498_15_gram51_checked : box5498_15_gram51.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram47_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram51_run box5498_15_gram51_left_eq box5498_15_gram51_right_eq box5498_15_gram52_checked box5498_15_gram53_checked

def box5498_15_gram47 : Tree 12 := .split 4 0x5362658281628632 3 8 (93977199178329) box5498_15_gram48 box5498_15_gram51
private theorem box5498_15_gram47_checked : box5498_15_gram47.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram47_run box5498_15_gram47_left_eq box5498_15_gram47_right_eq box5498_15_gram48_checked box5498_15_gram51_checked

def box5498_15_gram41 : Tree 12 := .split 10 0x6132603232102130321021303210213032102130 2 8 (-187221046937460) box5498_15_gram42 box5498_15_gram47
private theorem box5498_15_gram41_checked : box5498_15_gram41.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram25_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram41_run box5498_15_gram41_left_eq box5498_15_gram41_right_eq box5498_15_gram42_checked box5498_15_gram47_checked

def box5498_15_gram25 : Tree 12 := .split 1 0x5387 2 3 (88202709844687) box5498_15_gram26 box5498_15_gram41
private theorem box5498_15_gram25_checked : box5498_15_gram25.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram25_run box5498_15_gram25_left_eq box5498_15_gram25_right_eq box5498_15_gram26_checked box5498_15_gram41_checked

def box5498_15_gram3 : Tree 12 := .split 0 0x0 3 8 (72610256770087) box5498_15_gram4 box5498_15_gram25
private theorem box5498_15_gram3_checked : box5498_15_gram3.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram3_run box5498_15_gram3_left_eq box5498_15_gram3_right_eq box5498_15_gram4_checked box5498_15_gram25_checked

private theorem box5498_15_gram54_run : box5498_15_gram2_right.bind (run row5498Orientation.signs 0 0x0) = box5498_15_gram2_right :=
  run_from_zero row5498Orientation.signs 0 box5498_15_gram2_right

private def box5498_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram2_right 0 0 3 8 (72610256770087) false).map Grid.toRows)
private def box5498_15_gram54_left : Option (Grid 12) := box5498_15_gram54_leftRows.map Grid.ofRows
private theorem box5498_15_gram54_left_eq : splitChild? row5498Orientation.signs box5498_15_gram2_right 0 0 3 8 (72610256770087) false = box5498_15_gram54_left := by decide +kernel

private def box5498_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram2_right 0 0 3 8 (72610256770087) true).map Grid.toRows)
private def box5498_15_gram54_right : Option (Grid 12) := box5498_15_gram54_rightRows.map Grid.ofRows
private theorem box5498_15_gram54_right_eq : splitChild? row5498Orientation.signs box5498_15_gram2_right 0 0 3 8 (72610256770087) true = box5498_15_gram54_right := by decide +kernel

private def box5498_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram54_left.bind (run row5498Orientation.signs 2 0x53878073))).map Grid.toRows)
private def box5498_15_gram55_run0 : Option (Grid 12) := box5498_15_gram55_run0Rows.map Grid.ofRows
private theorem box5498_15_gram55_run0_eq : (box5498_15_gram54_left.bind (run row5498Orientation.signs 2 0x53878073)) = box5498_15_gram55_run0 := by decide +kernel

private theorem box5498_15_gram55_run : box5498_15_gram54_left.bind (run row5498Orientation.signs 2 0x53878073) = box5498_15_gram55_run0 :=
  box5498_15_gram55_run0_eq

private def box5498_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram55_run0 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5498_15_gram55_left : Option (Grid 12) := box5498_15_gram55_leftRows.map Grid.ofRows
private theorem box5498_15_gram55_left_eq : splitChild? row5498Orientation.signs box5498_15_gram55_run0 0 0 2 3 (88202709844687) false = box5498_15_gram55_left := by decide +kernel

private def box5498_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram55_run0 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5498_15_gram55_right : Option (Grid 12) := box5498_15_gram55_rightRows.map Grid.ofRows
private theorem box5498_15_gram55_right_eq : splitChild? row5498Orientation.signs box5498_15_gram55_run0 0 0 2 3 (88202709844687) true = box5498_15_gram55_right := by decide +kernel

private def box5498_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram55_left.bind (run row5498Orientation.signs 8 0x723121307183326161302130728575a4748381326032438132616130813260322130))).map Grid.toRows)
private def box5498_15_gram56_run0 : Option (Grid 12) := box5498_15_gram56_run0Rows.map Grid.ofRows
private theorem box5498_15_gram56_run0_eq : (box5498_15_gram55_left.bind (run row5498Orientation.signs 8 0x723121307183326161302130728575a4748381326032438132616130813260322130)) = box5498_15_gram56_run0 := by decide +kernel

private def box5498_15_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram56_run0.bind (run row5498Orientation.signs 8 0x723121307183326161302130728575a47483))).map Grid.toRows)
private def box5498_15_gram56_run8 : Option (Grid 12) := box5498_15_gram56_run8Rows.map Grid.ofRows
private theorem box5498_15_gram56_run8_eq : (box5498_15_gram56_run0.bind (run row5498Orientation.signs 8 0x723121307183326161302130728575a47483)) = box5498_15_gram56_run8 := by decide +kernel

private def box5498_15_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram56_run8.bind (run row5498Orientation.signs 1 0x7231))).map Grid.toRows)
private def box5498_15_gram56_run16 : Option (Grid 12) := box5498_15_gram56_run16Rows.map Grid.ofRows
private theorem box5498_15_gram56_run16_eq : (box5498_15_gram56_run8.bind (run row5498Orientation.signs 1 0x7231)) = box5498_15_gram56_run16 := by decide +kernel

private theorem box5498_15_gram56_run : box5498_15_gram55_left.bind (run row5498Orientation.signs 17 0x723121307183326161302130728575a4748381326032438132616130813260322130) = box5498_15_gram56_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x723121307183326161302130728575a4748381326032438132616130813260322130 box5498_15_gram56_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x723121307183326161302130728575a47483 box5498_15_gram56_run8_eq (box5498_15_gram56_run16_eq))

private def box5498_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram56_run16 0 0 2 8 (-142265425513501) false).map Grid.toRows)
private def box5498_15_gram56_left : Option (Grid 12) := box5498_15_gram56_leftRows.map Grid.ofRows
private theorem box5498_15_gram56_left_eq : splitChild? row5498Orientation.signs box5498_15_gram56_run16 0 0 2 8 (-142265425513501) false = box5498_15_gram56_left := by decide +kernel

private def box5498_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram56_run16 0 0 2 8 (-142265425513501) true).map Grid.toRows)
private def box5498_15_gram56_right : Option (Grid 12) := box5498_15_gram56_rightRows.map Grid.ofRows
private theorem box5498_15_gram56_right_eq : splitChild? row5498Orientation.signs box5498_15_gram56_run16 0 0 2 8 (-142265425513501) true = box5498_15_gram56_right := by decide +kernel

private def box5498_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram56_left.bind (run row5498Orientation.signs 7 0x3172713272857583538253626582))).map Grid.toRows)
private def box5498_15_gram57_run0 : Option (Grid 12) := box5498_15_gram57_run0Rows.map Grid.ofRows
private theorem box5498_15_gram57_run0_eq : (box5498_15_gram56_left.bind (run row5498Orientation.signs 7 0x3172713272857583538253626582)) = box5498_15_gram57_run0 := by decide +kernel

private theorem box5498_15_gram57_run : box5498_15_gram56_left.bind (run row5498Orientation.signs 7 0x3172713272857583538253626582) = box5498_15_gram57_run0 :=
  box5498_15_gram57_run0_eq

def box5498_15_gram57 : Tree 12 := .close 7 0x3172713272857583538253626582
private theorem box5498_15_gram57_checked : box5498_15_gram57.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram56_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram57_run (by decide +kernel)

private def box5498_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram56_right.bind (run row5498Orientation.signs 7 0x7132728072857082807280628632))).map Grid.toRows)
private def box5498_15_gram58_run0 : Option (Grid 12) := box5498_15_gram58_run0Rows.map Grid.ofRows
private theorem box5498_15_gram58_run0_eq : (box5498_15_gram56_right.bind (run row5498Orientation.signs 7 0x7132728072857082807280628632)) = box5498_15_gram58_run0 := by decide +kernel

private theorem box5498_15_gram58_run : box5498_15_gram56_right.bind (run row5498Orientation.signs 7 0x7132728072857082807280628632) = box5498_15_gram58_run0 :=
  box5498_15_gram58_run0_eq

def box5498_15_gram58 : Tree 12 := .close 7 0x7132728072857082807280628632
private theorem box5498_15_gram58_checked : box5498_15_gram58.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram58_run (by decide +kernel)

def box5498_15_gram56 : Tree 12 := .split 17 0x723121307183326161302130728575a4748381326032438132616130813260322130 2 8 (-142265425513501) box5498_15_gram57 box5498_15_gram58
private theorem box5498_15_gram56_checked : box5498_15_gram56.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram56_run box5498_15_gram56_left_eq box5498_15_gram56_right_eq box5498_15_gram57_checked box5498_15_gram58_checked

private def box5498_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram55_right.bind (run row5498Orientation.signs 8 0x723142103210b497728575a47483718343814031213032108132438121303210213032102130321081322130))).map Grid.toRows)
private def box5498_15_gram59_run0 : Option (Grid 12) := box5498_15_gram59_run0Rows.map Grid.ofRows
private theorem box5498_15_gram59_run0_eq : (box5498_15_gram55_right.bind (run row5498Orientation.signs 8 0x723142103210b497728575a47483718343814031213032108132438121303210213032102130321081322130)) = box5498_15_gram59_run0 := by decide +kernel

private def box5498_15_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram59_run0.bind (run row5498Orientation.signs 8 0x723142103210b497728575a474837183438140312130321081324381))).map Grid.toRows)
private def box5498_15_gram59_run8 : Option (Grid 12) := box5498_15_gram59_run8Rows.map Grid.ofRows
private theorem box5498_15_gram59_run8_eq : (box5498_15_gram59_run0.bind (run row5498Orientation.signs 8 0x723142103210b497728575a474837183438140312130321081324381)) = box5498_15_gram59_run8 := by decide +kernel

private def box5498_15_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram59_run8.bind (run row5498Orientation.signs 6 0x723142103210b497728575a4))).map Grid.toRows)
private def box5498_15_gram59_run16 : Option (Grid 12) := box5498_15_gram59_run16Rows.map Grid.ofRows
private theorem box5498_15_gram59_run16_eq : (box5498_15_gram59_run8.bind (run row5498Orientation.signs 6 0x723142103210b497728575a4)) = box5498_15_gram59_run16 := by decide +kernel

private theorem box5498_15_gram59_run : box5498_15_gram55_right.bind (run row5498Orientation.signs 22 0x723142103210b497728575a47483718343814031213032108132438121303210213032102130321081322130) = box5498_15_gram59_run16 :=
  run_from_eq row5498Orientation.signs 8 14 0x723142103210b497728575a47483718343814031213032108132438121303210213032102130321081322130 box5498_15_gram59_run0_eq (run_from_eq row5498Orientation.signs 8 6 0x723142103210b497728575a474837183438140312130321081324381 box5498_15_gram59_run8_eq (box5498_15_gram59_run16_eq))

private def box5498_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram59_run16 0 0 2 8 (-142265425513501) false).map Grid.toRows)
private def box5498_15_gram59_left : Option (Grid 12) := box5498_15_gram59_leftRows.map Grid.ofRows
private theorem box5498_15_gram59_left_eq : splitChild? row5498Orientation.signs box5498_15_gram59_run16 0 0 2 8 (-142265425513501) false = box5498_15_gram59_left := by decide +kernel

private def box5498_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram59_run16 0 0 2 8 (-142265425513501) true).map Grid.toRows)
private def box5498_15_gram59_right : Option (Grid 12) := box5498_15_gram59_rightRows.map Grid.ofRows
private theorem box5498_15_gram59_right_eq : splitChild? row5498Orientation.signs box5498_15_gram59_run16 0 0 2 8 (-142265425513501) true = box5498_15_gram59_right := by decide +kernel

private def box5498_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram59_left.bind (run row5498Orientation.signs 8 0x54205087428375427431403143214230428340834031432142b880328021))).map Grid.toRows)
private def box5498_15_gram60_run0 : Option (Grid 12) := box5498_15_gram60_run0Rows.map Grid.ofRows
private theorem box5498_15_gram60_run0_eq : (box5498_15_gram59_left.bind (run row5498Orientation.signs 8 0x54205087428375427431403143214230428340834031432142b880328021)) = box5498_15_gram60_run0 := by decide +kernel

private def box5498_15_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram60_run0.bind (run row5498Orientation.signs 7 0x5420508742837542743140314321))).map Grid.toRows)
private def box5498_15_gram60_run8 : Option (Grid 12) := box5498_15_gram60_run8Rows.map Grid.ofRows
private theorem box5498_15_gram60_run8_eq : (box5498_15_gram60_run0.bind (run row5498Orientation.signs 7 0x5420508742837542743140314321)) = box5498_15_gram60_run8 := by decide +kernel

private theorem box5498_15_gram60_run : box5498_15_gram59_left.bind (run row5498Orientation.signs 15 0x54205087428375427431403143214230428340834031432142b880328021) = box5498_15_gram60_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x54205087428375427431403143214230428340834031432142b880328021 box5498_15_gram60_run0_eq (box5498_15_gram60_run8_eq)

def box5498_15_gram60 : Tree 12 := .close 15 0x54205087428375427431403143214230428340834031432142b880328021
private theorem box5498_15_gram60_checked : box5498_15_gram60.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram60_run (by decide +kernel)

private def box5498_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram59_right.bind (run row5498Orientation.signs 5 0x87308320708280328021))).map Grid.toRows)
private def box5498_15_gram61_run0 : Option (Grid 12) := box5498_15_gram61_run0Rows.map Grid.ofRows
private theorem box5498_15_gram61_run0_eq : (box5498_15_gram59_right.bind (run row5498Orientation.signs 5 0x87308320708280328021)) = box5498_15_gram61_run0 := by decide +kernel

private theorem box5498_15_gram61_run : box5498_15_gram59_right.bind (run row5498Orientation.signs 5 0x87308320708280328021) = box5498_15_gram61_run0 :=
  box5498_15_gram61_run0_eq

def box5498_15_gram61 : Tree 12 := .close 5 0x87308320708280328021
private theorem box5498_15_gram61_checked : box5498_15_gram61.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram61_run (by decide +kernel)

def box5498_15_gram59 : Tree 12 := .split 22 0x723142103210b497728575a47483718343814031213032108132438121303210213032102130321081322130 2 8 (-142265425513501) box5498_15_gram60 box5498_15_gram61
private theorem box5498_15_gram59_checked : box5498_15_gram59.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram59_run box5498_15_gram59_left_eq box5498_15_gram59_right_eq box5498_15_gram60_checked box5498_15_gram61_checked

def box5498_15_gram55 : Tree 12 := .split 2 0x53878073 2 3 (88202709844687) box5498_15_gram56 box5498_15_gram59
private theorem box5498_15_gram55_checked : box5498_15_gram55.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram55_run box5498_15_gram55_left_eq box5498_15_gram55_right_eq box5498_15_gram56_checked box5498_15_gram59_checked

private def box5498_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram54_right.bind (run row5498Orientation.signs 1 0x5387))).map Grid.toRows)
private def box5498_15_gram62_run0 : Option (Grid 12) := box5498_15_gram62_run0Rows.map Grid.ofRows
private theorem box5498_15_gram62_run0_eq : (box5498_15_gram54_right.bind (run row5498Orientation.signs 1 0x5387)) = box5498_15_gram62_run0 := by decide +kernel

private theorem box5498_15_gram62_run : box5498_15_gram54_right.bind (run row5498Orientation.signs 1 0x5387) = box5498_15_gram62_run0 :=
  box5498_15_gram62_run0_eq

private def box5498_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram62_run0 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5498_15_gram62_left : Option (Grid 12) := box5498_15_gram62_leftRows.map Grid.ofRows
private theorem box5498_15_gram62_left_eq : splitChild? row5498Orientation.signs box5498_15_gram62_run0 0 0 2 3 (88202709844687) false = box5498_15_gram62_left := by decide +kernel

private def box5498_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram62_run0 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5498_15_gram62_right : Option (Grid 12) := box5498_15_gram62_rightRows.map Grid.ofRows
private theorem box5498_15_gram62_right_eq : splitChild? row5498Orientation.signs box5498_15_gram62_run0 0 0 2 3 (88202709844687) true = box5498_15_gram62_right := by decide +kernel

private def box5498_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram62_left.bind (run row5498Orientation.signs 2 0x32612130))).map Grid.toRows)
private def box5498_15_gram63_run0 : Option (Grid 12) := box5498_15_gram63_run0Rows.map Grid.ofRows
private theorem box5498_15_gram63_run0_eq : (box5498_15_gram62_left.bind (run row5498Orientation.signs 2 0x32612130)) = box5498_15_gram63_run0 := by decide +kernel

private theorem box5498_15_gram63_run : box5498_15_gram62_left.bind (run row5498Orientation.signs 2 0x32612130) = box5498_15_gram63_run0 :=
  box5498_15_gram63_run0_eq

private def box5498_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram63_run0 0 0 2 8 (-142265425513501) false).map Grid.toRows)
private def box5498_15_gram63_left : Option (Grid 12) := box5498_15_gram63_leftRows.map Grid.ofRows
private theorem box5498_15_gram63_left_eq : splitChild? row5498Orientation.signs box5498_15_gram63_run0 0 0 2 8 (-142265425513501) false = box5498_15_gram63_left := by decide +kernel

private def box5498_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram63_run0 0 0 2 8 (-142265425513501) true).map Grid.toRows)
private def box5498_15_gram63_right : Option (Grid 12) := box5498_15_gram63_rightRows.map Grid.ofRows
private theorem box5498_15_gram63_right_eq : splitChild? row5498Orientation.signs box5498_15_gram63_run0 0 0 2 8 (-142265425513501) true = box5498_15_gram63_right := by decide +kernel

private def box5498_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram63_left.bind (run row5498Orientation.signs 5 0x32855382536265828632))).map Grid.toRows)
private def box5498_15_gram64_run0 : Option (Grid 12) := box5498_15_gram64_run0Rows.map Grid.ofRows
private theorem box5498_15_gram64_run0_eq : (box5498_15_gram63_left.bind (run row5498Orientation.signs 5 0x32855382536265828632)) = box5498_15_gram64_run0 := by decide +kernel

private theorem box5498_15_gram64_run : box5498_15_gram63_left.bind (run row5498Orientation.signs 5 0x32855382536265828632) = box5498_15_gram64_run0 :=
  box5498_15_gram64_run0_eq

def box5498_15_gram64 : Tree 12 := .close 5 0x32855382536265828632
private theorem box5498_15_gram64_checked : box5498_15_gram64.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram64_run (by decide +kernel)

private def box5498_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram63_right.bind (run row5498Orientation.signs 5 0x82535382536265828632))).map Grid.toRows)
private def box5498_15_gram65_run0 : Option (Grid 12) := box5498_15_gram65_run0Rows.map Grid.ofRows
private theorem box5498_15_gram65_run0_eq : (box5498_15_gram63_right.bind (run row5498Orientation.signs 5 0x82535382536265828632)) = box5498_15_gram65_run0 := by decide +kernel

private theorem box5498_15_gram65_run : box5498_15_gram63_right.bind (run row5498Orientation.signs 5 0x82535382536265828632) = box5498_15_gram65_run0 :=
  box5498_15_gram65_run0_eq

def box5498_15_gram65 : Tree 12 := .close 5 0x82535382536265828632
private theorem box5498_15_gram65_checked : box5498_15_gram65.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram65_run (by decide +kernel)

def box5498_15_gram63 : Tree 12 := .split 2 0x32612130 2 8 (-142265425513501) box5498_15_gram64 box5498_15_gram65
private theorem box5498_15_gram63_checked : box5498_15_gram63.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram63_run box5498_15_gram63_left_eq box5498_15_gram63_right_eq box5498_15_gram64_checked box5498_15_gram65_checked

private def box5498_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram62_right.bind (run row5498Orientation.signs 8 0x806286326032438140313210213032108132438121303210813221303210816286322130))).map Grid.toRows)
private def box5498_15_gram66_run0 : Option (Grid 12) := box5498_15_gram66_run0Rows.map Grid.ofRows
private theorem box5498_15_gram66_run0_eq : (box5498_15_gram62_right.bind (run row5498Orientation.signs 8 0x806286326032438140313210213032108132438121303210813221303210816286322130)) = box5498_15_gram66_run0 := by decide +kernel

private def box5498_15_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram66_run0.bind (run row5498Orientation.signs 8 0x8062863260324381403132102130321081324381))).map Grid.toRows)
private def box5498_15_gram66_run8 : Option (Grid 12) := box5498_15_gram66_run8Rows.map Grid.ofRows
private theorem box5498_15_gram66_run8_eq : (box5498_15_gram66_run0.bind (run row5498Orientation.signs 8 0x8062863260324381403132102130321081324381)) = box5498_15_gram66_run8 := by decide +kernel

private def box5498_15_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram66_run8.bind (run row5498Orientation.signs 2 0x80628632))).map Grid.toRows)
private def box5498_15_gram66_run16 : Option (Grid 12) := box5498_15_gram66_run16Rows.map Grid.ofRows
private theorem box5498_15_gram66_run16_eq : (box5498_15_gram66_run8.bind (run row5498Orientation.signs 2 0x80628632)) = box5498_15_gram66_run16 := by decide +kernel

private theorem box5498_15_gram66_run : box5498_15_gram62_right.bind (run row5498Orientation.signs 18 0x806286326032438140313210213032108132438121303210813221303210816286322130) = box5498_15_gram66_run16 :=
  run_from_eq row5498Orientation.signs 8 10 0x806286326032438140313210213032108132438121303210813221303210816286322130 box5498_15_gram66_run0_eq (run_from_eq row5498Orientation.signs 8 2 0x8062863260324381403132102130321081324381 box5498_15_gram66_run8_eq (box5498_15_gram66_run16_eq))

private def box5498_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram66_run16 0 0 2 8 (-142265425513501) false).map Grid.toRows)
private def box5498_15_gram66_left : Option (Grid 12) := box5498_15_gram66_leftRows.map Grid.ofRows
private theorem box5498_15_gram66_left_eq : splitChild? row5498Orientation.signs box5498_15_gram66_run16 0 0 2 8 (-142265425513501) false = box5498_15_gram66_left := by decide +kernel

private def box5498_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram66_run16 0 0 2 8 (-142265425513501) true).map Grid.toRows)
private def box5498_15_gram66_right : Option (Grid 12) := box5498_15_gram66_rightRows.map Grid.ofRows
private theorem box5498_15_gram66_right_eq : splitChild? row5498Orientation.signs box5498_15_gram66_run16 0 0 2 8 (-142265425513501) true = box5498_15_gram66_right := by decide +kernel

private def box5498_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram66_left.bind (run row5498Orientation.signs 8 0x4031432142104031432142105362403142b865828132))).map Grid.toRows)
private def box5498_15_gram67_run0 : Option (Grid 12) := box5498_15_gram67_run0Rows.map Grid.ofRows
private theorem box5498_15_gram67_run0_eq : (box5498_15_gram66_left.bind (run row5498Orientation.signs 8 0x4031432142104031432142105362403142b865828132)) = box5498_15_gram67_run0 := by decide +kernel

private def box5498_15_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram67_run0.bind (run row5498Orientation.signs 3 0x403143214210))).map Grid.toRows)
private def box5498_15_gram67_run8 : Option (Grid 12) := box5498_15_gram67_run8Rows.map Grid.ofRows
private theorem box5498_15_gram67_run8_eq : (box5498_15_gram67_run0.bind (run row5498Orientation.signs 3 0x403143214210)) = box5498_15_gram67_run8 := by decide +kernel

private theorem box5498_15_gram67_run : box5498_15_gram66_left.bind (run row5498Orientation.signs 11 0x4031432142104031432142105362403142b865828132) = box5498_15_gram67_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x4031432142104031432142105362403142b865828132 box5498_15_gram67_run0_eq (box5498_15_gram67_run8_eq)

private def box5498_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram67_run8 0 0 3 8 (93977199178329) false).map Grid.toRows)
private def box5498_15_gram67_left : Option (Grid 12) := box5498_15_gram67_leftRows.map Grid.ofRows
private theorem box5498_15_gram67_left_eq : splitChild? row5498Orientation.signs box5498_15_gram67_run8 0 0 3 8 (93977199178329) false = box5498_15_gram67_left := by decide +kernel

private def box5498_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram67_run8 0 0 3 8 (93977199178329) true).map Grid.toRows)
private def box5498_15_gram67_right : Option (Grid 12) := box5498_15_gram67_rightRows.map Grid.ofRows
private theorem box5498_15_gram67_right_eq : splitChild? row5498Orientation.signs box5498_15_gram67_run8 0 0 3 8 (93977199178329) true = box5498_15_gram67_right := by decide +kernel

private def box5498_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram67_left.bind (run row5498Orientation.signs 8 0x75837543538283525342432142302130431053873285748342834083538280324381))).map Grid.toRows)
private def box5498_15_gram68_run0 : Option (Grid 12) := box5498_15_gram68_run0Rows.map Grid.ofRows
private theorem box5498_15_gram68_run0_eq : (box5498_15_gram67_left.bind (run row5498Orientation.signs 8 0x75837543538283525342432142302130431053873285748342834083538280324381)) = box5498_15_gram68_run0 := by decide +kernel

private def box5498_15_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram68_run0.bind (run row5498Orientation.signs 8 0x758375435382835253424321423021304310))).map Grid.toRows)
private def box5498_15_gram68_run8 : Option (Grid 12) := box5498_15_gram68_run8Rows.map Grid.ofRows
private theorem box5498_15_gram68_run8_eq : (box5498_15_gram68_run0.bind (run row5498Orientation.signs 8 0x758375435382835253424321423021304310)) = box5498_15_gram68_run8 := by decide +kernel

private def box5498_15_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram68_run8.bind (run row5498Orientation.signs 1 0x7583))).map Grid.toRows)
private def box5498_15_gram68_run16 : Option (Grid 12) := box5498_15_gram68_run16Rows.map Grid.ofRows
private theorem box5498_15_gram68_run16_eq : (box5498_15_gram68_run8.bind (run row5498Orientation.signs 1 0x7583)) = box5498_15_gram68_run16 := by decide +kernel

private theorem box5498_15_gram68_run : box5498_15_gram67_left.bind (run row5498Orientation.signs 17 0x75837543538283525342432142302130431053873285748342834083538280324381) = box5498_15_gram68_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x75837543538283525342432142302130431053873285748342834083538280324381 box5498_15_gram68_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x758375435382835253424321423021304310 box5498_15_gram68_run8_eq (box5498_15_gram68_run16_eq))

def box5498_15_gram68 : Tree 12 := .close 17 0x75837543538283525342432142302130431053873285748342834083538280324381
private theorem box5498_15_gram68_checked : box5498_15_gram68.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram68_run (by decide +kernel)

private def box5498_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram67_right.bind (run row5498Orientation.signs 8 0x32877285758372837543538253627231432142b853877483b283718365828632))).map Grid.toRows)
private def box5498_15_gram69_run0 : Option (Grid 12) := box5498_15_gram69_run0Rows.map Grid.ofRows
private theorem box5498_15_gram69_run0_eq : (box5498_15_gram67_right.bind (run row5498Orientation.signs 8 0x32877285758372837543538253627231432142b853877483b283718365828632)) = box5498_15_gram69_run0 := by decide +kernel

private def box5498_15_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram69_run0.bind (run row5498Orientation.signs 8 0x32877285758372837543538253627231))).map Grid.toRows)
private def box5498_15_gram69_run8 : Option (Grid 12) := box5498_15_gram69_run8Rows.map Grid.ofRows
private theorem box5498_15_gram69_run8_eq : (box5498_15_gram69_run0.bind (run row5498Orientation.signs 8 0x32877285758372837543538253627231)) = box5498_15_gram69_run8 := by decide +kernel

private theorem box5498_15_gram69_run : box5498_15_gram67_right.bind (run row5498Orientation.signs 16 0x32877285758372837543538253627231432142b853877483b283718365828632) = box5498_15_gram69_run8 :=
  run_from_eq row5498Orientation.signs 8 8 0x32877285758372837543538253627231432142b853877483b283718365828632 box5498_15_gram69_run0_eq (box5498_15_gram69_run8_eq)

def box5498_15_gram69 : Tree 12 := .close 16 0x32877285758372837543538253627231432142b853877483b283718365828632
private theorem box5498_15_gram69_checked : box5498_15_gram69.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram69_run (by decide +kernel)

def box5498_15_gram67 : Tree 12 := .split 11 0x4031432142104031432142105362403142b865828132 3 8 (93977199178329) box5498_15_gram68 box5498_15_gram69
private theorem box5498_15_gram67_checked : box5498_15_gram67.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram67_run box5498_15_gram67_left_eq box5498_15_gram67_right_eq box5498_15_gram68_checked box5498_15_gram69_checked

private def box5498_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram66_right.bind (run row5498Orientation.signs 8 0x547353427421432174804230748342835362723180314031432142b8728580324210))).map Grid.toRows)
private def box5498_15_gram70_run0 : Option (Grid 12) := box5498_15_gram70_run0Rows.map Grid.ofRows
private theorem box5498_15_gram70_run0_eq : (box5498_15_gram66_right.bind (run row5498Orientation.signs 8 0x547353427421432174804230748342835362723180314031432142b8728580324210)) = box5498_15_gram70_run0 := by decide +kernel

private def box5498_15_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram70_run0.bind (run row5498Orientation.signs 8 0x547353427421432174804230748342835362))).map Grid.toRows)
private def box5498_15_gram70_run8 : Option (Grid 12) := box5498_15_gram70_run8Rows.map Grid.ofRows
private theorem box5498_15_gram70_run8_eq : (box5498_15_gram70_run0.bind (run row5498Orientation.signs 8 0x547353427421432174804230748342835362)) = box5498_15_gram70_run8 := by decide +kernel

private def box5498_15_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram70_run8.bind (run row5498Orientation.signs 1 0x5473))).map Grid.toRows)
private def box5498_15_gram70_run16 : Option (Grid 12) := box5498_15_gram70_run16Rows.map Grid.ofRows
private theorem box5498_15_gram70_run16_eq : (box5498_15_gram70_run8.bind (run row5498Orientation.signs 1 0x5473)) = box5498_15_gram70_run16 := by decide +kernel

private theorem box5498_15_gram70_run : box5498_15_gram66_right.bind (run row5498Orientation.signs 17 0x547353427421432174804230748342835362723180314031432142b8728580324210) = box5498_15_gram70_run16 :=
  run_from_eq row5498Orientation.signs 8 9 0x547353427421432174804230748342835362723180314031432142b8728580324210 box5498_15_gram70_run0_eq (run_from_eq row5498Orientation.signs 8 1 0x547353427421432174804230748342835362 box5498_15_gram70_run8_eq (box5498_15_gram70_run16_eq))

def box5498_15_gram70 : Tree 12 := .close 17 0x547353427421432174804230748342835362723180314031432142b8728580324210
private theorem box5498_15_gram70_checked : box5498_15_gram70.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram70_run (by decide +kernel)

def box5498_15_gram66 : Tree 12 := .split 18 0x806286326032438140313210213032108132438121303210813221303210816286322130 2 8 (-142265425513501) box5498_15_gram67 box5498_15_gram70
private theorem box5498_15_gram66_checked : box5498_15_gram66.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram66_run box5498_15_gram66_left_eq box5498_15_gram66_right_eq box5498_15_gram67_checked box5498_15_gram70_checked

def box5498_15_gram62 : Tree 12 := .split 1 0x5387 2 3 (88202709844687) box5498_15_gram63 box5498_15_gram66
private theorem box5498_15_gram62_checked : box5498_15_gram62.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram62_run box5498_15_gram62_left_eq box5498_15_gram62_right_eq box5498_15_gram63_checked box5498_15_gram66_checked

def box5498_15_gram54 : Tree 12 := .split 0 0x0 3 8 (72610256770087) box5498_15_gram55 box5498_15_gram62
private theorem box5498_15_gram54_checked : box5498_15_gram54.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram54_run box5498_15_gram54_left_eq box5498_15_gram54_right_eq box5498_15_gram55_checked box5498_15_gram62_checked

def box5498_15_gram2 : Tree 12 := .split 0 0x0 2 8 (-164743236225480) box5498_15_gram3 box5498_15_gram54
theorem box5498_15_gram2_checked : box5498_15_gram2.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram2_run box5498_15_gram2_left_eq box5498_15_gram2_right_eq box5498_15_gram3_checked box5498_15_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
