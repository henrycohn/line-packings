module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17096Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17096 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17096_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17096Pattern row17096Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box17096_6_start : Option (Grid 12) := box17096_6_startRows.map Grid.ofRows
private theorem box17096_6_start_eq : (some (angleStart row17096Pattern row17096Cuts (206743370393976, 207112806300908))) = box17096_6_start := by decide +kernel

private def box17096_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_6_start.bind (run row17096Orientation.signs 9 0x7352613063b953b951a86597927551429460))).map Grid.toRows)
private def box17096_6_gram0_run0 : Option (Grid 12) := box17096_6_gram0_run0Rows.map Grid.ofRows
private theorem box17096_6_gram0_run0_eq : (box17096_6_start.bind (run row17096Orientation.signs 9 0x7352613063b953b951a86597927551429460)) = box17096_6_gram0_run0 := by decide +kernel

private theorem box17096_6_gram0_run : box17096_6_start.bind (run row17096Orientation.signs 9 0x7352613063b953b951a86597927551429460) = box17096_6_gram0_run0 :=
  box17096_6_gram0_run0_eq

private def box17096_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_6_gram0_run0 0 0 2 9 (-129366020148848) false).map Grid.toRows)
private def box17096_6_gram0_left : Option (Grid 12) := box17096_6_gram0_leftRows.map Grid.ofRows
private theorem box17096_6_gram0_left_eq : splitChild? row17096Orientation.signs box17096_6_gram0_run0 0 0 2 9 (-129366020148848) false = box17096_6_gram0_left := by decide +kernel

private def box17096_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_6_gram0_run0 0 0 2 9 (-129366020148848) true).map Grid.toRows)
private def box17096_6_gram0_right : Option (Grid 12) := box17096_6_gram0_rightRows.map Grid.ofRows
private theorem box17096_6_gram0_right_eq : splitChild? row17096Orientation.signs box17096_6_gram0_run0 0 0 2 9 (-129366020148848) true = box17096_6_gram0_right := by decide +kernel

private def box17096_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_6_gram0_left.bind (run row17096Orientation.signs 6 0xa28787a232b9a28787959832))).map Grid.toRows)
private def box17096_6_gram1_run0 : Option (Grid 12) := box17096_6_gram1_run0Rows.map Grid.ofRows
private theorem box17096_6_gram1_run0_eq : (box17096_6_gram0_left.bind (run row17096Orientation.signs 6 0xa28787a232b9a28787959832)) = box17096_6_gram1_run0 := by decide +kernel

private theorem box17096_6_gram1_run : box17096_6_gram0_left.bind (run row17096Orientation.signs 6 0xa28787a232b9a28787959832) = box17096_6_gram1_run0 :=
  box17096_6_gram1_run0_eq

private def box17096_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_6_gram1_run0 0 0 2 3 (62658811437059) false).map Grid.toRows)
private def box17096_6_gram1_left : Option (Grid 12) := box17096_6_gram1_leftRows.map Grid.ofRows
private theorem box17096_6_gram1_left_eq : splitChild? row17096Orientation.signs box17096_6_gram1_run0 0 0 2 3 (62658811437059) false = box17096_6_gram1_left := by decide +kernel

private def box17096_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_6_gram1_run0 0 0 2 3 (62658811437059) true).map Grid.toRows)
private def box17096_6_gram1_right : Option (Grid 12) := box17096_6_gram1_rightRows.map Grid.ofRows
private theorem box17096_6_gram1_right_eq : splitChild? row17096Orientation.signs box17096_6_gram1_run0 0 0 2 3 (62658811437059) true = box17096_6_gram1_right := by decide +kernel

private def box17096_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_6_gram1_left.bind (run row17096Orientation.signs 18 0x65a7a964a672a276a672a3b6a276a672a276a672a276a672a276a672a67171a571327362))).map Grid.toRows)
private def box17096_6_gram2_run0 : Option (Grid 12) := box17096_6_gram2_run0Rows.map Grid.ofRows
private theorem box17096_6_gram2_run0_eq : (box17096_6_gram1_left.bind (run row17096Orientation.signs 18 0x65a7a964a672a276a672a3b6a276a672a276a672a276a672a276a672a67171a571327362)) = box17096_6_gram2_run0 := by decide +kernel

private theorem box17096_6_gram2_run : box17096_6_gram1_left.bind (run row17096Orientation.signs 18 0x65a7a964a672a276a672a3b6a276a672a276a672a276a672a276a672a67171a571327362) = box17096_6_gram2_run0 :=
  box17096_6_gram2_run0_eq

private def box17096_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_6_gram2_run0 0 0 2 9 (-168239413224878) false).map Grid.toRows)
private def box17096_6_gram2_left : Option (Grid 12) := box17096_6_gram2_leftRows.map Grid.ofRows
private theorem box17096_6_gram2_left_eq : splitChild? row17096Orientation.signs box17096_6_gram2_run0 0 0 2 9 (-168239413224878) false = box17096_6_gram2_left := by decide +kernel

private def box17096_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_6_gram2_run0 0 0 2 9 (-168239413224878) true).map Grid.toRows)
private def box17096_6_gram2_right : Option (Grid 12) := box17096_6_gram2_rightRows.map Grid.ofRows
private theorem box17096_6_gram2_right_eq : splitChild? row17096Orientation.signs box17096_6_gram2_run0 0 0 2 9 (-168239413224878) true = box17096_6_gram2_right := by decide +kernel

private def box17096_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_6_gram2_left.bind (run row17096Orientation.signs 2 0x92656592))).map Grid.toRows)
private def box17096_6_gram3_run0 : Option (Grid 12) := box17096_6_gram3_run0Rows.map Grid.ofRows
private theorem box17096_6_gram3_run0_eq : (box17096_6_gram2_left.bind (run row17096Orientation.signs 2 0x92656592)) = box17096_6_gram3_run0 := by decide +kernel

private theorem box17096_6_gram3_run : box17096_6_gram2_left.bind (run row17096Orientation.signs 2 0x92656592) = box17096_6_gram3_run0 :=
  box17096_6_gram3_run0_eq

def box17096_6_gram3 : Tree 12 := .close 2 0x92656592
private theorem box17096_6_gram3_checked : box17096_6_gram3.checkToFrom row17096Orientation.signs (fun _ => false) box17096_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box17096_6_gram3_run (by decide +kernel)

private def box17096_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_6_gram2_right.bind (run row17096Orientation.signs 5 0x32a7a295a983a382a962))).map Grid.toRows)
private def box17096_6_gram4_run0 : Option (Grid 12) := box17096_6_gram4_run0Rows.map Grid.ofRows
private theorem box17096_6_gram4_run0_eq : (box17096_6_gram2_right.bind (run row17096Orientation.signs 5 0x32a7a295a983a382a962)) = box17096_6_gram4_run0 := by decide +kernel

private theorem box17096_6_gram4_run : box17096_6_gram2_right.bind (run row17096Orientation.signs 5 0x32a7a295a983a382a962) = box17096_6_gram4_run0 :=
  box17096_6_gram4_run0_eq

def box17096_6_gram4 : Tree 12 := .close 5 0x32a7a295a983a382a962
private theorem box17096_6_gram4_checked : box17096_6_gram4.checkToFrom row17096Orientation.signs (fun _ => false) box17096_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box17096_6_gram4_run (by decide +kernel)

def box17096_6_gram2 : Tree 12 := .split 18 0x65a7a964a672a276a672a3b6a276a672a276a672a276a672a276a672a67171a571327362 2 9 (-168239413224878) box17096_6_gram3 box17096_6_gram4
private theorem box17096_6_gram2_checked : box17096_6_gram2.checkToFrom row17096Orientation.signs (fun _ => false) box17096_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box17096_6_gram2_run box17096_6_gram2_left_eq box17096_6_gram2_right_eq box17096_6_gram3_checked box17096_6_gram4_checked

private def box17096_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_6_gram1_right.bind (run row17096Orientation.signs 14 0xa295a964a26494b3a9839463a672a6429832a2819231a32143212130))).map Grid.toRows)
private def box17096_6_gram5_run0 : Option (Grid 12) := box17096_6_gram5_run0Rows.map Grid.ofRows
private theorem box17096_6_gram5_run0_eq : (box17096_6_gram1_right.bind (run row17096Orientation.signs 14 0xa295a964a26494b3a9839463a672a6429832a2819231a32143212130)) = box17096_6_gram5_run0 := by decide +kernel

private theorem box17096_6_gram5_run : box17096_6_gram1_right.bind (run row17096Orientation.signs 14 0xa295a964a26494b3a9839463a672a6429832a2819231a32143212130) = box17096_6_gram5_run0 :=
  box17096_6_gram5_run0_eq

def box17096_6_gram5 : Tree 12 := .close 14 0xa295a964a26494b3a9839463a672a6429832a2819231a32143212130
private theorem box17096_6_gram5_checked : box17096_6_gram5.checkToFrom row17096Orientation.signs (fun _ => false) box17096_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box17096_6_gram5_run (by decide +kernel)

def box17096_6_gram1 : Tree 12 := .split 6 0xa28787a232b9a28787959832 2 3 (62658811437059) box17096_6_gram2 box17096_6_gram5
private theorem box17096_6_gram1_checked : box17096_6_gram1.checkToFrom row17096Orientation.signs (fun _ => false) box17096_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box17096_6_gram1_run box17096_6_gram1_left_eq box17096_6_gram1_right_eq box17096_6_gram2_checked box17096_6_gram5_checked

private def box17096_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_6_gram0_right.bind (run row17096Orientation.signs 5 0xa2873280b29594528042))).map Grid.toRows)
private def box17096_6_gram6_run0 : Option (Grid 12) := box17096_6_gram6_run0Rows.map Grid.ofRows
private theorem box17096_6_gram6_run0_eq : (box17096_6_gram0_right.bind (run row17096Orientation.signs 5 0xa2873280b29594528042)) = box17096_6_gram6_run0 := by decide +kernel

private theorem box17096_6_gram6_run : box17096_6_gram0_right.bind (run row17096Orientation.signs 5 0xa2873280b29594528042) = box17096_6_gram6_run0 :=
  box17096_6_gram6_run0_eq

private def box17096_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_6_gram6_run0 0 0 2 3 (81417494343824) false).map Grid.toRows)
private def box17096_6_gram6_left : Option (Grid 12) := box17096_6_gram6_leftRows.map Grid.ofRows
private theorem box17096_6_gram6_left_eq : splitChild? row17096Orientation.signs box17096_6_gram6_run0 0 0 2 3 (81417494343824) false = box17096_6_gram6_left := by decide +kernel

private def box17096_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_6_gram6_run0 0 0 2 3 (81417494343824) true).map Grid.toRows)
private def box17096_6_gram6_right : Option (Grid 12) := box17096_6_gram6_rightRows.map Grid.ofRows
private theorem box17096_6_gram6_right_eq : splitChild? row17096Orientation.signs box17096_6_gram6_run0 0 0 2 3 (81417494343824) true = box17096_6_gram6_right := by decide +kernel

private theorem box17096_6_gram7_run : box17096_6_gram6_left.bind (run row17096Orientation.signs 0 0x0) = box17096_6_gram6_left :=
  run_from_zero row17096Orientation.signs 0 box17096_6_gram6_left

private def box17096_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_6_gram6_left 0 0 2 9 (-90492627072818) false).map Grid.toRows)
private def box17096_6_gram7_left : Option (Grid 12) := box17096_6_gram7_leftRows.map Grid.ofRows
private theorem box17096_6_gram7_left_eq : splitChild? row17096Orientation.signs box17096_6_gram6_left 0 0 2 9 (-90492627072818) false = box17096_6_gram7_left := by decide +kernel

private def box17096_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17096Orientation.signs box17096_6_gram6_left 0 0 2 9 (-90492627072818) true).map Grid.toRows)
private def box17096_6_gram7_right : Option (Grid 12) := box17096_6_gram7_rightRows.map Grid.ofRows
private theorem box17096_6_gram7_right_eq : splitChild? row17096Orientation.signs box17096_6_gram6_left 0 0 2 9 (-90492627072818) true = box17096_6_gram7_right := by decide +kernel

private def box17096_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_6_gram7_left.bind (run row17096Orientation.signs 5 0x42b554a7756265927492))).map Grid.toRows)
private def box17096_6_gram8_run0 : Option (Grid 12) := box17096_6_gram8_run0Rows.map Grid.ofRows
private theorem box17096_6_gram8_run0_eq : (box17096_6_gram7_left.bind (run row17096Orientation.signs 5 0x42b554a7756265927492)) = box17096_6_gram8_run0 := by decide +kernel

private theorem box17096_6_gram8_run : box17096_6_gram7_left.bind (run row17096Orientation.signs 5 0x42b554a7756265927492) = box17096_6_gram8_run0 :=
  box17096_6_gram8_run0_eq

def box17096_6_gram8 : Tree 12 := .close 5 0x42b554a7756265927492
private theorem box17096_6_gram8_checked : box17096_6_gram8.checkToFrom row17096Orientation.signs (fun _ => false) box17096_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box17096_6_gram8_run (by decide +kernel)

private def box17096_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_6_gram7_right.bind (run row17096Orientation.signs 6 0x74a575a47492549294629452))).map Grid.toRows)
private def box17096_6_gram9_run0 : Option (Grid 12) := box17096_6_gram9_run0Rows.map Grid.ofRows
private theorem box17096_6_gram9_run0_eq : (box17096_6_gram7_right.bind (run row17096Orientation.signs 6 0x74a575a47492549294629452)) = box17096_6_gram9_run0 := by decide +kernel

private theorem box17096_6_gram9_run : box17096_6_gram7_right.bind (run row17096Orientation.signs 6 0x74a575a47492549294629452) = box17096_6_gram9_run0 :=
  box17096_6_gram9_run0_eq

def box17096_6_gram9 : Tree 12 := .close 6 0x74a575a47492549294629452
private theorem box17096_6_gram9_checked : box17096_6_gram9.checkToFrom row17096Orientation.signs (fun _ => false) box17096_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box17096_6_gram9_run (by decide +kernel)

def box17096_6_gram7 : Tree 12 := .split 0 0x0 2 9 (-90492627072818) box17096_6_gram8 box17096_6_gram9
private theorem box17096_6_gram7_checked : box17096_6_gram7.checkToFrom row17096Orientation.signs (fun _ => false) box17096_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box17096_6_gram7_run box17096_6_gram7_left_eq box17096_6_gram7_right_eq box17096_6_gram8_checked box17096_6_gram9_checked

private def box17096_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17096_6_gram6_right.bind (run row17096Orientation.signs 6 0xa276a672a642a28182302130))).map Grid.toRows)
private def box17096_6_gram10_run0 : Option (Grid 12) := box17096_6_gram10_run0Rows.map Grid.ofRows
private theorem box17096_6_gram10_run0_eq : (box17096_6_gram6_right.bind (run row17096Orientation.signs 6 0xa276a672a642a28182302130)) = box17096_6_gram10_run0 := by decide +kernel

private theorem box17096_6_gram10_run : box17096_6_gram6_right.bind (run row17096Orientation.signs 6 0xa276a672a642a28182302130) = box17096_6_gram10_run0 :=
  box17096_6_gram10_run0_eq

def box17096_6_gram10 : Tree 12 := .close 6 0xa276a672a642a28182302130
private theorem box17096_6_gram10_checked : box17096_6_gram10.checkToFrom row17096Orientation.signs (fun _ => false) box17096_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box17096_6_gram10_run (by decide +kernel)

def box17096_6_gram6 : Tree 12 := .split 5 0xa2873280b29594528042 2 3 (81417494343824) box17096_6_gram7 box17096_6_gram10
private theorem box17096_6_gram6_checked : box17096_6_gram6.checkToFrom row17096Orientation.signs (fun _ => false) box17096_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box17096_6_gram6_run box17096_6_gram6_left_eq box17096_6_gram6_right_eq box17096_6_gram7_checked box17096_6_gram10_checked

def box17096_6_gram0 : Tree 12 := .split 9 0x7352613063b953b951a86597927551429460 2 9 (-129366020148848) box17096_6_gram1 box17096_6_gram6
private theorem box17096_6_gram0_checked : box17096_6_gram0.checkToFrom row17096Orientation.signs (fun _ => false) box17096_6_start = true :=
  Tree.checkToFrom_split_eq box17096_6_gram0_run box17096_6_gram0_left_eq box17096_6_gram0_right_eq box17096_6_gram1_checked box17096_6_gram6_checked

def box17096_6 : CoherenceTree 12 := .box box17096_6_gram0

theorem box17096_6_checked : box17096_6.withAngles row17096Pattern row17096Orientation.signs row17096Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17096Pattern) (s := row17096Orientation.signs) (cuts := row17096Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box17096_6_gram0)
    box17096_6_start_eq box17096_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
