module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30367Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30367 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30367_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30367Pattern row30367Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30367_0_start : Option (Grid 12) := box30367_0_startRows.map Grid.ofRows
private theorem box30367_0_start_eq : (some (angleStart row30367Pattern row30367Cuts (203787883138514, 204157319045446))) = box30367_0_start := by decide +kernel

private def box30367_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_0_start.bind (run row30367Orientation.signs 6 0x81a5a1b585baba9743866384))).map Grid.toRows)
private def box30367_0_gram0_run0 : Option (Grid 12) := box30367_0_gram0_run0Rows.map Grid.ofRows
private theorem box30367_0_gram0_run0_eq : (box30367_0_start.bind (run row30367Orientation.signs 6 0x81a5a1b585baba9743866384)) = box30367_0_gram0_run0 := by decide +kernel

private theorem box30367_0_gram0_run : box30367_0_start.bind (run row30367Orientation.signs 6 0x81a5a1b585baba9743866384) = box30367_0_gram0_run0 :=
  box30367_0_gram0_run0_eq

private def box30367_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_0_gram0_run0 0 0 4 5 (111320701832466) false).map Grid.toRows)
private def box30367_0_gram0_left : Option (Grid 12) := box30367_0_gram0_leftRows.map Grid.ofRows
private theorem box30367_0_gram0_left_eq : splitChild? row30367Orientation.signs box30367_0_gram0_run0 0 0 4 5 (111320701832466) false = box30367_0_gram0_left := by decide +kernel

private def box30367_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_0_gram0_run0 0 0 4 5 (111320701832466) true).map Grid.toRows)
private def box30367_0_gram0_right : Option (Grid 12) := box30367_0_gram0_rightRows.map Grid.ofRows
private theorem box30367_0_gram0_right_eq : splitChild? row30367Orientation.signs box30367_0_gram0_run0 0 0 4 5 (111320701832466) true = box30367_0_gram0_right := by decide +kernel

private def box30367_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_0_gram0_left.bind (run row30367Orientation.signs 4 0x4086608181a5a154))).map Grid.toRows)
private def box30367_0_gram1_run0 : Option (Grid 12) := box30367_0_gram1_run0Rows.map Grid.ofRows
private theorem box30367_0_gram1_run0_eq : (box30367_0_gram0_left.bind (run row30367Orientation.signs 4 0x4086608181a5a154)) = box30367_0_gram1_run0 := by decide +kernel

private theorem box30367_0_gram1_run : box30367_0_gram0_left.bind (run row30367Orientation.signs 4 0x4086608181a5a154) = box30367_0_gram1_run0 :=
  box30367_0_gram1_run0_eq

private def box30367_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_0_gram1_run0 0 0 5 6 (111320701832466) false).map Grid.toRows)
private def box30367_0_gram1_left : Option (Grid 12) := box30367_0_gram1_leftRows.map Grid.ofRows
private theorem box30367_0_gram1_left_eq : splitChild? row30367Orientation.signs box30367_0_gram1_run0 0 0 5 6 (111320701832466) false = box30367_0_gram1_left := by decide +kernel

private def box30367_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_0_gram1_run0 0 0 5 6 (111320701832466) true).map Grid.toRows)
private def box30367_0_gram1_right : Option (Grid 12) := box30367_0_gram1_rightRows.map Grid.ofRows
private theorem box30367_0_gram1_right_eq : splitChild? row30367Orientation.signs box30367_0_gram1_run0 0 0 5 6 (111320701832466) true = box30367_0_gram1_right := by decide +kernel

private def box30367_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_0_gram1_left.bind (run row30367Orientation.signs 4 0x5084408282b5b265))).map Grid.toRows)
private def box30367_0_gram2_run0 : Option (Grid 12) := box30367_0_gram2_run0Rows.map Grid.ofRows
private theorem box30367_0_gram2_run0_eq : (box30367_0_gram1_left.bind (run row30367Orientation.signs 4 0x5084408282b5b265)) = box30367_0_gram2_run0 := by decide +kernel

private theorem box30367_0_gram2_run : box30367_0_gram1_left.bind (run row30367Orientation.signs 4 0x5084408282b5b265) = box30367_0_gram2_run0 :=
  box30367_0_gram2_run0_eq

private def box30367_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_0_gram2_run0 0 0 4 5 (64902393225976) false).map Grid.toRows)
private def box30367_0_gram2_left : Option (Grid 12) := box30367_0_gram2_leftRows.map Grid.ofRows
private theorem box30367_0_gram2_left_eq : splitChild? row30367Orientation.signs box30367_0_gram2_run0 0 0 4 5 (64902393225976) false = box30367_0_gram2_left := by decide +kernel

private def box30367_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30367Orientation.signs box30367_0_gram2_run0 0 0 4 5 (64902393225976) true).map Grid.toRows)
private def box30367_0_gram2_right : Option (Grid 12) := box30367_0_gram2_rightRows.map Grid.ofRows
private theorem box30367_0_gram2_right_eq : splitChild? row30367Orientation.signs box30367_0_gram2_run0 0 0 4 5 (64902393225976) true = box30367_0_gram2_right := by decide +kernel

private def box30367_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_0_gram2_left.bind (run row30367Orientation.signs 9 0x842121808120821082b52184856482548154))).map Grid.toRows)
private def box30367_0_gram3_run0 : Option (Grid 12) := box30367_0_gram3_run0Rows.map Grid.ofRows
private theorem box30367_0_gram3_run0_eq : (box30367_0_gram2_left.bind (run row30367Orientation.signs 9 0x842121808120821082b52184856482548154)) = box30367_0_gram3_run0 := by decide +kernel

private theorem box30367_0_gram3_run : box30367_0_gram2_left.bind (run row30367Orientation.signs 9 0x842121808120821082b52184856482548154) = box30367_0_gram3_run0 :=
  box30367_0_gram3_run0_eq

def box30367_0_gram3 : Tree 12 := .close 9 0x842121808120821082b52184856482548154
private theorem box30367_0_gram3_checked : box30367_0_gram3.checkToFrom row30367Orientation.signs (fun _ => false) box30367_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box30367_0_gram3_run (by decide +kernel)

private def box30367_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_0_gram2_right.bind (run row30367Orientation.signs 21 0x8421218081204286218682b581a5618486b1854161802180816081a56082854082405084408140515041))).map Grid.toRows)
private def box30367_0_gram4_run0 : Option (Grid 12) := box30367_0_gram4_run0Rows.map Grid.ofRows
private theorem box30367_0_gram4_run0_eq : (box30367_0_gram2_right.bind (run row30367Orientation.signs 21 0x8421218081204286218682b581a5618486b1854161802180816081a56082854082405084408140515041)) = box30367_0_gram4_run0 := by decide +kernel

private theorem box30367_0_gram4_run : box30367_0_gram2_right.bind (run row30367Orientation.signs 21 0x8421218081204286218682b581a5618486b1854161802180816081a56082854082405084408140515041) = box30367_0_gram4_run0 :=
  box30367_0_gram4_run0_eq

def box30367_0_gram4 : Tree 12 := .close 21 0x8421218081204286218682b581a5618486b1854161802180816081a56082854082405084408140515041
private theorem box30367_0_gram4_checked : box30367_0_gram4.checkToFrom row30367Orientation.signs (fun _ => false) box30367_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box30367_0_gram4_run (by decide +kernel)

def box30367_0_gram2 : Tree 12 := .split 4 0x5084408282b5b265 4 5 (64902393225976) box30367_0_gram3 box30367_0_gram4
private theorem box30367_0_gram2_checked : box30367_0_gram2.checkToFrom row30367Orientation.signs (fun _ => false) box30367_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30367_0_gram2_run box30367_0_gram2_left_eq box30367_0_gram2_right_eq box30367_0_gram3_checked box30367_0_gram4_checked

private def box30367_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_0_gram1_right.bind (run row30367Orientation.signs 20 0x10b881a5b085b065508480545062b052605260814081b06150616180856081606510506260525061))).map Grid.toRows)
private def box30367_0_gram5_run0 : Option (Grid 12) := box30367_0_gram5_run0Rows.map Grid.ofRows
private theorem box30367_0_gram5_run0_eq : (box30367_0_gram1_right.bind (run row30367Orientation.signs 20 0x10b881a5b085b065508480545062b052605260814081b06150616180856081606510506260525061)) = box30367_0_gram5_run0 := by decide +kernel

private theorem box30367_0_gram5_run : box30367_0_gram1_right.bind (run row30367Orientation.signs 20 0x10b881a5b085b065508480545062b052605260814081b06150616180856081606510506260525061) = box30367_0_gram5_run0 :=
  box30367_0_gram5_run0_eq

def box30367_0_gram5 : Tree 12 := .close 20 0x10b881a5b085b065508480545062b052605260814081b06150616180856081606510506260525061
private theorem box30367_0_gram5_checked : box30367_0_gram5.checkToFrom row30367Orientation.signs (fun _ => false) box30367_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box30367_0_gram5_run (by decide +kernel)

def box30367_0_gram1 : Tree 12 := .split 4 0x4086608181a5a154 5 6 (111320701832466) box30367_0_gram2 box30367_0_gram5
private theorem box30367_0_gram1_checked : box30367_0_gram1.checkToFrom row30367Orientation.signs (fun _ => false) box30367_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30367_0_gram1_run box30367_0_gram1_left_eq box30367_0_gram1_right_eq box30367_0_gram2_checked box30367_0_gram5_checked

private def box30367_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30367_0_gram0_right.bind (run row30367Orientation.signs 19 0x608565438541534150418160316031405410408660825042504182404082405182b5b2545042))).map Grid.toRows)
private def box30367_0_gram6_run0 : Option (Grid 12) := box30367_0_gram6_run0Rows.map Grid.ofRows
private theorem box30367_0_gram6_run0_eq : (box30367_0_gram0_right.bind (run row30367Orientation.signs 19 0x608565438541534150418160316031405410408660825042504182404082405182b5b2545042)) = box30367_0_gram6_run0 := by decide +kernel

private theorem box30367_0_gram6_run : box30367_0_gram0_right.bind (run row30367Orientation.signs 19 0x608565438541534150418160316031405410408660825042504182404082405182b5b2545042) = box30367_0_gram6_run0 :=
  box30367_0_gram6_run0_eq

def box30367_0_gram6 : Tree 12 := .close 19 0x608565438541534150418160316031405410408660825042504182404082405182b5b2545042
private theorem box30367_0_gram6_checked : box30367_0_gram6.checkToFrom row30367Orientation.signs (fun _ => false) box30367_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box30367_0_gram6_run (by decide +kernel)

def box30367_0_gram0 : Tree 12 := .split 6 0x81a5a1b585baba9743866384 4 5 (111320701832466) box30367_0_gram1 box30367_0_gram6
private theorem box30367_0_gram0_checked : box30367_0_gram0.checkToFrom row30367Orientation.signs (fun _ => false) box30367_0_start = true :=
  Tree.checkToFrom_split_eq box30367_0_gram0_run box30367_0_gram0_left_eq box30367_0_gram0_right_eq box30367_0_gram1_checked box30367_0_gram6_checked

def box30367_0 : CoherenceTree 12 := .box box30367_0_gram0

theorem box30367_0_checked : box30367_0.withAngles row30367Pattern row30367Orientation.signs row30367Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30367Pattern) (s := row30367Orientation.signs) (cuts := row30367Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30367_0_gram0)
    box30367_0_start_eq box30367_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
