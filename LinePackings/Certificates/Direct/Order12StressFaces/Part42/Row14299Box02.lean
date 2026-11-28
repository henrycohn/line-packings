module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box14299_2_start : Option (Grid 12) := box14299_2_startRows.map Grid.ofRows
private theorem box14299_2_start_eq : (some (angleStart row14299Pattern row14299Cuts (204896190859312, 205265626766245))) = box14299_2_start := by decide +kernel

private def box14299_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_2_start.bind (run row14299Orientation.signs 9 0xb1842130321021303210a09343a121303210))).map Grid.toRows)
private def box14299_2_gram0_run0 : Option (Grid 12) := box14299_2_gram0_run0Rows.map Grid.ofRows
private theorem box14299_2_gram0_run0_eq : (box14299_2_start.bind (run row14299Orientation.signs 9 0xb1842130321021303210a09343a121303210)) = box14299_2_gram0_run0 := by decide +kernel

private theorem box14299_2_gram0_run : box14299_2_start.bind (run row14299Orientation.signs 9 0xb1842130321021303210a09343a121303210) = box14299_2_gram0_run0 :=
  box14299_2_gram0_run0_eq

private def box14299_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_2_gram0_run0 0 0 3 11 (-90867197594831) false).map Grid.toRows)
private def box14299_2_gram0_left : Option (Grid 12) := box14299_2_gram0_leftRows.map Grid.ofRows
private theorem box14299_2_gram0_left_eq : splitChild? row14299Orientation.signs box14299_2_gram0_run0 0 0 3 11 (-90867197594831) false = box14299_2_gram0_left := by decide +kernel

private def box14299_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_2_gram0_run0 0 0 3 11 (-90867197594831) true).map Grid.toRows)
private def box14299_2_gram0_right : Option (Grid 12) := box14299_2_gram0_rightRows.map Grid.ofRows
private theorem box14299_2_gram0_right_eq : splitChild? row14299Orientation.signs box14299_2_gram0_run0 0 0 3 11 (-90867197594831) true = box14299_2_gram0_right := by decide +kernel

private def box14299_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_2_gram0_left.bind (run row14299Orientation.signs 8 0x408184b0b09740314310b093b0814031))).map Grid.toRows)
private def box14299_2_gram1_run0 : Option (Grid 12) := box14299_2_gram1_run0Rows.map Grid.ofRows
private theorem box14299_2_gram1_run0_eq : (box14299_2_gram0_left.bind (run row14299Orientation.signs 8 0x408184b0b09740314310b093b0814031)) = box14299_2_gram1_run0 := by decide +kernel

private theorem box14299_2_gram1_run : box14299_2_gram0_left.bind (run row14299Orientation.signs 8 0x408184b0b09740314310b093b0814031) = box14299_2_gram1_run0 :=
  box14299_2_gram1_run0_eq

private def box14299_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_2_gram1_run0 0 0 3 4 (89325251884654) false).map Grid.toRows)
private def box14299_2_gram1_left : Option (Grid 12) := box14299_2_gram1_leftRows.map Grid.ofRows
private theorem box14299_2_gram1_left_eq : splitChild? row14299Orientation.signs box14299_2_gram1_run0 0 0 3 4 (89325251884654) false = box14299_2_gram1_left := by decide +kernel

private def box14299_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_2_gram1_run0 0 0 3 4 (89325251884654) true).map Grid.toRows)
private def box14299_2_gram1_right : Option (Grid 12) := box14299_2_gram1_rightRows.map Grid.ofRows
private theorem box14299_2_gram1_right_eq : splitChild? row14299Orientation.signs box14299_2_gram1_run0 0 0 3 4 (89325251884654) true = box14299_2_gram1_right := by decide +kernel

private def box14299_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_2_gram1_left.bind (run row14299Orientation.signs 16 0x40a990a4a05240315084a543508243a1a23184b05394a19453849143403184b0))).map Grid.toRows)
private def box14299_2_gram2_run0 : Option (Grid 12) := box14299_2_gram2_run0Rows.map Grid.ofRows
private theorem box14299_2_gram2_run0_eq : (box14299_2_gram1_left.bind (run row14299Orientation.signs 16 0x40a990a4a05240315084a543508243a1a23184b05394a19453849143403184b0)) = box14299_2_gram2_run0 := by decide +kernel

private theorem box14299_2_gram2_run : box14299_2_gram1_left.bind (run row14299Orientation.signs 16 0x40a990a4a05240315084a543508243a1a23184b05394a19453849143403184b0) = box14299_2_gram2_run0 :=
  box14299_2_gram2_run0_eq

def box14299_2_gram2 : Tree 12 := .close 16 0x40a990a4a05240315084a543508243a1a23184b05394a19453849143403184b0
private theorem box14299_2_gram2_checked : box14299_2_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box14299_2_gram2_run (by decide +kernel)

private def box14299_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_2_gram1_right.bind (run row14299Orientation.signs 14 0xb370b34070b990b79783b073b0434031b9409840b340431040314310))).map Grid.toRows)
private def box14299_2_gram3_run0 : Option (Grid 12) := box14299_2_gram3_run0Rows.map Grid.ofRows
private theorem box14299_2_gram3_run0_eq : (box14299_2_gram1_right.bind (run row14299Orientation.signs 14 0xb370b34070b990b79783b073b0434031b9409840b340431040314310)) = box14299_2_gram3_run0 := by decide +kernel

private theorem box14299_2_gram3_run : box14299_2_gram1_right.bind (run row14299Orientation.signs 14 0xb370b34070b990b79783b073b0434031b9409840b340431040314310) = box14299_2_gram3_run0 :=
  box14299_2_gram3_run0_eq

def box14299_2_gram3 : Tree 12 := .close 14 0xb370b34070b990b79783b073b0434031b9409840b340431040314310
private theorem box14299_2_gram3_checked : box14299_2_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_2_gram3_run (by decide +kernel)

def box14299_2_gram1 : Tree 12 := .split 8 0x408184b0b09740314310b093b0814031 3 4 (89325251884654) box14299_2_gram2 box14299_2_gram3
private theorem box14299_2_gram1_checked : box14299_2_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_2_gram1_run box14299_2_gram1_left_eq box14299_2_gram1_right_eq box14299_2_gram2_checked box14299_2_gram3_checked

private def box14299_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_2_gram0_right.bind (run row14299Orientation.signs 6 0x431040314310403143104031))).map Grid.toRows)
private def box14299_2_gram4_run0 : Option (Grid 12) := box14299_2_gram4_run0Rows.map Grid.ofRows
private theorem box14299_2_gram4_run0_eq : (box14299_2_gram0_right.bind (run row14299Orientation.signs 6 0x431040314310403143104031)) = box14299_2_gram4_run0 := by decide +kernel

private theorem box14299_2_gram4_run : box14299_2_gram0_right.bind (run row14299Orientation.signs 6 0x431040314310403143104031) = box14299_2_gram4_run0 :=
  box14299_2_gram4_run0_eq

private def box14299_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_2_gram4_run0 0 0 3 4 (89358010764164) false).map Grid.toRows)
private def box14299_2_gram4_left : Option (Grid 12) := box14299_2_gram4_leftRows.map Grid.ofRows
private theorem box14299_2_gram4_left_eq : splitChild? row14299Orientation.signs box14299_2_gram4_run0 0 0 3 4 (89358010764164) false = box14299_2_gram4_left := by decide +kernel

private def box14299_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_2_gram4_run0 0 0 3 4 (89358010764164) true).map Grid.toRows)
private def box14299_2_gram4_right : Option (Grid 12) := box14299_2_gram4_rightRows.map Grid.ofRows
private theorem box14299_2_gram4_right_eq : splitChild? row14299Orientation.signs box14299_2_gram4_run0 0 0 3 4 (89358010764164) true = box14299_2_gram4_right := by decide +kernel

private def box14299_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_2_gram4_left.bind (run row14299Orientation.signs 32 0xa062a23121303210219772a692856072a781a271827172a681a370939783a781a27172a6a89587b381a3a543a781a871a271539872a6a895a3948193a54343a1a781a731a2319840a830a895a3945394a194a094a54391434031))).map Grid.toRows)
private def box14299_2_gram5_run0 : Option (Grid 12) := box14299_2_gram5_run0Rows.map Grid.ofRows
private theorem box14299_2_gram5_run0_eq : (box14299_2_gram4_left.bind (run row14299Orientation.signs 32 0xa062a23121303210219772a692856072a781a271827172a681a370939783a781a27172a6a89587b381a3a543a781a871a271539872a6a895a3948193a54343a1a781a731a2319840a830a895a3945394a194a094a54391434031)) = box14299_2_gram5_run0 := by decide +kernel

private def box14299_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_2_gram5_run0.bind (run row14299Orientation.signs 13 0xa062a23121303210219772a692856072a781a271827172a681a3))).map Grid.toRows)
private def box14299_2_gram5_run32 : Option (Grid 12) := box14299_2_gram5_run32Rows.map Grid.ofRows
private theorem box14299_2_gram5_run32_eq : (box14299_2_gram5_run0.bind (run row14299Orientation.signs 13 0xa062a23121303210219772a692856072a781a271827172a681a3)) = box14299_2_gram5_run32 := by decide +kernel

private theorem box14299_2_gram5_run : box14299_2_gram4_left.bind (run row14299Orientation.signs 45 0xa062a23121303210219772a692856072a781a271827172a681a370939783a781a27172a6a89587b381a3a543a781a871a271539872a6a895a3948193a54343a1a781a731a2319840a830a895a3945394a194a094a54391434031) = box14299_2_gram5_run32 :=
  run_from_eq row14299Orientation.signs 32 13 0xa062a23121303210219772a692856072a781a271827172a681a370939783a781a27172a6a89587b381a3a543a781a871a271539872a6a895a3948193a54343a1a781a731a2319840a830a895a3945394a194a094a54391434031 box14299_2_gram5_run0_eq (box14299_2_gram5_run32_eq)

def box14299_2_gram5 : Tree 12 := .close 45 0xa062a23121303210219772a692856072a781a271827172a681a370939783a781a27172a6a89587b381a3a543a781a871a271539872a6a895a3948193a54343a1a781a731a2319840a830a895a3945394a194a094a54391434031
private theorem box14299_2_gram5_checked : box14299_2_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box14299_2_gram5_run (by decide +kernel)

private def box14299_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_2_gram4_right.bind (run row14299Orientation.signs 20 0x805282a1a841a8312150a830a394a194a09451845084819391439043508240319840843043104031))).map Grid.toRows)
private def box14299_2_gram6_run0 : Option (Grid 12) := box14299_2_gram6_run0Rows.map Grid.ofRows
private theorem box14299_2_gram6_run0_eq : (box14299_2_gram4_right.bind (run row14299Orientation.signs 20 0x805282a1a841a8312150a830a394a194a09451845084819391439043508240319840843043104031)) = box14299_2_gram6_run0 := by decide +kernel

private theorem box14299_2_gram6_run : box14299_2_gram4_right.bind (run row14299Orientation.signs 20 0x805282a1a841a8312150a830a394a194a09451845084819391439043508240319840843043104031) = box14299_2_gram6_run0 :=
  box14299_2_gram6_run0_eq

def box14299_2_gram6 : Tree 12 := .close 20 0x805282a1a841a8312150a830a394a194a09451845084819391439043508240319840843043104031
private theorem box14299_2_gram6_checked : box14299_2_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_2_gram6_run (by decide +kernel)

def box14299_2_gram4 : Tree 12 := .split 6 0x431040314310403143104031 3 4 (89358010764164) box14299_2_gram5 box14299_2_gram6
private theorem box14299_2_gram4_checked : box14299_2_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_2_gram4_run box14299_2_gram4_left_eq box14299_2_gram4_right_eq box14299_2_gram5_checked box14299_2_gram6_checked

def box14299_2_gram0 : Tree 12 := .split 9 0xb1842130321021303210a09343a121303210 3 11 (-90867197594831) box14299_2_gram1 box14299_2_gram4
private theorem box14299_2_gram0_checked : box14299_2_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_2_start = true :=
  Tree.checkToFrom_split_eq box14299_2_gram0_run box14299_2_gram0_left_eq box14299_2_gram0_right_eq box14299_2_gram1_checked box14299_2_gram4_checked

def box14299_2 : CoherenceTree 12 := .box box14299_2_gram0

theorem box14299_2_checked : box14299_2.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box14299_2_gram0)
    box14299_2_start_eq box14299_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
