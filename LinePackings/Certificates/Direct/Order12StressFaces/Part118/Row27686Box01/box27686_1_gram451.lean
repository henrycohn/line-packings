module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram450_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_1_gram451_run0 : Option (Grid 12) := box27686_1_gram451_run0Rows.map Grid.ofRows
private theorem box27686_1_gram451_run0_eq : (box27686_1_gram450_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_1_gram451_run0 := by decide +kernel

private theorem box27686_1_gram451_run : box27686_1_gram450_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_1_gram451_run0 :=
  box27686_1_gram451_run0_eq

private def box27686_1_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram451_run0 0 0 1 10 (85399659460456) false).map Grid.toRows)
private def box27686_1_gram451_left : Option (Grid 12) := box27686_1_gram451_leftRows.map Grid.ofRows
private theorem box27686_1_gram451_left_eq : splitChild? row27686Orientation.signs box27686_1_gram451_run0 0 0 1 10 (85399659460456) false = box27686_1_gram451_left := by decide +kernel

private def box27686_1_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram451_run0 0 0 1 10 (85399659460456) true).map Grid.toRows)
private def box27686_1_gram451_right : Option (Grid 12) := box27686_1_gram451_rightRows.map Grid.ofRows
private theorem box27686_1_gram451_right_eq : splitChild? row27686Orientation.signs box27686_1_gram451_run0 0 0 1 10 (85399659460456) true = box27686_1_gram451_right := by decide +kernel

private def box27686_1_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram451_left.bind (run row27686Orientation.signs 11 0xa8718731817484a1a4818490983084a7807387a1a471))).map Grid.toRows)
private def box27686_1_gram452_run0 : Option (Grid 12) := box27686_1_gram452_run0Rows.map Grid.ofRows
private theorem box27686_1_gram452_run0_eq : (box27686_1_gram451_left.bind (run row27686Orientation.signs 11 0xa8718731817484a1a4818490983084a7807387a1a471)) = box27686_1_gram452_run0 := by decide +kernel

private theorem box27686_1_gram452_run : box27686_1_gram451_left.bind (run row27686Orientation.signs 11 0xa8718731817484a1a4818490983084a7807387a1a471) = box27686_1_gram452_run0 :=
  box27686_1_gram452_run0_eq

def box27686_1_gram452 : Tree 12 := .close 11 0xa8718731817484a1a4818490983084a7807387a1a471
private theorem box27686_1_gram452_checked : box27686_1_gram452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram451_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram452_run (by decide +kernel)

private def box27686_1_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram451_right.bind (run row27686Orientation.signs 32 0x8174817387a18490984081939173807387a140819871847187419031849084a79174819397839173807387a198718731917481939783917398719731917481939783917387a198719731917481939783917398719731917497839180984084a0a081a0518490983084a78073507387a175a1a471))).map Grid.toRows)
private def box27686_1_gram453_run0 : Option (Grid 12) := box27686_1_gram453_run0Rows.map Grid.ofRows
private theorem box27686_1_gram453_run0_eq : (box27686_1_gram451_right.bind (run row27686Orientation.signs 32 0x8174817387a18490984081939173807387a140819871847187419031849084a79174819397839173807387a198718731917481939783917398719731917481939783917387a198719731917481939783917398719731917497839180984084a0a081a0518490983084a78073507387a175a1a471)) = box27686_1_gram453_run0 := by decide +kernel

private def box27686_1_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram453_run0.bind (run row27686Orientation.signs 26 0x8174817387a18490984081939173807387a140819871847187419031849084a79174819397839173807387a19871873191748193))).map Grid.toRows)
private def box27686_1_gram453_run32 : Option (Grid 12) := box27686_1_gram453_run32Rows.map Grid.ofRows
private theorem box27686_1_gram453_run32_eq : (box27686_1_gram453_run0.bind (run row27686Orientation.signs 26 0x8174817387a18490984081939173807387a140819871847187419031849084a79174819397839173807387a19871873191748193)) = box27686_1_gram453_run32 := by decide +kernel

private theorem box27686_1_gram453_run : box27686_1_gram451_right.bind (run row27686Orientation.signs 58 0x8174817387a18490984081939173807387a140819871847187419031849084a79174819397839173807387a198718731917481939783917398719731917481939783917387a198719731917481939783917398719731917497839180984084a0a081a0518490983084a78073507387a175a1a471) = box27686_1_gram453_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x8174817387a18490984081939173807387a140819871847187419031849084a79174819397839173807387a198718731917481939783917398719731917481939783917387a198719731917481939783917398719731917497839180984084a0a081a0518490983084a78073507387a175a1a471 box27686_1_gram453_run0_eq (box27686_1_gram453_run32_eq)

def box27686_1_gram453 : Tree 12 := .close 58 0x8174817387a18490984081939173807387a140819871847187419031849084a79174819397839173807387a198718731917481939783917398719731917481939783917387a198719731917481939783917398719731917497839180984084a0a081a0518490983084a78073507387a175a1a471
private theorem box27686_1_gram453_checked : box27686_1_gram453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram451_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram453_run (by decide +kernel)

def box27686_1_gram451 : Tree 12 := .split 2 0x84717031 1 10 (85399659460456) box27686_1_gram452 box27686_1_gram453
theorem box27686_1_gram451_checked : box27686_1_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram450_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram451_run box27686_1_gram451_left_eq box27686_1_gram451_right_eq box27686_1_gram452_checked box27686_1_gram453_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
