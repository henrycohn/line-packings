module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram448_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_0_gram449_run0 : Option (Grid 12) := box27686_0_gram449_run0Rows.map Grid.ofRows
private theorem box27686_0_gram449_run0_eq : (box27686_0_gram448_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_0_gram449_run0 := by decide +kernel

private theorem box27686_0_gram449_run : box27686_0_gram448_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_0_gram449_run0 :=
  box27686_0_gram449_run0_eq

private def box27686_0_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram449_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram449_left : Option (Grid 12) := box27686_0_gram449_leftRows.map Grid.ofRows
private theorem box27686_0_gram449_left_eq : splitChild? row27686Orientation.signs box27686_0_gram449_run0 0 0 1 10 (84995899205686) false = box27686_0_gram449_left := by decide +kernel

private def box27686_0_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram449_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram449_right : Option (Grid 12) := box27686_0_gram449_rightRows.map Grid.ofRows
private theorem box27686_0_gram449_right_eq : splitChild? row27686Orientation.signs box27686_0_gram449_run0 0 0 1 10 (84995899205686) true = box27686_0_gram449_right := by decide +kernel

private def box27686_0_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram449_left.bind (run row27686Orientation.signs 10 0x8731817484a1a4818490983084a7807387a1a471))).map Grid.toRows)
private def box27686_0_gram450_run0 : Option (Grid 12) := box27686_0_gram450_run0Rows.map Grid.ofRows
private theorem box27686_0_gram450_run0_eq : (box27686_0_gram449_left.bind (run row27686Orientation.signs 10 0x8731817484a1a4818490983084a7807387a1a471)) = box27686_0_gram450_run0 := by decide +kernel

private theorem box27686_0_gram450_run : box27686_0_gram449_left.bind (run row27686Orientation.signs 10 0x8731817484a1a4818490983084a7807387a1a471) = box27686_0_gram450_run0 :=
  box27686_0_gram450_run0_eq

def box27686_0_gram450 : Tree 12 := .close 10 0x8731817484a1a4818490983084a7807387a1a471
private theorem box27686_0_gram450_checked : box27686_0_gram450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram449_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram450_run (by decide +kernel)

private def box27686_0_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram449_right.bind (run row27686Orientation.signs 32 0x8174817387a1849098407184819391738173807387a14081987184718741849084a79174819397839173807387a140819871873184a0917481939783917387a1a08198719731917481939783917398719731917497839180984084a0a081a0518490983084a78073507387a175a1a471))).map Grid.toRows)
private def box27686_0_gram451_run0 : Option (Grid 12) := box27686_0_gram451_run0Rows.map Grid.ofRows
private theorem box27686_0_gram451_run0_eq : (box27686_0_gram449_right.bind (run row27686Orientation.signs 32 0x8174817387a1849098407184819391738173807387a14081987184718741849084a79174819397839173807387a140819871873184a0917481939783917387a1a08198719731917481939783917398719731917497839180984084a0a081a0518490983084a78073507387a175a1a471)) = box27686_0_gram451_run0 := by decide +kernel

private def box27686_0_gram451_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram451_run0.bind (run row27686Orientation.signs 24 0x8174817387a1849098407184819391738173807387a14081987184718741849084a79174819397839173807387a14081))).map Grid.toRows)
private def box27686_0_gram451_run32 : Option (Grid 12) := box27686_0_gram451_run32Rows.map Grid.ofRows
private theorem box27686_0_gram451_run32_eq : (box27686_0_gram451_run0.bind (run row27686Orientation.signs 24 0x8174817387a1849098407184819391738173807387a14081987184718741849084a79174819397839173807387a14081)) = box27686_0_gram451_run32 := by decide +kernel

private theorem box27686_0_gram451_run : box27686_0_gram449_right.bind (run row27686Orientation.signs 56 0x8174817387a1849098407184819391738173807387a14081987184718741849084a79174819397839173807387a140819871873184a0917481939783917387a1a08198719731917481939783917398719731917497839180984084a0a081a0518490983084a78073507387a175a1a471) = box27686_0_gram451_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x8174817387a1849098407184819391738173807387a14081987184718741849084a79174819397839173807387a140819871873184a0917481939783917387a1a08198719731917481939783917398719731917497839180984084a0a081a0518490983084a78073507387a175a1a471 box27686_0_gram451_run0_eq (box27686_0_gram451_run32_eq)

def box27686_0_gram451 : Tree 12 := .close 56 0x8174817387a1849098407184819391738173807387a14081987184718741849084a79174819397839173807387a140819871873184a0917481939783917387a1a08198719731917481939783917398719731917497839180984084a0a081a0518490983084a78073507387a175a1a471
private theorem box27686_0_gram451_checked : box27686_0_gram451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram449_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram451_run (by decide +kernel)

def box27686_0_gram449 : Tree 12 := .split 2 0x84717031 1 10 (84995899205686) box27686_0_gram450 box27686_0_gram451
theorem box27686_0_gram449_checked : box27686_0_gram449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram448_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram449_run box27686_0_gram449_left_eq box27686_0_gram449_right_eq box27686_0_gram450_checked box27686_0_gram451_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
