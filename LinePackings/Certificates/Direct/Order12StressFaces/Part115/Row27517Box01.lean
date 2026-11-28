module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box27517_1_start : Option (Grid 12) := box27517_1_startRows.map Grid.ofRows
private theorem box27517_1_start_eq : (some (angleStart row27517Pattern row27517Cuts (204526754952379, 205265626766245))) = box27517_1_start := by decide +kernel

private def box27517_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_1_start.bind (run row27517Orientation.signs 14 0xa497a9874385b05180515210759854985098b3979185985498535481))).map Grid.toRows)
private def box27517_1_gram0_run0 : Option (Grid 12) := box27517_1_gram0_run0Rows.map Grid.ofRows
private theorem box27517_1_gram0_run0_eq : (box27517_1_start.bind (run row27517Orientation.signs 14 0xa497a9874385b05180515210759854985098b3979185985498535481)) = box27517_1_gram0_run0 := by decide +kernel

private theorem box27517_1_gram0_run : box27517_1_start.bind (run row27517Orientation.signs 14 0xa497a9874385b05180515210759854985098b3979185985498535481) = box27517_1_gram0_run0 :=
  box27517_1_gram0_run0_eq

private def box27517_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_1_gram0_run0 0 0 4 10 (103261199634457) false).map Grid.toRows)
private def box27517_1_gram0_left : Option (Grid 12) := box27517_1_gram0_leftRows.map Grid.ofRows
private theorem box27517_1_gram0_left_eq : splitChild? row27517Orientation.signs box27517_1_gram0_run0 0 0 4 10 (103261199634457) false = box27517_1_gram0_left := by decide +kernel

private def box27517_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_1_gram0_run0 0 0 4 10 (103261199634457) true).map Grid.toRows)
private def box27517_1_gram0_right : Option (Grid 12) := box27517_1_gram0_rightRows.map Grid.ofRows
private theorem box27517_1_gram0_right_eq : splitChild? row27517Orientation.signs box27517_1_gram0_run0 0 0 4 10 (103261199634457) true = box27517_1_gram0_right := by decide +kernel

private def box27517_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_1_gram0_left.bind (run row27517Orientation.signs 32 0x63946094a05463a29631a470a320a310321063a2a06263946094963121a0a320a3103210a1b5b1a5639463a221a0a320a31063103210a1b5b1a560a221a02160a1b5b1a552a4a184a054a470a1b5a0b5b1a550a4a062b097a1b5b1a56094a084a07270629681864060949681a1b5b1a5867282a4764242a742a6a184))).map Grid.toRows)
private def box27517_1_gram1_run0 : Option (Grid 12) := box27517_1_gram1_run0Rows.map Grid.ofRows
private theorem box27517_1_gram1_run0_eq : (box27517_1_gram0_left.bind (run row27517Orientation.signs 32 0x63946094a05463a29631a470a320a310321063a2a06263946094963121a0a320a3103210a1b5b1a5639463a221a0a320a31063103210a1b5b1a560a221a02160a1b5b1a552a4a184a054a470a1b5a0b5b1a550a4a062b097a1b5b1a56094a084a07270629681864060949681a1b5b1a5867282a4764242a742a6a184)) = box27517_1_gram1_run0 := by decide +kernel

private def box27517_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_1_gram1_run0.bind (run row27517Orientation.signs 30 0x63946094a05463a29631a470a320a310321063a2a06263946094963121a0a320a3103210a1b5b1a5639463a221a0a320a31063103210a1b5b1a560a2))).map Grid.toRows)
private def box27517_1_gram1_run32 : Option (Grid 12) := box27517_1_gram1_run32Rows.map Grid.ofRows
private theorem box27517_1_gram1_run32_eq : (box27517_1_gram1_run0.bind (run row27517Orientation.signs 30 0x63946094a05463a29631a470a320a310321063a2a06263946094963121a0a320a3103210a1b5b1a5639463a221a0a320a31063103210a1b5b1a560a2)) = box27517_1_gram1_run32 := by decide +kernel

private theorem box27517_1_gram1_run : box27517_1_gram0_left.bind (run row27517Orientation.signs 62 0x63946094a05463a29631a470a320a310321063a2a06263946094963121a0a320a3103210a1b5b1a5639463a221a0a320a31063103210a1b5b1a560a221a02160a1b5b1a552a4a184a054a470a1b5a0b5b1a550a4a062b097a1b5b1a56094a084a07270629681864060949681a1b5b1a5867282a4764242a742a6a184) = box27517_1_gram1_run32 :=
  run_from_eq row27517Orientation.signs 32 30 0x63946094a05463a29631a470a320a310321063a2a06263946094963121a0a320a3103210a1b5b1a5639463a221a0a320a31063103210a1b5b1a560a221a02160a1b5b1a552a4a184a054a470a1b5a0b5b1a550a4a062b097a1b5b1a56094a084a07270629681864060949681a1b5b1a5867282a4764242a742a6a184 box27517_1_gram1_run0_eq (box27517_1_gram1_run32_eq)

private def box27517_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_1_gram1_run32 0 0 4 11 (-100884183852298) false).map Grid.toRows)
private def box27517_1_gram1_left : Option (Grid 12) := box27517_1_gram1_leftRows.map Grid.ofRows
private theorem box27517_1_gram1_left_eq : splitChild? row27517Orientation.signs box27517_1_gram1_run32 0 0 4 11 (-100884183852298) false = box27517_1_gram1_left := by decide +kernel

private def box27517_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_1_gram1_run32 0 0 4 11 (-100884183852298) true).map Grid.toRows)
private def box27517_1_gram1_right : Option (Grid 12) := box27517_1_gram1_rightRows.map Grid.ofRows
private theorem box27517_1_gram1_right_eq : splitChild? row27517Orientation.signs box27517_1_gram1_run32 0 0 4 11 (-100884183852298) true = box27517_1_gram1_right := by decide +kernel

private def box27517_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_1_gram1_left.bind (run row27517Orientation.signs 18 0xb21021a6a1b5b1a5b0a550a4b094b264a162a062213032a6b4a5639460949631403143b9))).map Grid.toRows)
private def box27517_1_gram2_run0 : Option (Grid 12) := box27517_1_gram2_run0Rows.map Grid.ofRows
private theorem box27517_1_gram2_run0_eq : (box27517_1_gram1_left.bind (run row27517Orientation.signs 18 0xb21021a6a1b5b1a5b0a550a4b094b264a162a062213032a6b4a5639460949631403143b9)) = box27517_1_gram2_run0 := by decide +kernel

private theorem box27517_1_gram2_run : box27517_1_gram1_left.bind (run row27517Orientation.signs 18 0xb21021a6a1b5b1a5b0a550a4b094b264a162a062213032a6b4a5639460949631403143b9) = box27517_1_gram2_run0 :=
  box27517_1_gram2_run0_eq

def box27517_1_gram2 : Tree 12 := .close 18 0xb21021a6a1b5b1a5b0a550a4b094b264a162a062213032a6b4a5639460949631403143b9
private theorem box27517_1_gram2_checked : box27517_1_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27517_1_gram2_run (by decide +kernel)

private def box27517_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_1_gram1_right.bind (run row27517Orientation.signs 32 0xa62121306120321021a6a1b5b1a53295a16292312130329592812130321032a621a0a320a3103210a1b5b1a5a184a0549283a062a4702160529732a6a1b5b1a582a463946094a184926460a2a0629631))).map Grid.toRows)
private def box27517_1_gram3_run0 : Option (Grid 12) := box27517_1_gram3_run0Rows.map Grid.ofRows
private theorem box27517_1_gram3_run0_eq : (box27517_1_gram1_right.bind (run row27517Orientation.signs 32 0xa62121306120321021a6a1b5b1a53295a16292312130329592812130321032a621a0a320a3103210a1b5b1a5a184a0549283a062a4702160529732a6a1b5b1a582a463946094a184926460a2a0629631)) = box27517_1_gram3_run0 := by decide +kernel

private def box27517_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_1_gram3_run0.bind (run row27517Orientation.signs 8 0xa62121306120321021a6a1b5b1a53295))).map Grid.toRows)
private def box27517_1_gram3_run32 : Option (Grid 12) := box27517_1_gram3_run32Rows.map Grid.ofRows
private theorem box27517_1_gram3_run32_eq : (box27517_1_gram3_run0.bind (run row27517Orientation.signs 8 0xa62121306120321021a6a1b5b1a53295)) = box27517_1_gram3_run32 := by decide +kernel

private theorem box27517_1_gram3_run : box27517_1_gram1_right.bind (run row27517Orientation.signs 40 0xa62121306120321021a6a1b5b1a53295a16292312130329592812130321032a621a0a320a3103210a1b5b1a5a184a0549283a062a4702160529732a6a1b5b1a582a463946094a184926460a2a0629631) = box27517_1_gram3_run32 :=
  run_from_eq row27517Orientation.signs 32 8 0xa62121306120321021a6a1b5b1a53295a16292312130329592812130321032a621a0a320a3103210a1b5b1a5a184a0549283a062a4702160529732a6a1b5b1a582a463946094a184926460a2a0629631 box27517_1_gram3_run0_eq (box27517_1_gram3_run32_eq)

def box27517_1_gram3 : Tree 12 := .close 40 0xa62121306120321021a6a1b5b1a53295a16292312130329592812130321032a621a0a320a3103210a1b5b1a5a184a0549283a062a4702160529732a6a1b5b1a582a463946094a184926460a2a0629631
private theorem box27517_1_gram3_checked : box27517_1_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27517_1_gram3_run (by decide +kernel)

def box27517_1_gram1 : Tree 12 := .split 62 0x63946094a05463a29631a470a320a310321063a2a06263946094963121a0a320a3103210a1b5b1a5639463a221a0a320a31063103210a1b5b1a560a221a02160a1b5b1a552a4a184a054a470a1b5a0b5b1a550a4a062b097a1b5b1a56094a084a07270629681864060949681a1b5b1a5867282a4764242a742a6a184 4 11 (-100884183852298) box27517_1_gram2 box27517_1_gram3
private theorem box27517_1_gram1_checked : box27517_1_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_1_gram1_run box27517_1_gram1_left_eq box27517_1_gram1_right_eq box27517_1_gram2_checked box27517_1_gram3_checked

private def box27517_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_1_gram0_right.bind (run row27517Orientation.signs 15 0x612021a6a1b5b1a5619460949184a1549154548184a754a7a1b5b1a596a4))).map Grid.toRows)
private def box27517_1_gram4_run0 : Option (Grid 12) := box27517_1_gram4_run0Rows.map Grid.ofRows
private theorem box27517_1_gram4_run0_eq : (box27517_1_gram0_right.bind (run row27517Orientation.signs 15 0x612021a6a1b5b1a5619460949184a1549154548184a754a7a1b5b1a596a4)) = box27517_1_gram4_run0 := by decide +kernel

private theorem box27517_1_gram4_run : box27517_1_gram0_right.bind (run row27517Orientation.signs 15 0x612021a6a1b5b1a5619460949184a1549154548184a754a7a1b5b1a596a4) = box27517_1_gram4_run0 :=
  box27517_1_gram4_run0_eq

def box27517_1_gram4 : Tree 12 := .close 15 0x612021a6a1b5b1a5619460949184a1549154548184a754a7a1b5b1a596a4
private theorem box27517_1_gram4_checked : box27517_1_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box27517_1_gram4_run (by decide +kernel)

def box27517_1_gram0 : Tree 12 := .split 14 0xa497a9874385b05180515210759854985098b3979185985498535481 4 10 (103261199634457) box27517_1_gram1 box27517_1_gram4
private theorem box27517_1_gram0_checked : box27517_1_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_1_start = true :=
  Tree.checkToFrom_split_eq box27517_1_gram0_run box27517_1_gram0_left_eq box27517_1_gram0_right_eq box27517_1_gram1_checked box27517_1_gram4_checked

def box27517_1 : CoherenceTree 12 := .box box27517_1_gram0

theorem box27517_1_checked : box27517_1.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box27517_1_gram0)
    box27517_1_start_eq box27517_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
