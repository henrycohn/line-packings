module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11104 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11104_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11104Pattern row11104Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11104_4_start : Option (Grid 12) := box11104_4_startRows.map Grid.ofRows
private theorem box11104_4_start_eq : (some (angleStart row11104Pattern row11104Cuts (205265626766245, 205635062673177))) = box11104_4_start := by decide +kernel

private def box11104_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_start.bind (run row11104Orientation.signs 4 0x321051a4a197a7b9))).map Grid.toRows)
private def box11104_4_gram0_run0 : Option (Grid 12) := box11104_4_gram0_run0Rows.map Grid.ofRows
private theorem box11104_4_gram0_run0_eq : (box11104_4_start.bind (run row11104Orientation.signs 4 0x321051a4a197a7b9)) = box11104_4_gram0_run0 := by decide +kernel

private theorem box11104_4_gram0_run : box11104_4_start.bind (run row11104Orientation.signs 4 0x321051a4a197a7b9) = box11104_4_gram0_run0 :=
  box11104_4_gram0_run0_eq

private def box11104_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram0_run0 0 0 3 6 (111770001300543) false).map Grid.toRows)
private def box11104_4_gram0_left : Option (Grid 12) := box11104_4_gram0_leftRows.map Grid.ofRows
private theorem box11104_4_gram0_left_eq : splitChild? row11104Orientation.signs box11104_4_gram0_run0 0 0 3 6 (111770001300543) false = box11104_4_gram0_left := by decide +kernel

private def box11104_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram0_run0 0 0 3 6 (111770001300543) true).map Grid.toRows)
private def box11104_4_gram0_right : Option (Grid 12) := box11104_4_gram0_rightRows.map Grid.ofRows
private theorem box11104_4_gram0_right_eq : splitChild? row11104Orientation.signs box11104_4_gram0_run0 0 0 3 6 (111770001300543) true = box11104_4_gram0_right := by decide +kernel

private theorem box11104_4_gram1_run : box11104_4_gram0_left.bind (run row11104Orientation.signs 0 0x0) = box11104_4_gram0_left :=
  run_from_zero row11104Orientation.signs 0 box11104_4_gram0_left

private def box11104_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram0_left 0 0 3 4 (100681131799397) false).map Grid.toRows)
private def box11104_4_gram1_left : Option (Grid 12) := box11104_4_gram1_leftRows.map Grid.ofRows
private theorem box11104_4_gram1_left_eq : splitChild? row11104Orientation.signs box11104_4_gram0_left 0 0 3 4 (100681131799397) false = box11104_4_gram1_left := by decide +kernel

private def box11104_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram0_left 0 0 3 4 (100681131799397) true).map Grid.toRows)
private def box11104_4_gram1_right : Option (Grid 12) := box11104_4_gram1_rightRows.map Grid.ofRows
private theorem box11104_4_gram1_right_eq : splitChild? row11104Orientation.signs box11104_4_gram0_left 0 0 3 4 (100681131799397) true = box11104_4_gram1_right := by decide +kernel

private theorem box11104_4_gram2_run : box11104_4_gram1_left.bind (run row11104Orientation.signs 0 0x0) = box11104_4_gram1_left :=
  run_from_zero row11104Orientation.signs 0 box11104_4_gram1_left

private def box11104_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram1_left 0 0 3 6 (64837470614226) false).map Grid.toRows)
private def box11104_4_gram2_left : Option (Grid 12) := box11104_4_gram2_leftRows.map Grid.ofRows
private theorem box11104_4_gram2_left_eq : splitChild? row11104Orientation.signs box11104_4_gram1_left 0 0 3 6 (64837470614226) false = box11104_4_gram2_left := by decide +kernel

private def box11104_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram1_left 0 0 3 6 (64837470614226) true).map Grid.toRows)
private def box11104_4_gram2_right : Option (Grid 12) := box11104_4_gram2_rightRows.map Grid.ofRows
private theorem box11104_4_gram2_right_eq : splitChild? row11104Orientation.signs box11104_4_gram1_left 0 0 3 6 (64837470614226) true = box11104_4_gram2_right := by decide +kernel

private theorem box11104_4_gram3_run : box11104_4_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_4_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_4_gram2_left

private def box11104_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram2_left 0 0 3 4 (59293035863653) false).map Grid.toRows)
private def box11104_4_gram3_left : Option (Grid 12) := box11104_4_gram3_leftRows.map Grid.ofRows
private theorem box11104_4_gram3_left_eq : splitChild? row11104Orientation.signs box11104_4_gram2_left 0 0 3 4 (59293035863653) false = box11104_4_gram3_left := by decide +kernel

private def box11104_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram2_left 0 0 3 4 (59293035863653) true).map Grid.toRows)
private def box11104_4_gram3_right : Option (Grid 12) := box11104_4_gram3_rightRows.map Grid.ofRows
private theorem box11104_4_gram3_right_eq : splitChild? row11104Orientation.signs box11104_4_gram2_left 0 0 3 4 (59293035863653) true = box11104_4_gram3_right := by decide +kernel

private def box11104_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram3_left.bind (run row11104Orientation.signs 3 0x324021404031))).map Grid.toRows)
private def box11104_4_gram4_run0 : Option (Grid 12) := box11104_4_gram4_run0Rows.map Grid.ofRows
private theorem box11104_4_gram4_run0_eq : (box11104_4_gram3_left.bind (run row11104Orientation.signs 3 0x324021404031)) = box11104_4_gram4_run0 := by decide +kernel

private theorem box11104_4_gram4_run : box11104_4_gram3_left.bind (run row11104Orientation.signs 3 0x324021404031) = box11104_4_gram4_run0 :=
  box11104_4_gram4_run0_eq

private def box11104_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram4_run0 0 0 3 6 (41371205271068) false).map Grid.toRows)
private def box11104_4_gram4_left : Option (Grid 12) := box11104_4_gram4_leftRows.map Grid.ofRows
private theorem box11104_4_gram4_left_eq : splitChild? row11104Orientation.signs box11104_4_gram4_run0 0 0 3 6 (41371205271068) false = box11104_4_gram4_left := by decide +kernel

private def box11104_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram4_run0 0 0 3 6 (41371205271068) true).map Grid.toRows)
private def box11104_4_gram4_right : Option (Grid 12) := box11104_4_gram4_rightRows.map Grid.ofRows
private theorem box11104_4_gram4_right_eq : splitChild? row11104Orientation.signs box11104_4_gram4_run0 0 0 3 6 (41371205271068) true = box11104_4_gram4_right := by decide +kernel

private def box11104_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram4_left.bind (run row11104Orientation.signs 32 0xa376a37575a4a764a36454a3a653a643a632653232105496a376a364a653743275617261a321a254a1545463a6326532a3412130321095a75496a1545463726342632163653275612130321095a7549621636532756175312130321051632163653221303210216321303210a3b7b39793646173756374632163))).map Grid.toRows)
private def box11104_4_gram5_run0 : Option (Grid 12) := box11104_4_gram5_run0Rows.map Grid.ofRows
private theorem box11104_4_gram5_run0_eq : (box11104_4_gram4_left.bind (run row11104Orientation.signs 32 0xa376a37575a4a764a36454a3a653a643a632653232105496a376a364a653743275617261a321a254a1545463a6326532a3412130321095a75496a1545463726342632163653275612130321095a7549621636532756175312130321051632163653221303210216321303210a3b7b39793646173756374632163)) = box11104_4_gram5_run0 := by decide +kernel

private def box11104_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram5_run0.bind (run row11104Orientation.signs 29 0xa376a37575a4a764a36454a3a653a643a632653232105496a376a364a653743275617261a321a254a1545463a6326532a3412130321095a75496))).map Grid.toRows)
private def box11104_4_gram5_run32 : Option (Grid 12) := box11104_4_gram5_run32Rows.map Grid.ofRows
private theorem box11104_4_gram5_run32_eq : (box11104_4_gram5_run0.bind (run row11104Orientation.signs 29 0xa376a37575a4a764a36454a3a653a643a632653232105496a376a364a653743275617261a321a254a1545463a6326532a3412130321095a75496)) = box11104_4_gram5_run32 := by decide +kernel

private theorem box11104_4_gram5_run : box11104_4_gram4_left.bind (run row11104Orientation.signs 61 0xa376a37575a4a764a36454a3a653a643a632653232105496a376a364a653743275617261a321a254a1545463a6326532a3412130321095a75496a1545463726342632163653275612130321095a7549621636532756175312130321051632163653221303210216321303210a3b7b39793646173756374632163) = box11104_4_gram5_run32 :=
  run_from_eq row11104Orientation.signs 32 29 0xa376a37575a4a764a36454a3a653a643a632653232105496a376a364a653743275617261a321a254a1545463a6326532a3412130321095a75496a1545463726342632163653275612130321095a7549621636532756175312130321051632163653221303210216321303210a3b7b39793646173756374632163 box11104_4_gram5_run0_eq (box11104_4_gram5_run32_eq)

def box11104_4_gram5 : Tree 12 := .close 61 0xa376a37575a4a764a36454a3a653a643a632653232105496a376a364a653743275617261a321a254a1545463a6326532a3412130321095a75496a1545463726342632163653275612130321095a7549621636532756175312130321051632163653221303210216321303210a3b7b39793646173756374632163
private theorem box11104_4_gram5_checked : box11104_4_gram5.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11104_4_gram5_run (by decide +kernel)

private def box11104_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram4_right.bind (run row11104Orientation.signs 2 0x93647263))).map Grid.toRows)
private def box11104_4_gram6_run0 : Option (Grid 12) := box11104_4_gram6_run0Rows.map Grid.ofRows
private theorem box11104_4_gram6_run0_eq : (box11104_4_gram4_right.bind (run row11104Orientation.signs 2 0x93647263)) = box11104_4_gram6_run0 := by decide +kernel

private theorem box11104_4_gram6_run : box11104_4_gram4_right.bind (run row11104Orientation.signs 2 0x93647263) = box11104_4_gram6_run0 :=
  box11104_4_gram6_run0_eq

private def box11104_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram6_run0 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11104_4_gram6_left : Option (Grid 12) := box11104_4_gram6_leftRows.map Grid.ofRows
private theorem box11104_4_gram6_left_eq : splitChild? row11104Orientation.signs box11104_4_gram6_run0 0 0 3 4 (38598987895781) false = box11104_4_gram6_left := by decide +kernel

private def box11104_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram6_run0 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11104_4_gram6_right : Option (Grid 12) := box11104_4_gram6_rightRows.map Grid.ofRows
private theorem box11104_4_gram6_right_eq : splitChild? row11104Orientation.signs box11104_4_gram6_run0 0 0 3 4 (38598987895781) true = box11104_4_gram6_right := by decide +kernel

private def box11104_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram6_left.bind (run row11104Orientation.signs 8 0x75626532603132406543614360434031))).map Grid.toRows)
private def box11104_4_gram7_run0 : Option (Grid 12) := box11104_4_gram7_run0Rows.map Grid.ofRows
private theorem box11104_4_gram7_run0_eq : (box11104_4_gram6_left.bind (run row11104Orientation.signs 8 0x75626532603132406543614360434031)) = box11104_4_gram7_run0 := by decide +kernel

private theorem box11104_4_gram7_run : box11104_4_gram6_left.bind (run row11104Orientation.signs 8 0x75626532603132406543614360434031) = box11104_4_gram7_run0 :=
  box11104_4_gram7_run0_eq

private def box11104_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram7_run0 0 0 3 6 (53104337942647) false).map Grid.toRows)
private def box11104_4_gram7_left : Option (Grid 12) := box11104_4_gram7_leftRows.map Grid.ofRows
private theorem box11104_4_gram7_left_eq : splitChild? row11104Orientation.signs box11104_4_gram7_run0 0 0 3 6 (53104337942647) false = box11104_4_gram7_left := by decide +kernel

private def box11104_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram7_run0 0 0 3 6 (53104337942647) true).map Grid.toRows)
private def box11104_4_gram7_right : Option (Grid 12) := box11104_4_gram7_rightRows.map Grid.ofRows
private theorem box11104_4_gram7_right_eq : splitChild? row11104Orientation.signs box11104_4_gram7_run0 0 0 3 6 (53104337942647) true = box11104_4_gram7_right := by decide +kernel

private def box11104_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram7_left.bind (run row11104Orientation.signs 20 0xa16551a4a674a764a15474635463a653653232407430a3b7b397a394936442635163706340636031))).map Grid.toRows)
private def box11104_4_gram8_run0 : Option (Grid 12) := box11104_4_gram8_run0Rows.map Grid.ofRows
private theorem box11104_4_gram8_run0_eq : (box11104_4_gram7_left.bind (run row11104Orientation.signs 20 0xa16551a4a674a764a15474635463a653653232407430a3b7b397a394936442635163706340636031)) = box11104_4_gram8_run0 := by decide +kernel

private theorem box11104_4_gram8_run : box11104_4_gram7_left.bind (run row11104Orientation.signs 20 0xa16551a4a674a764a15474635463a653653232407430a3b7b397a394936442635163706340636031) = box11104_4_gram8_run0 :=
  box11104_4_gram8_run0_eq

def box11104_4_gram8 : Tree 12 := .close 20 0xa16551a4a674a764a15474635463a653653232407430a3b7b397a394936442635163706340636031
private theorem box11104_4_gram8_checked : box11104_4_gram8.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box11104_4_gram8_run (by decide +kernel)

private def box11104_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram7_right.bind (run row11104Orientation.signs 17 0x637575a4a76475637463546365327561324074304263516370634063653260313260))).map Grid.toRows)
private def box11104_4_gram9_run0 : Option (Grid 12) := box11104_4_gram9_run0Rows.map Grid.ofRows
private theorem box11104_4_gram9_run0_eq : (box11104_4_gram7_right.bind (run row11104Orientation.signs 17 0x637575a4a76475637463546365327561324074304263516370634063653260313260)) = box11104_4_gram9_run0 := by decide +kernel

private theorem box11104_4_gram9_run : box11104_4_gram7_right.bind (run row11104Orientation.signs 17 0x637575a4a76475637463546365327561324074304263516370634063653260313260) = box11104_4_gram9_run0 :=
  box11104_4_gram9_run0_eq

def box11104_4_gram9 : Tree 12 := .close 17 0x637575a4a76475637463546365327561324074304263516370634063653260313260
private theorem box11104_4_gram9_checked : box11104_4_gram9.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram9_run (by decide +kernel)

def box11104_4_gram7 : Tree 12 := .split 8 0x75626532603132406543614360434031 3 6 (53104337942647) box11104_4_gram8 box11104_4_gram9
private theorem box11104_4_gram7_checked : box11104_4_gram7.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram6_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram7_run box11104_4_gram7_left_eq box11104_4_gram7_right_eq box11104_4_gram8_checked box11104_4_gram9_checked

private def box11104_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram6_right.bind (run row11104Orientation.signs 15 0xa7647463a6536532a34032407430a097706390436043a341a04190414031))).map Grid.toRows)
private def box11104_4_gram10_run0 : Option (Grid 12) := box11104_4_gram10_run0Rows.map Grid.ofRows
private theorem box11104_4_gram10_run0_eq : (box11104_4_gram6_right.bind (run row11104Orientation.signs 15 0xa7647463a6536532a34032407430a097706390436043a341a04190414031)) = box11104_4_gram10_run0 := by decide +kernel

private theorem box11104_4_gram10_run : box11104_4_gram6_right.bind (run row11104Orientation.signs 15 0xa7647463a6536532a34032407430a097706390436043a341a04190414031) = box11104_4_gram10_run0 :=
  box11104_4_gram10_run0_eq

def box11104_4_gram10 : Tree 12 := .close 15 0xa7647463a6536532a34032407430a097706390436043a341a04190414031
private theorem box11104_4_gram10_checked : box11104_4_gram10.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram10_run (by decide +kernel)

def box11104_4_gram6 : Tree 12 := .split 2 0x93647263 3 4 (38598987895781) box11104_4_gram7 box11104_4_gram10
private theorem box11104_4_gram6_checked : box11104_4_gram6.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box11104_4_gram6_run box11104_4_gram6_left_eq box11104_4_gram6_right_eq box11104_4_gram7_checked box11104_4_gram10_checked

def box11104_4_gram4 : Tree 12 := .split 3 0x324021404031 3 6 (41371205271068) box11104_4_gram5 box11104_4_gram6
private theorem box11104_4_gram4_checked : box11104_4_gram4.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram4_run box11104_4_gram4_left_eq box11104_4_gram4_right_eq box11104_4_gram5_checked box11104_4_gram6_checked

private def box11104_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram3_right.bind (run row11104Orientation.signs 32 0xa073a372a342a042a240a72070a9a3b772a3a073a2539062a342a042a721a34072a992a7a197a09772a3a073a2539062a342a142a042a72172a970a992a7a2539062a342a142a04292a7a25372612130a265a6532143653260323240a3b7b3979364a341a04190414031))).map Grid.toRows)
private def box11104_4_gram11_run0 : Option (Grid 12) := box11104_4_gram11_run0Rows.map Grid.ofRows
private theorem box11104_4_gram11_run0_eq : (box11104_4_gram3_right.bind (run row11104Orientation.signs 32 0xa073a372a342a042a240a72070a9a3b772a3a073a2539062a342a042a721a34072a992a7a197a09772a3a073a2539062a342a142a042a72172a970a992a7a2539062a342a142a04292a7a25372612130a265a6532143653260323240a3b7b3979364a341a04190414031)) = box11104_4_gram11_run0 := by decide +kernel

private def box11104_4_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram11_run0.bind (run row11104Orientation.signs 21 0xa073a372a342a042a240a72070a9a3b772a3a073a2539062a342a042a721a34072a992a7a197a09772a3))).map Grid.toRows)
private def box11104_4_gram11_run32 : Option (Grid 12) := box11104_4_gram11_run32Rows.map Grid.ofRows
private theorem box11104_4_gram11_run32_eq : (box11104_4_gram11_run0.bind (run row11104Orientation.signs 21 0xa073a372a342a042a240a72070a9a3b772a3a073a2539062a342a042a721a34072a992a7a197a09772a3)) = box11104_4_gram11_run32 := by decide +kernel

private theorem box11104_4_gram11_run : box11104_4_gram3_right.bind (run row11104Orientation.signs 53 0xa073a372a342a042a240a72070a9a3b772a3a073a2539062a342a042a721a34072a992a7a197a09772a3a073a2539062a342a142a042a72172a970a992a7a2539062a342a142a04292a7a25372612130a265a6532143653260323240a3b7b3979364a341a04190414031) = box11104_4_gram11_run32 :=
  run_from_eq row11104Orientation.signs 32 21 0xa073a372a342a042a240a72070a9a3b772a3a073a2539062a342a042a721a34072a992a7a197a09772a3a073a2539062a342a142a042a72172a970a992a7a2539062a342a142a04292a7a25372612130a265a6532143653260323240a3b7b3979364a341a04190414031 box11104_4_gram11_run0_eq (box11104_4_gram11_run32_eq)

def box11104_4_gram11 : Tree 12 := .close 53 0xa073a372a342a042a240a72070a9a3b772a3a073a2539062a342a042a721a34072a992a7a197a09772a3a073a2539062a342a142a042a72172a970a992a7a2539062a342a142a04292a7a25372612130a265a6532143653260323240a3b7b3979364a341a04190414031
private theorem box11104_4_gram11_checked : box11104_4_gram11.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram11_run (by decide +kernel)

def box11104_4_gram3 : Tree 12 := .split 0 0x0 3 4 (59293035863653) box11104_4_gram4 box11104_4_gram11
private theorem box11104_4_gram3_checked : box11104_4_gram3.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram3_run box11104_4_gram3_left_eq box11104_4_gram3_right_eq box11104_4_gram4_checked box11104_4_gram11_checked

private theorem box11104_4_gram12_run : box11104_4_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_4_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_4_gram2_right

private def box11104_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram2_right 0 0 3 4 (59293035863653) false).map Grid.toRows)
private def box11104_4_gram12_left : Option (Grid 12) := box11104_4_gram12_leftRows.map Grid.ofRows
private theorem box11104_4_gram12_left_eq : splitChild? row11104Orientation.signs box11104_4_gram2_right 0 0 3 4 (59293035863653) false = box11104_4_gram12_left := by decide +kernel

private def box11104_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram2_right 0 0 3 4 (59293035863653) true).map Grid.toRows)
private def box11104_4_gram12_right : Option (Grid 12) := box11104_4_gram12_rightRows.map Grid.ofRows
private theorem box11104_4_gram12_right_eq : splitChild? row11104Orientation.signs box11104_4_gram2_right 0 0 3 4 (59293035863653) true = box11104_4_gram12_right := by decide +kernel

private def box11104_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram12_left.bind (run row11104Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11104_4_gram13_run0 : Option (Grid 12) := box11104_4_gram13_run0Rows.map Grid.ofRows
private theorem box11104_4_gram13_run0_eq : (box11104_4_gram12_left.bind (run row11104Orientation.signs 2 0x32404031)) = box11104_4_gram13_run0 := by decide +kernel

private theorem box11104_4_gram13_run : box11104_4_gram12_left.bind (run row11104Orientation.signs 2 0x32404031) = box11104_4_gram13_run0 :=
  box11104_4_gram13_run0_eq

private def box11104_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram13_run0 0 0 3 6 (88303735957384) false).map Grid.toRows)
private def box11104_4_gram13_left : Option (Grid 12) := box11104_4_gram13_leftRows.map Grid.ofRows
private theorem box11104_4_gram13_left_eq : splitChild? row11104Orientation.signs box11104_4_gram13_run0 0 0 3 6 (88303735957384) false = box11104_4_gram13_left := by decide +kernel

private def box11104_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram13_run0 0 0 3 6 (88303735957384) true).map Grid.toRows)
private def box11104_4_gram13_right : Option (Grid 12) := box11104_4_gram13_rightRows.map Grid.ofRows
private theorem box11104_4_gram13_right_eq : splitChild? row11104Orientation.signs box11104_4_gram13_run0 0 0 3 6 (88303735957384) true = box11104_4_gram13_right := by decide +kernel

private def box11104_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram13_left.bind (run row11104Orientation.signs 2 0x93647263))).map Grid.toRows)
private def box11104_4_gram14_run0 : Option (Grid 12) := box11104_4_gram14_run0Rows.map Grid.ofRows
private theorem box11104_4_gram14_run0_eq : (box11104_4_gram13_left.bind (run row11104Orientation.signs 2 0x93647263)) = box11104_4_gram14_run0 := by decide +kernel

private theorem box11104_4_gram14_run : box11104_4_gram13_left.bind (run row11104Orientation.signs 2 0x93647263) = box11104_4_gram14_run0 :=
  box11104_4_gram14_run0_eq

private def box11104_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram14_run0 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11104_4_gram14_left : Option (Grid 12) := box11104_4_gram14_leftRows.map Grid.ofRows
private theorem box11104_4_gram14_left_eq : splitChild? row11104Orientation.signs box11104_4_gram14_run0 0 0 3 4 (38598987895781) false = box11104_4_gram14_left := by decide +kernel

private def box11104_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram14_run0 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11104_4_gram14_right : Option (Grid 12) := box11104_4_gram14_rightRows.map Grid.ofRows
private theorem box11104_4_gram14_right_eq : splitChild? row11104Orientation.signs box11104_4_gram14_run0 0 0 3 4 (38598987895781) true = box11104_4_gram14_right := by decide +kernel

private def box11104_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram14_left.bind (run row11104Orientation.signs 9 0x6194914375626532324093646543a3414031))).map Grid.toRows)
private def box11104_4_gram15_run0 : Option (Grid 12) := box11104_4_gram15_run0Rows.map Grid.ofRows
private theorem box11104_4_gram15_run0_eq : (box11104_4_gram14_left.bind (run row11104Orientation.signs 9 0x6194914375626532324093646543a3414031)) = box11104_4_gram15_run0 := by decide +kernel

private theorem box11104_4_gram15_run : box11104_4_gram14_left.bind (run row11104Orientation.signs 9 0x6194914375626532324093646543a3414031) = box11104_4_gram15_run0 :=
  box11104_4_gram15_run0_eq

private def box11104_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram15_run0 0 0 3 6 (76570603285805) false).map Grid.toRows)
private def box11104_4_gram15_left : Option (Grid 12) := box11104_4_gram15_leftRows.map Grid.ofRows
private theorem box11104_4_gram15_left_eq : splitChild? row11104Orientation.signs box11104_4_gram15_run0 0 0 3 6 (76570603285805) false = box11104_4_gram15_left := by decide +kernel

private def box11104_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram15_run0 0 0 3 6 (76570603285805) true).map Grid.toRows)
private def box11104_4_gram15_right : Option (Grid 12) := box11104_4_gram15_rightRows.map Grid.ofRows
private theorem box11104_4_gram15_right_eq : splitChild? row11104Orientation.signs box11104_4_gram15_run0 0 0 3 6 (76570603285805) true = box11104_4_gram15_right := by decide +kernel

private def box11104_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram15_left.bind (run row11104Orientation.signs 29 0xa25454a354634263a2436532a3613260a3765376a17575a4a674a764756374635463653275616031326074304263716351637063614360436031))).map Grid.toRows)
private def box11104_4_gram16_run0 : Option (Grid 12) := box11104_4_gram16_run0Rows.map Grid.ofRows
private theorem box11104_4_gram16_run0_eq : (box11104_4_gram15_left.bind (run row11104Orientation.signs 29 0xa25454a354634263a2436532a3613260a3765376a17575a4a674a764756374635463653275616031326074304263716351637063614360436031)) = box11104_4_gram16_run0 := by decide +kernel

private theorem box11104_4_gram16_run : box11104_4_gram15_left.bind (run row11104Orientation.signs 29 0xa25454a354634263a2436532a3613260a3765376a17575a4a674a764756374635463653275616031326074304263716351637063614360436031) = box11104_4_gram16_run0 :=
  box11104_4_gram16_run0_eq

def box11104_4_gram16 : Tree 12 := .close 29 0xa25454a354634263a2436532a3613260a3765376a17575a4a674a764756374635463653275616031326074304263716351637063614360436031
private theorem box11104_4_gram16_checked : box11104_4_gram16.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box11104_4_gram16_run (by decide +kernel)

private def box11104_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram15_right.bind (run row11104Orientation.signs 32 0xa275a76575a4a25454a36573a76354637263a643a2436532a361a376327672a575a4a25454a3a643a243a376a674a76475637463743275615463726351636532))).map Grid.toRows)
private def box11104_4_gram17_run0 : Option (Grid 12) := box11104_4_gram17_run0Rows.map Grid.ofRows
private theorem box11104_4_gram17_run0_eq : (box11104_4_gram15_right.bind (run row11104Orientation.signs 32 0xa275a76575a4a25454a36573a76354637263a643a2436532a361a376327672a575a4a25454a3a643a243a376a674a76475637463743275615463726351636532)) = box11104_4_gram17_run0 := by decide +kernel

private theorem box11104_4_gram17_run : box11104_4_gram15_right.bind (run row11104Orientation.signs 32 0xa275a76575a4a25454a36573a76354637263a643a2436532a361a376327672a575a4a25454a3a643a243a376a674a76475637463743275615463726351636532) = box11104_4_gram17_run0 :=
  box11104_4_gram17_run0_eq

def box11104_4_gram17 : Tree 12 := .close 32 0xa275a76575a4a25454a36573a76354637263a643a2436532a361a376327672a575a4a25454a3a643a243a376a674a76475637463743275615463726351636532
private theorem box11104_4_gram17_checked : box11104_4_gram17.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram17_run (by decide +kernel)

def box11104_4_gram15 : Tree 12 := .split 9 0x6194914375626532324093646543a3414031 3 6 (76570603285805) box11104_4_gram16 box11104_4_gram17
private theorem box11104_4_gram15_checked : box11104_4_gram15.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram15_run box11104_4_gram15_left_eq box11104_4_gram15_right_eq box11104_4_gram16_checked box11104_4_gram17_checked

private def box11104_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram14_right.bind (run row11104Orientation.signs 19 0x72a4a76474637263a653a253a2436532a34032407430a097706390436043a341a04190414031))).map Grid.toRows)
private def box11104_4_gram18_run0 : Option (Grid 12) := box11104_4_gram18_run0Rows.map Grid.ofRows
private theorem box11104_4_gram18_run0_eq : (box11104_4_gram14_right.bind (run row11104Orientation.signs 19 0x72a4a76474637263a653a253a2436532a34032407430a097706390436043a341a04190414031)) = box11104_4_gram18_run0 := by decide +kernel

private theorem box11104_4_gram18_run : box11104_4_gram14_right.bind (run row11104Orientation.signs 19 0x72a4a76474637263a653a253a2436532a34032407430a097706390436043a341a04190414031) = box11104_4_gram18_run0 :=
  box11104_4_gram18_run0_eq

def box11104_4_gram18 : Tree 12 := .close 19 0x72a4a76474637263a653a253a2436532a34032407430a097706390436043a341a04190414031
private theorem box11104_4_gram18_checked : box11104_4_gram18.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram18_run (by decide +kernel)

def box11104_4_gram14 : Tree 12 := .split 2 0x93647263 3 4 (38598987895781) box11104_4_gram15 box11104_4_gram18
private theorem box11104_4_gram14_checked : box11104_4_gram14.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram14_run box11104_4_gram14_left_eq box11104_4_gram14_right_eq box11104_4_gram15_checked box11104_4_gram18_checked

private def box11104_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram13_right.bind (run row11104Orientation.signs 2 0x93645463))).map Grid.toRows)
private def box11104_4_gram19_run0 : Option (Grid 12) := box11104_4_gram19_run0Rows.map Grid.ofRows
private theorem box11104_4_gram19_run0_eq : (box11104_4_gram13_right.bind (run row11104Orientation.signs 2 0x93645463)) = box11104_4_gram19_run0 := by decide +kernel

private theorem box11104_4_gram19_run : box11104_4_gram13_right.bind (run row11104Orientation.signs 2 0x93645463) = box11104_4_gram19_run0 :=
  box11104_4_gram19_run0_eq

private def box11104_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram19_run0 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11104_4_gram19_left : Option (Grid 12) := box11104_4_gram19_leftRows.map Grid.ofRows
private theorem box11104_4_gram19_left_eq : splitChild? row11104Orientation.signs box11104_4_gram19_run0 0 0 3 4 (38598987895781) false = box11104_4_gram19_left := by decide +kernel

private def box11104_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram19_run0 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11104_4_gram19_right : Option (Grid 12) := box11104_4_gram19_rightRows.map Grid.ofRows
private theorem box11104_4_gram19_right_eq : splitChild? row11104Orientation.signs box11104_4_gram19_run0 0 0 3 4 (38598987895781) true = box11104_4_gram19_right := by decide +kernel

private def box11104_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram19_left.bind (run row11104Orientation.signs 25 0xb5a8a37675a454a3a843a643a376a643a376a643a376a643a376a674746375627432726365323240b39893646543a3414031))).map Grid.toRows)
private def box11104_4_gram20_run0 : Option (Grid 12) := box11104_4_gram20_run0Rows.map Grid.ofRows
private theorem box11104_4_gram20_run0_eq : (box11104_4_gram19_left.bind (run row11104Orientation.signs 25 0xb5a8a37675a454a3a843a643a376a643a376a643a376a643a376a674746375627432726365323240b39893646543a3414031)) = box11104_4_gram20_run0 := by decide +kernel

private theorem box11104_4_gram20_run : box11104_4_gram19_left.bind (run row11104Orientation.signs 25 0xb5a8a37675a454a3a843a643a376a643a376a643a376a643a376a674746375627432726365323240b39893646543a3414031) = box11104_4_gram20_run0 :=
  box11104_4_gram20_run0_eq

private def box11104_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram20_run0 0 0 3 6 (100036868628963) false).map Grid.toRows)
private def box11104_4_gram20_left : Option (Grid 12) := box11104_4_gram20_leftRows.map Grid.ofRows
private theorem box11104_4_gram20_left_eq : splitChild? row11104Orientation.signs box11104_4_gram20_run0 0 0 3 6 (100036868628963) false = box11104_4_gram20_left := by decide +kernel

private def box11104_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram20_run0 0 0 3 6 (100036868628963) true).map Grid.toRows)
private def box11104_4_gram20_right : Option (Grid 12) := box11104_4_gram20_rightRows.map Grid.ofRows
private theorem box11104_4_gram20_right_eq : splitChild? row11104Orientation.signs box11104_4_gram20_run0 0 0 3 6 (100036868628963) true = box11104_4_gram20_right := by decide +kernel

private def box11104_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram20_left.bind (run row11104Orientation.signs 26 0x54323261213054bab47642763276b6a572a575a4a25454a3b5736573a7637563a643a2436532a361b6a9a376a17675a47463a643))).map Grid.toRows)
private def box11104_4_gram21_run0 : Option (Grid 12) := box11104_4_gram21_run0Rows.map Grid.ofRows
private theorem box11104_4_gram21_run0_eq : (box11104_4_gram20_left.bind (run row11104Orientation.signs 26 0x54323261213054bab47642763276b6a572a575a4a25454a3b5736573a7637563a643a2436532a361b6a9a376a17675a47463a643)) = box11104_4_gram21_run0 := by decide +kernel

private theorem box11104_4_gram21_run : box11104_4_gram20_left.bind (run row11104Orientation.signs 26 0x54323261213054bab47642763276b6a572a575a4a25454a3b5736573a7637563a643a2436532a361b6a9a376a17675a47463a643) = box11104_4_gram21_run0 :=
  box11104_4_gram21_run0_eq

def box11104_4_gram21 : Tree 12 := .close 26 0x54323261213054bab47642763276b6a572a575a4a25454a3b5736573a7637563a643a2436532a361b6a9a376a17675a47463a643
private theorem box11104_4_gram21_checked : box11104_4_gram21.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box11104_4_gram21_run (by decide +kernel)

private def box11104_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram20_right.bind (run row11104Orientation.signs 32 0x715251427132513272613261213054bab4763276b6a572a575a4a254b483b5736573a763a643a24354bab6a9b398b4a7a37675a4936454a3b573a763756374637163a6436532))).map Grid.toRows)
private def box11104_4_gram22_run0 : Option (Grid 12) := box11104_4_gram22_run0Rows.map Grid.ofRows
private theorem box11104_4_gram22_run0_eq : (box11104_4_gram20_right.bind (run row11104Orientation.signs 32 0x715251427132513272613261213054bab4763276b6a572a575a4a254b483b5736573a763a643a24354bab6a9b398b4a7a37675a4936454a3b573a763756374637163a6436532)) = box11104_4_gram22_run0 := by decide +kernel

private def box11104_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram22_run0.bind (run row11104Orientation.signs 3 0x715251427132))).map Grid.toRows)
private def box11104_4_gram22_run32 : Option (Grid 12) := box11104_4_gram22_run32Rows.map Grid.ofRows
private theorem box11104_4_gram22_run32_eq : (box11104_4_gram22_run0.bind (run row11104Orientation.signs 3 0x715251427132)) = box11104_4_gram22_run32 := by decide +kernel

private theorem box11104_4_gram22_run : box11104_4_gram20_right.bind (run row11104Orientation.signs 35 0x715251427132513272613261213054bab4763276b6a572a575a4a254b483b5736573a763a643a24354bab6a9b398b4a7a37675a4936454a3b573a763756374637163a6436532) = box11104_4_gram22_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0x715251427132513272613261213054bab4763276b6a572a575a4a254b483b5736573a763a643a24354bab6a9b398b4a7a37675a4936454a3b573a763756374637163a6436532 box11104_4_gram22_run0_eq (box11104_4_gram22_run32_eq)

def box11104_4_gram22 : Tree 12 := .close 35 0x715251427132513272613261213054bab4763276b6a572a575a4a254b483b5736573a763a643a24354bab6a9b398b4a7a37675a4936454a3b573a763756374637163a6436532
private theorem box11104_4_gram22_checked : box11104_4_gram22.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram22_run (by decide +kernel)

def box11104_4_gram20 : Tree 12 := .split 25 0xb5a8a37675a454a3a843a643a376a643a376a643a376a643a376a674746375627432726365323240b39893646543a3414031 3 6 (100036868628963) box11104_4_gram21 box11104_4_gram22
private theorem box11104_4_gram20_checked : box11104_4_gram20.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram19_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram20_run box11104_4_gram20_left_eq box11104_4_gram20_right_eq box11104_4_gram21_checked box11104_4_gram22_checked

private def box11104_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram19_right.bind (run row11104Orientation.signs 18 0x72a4a76474637263a653a25365327432a341a3403240a097726370639043a04190414031))).map Grid.toRows)
private def box11104_4_gram23_run0 : Option (Grid 12) := box11104_4_gram23_run0Rows.map Grid.ofRows
private theorem box11104_4_gram23_run0_eq : (box11104_4_gram19_right.bind (run row11104Orientation.signs 18 0x72a4a76474637263a653a25365327432a341a3403240a097726370639043a04190414031)) = box11104_4_gram23_run0 := by decide +kernel

private theorem box11104_4_gram23_run : box11104_4_gram19_right.bind (run row11104Orientation.signs 18 0x72a4a76474637263a653a25365327432a341a3403240a097726370639043a04190414031) = box11104_4_gram23_run0 :=
  box11104_4_gram23_run0_eq

def box11104_4_gram23 : Tree 12 := .close 18 0x72a4a76474637263a653a25365327432a341a3403240a097726370639043a04190414031
private theorem box11104_4_gram23_checked : box11104_4_gram23.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram23_run (by decide +kernel)

def box11104_4_gram19 : Tree 12 := .split 2 0x93645463 3 4 (38598987895781) box11104_4_gram20 box11104_4_gram23
private theorem box11104_4_gram19_checked : box11104_4_gram19.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box11104_4_gram19_run box11104_4_gram19_left_eq box11104_4_gram19_right_eq box11104_4_gram20_checked box11104_4_gram23_checked

def box11104_4_gram13 : Tree 12 := .split 2 0x32404031 3 6 (88303735957384) box11104_4_gram14 box11104_4_gram19
private theorem box11104_4_gram13_checked : box11104_4_gram13.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram13_run box11104_4_gram13_left_eq box11104_4_gram13_right_eq box11104_4_gram14_checked box11104_4_gram19_checked

private def box11104_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram12_right.bind (run row11104Orientation.signs 18 0xa372a342a2537261a340a0979062926472634263a2439243603232409364a341a0414031))).map Grid.toRows)
private def box11104_4_gram24_run0 : Option (Grid 12) := box11104_4_gram24_run0Rows.map Grid.ofRows
private theorem box11104_4_gram24_run0_eq : (box11104_4_gram12_right.bind (run row11104Orientation.signs 18 0xa372a342a2537261a340a0979062926472634263a2439243603232409364a341a0414031)) = box11104_4_gram24_run0 := by decide +kernel

private theorem box11104_4_gram24_run : box11104_4_gram12_right.bind (run row11104Orientation.signs 18 0xa372a342a2537261a340a0979062926472634263a2439243603232409364a341a0414031) = box11104_4_gram24_run0 :=
  box11104_4_gram24_run0_eq

def box11104_4_gram24 : Tree 12 := .close 18 0xa372a342a2537261a340a0979062926472634263a2439243603232409364a341a0414031
private theorem box11104_4_gram24_checked : box11104_4_gram24.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram24_run (by decide +kernel)

def box11104_4_gram12 : Tree 12 := .split 0 0x0 3 4 (59293035863653) box11104_4_gram13 box11104_4_gram24
private theorem box11104_4_gram12_checked : box11104_4_gram12.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11104_4_gram12_run box11104_4_gram12_left_eq box11104_4_gram12_right_eq box11104_4_gram13_checked box11104_4_gram24_checked

def box11104_4_gram2 : Tree 12 := .split 0 0x0 3 6 (64837470614226) box11104_4_gram3 box11104_4_gram12
private theorem box11104_4_gram2_checked : box11104_4_gram2.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram2_run box11104_4_gram2_left_eq box11104_4_gram2_right_eq box11104_4_gram3_checked box11104_4_gram12_checked

private def box11104_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram1_right.bind (run row11104Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11104_4_gram25_run0 : Option (Grid 12) := box11104_4_gram25_run0Rows.map Grid.ofRows
private theorem box11104_4_gram25_run0_eq : (box11104_4_gram1_right.bind (run row11104Orientation.signs 1 0x3041)) = box11104_4_gram25_run0 := by decide +kernel

private theorem box11104_4_gram25_run : box11104_4_gram1_right.bind (run row11104Orientation.signs 1 0x3041) = box11104_4_gram25_run0 :=
  box11104_4_gram25_run0_eq

def box11104_4_gram25 : Tree 12 := .close 1 0x3041
private theorem box11104_4_gram25_checked : box11104_4_gram25.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram25_run (by decide +kernel)

def box11104_4_gram1 : Tree 12 := .split 0 0x0 3 4 (100681131799397) box11104_4_gram2 box11104_4_gram25
private theorem box11104_4_gram1_checked : box11104_4_gram1.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram1_run box11104_4_gram1_left_eq box11104_4_gram1_right_eq box11104_4_gram2_checked box11104_4_gram25_checked

private def box11104_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram0_right.bind (run row11104Orientation.signs 1 0x4361))).map Grid.toRows)
private def box11104_4_gram26_run0 : Option (Grid 12) := box11104_4_gram26_run0Rows.map Grid.ofRows
private theorem box11104_4_gram26_run0_eq : (box11104_4_gram0_right.bind (run row11104Orientation.signs 1 0x4361)) = box11104_4_gram26_run0 := by decide +kernel

private theorem box11104_4_gram26_run : box11104_4_gram0_right.bind (run row11104Orientation.signs 1 0x4361) = box11104_4_gram26_run0 :=
  box11104_4_gram26_run0_eq

private def box11104_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram26_run0 0 0 3 4 (73597145592400) false).map Grid.toRows)
private def box11104_4_gram26_left : Option (Grid 12) := box11104_4_gram26_leftRows.map Grid.ofRows
private theorem box11104_4_gram26_left_eq : splitChild? row11104Orientation.signs box11104_4_gram26_run0 0 0 3 4 (73597145592400) false = box11104_4_gram26_left := by decide +kernel

private def box11104_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram26_run0 0 0 3 4 (73597145592400) true).map Grid.toRows)
private def box11104_4_gram26_right : Option (Grid 12) := box11104_4_gram26_rightRows.map Grid.ofRows
private theorem box11104_4_gram26_right_eq : splitChild? row11104Orientation.signs box11104_4_gram26_run0 0 0 3 4 (73597145592400) true = box11104_4_gram26_right := by decide +kernel

private theorem box11104_4_gram27_run : box11104_4_gram26_left.bind (run row11104Orientation.signs 0 0x0) = box11104_4_gram26_left :=
  run_from_zero row11104Orientation.signs 0 box11104_4_gram26_left

private def box11104_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram26_left 0 0 3 6 (143598829329852) false).map Grid.toRows)
private def box11104_4_gram27_left : Option (Grid 12) := box11104_4_gram27_leftRows.map Grid.ofRows
private theorem box11104_4_gram27_left_eq : splitChild? row11104Orientation.signs box11104_4_gram26_left 0 0 3 6 (143598829329852) false = box11104_4_gram27_left := by decide +kernel

private def box11104_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram26_left 0 0 3 6 (143598829329852) true).map Grid.toRows)
private def box11104_4_gram27_right : Option (Grid 12) := box11104_4_gram27_rightRows.map Grid.ofRows
private theorem box11104_4_gram27_right_eq : splitChild? row11104Orientation.signs box11104_4_gram26_left 0 0 3 6 (143598829329852) true = box11104_4_gram27_right := by decide +kernel

private theorem box11104_4_gram28_run : box11104_4_gram27_left.bind (run row11104Orientation.signs 0 0x0) = box11104_4_gram27_left :=
  run_from_zero row11104Orientation.signs 0 box11104_4_gram27_left

private def box11104_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram27_left 0 0 3 4 (45751042760155) false).map Grid.toRows)
private def box11104_4_gram28_left : Option (Grid 12) := box11104_4_gram28_leftRows.map Grid.ofRows
private theorem box11104_4_gram28_left_eq : splitChild? row11104Orientation.signs box11104_4_gram27_left 0 0 3 4 (45751042760155) false = box11104_4_gram28_left := by decide +kernel

private def box11104_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram27_left 0 0 3 4 (45751042760155) true).map Grid.toRows)
private def box11104_4_gram28_right : Option (Grid 12) := box11104_4_gram28_rightRows.map Grid.ofRows
private theorem box11104_4_gram28_right_eq : splitChild? row11104Orientation.signs box11104_4_gram27_left 0 0 3 4 (45751042760155) true = box11104_4_gram28_right := by decide +kernel

private def box11104_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram28_left.bind (run row11104Orientation.signs 9 0x743272633240b39893643264845365434031))).map Grid.toRows)
private def box11104_4_gram29_run0 : Option (Grid 12) := box11104_4_gram29_run0Rows.map Grid.ofRows
private theorem box11104_4_gram29_run0_eq : (box11104_4_gram28_left.bind (run row11104Orientation.signs 9 0x743272633240b39893643264845365434031)) = box11104_4_gram29_run0 := by decide +kernel

private theorem box11104_4_gram29_run : box11104_4_gram28_left.bind (run row11104Orientation.signs 9 0x743272633240b39893643264845365434031) = box11104_4_gram29_run0 :=
  box11104_4_gram29_run0_eq

private def box11104_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram29_run0 0 0 3 6 (127684415315197) false).map Grid.toRows)
private def box11104_4_gram29_left : Option (Grid 12) := box11104_4_gram29_leftRows.map Grid.ofRows
private theorem box11104_4_gram29_left_eq : splitChild? row11104Orientation.signs box11104_4_gram29_run0 0 0 3 6 (127684415315197) false = box11104_4_gram29_left := by decide +kernel

private def box11104_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram29_run0 0 0 3 6 (127684415315197) true).map Grid.toRows)
private def box11104_4_gram29_right : Option (Grid 12) := box11104_4_gram29_rightRows.map Grid.ofRows
private theorem box11104_4_gram29_right_eq : splitChild? row11104Orientation.signs box11104_4_gram29_run0 0 0 3 6 (127684415315197) true = box11104_4_gram29_right := by decide +kernel

private def box11104_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram29_left.bind (run row11104Orientation.signs 7 0xa397a376a6747463546375626532))).map Grid.toRows)
private def box11104_4_gram30_run0 : Option (Grid 12) := box11104_4_gram30_run0Rows.map Grid.ofRows
private theorem box11104_4_gram30_run0_eq : (box11104_4_gram29_left.bind (run row11104Orientation.signs 7 0xa397a376a6747463546375626532)) = box11104_4_gram30_run0 := by decide +kernel

private theorem box11104_4_gram30_run : box11104_4_gram29_left.bind (run row11104Orientation.signs 7 0xa397a376a6747463546375626532) = box11104_4_gram30_run0 :=
  box11104_4_gram30_run0_eq

private def box11104_4_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram30_run0 0 0 3 4 (31827991344032) false).map Grid.toRows)
private def box11104_4_gram30_left : Option (Grid 12) := box11104_4_gram30_leftRows.map Grid.ofRows
private theorem box11104_4_gram30_left_eq : splitChild? row11104Orientation.signs box11104_4_gram30_run0 0 0 3 4 (31827991344032) false = box11104_4_gram30_left := by decide +kernel

private def box11104_4_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_4_gram30_run0 0 0 3 4 (31827991344032) true).map Grid.toRows)
private def box11104_4_gram30_right : Option (Grid 12) := box11104_4_gram30_rightRows.map Grid.ofRows
private theorem box11104_4_gram30_right_eq : splitChild? row11104Orientation.signs box11104_4_gram30_run0 0 0 3 4 (31827991344032) true = box11104_4_gram30_right := by decide +kernel

private def box11104_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram30_left.bind (run row11104Orientation.signs 27 0x32b732b6b2a572a575a4a25454a3b673b573b273a7637563726342633240b398b397a37675a49364326454a37463a643a243a3414031))).map Grid.toRows)
private def box11104_4_gram31_run0 : Option (Grid 12) := box11104_4_gram31_run0Rows.map Grid.ofRows
private theorem box11104_4_gram31_run0_eq : (box11104_4_gram30_left.bind (run row11104Orientation.signs 27 0x32b732b6b2a572a575a4a25454a3b673b573b273a7637563726342633240b398b397a37675a49364326454a37463a643a243a3414031)) = box11104_4_gram31_run0 := by decide +kernel

private theorem box11104_4_gram31_run : box11104_4_gram30_left.bind (run row11104Orientation.signs 27 0x32b732b6b2a572a575a4a25454a3b673b573b273a7637563726342633240b398b397a37675a49364326454a37463a643a243a3414031) = box11104_4_gram31_run0 :=
  box11104_4_gram31_run0_eq

def box11104_4_gram31 : Tree 12 := .close 27 0x32b732b6b2a572a575a4a25454a3b673b573b273a7637563726342633240b398b397a37675a49364326454a37463a643a243a3414031
private theorem box11104_4_gram31_checked : box11104_4_gram31.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram30_left = true :=
  Tree.checkToFrom_close_eq box11104_4_gram31_run (by decide +kernel)

private def box11104_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram30_right.bind (run row11104Orientation.signs 16 0xa275a26575a465a4a25454a3a673a763756374637263a643a2436532a3413240))).map Grid.toRows)
private def box11104_4_gram32_run0 : Option (Grid 12) := box11104_4_gram32_run0Rows.map Grid.ofRows
private theorem box11104_4_gram32_run0_eq : (box11104_4_gram30_right.bind (run row11104Orientation.signs 16 0xa275a26575a465a4a25454a3a673a763756374637263a643a2436532a3413240)) = box11104_4_gram32_run0 := by decide +kernel

private theorem box11104_4_gram32_run : box11104_4_gram30_right.bind (run row11104Orientation.signs 16 0xa275a26575a465a4a25454a3a673a763756374637263a643a2436532a3413240) = box11104_4_gram32_run0 :=
  box11104_4_gram32_run0_eq

def box11104_4_gram32 : Tree 12 := .close 16 0xa275a26575a465a4a25454a3a673a763756374637263a643a2436532a3413240
private theorem box11104_4_gram32_checked : box11104_4_gram32.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram30_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram32_run (by decide +kernel)

def box11104_4_gram30 : Tree 12 := .split 7 0xa397a376a6747463546375626532 3 4 (31827991344032) box11104_4_gram31 box11104_4_gram32
private theorem box11104_4_gram30_checked : box11104_4_gram30.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram29_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram30_run box11104_4_gram30_left_eq box11104_4_gram30_right_eq box11104_4_gram31_checked box11104_4_gram32_checked

private def box11104_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram29_right.bind (run row11104Orientation.signs 20 0x32b6b376b28582653265869465b38493b673b563b6536532824093b8b398b39793643264b6738463))).map Grid.toRows)
private def box11104_4_gram33_run0 : Option (Grid 12) := box11104_4_gram33_run0Rows.map Grid.ofRows
private theorem box11104_4_gram33_run0_eq : (box11104_4_gram29_right.bind (run row11104Orientation.signs 20 0x32b6b376b28582653265869465b38493b673b563b6536532824093b8b398b39793643264b6738463)) = box11104_4_gram33_run0 := by decide +kernel

private theorem box11104_4_gram33_run : box11104_4_gram29_right.bind (run row11104Orientation.signs 20 0x32b6b376b28582653265869465b38493b673b563b6536532824093b8b398b39793643264b6738463) = box11104_4_gram33_run0 :=
  box11104_4_gram33_run0_eq

def box11104_4_gram33 : Tree 12 := .close 20 0x32b6b376b28582653265869465b38493b673b563b6536532824093b8b398b39793643264b6738463
private theorem box11104_4_gram33_checked : box11104_4_gram33.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram33_run (by decide +kernel)

def box11104_4_gram29 : Tree 12 := .split 9 0x743272633240b39893643264845365434031 3 6 (127684415315197) box11104_4_gram30 box11104_4_gram33
private theorem box11104_4_gram29_checked : box11104_4_gram29.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram29_run box11104_4_gram29_left_eq box11104_4_gram29_right_eq box11104_4_gram30_checked box11104_4_gram33_checked

private def box11104_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram28_right.bind (run row11104Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11104_4_gram34_run0 : Option (Grid 12) := box11104_4_gram34_run0Rows.map Grid.ofRows
private theorem box11104_4_gram34_run0_eq : (box11104_4_gram28_right.bind (run row11104Orientation.signs 3 0x432032644031)) = box11104_4_gram34_run0 := by decide +kernel

private theorem box11104_4_gram34_run : box11104_4_gram28_right.bind (run row11104Orientation.signs 3 0x432032644031) = box11104_4_gram34_run0 :=
  box11104_4_gram34_run0_eq

def box11104_4_gram34 : Tree 12 := .close 3 0x432032644031
private theorem box11104_4_gram34_checked : box11104_4_gram34.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram34_run (by decide +kernel)

def box11104_4_gram28 : Tree 12 := .split 0 0x0 3 4 (45751042760155) box11104_4_gram29 box11104_4_gram34
private theorem box11104_4_gram28_checked : box11104_4_gram28.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram28_run box11104_4_gram28_left_eq box11104_4_gram28_right_eq box11104_4_gram29_checked box11104_4_gram34_checked

private def box11104_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram27_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364))).map Grid.toRows)
private def box11104_4_gram35_run0 : Option (Grid 12) := box11104_4_gram35_run0Rows.map Grid.ofRows
private theorem box11104_4_gram35_run0_eq : (box11104_4_gram27_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364)) = box11104_4_gram35_run0 := by decide +kernel

private theorem box11104_4_gram35_run : box11104_4_gram27_right.bind (run row11104Orientation.signs 4 0x946393b8b3979364) = box11104_4_gram35_run0 :=
  box11104_4_gram35_run0_eq

def box11104_4_gram35 : Tree 12 := .close 4 0x946393b8b3979364
private theorem box11104_4_gram35_checked : box11104_4_gram35.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram27_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram35_run (by decide +kernel)

def box11104_4_gram27 : Tree 12 := .split 0 0x0 3 6 (143598829329852) box11104_4_gram28 box11104_4_gram35
private theorem box11104_4_gram27_checked : box11104_4_gram27.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram26_left = true :=
  Tree.checkToFrom_split_eq box11104_4_gram27_run box11104_4_gram27_left_eq box11104_4_gram27_right_eq box11104_4_gram28_checked box11104_4_gram35_checked

private def box11104_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_4_gram26_right.bind (run row11104Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11104_4_gram36_run0 : Option (Grid 12) := box11104_4_gram36_run0Rows.map Grid.ofRows
private theorem box11104_4_gram36_run0_eq : (box11104_4_gram26_right.bind (run row11104Orientation.signs 2 0x31203264)) = box11104_4_gram36_run0 := by decide +kernel

private theorem box11104_4_gram36_run : box11104_4_gram26_right.bind (run row11104Orientation.signs 2 0x31203264) = box11104_4_gram36_run0 :=
  box11104_4_gram36_run0_eq

def box11104_4_gram36 : Tree 12 := .close 2 0x31203264
private theorem box11104_4_gram36_checked : box11104_4_gram36.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box11104_4_gram36_run (by decide +kernel)

def box11104_4_gram26 : Tree 12 := .split 1 0x4361 3 4 (73597145592400) box11104_4_gram27 box11104_4_gram36
private theorem box11104_4_gram26_checked : box11104_4_gram26.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11104_4_gram26_run box11104_4_gram26_left_eq box11104_4_gram26_right_eq box11104_4_gram27_checked box11104_4_gram36_checked

def box11104_4_gram0 : Tree 12 := .split 4 0x321051a4a197a7b9 3 6 (111770001300543) box11104_4_gram1 box11104_4_gram26
private theorem box11104_4_gram0_checked : box11104_4_gram0.checkToFrom row11104Orientation.signs (fun _ => false) box11104_4_start = true :=
  Tree.checkToFrom_split_eq box11104_4_gram0_run box11104_4_gram0_left_eq box11104_4_gram0_right_eq box11104_4_gram1_checked box11104_4_gram26_checked

def box11104_4 : CoherenceTree 12 := .box box11104_4_gram0

theorem box11104_4_checked : box11104_4.withAngles row11104Pattern row11104Orientation.signs row11104Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11104Pattern) (s := row11104Orientation.signs) (cuts := row11104Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11104_4_gram0)
    box11104_4_start_eq box11104_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
