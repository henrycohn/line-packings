module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23640 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23640_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23640Pattern row23640Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box23640_11_start : Option (Grid 12) := box23640_11_startRows.map Grid.ofRows
private theorem box23640_11_start_eq : (some (angleStart row23640Pattern row23640Cuts (208590549928640, 208959985835573))) = box23640_11_start := by decide +kernel

private def box23640_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_11_start.bind (run row23640Orientation.signs 32 0x94a7917597a49460642094a797a46352753240614321946021306420321094a797a461524061946021306420321094a797a497537532406194a797a461522130321094a797a4975375325021946021602130321094a72165975343b2615260425371735185312160213064203210))).map Grid.toRows)
private def box23640_11_gram0_run0 : Option (Grid 12) := box23640_11_gram0_run0Rows.map Grid.ofRows
private theorem box23640_11_gram0_run0_eq : (box23640_11_start.bind (run row23640Orientation.signs 32 0x94a7917597a49460642094a797a46352753240614321946021306420321094a797a461524061946021306420321094a797a497537532406194a797a461522130321094a797a4975375325021946021602130321094a72165975343b2615260425371735185312160213064203210)) = box23640_11_gram0_run0 := by decide +kernel

private def box23640_11_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_11_gram0_run0.bind (run row23640Orientation.signs 23 0x94a7917597a49460642094a797a46352753240614321946021306420321094a797a4615240619460213064203210))).map Grid.toRows)
private def box23640_11_gram0_run32 : Option (Grid 12) := box23640_11_gram0_run32Rows.map Grid.ofRows
private theorem box23640_11_gram0_run32_eq : (box23640_11_gram0_run0.bind (run row23640Orientation.signs 23 0x94a7917597a49460642094a797a46352753240614321946021306420321094a797a4615240619460213064203210)) = box23640_11_gram0_run32 := by decide +kernel

private theorem box23640_11_gram0_run : box23640_11_start.bind (run row23640Orientation.signs 55 0x94a7917597a49460642094a797a46352753240614321946021306420321094a797a461524061946021306420321094a797a497537532406194a797a461522130321094a797a4975375325021946021602130321094a72165975343b2615260425371735185312160213064203210) = box23640_11_gram0_run32 :=
  run_from_eq row23640Orientation.signs 32 23 0x94a7917597a49460642094a797a46352753240614321946021306420321094a797a461524061946021306420321094a797a497537532406194a797a461522130321094a797a4975375325021946021602130321094a72165975343b2615260425371735185312160213064203210 box23640_11_gram0_run0_eq (box23640_11_gram0_run32_eq)

private def box23640_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23640Orientation.signs box23640_11_gram0_run32 0 0 3 4 (95852414875276) false).map Grid.toRows)
private def box23640_11_gram0_left : Option (Grid 12) := box23640_11_gram0_leftRows.map Grid.ofRows
private theorem box23640_11_gram0_left_eq : splitChild? row23640Orientation.signs box23640_11_gram0_run32 0 0 3 4 (95852414875276) false = box23640_11_gram0_left := by decide +kernel

private def box23640_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23640Orientation.signs box23640_11_gram0_run32 0 0 3 4 (95852414875276) true).map Grid.toRows)
private def box23640_11_gram0_right : Option (Grid 12) := box23640_11_gram0_rightRows.map Grid.ofRows
private theorem box23640_11_gram0_right_eq : splitChild? row23640Orientation.signs box23640_11_gram0_run32 0 0 3 4 (95852414875276) true = box23640_11_gram0_right := by decide +kernel

private def box23640_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_11_gram0_left.bind (run row23640Orientation.signs 9 0x94a797a494a797a494606420405154325431))).map Grid.toRows)
private def box23640_11_gram1_run0 : Option (Grid 12) := box23640_11_gram1_run0Rows.map Grid.ofRows
private theorem box23640_11_gram1_run0_eq : (box23640_11_gram0_left.bind (run row23640Orientation.signs 9 0x94a797a494a797a494606420405154325431)) = box23640_11_gram1_run0 := by decide +kernel

private theorem box23640_11_gram1_run : box23640_11_gram0_left.bind (run row23640Orientation.signs 9 0x94a797a494a797a494606420405154325431) = box23640_11_gram1_run0 :=
  box23640_11_gram1_run0_eq

private def box23640_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23640Orientation.signs box23640_11_gram1_run0 0 0 3 4 (63768088508672) false).map Grid.toRows)
private def box23640_11_gram1_left : Option (Grid 12) := box23640_11_gram1_leftRows.map Grid.ofRows
private theorem box23640_11_gram1_left_eq : splitChild? row23640Orientation.signs box23640_11_gram1_run0 0 0 3 4 (63768088508672) false = box23640_11_gram1_left := by decide +kernel

private def box23640_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23640Orientation.signs box23640_11_gram1_run0 0 0 3 4 (63768088508672) true).map Grid.toRows)
private def box23640_11_gram1_right : Option (Grid 12) := box23640_11_gram1_rightRows.map Grid.ofRows
private theorem box23640_11_gram1_right_eq : splitChild? row23640Orientation.signs box23640_11_gram1_run0 0 0 3 4 (63768088508672) true = box23640_11_gram1_right := by decide +kernel

private def box23640_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_11_gram1_left.bind (run row23640Orientation.signs 27 0x907697a4709490434062604276906490946094a797a470947643904364909460642094a797a490434051946064209043543240515431))).map Grid.toRows)
private def box23640_11_gram2_run0 : Option (Grid 12) := box23640_11_gram2_run0Rows.map Grid.ofRows
private theorem box23640_11_gram2_run0_eq : (box23640_11_gram1_left.bind (run row23640Orientation.signs 27 0x907697a4709490434062604276906490946094a797a470947643904364909460642094a797a490434051946064209043543240515431)) = box23640_11_gram2_run0 := by decide +kernel

private theorem box23640_11_gram2_run : box23640_11_gram1_left.bind (run row23640Orientation.signs 27 0x907697a4709490434062604276906490946094a797a470947643904364909460642094a797a490434051946064209043543240515431) = box23640_11_gram2_run0 :=
  box23640_11_gram2_run0_eq

def box23640_11_gram2 : Tree 12 := .close 27 0x907697a4709490434062604276906490946094a797a470947643904364909460642094a797a490434051946064209043543240515431
private theorem box23640_11_gram2_checked : box23640_11_gram2.checkToFrom row23640Orientation.signs (fun _ => false) box23640_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box23640_11_gram2_run (by decide +kernel)

private def box23640_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_11_gram1_right.bind (run row23640Orientation.signs 17 0x53979576739597a4736476436352649094603240642094a797a49453904354324031))).map Grid.toRows)
private def box23640_11_gram3_run0 : Option (Grid 12) := box23640_11_gram3_run0Rows.map Grid.ofRows
private theorem box23640_11_gram3_run0_eq : (box23640_11_gram1_right.bind (run row23640Orientation.signs 17 0x53979576739597a4736476436352649094603240642094a797a49453904354324031)) = box23640_11_gram3_run0 := by decide +kernel

private theorem box23640_11_gram3_run : box23640_11_gram1_right.bind (run row23640Orientation.signs 17 0x53979576739597a4736476436352649094603240642094a797a49453904354324031) = box23640_11_gram3_run0 :=
  box23640_11_gram3_run0_eq

def box23640_11_gram3 : Tree 12 := .close 17 0x53979576739597a4736476436352649094603240642094a797a49453904354324031
private theorem box23640_11_gram3_checked : box23640_11_gram3.checkToFrom row23640Orientation.signs (fun _ => false) box23640_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box23640_11_gram3_run (by decide +kernel)

def box23640_11_gram1 : Tree 12 := .split 9 0x94a797a494a797a494606420405154325431 3 4 (63768088508672) box23640_11_gram2 box23640_11_gram3
private theorem box23640_11_gram1_checked : box23640_11_gram1.checkToFrom row23640Orientation.signs (fun _ => false) box23640_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box23640_11_gram1_run box23640_11_gram1_left_eq box23640_11_gram1_right_eq box23640_11_gram2_checked box23640_11_gram3_checked

private def box23640_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23640_11_gram0_right.bind (run row23640Orientation.signs 17 0x97a4975394539543753243919431543194a75487917597a473646473914394318430))).map Grid.toRows)
private def box23640_11_gram4_run0 : Option (Grid 12) := box23640_11_gram4_run0Rows.map Grid.ofRows
private theorem box23640_11_gram4_run0_eq : (box23640_11_gram0_right.bind (run row23640Orientation.signs 17 0x97a4975394539543753243919431543194a75487917597a473646473914394318430)) = box23640_11_gram4_run0 := by decide +kernel

private theorem box23640_11_gram4_run : box23640_11_gram0_right.bind (run row23640Orientation.signs 17 0x97a4975394539543753243919431543194a75487917597a473646473914394318430) = box23640_11_gram4_run0 :=
  box23640_11_gram4_run0_eq

def box23640_11_gram4 : Tree 12 := .close 17 0x97a4975394539543753243919431543194a75487917597a473646473914394318430
private theorem box23640_11_gram4_checked : box23640_11_gram4.checkToFrom row23640Orientation.signs (fun _ => false) box23640_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box23640_11_gram4_run (by decide +kernel)

def box23640_11_gram0 : Tree 12 := .split 55 0x94a7917597a49460642094a797a46352753240614321946021306420321094a797a461524061946021306420321094a797a497537532406194a797a461522130321094a797a4975375325021946021602130321094a72165975343b2615260425371735185312160213064203210 3 4 (95852414875276) box23640_11_gram1 box23640_11_gram4
private theorem box23640_11_gram0_checked : box23640_11_gram0.checkToFrom row23640Orientation.signs (fun _ => false) box23640_11_start = true :=
  Tree.checkToFrom_split_eq box23640_11_gram0_run box23640_11_gram0_left_eq box23640_11_gram0_right_eq box23640_11_gram1_checked box23640_11_gram4_checked

def box23640_11 : CoherenceTree 12 := .box box23640_11_gram0

theorem box23640_11_checked : box23640_11.withAngles row23640Pattern row23640Orientation.signs row23640Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23640Pattern) (s := row23640Orientation.signs) (cuts := row23640Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box23640_11_gram0)
    box23640_11_start_eq box23640_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
