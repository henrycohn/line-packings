module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29682Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29682 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29682_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29682Pattern row29682Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box29682_5_start : Option (Grid 12) := box29682_5_startRows.map Grid.ofRows
private theorem box29682_5_start_eq : (some (angleStart row29682Pattern row29682Cuts (206373934487043, 206743370393976))) = box29682_5_start := by decide +kernel

private def box29682_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_5_start.bind (run row29682Orientation.signs 7 0xa5969563b7a961a995a3b092a470))).map Grid.toRows)
private def box29682_5_gram0_run0 : Option (Grid 12) := box29682_5_gram0_run0Rows.map Grid.ofRows
private theorem box29682_5_gram0_run0_eq : (box29682_5_start.bind (run row29682Orientation.signs 7 0xa5969563b7a961a995a3b092a470)) = box29682_5_gram0_run0 := by decide +kernel

private theorem box29682_5_gram0_run : box29682_5_start.bind (run row29682Orientation.signs 7 0xa5969563b7a961a995a3b092a470) = box29682_5_gram0_run0 :=
  box29682_5_gram0_run0_eq

private def box29682_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_5_gram0_run0 0 0 0 6 (106177642635228) false).map Grid.toRows)
private def box29682_5_gram0_left : Option (Grid 12) := box29682_5_gram0_leftRows.map Grid.ofRows
private theorem box29682_5_gram0_left_eq : splitChild? row29682Orientation.signs box29682_5_gram0_run0 0 0 0 6 (106177642635228) false = box29682_5_gram0_left := by decide +kernel

private def box29682_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_5_gram0_run0 0 0 0 6 (106177642635228) true).map Grid.toRows)
private def box29682_5_gram0_right : Option (Grid 12) := box29682_5_gram0_rightRows.map Grid.ofRows
private theorem box29682_5_gram0_right_eq : splitChild? row29682Orientation.signs box29682_5_gram0_run0 0 0 0 6 (106177642635228) true = box29682_5_gram0_right := by decide +kernel

private def box29682_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_5_gram0_left.bind (run row29682Orientation.signs 32 0xb0a7b0a5b0a450a4b784a063607276a0a470b4a5b0a5a063607270625061b7a076a0a47061305496a0636072645176a094a064a0a47094706130a0636072706276a094b8a063906398726072706276a0b4a0876090a6b0a550a4a063607276a054a0a470a063607276a09486a063607276a064a06470762064a7a0636072806276a0))).map Grid.toRows)
private def box29682_5_gram1_run0 : Option (Grid 12) := box29682_5_gram1_run0Rows.map Grid.ofRows
private theorem box29682_5_gram1_run0_eq : (box29682_5_gram0_left.bind (run row29682Orientation.signs 32 0xb0a7b0a5b0a450a4b784a063607276a0a470b4a5b0a5a063607270625061b7a076a0a47061305496a0636072645176a094a064a0a47094706130a0636072706276a094b8a063906398726072706276a0b4a0876090a6b0a550a4a063607276a054a0a470a063607276a09486a063607276a064a06470762064a7a0636072806276a0)) = box29682_5_gram1_run0 := by decide +kernel

private def box29682_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_5_gram1_run0.bind (run row29682Orientation.signs 32 0xb0a7b0a5b0a450a4b784a063607276a0a470b4a5b0a5a063607270625061b7a076a0a47061305496a0636072645176a094a064a0a47094706130a0636072706276a0))).map Grid.toRows)
private def box29682_5_gram1_run32 : Option (Grid 12) := box29682_5_gram1_run32Rows.map Grid.ofRows
private theorem box29682_5_gram1_run32_eq : (box29682_5_gram1_run0.bind (run row29682Orientation.signs 32 0xb0a7b0a5b0a450a4b784a063607276a0a470b4a5b0a5a063607270625061b7a076a0a47061305496a0636072645176a094a064a0a47094706130a0636072706276a0)) = box29682_5_gram1_run32 := by decide +kernel

private def box29682_5_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_5_gram1_run32.bind (run row29682Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box29682_5_gram1_run64 : Option (Grid 12) := box29682_5_gram1_run64Rows.map Grid.ofRows
private theorem box29682_5_gram1_run64_eq : (box29682_5_gram1_run32.bind (run row29682Orientation.signs 1 0xb0a7)) = box29682_5_gram1_run64 := by decide +kernel

private theorem box29682_5_gram1_run : box29682_5_gram0_left.bind (run row29682Orientation.signs 65 0xb0a7b0a5b0a450a4b784a063607276a0a470b4a5b0a5a063607270625061b7a076a0a47061305496a0636072645176a094a064a0a47094706130a0636072706276a094b8a063906398726072706276a0b4a0876090a6b0a550a4a063607276a054a0a470a063607276a09486a063607276a064a06470762064a7a0636072806276a0) = box29682_5_gram1_run64 :=
  run_from_eq row29682Orientation.signs 32 33 0xb0a7b0a5b0a450a4b784a063607276a0a470b4a5b0a5a063607270625061b7a076a0a47061305496a0636072645176a094a064a0a47094706130a0636072706276a094b8a063906398726072706276a0b4a0876090a6b0a550a4a063607276a054a0a470a063607276a09486a063607276a064a06470762064a7a0636072806276a0 box29682_5_gram1_run0_eq (run_from_eq row29682Orientation.signs 32 1 0xb0a7b0a5b0a450a4b784a063607276a0a470b4a5b0a5a063607270625061b7a076a0a47061305496a0636072645176a094a064a0a47094706130a0636072706276a0 box29682_5_gram1_run32_eq (box29682_5_gram1_run64_eq))

def box29682_5_gram1 : Tree 12 := .close 65 0xb0a7b0a5b0a450a4b784a063607276a0a470b4a5b0a5a063607270625061b7a076a0a47061305496a0636072645176a094a064a0a47094706130a0636072706276a094b8a063906398726072706276a0b4a0876090a6b0a550a4a063607276a054a0a470a063607276a09486a063607276a064a06470762064a7a0636072806276a0
private theorem box29682_5_gram1_checked : box29682_5_gram1.checkToFrom row29682Orientation.signs (fun _ => false) box29682_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box29682_5_gram1_run (by decide +kernel)

private def box29682_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_5_gram0_right.bind (run row29682Orientation.signs 10 0x7541b7848721b4a054a0a1907190b0a590635063))).map Grid.toRows)
private def box29682_5_gram2_run0 : Option (Grid 12) := box29682_5_gram2_run0Rows.map Grid.ofRows
private theorem box29682_5_gram2_run0_eq : (box29682_5_gram0_right.bind (run row29682Orientation.signs 10 0x7541b7848721b4a054a0a1907190b0a590635063)) = box29682_5_gram2_run0 := by decide +kernel

private theorem box29682_5_gram2_run : box29682_5_gram0_right.bind (run row29682Orientation.signs 10 0x7541b7848721b4a054a0a1907190b0a590635063) = box29682_5_gram2_run0 :=
  box29682_5_gram2_run0_eq

private def box29682_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_5_gram2_run0 0 0 0 6 (141628077393570) false).map Grid.toRows)
private def box29682_5_gram2_left : Option (Grid 12) := box29682_5_gram2_leftRows.map Grid.ofRows
private theorem box29682_5_gram2_left_eq : splitChild? row29682Orientation.signs box29682_5_gram2_run0 0 0 0 6 (141628077393570) false = box29682_5_gram2_left := by decide +kernel

private def box29682_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_5_gram2_run0 0 0 0 6 (141628077393570) true).map Grid.toRows)
private def box29682_5_gram2_right : Option (Grid 12) := box29682_5_gram2_rightRows.map Grid.ofRows
private theorem box29682_5_gram2_right_eq : splitChild? row29682Orientation.signs box29682_5_gram2_run0 0 0 0 6 (141628077393570) true = box29682_5_gram2_right := by decide +kernel

private theorem box29682_5_gram3_run : box29682_5_gram2_left.bind (run row29682Orientation.signs 0 0x0) = box29682_5_gram2_left :=
  run_from_zero row29682Orientation.signs 0 box29682_5_gram2_left

private def box29682_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_5_gram2_left 0 0 0 6 (123902860014399) false).map Grid.toRows)
private def box29682_5_gram3_left : Option (Grid 12) := box29682_5_gram3_leftRows.map Grid.ofRows
private theorem box29682_5_gram3_left_eq : splitChild? row29682Orientation.signs box29682_5_gram2_left 0 0 0 6 (123902860014399) false = box29682_5_gram3_left := by decide +kernel

private def box29682_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29682Orientation.signs box29682_5_gram2_left 0 0 0 6 (123902860014399) true).map Grid.toRows)
private def box29682_5_gram3_right : Option (Grid 12) := box29682_5_gram3_rightRows.map Grid.ofRows
private theorem box29682_5_gram3_right_eq : splitChild? row29682Orientation.signs box29682_5_gram2_left 0 0 0 6 (123902860014399) true = box29682_5_gram3_right := by decide +kernel

private def box29682_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_5_gram3_left.bind (run row29682Orientation.signs 25 0xa09797b575b4b7848763906383929872736270628721b7a097a076a075a0b4a054a0a470b0a590a3a0638361506121606130))).map Grid.toRows)
private def box29682_5_gram4_run0 : Option (Grid 12) := box29682_5_gram4_run0Rows.map Grid.ofRows
private theorem box29682_5_gram4_run0_eq : (box29682_5_gram3_left.bind (run row29682Orientation.signs 25 0xa09797b575b4b7848763906383929872736270628721b7a097a076a075a0b4a054a0a470b0a590a3a0638361506121606130)) = box29682_5_gram4_run0 := by decide +kernel

private theorem box29682_5_gram4_run : box29682_5_gram3_left.bind (run row29682Orientation.signs 25 0xa09797b575b4b7848763906383929872736270628721b7a097a076a075a0b4a054a0a470b0a590a3a0638361506121606130) = box29682_5_gram4_run0 :=
  box29682_5_gram4_run0_eq

def box29682_5_gram4 : Tree 12 := .close 25 0xa09797b575b4b7848763906383929872736270628721b7a097a076a075a0b4a054a0a470b0a590a3a0638361506121606130
private theorem box29682_5_gram4_checked : box29682_5_gram4.checkToFrom row29682Orientation.signs (fun _ => false) box29682_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box29682_5_gram4_run (by decide +kernel)

private def box29682_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_5_gram3_right.bind (run row29682Orientation.signs 26 0xb094b07494a394b0b7a0431040ba94b8b0a7b784b074987243a18721b4a0b790a1907190a470b0a591a3a16390635063706276a0))).map Grid.toRows)
private def box29682_5_gram5_run0 : Option (Grid 12) := box29682_5_gram5_run0Rows.map Grid.ofRows
private theorem box29682_5_gram5_run0_eq : (box29682_5_gram3_right.bind (run row29682Orientation.signs 26 0xb094b07494a394b0b7a0431040ba94b8b0a7b784b074987243a18721b4a0b790a1907190a470b0a591a3a16390635063706276a0)) = box29682_5_gram5_run0 := by decide +kernel

private theorem box29682_5_gram5_run : box29682_5_gram3_right.bind (run row29682Orientation.signs 26 0xb094b07494a394b0b7a0431040ba94b8b0a7b784b074987243a18721b4a0b790a1907190a470b0a591a3a16390635063706276a0) = box29682_5_gram5_run0 :=
  box29682_5_gram5_run0_eq

def box29682_5_gram5 : Tree 12 := .close 26 0xb094b07494a394b0b7a0431040ba94b8b0a7b784b074987243a18721b4a0b790a1907190a470b0a591a3a16390635063706276a0
private theorem box29682_5_gram5_checked : box29682_5_gram5.checkToFrom row29682Orientation.signs (fun _ => false) box29682_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box29682_5_gram5_run (by decide +kernel)

def box29682_5_gram3 : Tree 12 := .split 0 0x0 0 6 (123902860014399) box29682_5_gram4 box29682_5_gram5
private theorem box29682_5_gram3_checked : box29682_5_gram3.checkToFrom row29682Orientation.signs (fun _ => false) box29682_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box29682_5_gram3_run box29682_5_gram3_left_eq box29682_5_gram3_right_eq box29682_5_gram4_checked box29682_5_gram5_checked

private def box29682_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29682_5_gram2_right.bind (run row29682Orientation.signs 1 0x6130))).map Grid.toRows)
private def box29682_5_gram6_run0 : Option (Grid 12) := box29682_5_gram6_run0Rows.map Grid.ofRows
private theorem box29682_5_gram6_run0_eq : (box29682_5_gram2_right.bind (run row29682Orientation.signs 1 0x6130)) = box29682_5_gram6_run0 := by decide +kernel

private theorem box29682_5_gram6_run : box29682_5_gram2_right.bind (run row29682Orientation.signs 1 0x6130) = box29682_5_gram6_run0 :=
  box29682_5_gram6_run0_eq

def box29682_5_gram6 : Tree 12 := .close 1 0x6130
private theorem box29682_5_gram6_checked : box29682_5_gram6.checkToFrom row29682Orientation.signs (fun _ => false) box29682_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box29682_5_gram6_run (by decide +kernel)

def box29682_5_gram2 : Tree 12 := .split 10 0x7541b7848721b4a054a0a1907190b0a590635063 0 6 (141628077393570) box29682_5_gram3 box29682_5_gram6
private theorem box29682_5_gram2_checked : box29682_5_gram2.checkToFrom row29682Orientation.signs (fun _ => false) box29682_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box29682_5_gram2_run box29682_5_gram2_left_eq box29682_5_gram2_right_eq box29682_5_gram3_checked box29682_5_gram6_checked

def box29682_5_gram0 : Tree 12 := .split 7 0xa5969563b7a961a995a3b092a470 0 6 (106177642635228) box29682_5_gram1 box29682_5_gram2
private theorem box29682_5_gram0_checked : box29682_5_gram0.checkToFrom row29682Orientation.signs (fun _ => false) box29682_5_start = true :=
  Tree.checkToFrom_split_eq box29682_5_gram0_run box29682_5_gram0_left_eq box29682_5_gram0_right_eq box29682_5_gram1_checked box29682_5_gram2_checked

def box29682_5 : CoherenceTree 12 := .box box29682_5_gram0

theorem box29682_5_checked : box29682_5.withAngles row29682Pattern row29682Orientation.signs row29682Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29682Pattern) (s := row29682Orientation.signs) (cuts := row29682Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box29682_5_gram0)
    box29682_5_start_eq box29682_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
