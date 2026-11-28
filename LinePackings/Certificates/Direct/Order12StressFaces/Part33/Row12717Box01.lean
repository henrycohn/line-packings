module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12717_1_start : Option (Grid 12) := box12717_1_startRows.map Grid.ofRows
private theorem box12717_1_start_eq : (some (angleStart row12717Pattern row12717Cuts (204157319045446, 204526754952379))) = box12717_1_start := by decide +kernel

private def box12717_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_1_start.bind (run row12717Orientation.signs 7 0x321043955394954372a121303210))).map Grid.toRows)
private def box12717_1_gram0_run0 : Option (Grid 12) := box12717_1_gram0_run0Rows.map Grid.ofRows
private theorem box12717_1_gram0_run0_eq : (box12717_1_start.bind (run row12717Orientation.signs 7 0x321043955394954372a121303210)) = box12717_1_gram0_run0 := by decide +kernel

private theorem box12717_1_gram0_run : box12717_1_start.bind (run row12717Orientation.signs 7 0x321043955394954372a121303210) = box12717_1_gram0_run0 :=
  box12717_1_gram0_run0_eq

private def box12717_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_1_gram0_run0 0 0 3 10 (-112005162850217) false).map Grid.toRows)
private def box12717_1_gram0_left : Option (Grid 12) := box12717_1_gram0_leftRows.map Grid.ofRows
private theorem box12717_1_gram0_left_eq : splitChild? row12717Orientation.signs box12717_1_gram0_run0 0 0 3 10 (-112005162850217) false = box12717_1_gram0_left := by decide +kernel

private def box12717_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_1_gram0_run0 0 0 3 10 (-112005162850217) true).map Grid.toRows)
private def box12717_1_gram0_right : Option (Grid 12) := box12717_1_gram0_rightRows.map Grid.ofRows
private theorem box12717_1_gram0_right_eq : splitChild? row12717Orientation.signs box12717_1_gram0_run0 0 0 3 10 (-112005162850217) true = box12717_1_gram0_right := by decide +kernel

private theorem box12717_1_gram1_run : box12717_1_gram0_left.bind (run row12717Orientation.signs 0 0x0) = box12717_1_gram0_left :=
  run_from_zero row12717Orientation.signs 0 box12717_1_gram0_left

private def box12717_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_1_gram0_left 0 0 3 4 (64437332024071) false).map Grid.toRows)
private def box12717_1_gram1_left : Option (Grid 12) := box12717_1_gram1_leftRows.map Grid.ofRows
private theorem box12717_1_gram1_left_eq : splitChild? row12717Orientation.signs box12717_1_gram0_left 0 0 3 4 (64437332024071) false = box12717_1_gram1_left := by decide +kernel

private def box12717_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_1_gram0_left 0 0 3 4 (64437332024071) true).map Grid.toRows)
private def box12717_1_gram1_right : Option (Grid 12) := box12717_1_gram1_rightRows.map Grid.ofRows
private theorem box12717_1_gram1_right_eq : splitChild? row12717Orientation.signs box12717_1_gram0_left 0 0 3 4 (64437332024071) true = box12717_1_gram1_right := by decide +kernel

private def box12717_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_1_gram1_left.bind (run row12717Orientation.signs 5 0x90419843914381434031))).map Grid.toRows)
private def box12717_1_gram2_run0 : Option (Grid 12) := box12717_1_gram2_run0Rows.map Grid.ofRows
private theorem box12717_1_gram2_run0_eq : (box12717_1_gram1_left.bind (run row12717Orientation.signs 5 0x90419843914381434031)) = box12717_1_gram2_run0 := by decide +kernel

private theorem box12717_1_gram2_run : box12717_1_gram1_left.bind (run row12717Orientation.signs 5 0x90419843914381434031) = box12717_1_gram2_run0 :=
  box12717_1_gram2_run0_eq

private def box12717_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_1_gram2_run0 0 0 3 10 (-158265958901298) false).map Grid.toRows)
private def box12717_1_gram2_left : Option (Grid 12) := box12717_1_gram2_leftRows.map Grid.ofRows
private theorem box12717_1_gram2_left_eq : splitChild? row12717Orientation.signs box12717_1_gram2_run0 0 0 3 10 (-158265958901298) false = box12717_1_gram2_left := by decide +kernel

private def box12717_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_1_gram2_run0 0 0 3 10 (-158265958901298) true).map Grid.toRows)
private def box12717_1_gram2_right : Option (Grid 12) := box12717_1_gram2_rightRows.map Grid.ofRows
private theorem box12717_1_gram2_right_eq : splitChild? row12717Orientation.signs box12717_1_gram2_run0 0 0 3 10 (-158265958901298) true = box12717_1_gram2_right := by decide +kernel

private def box12717_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_1_gram2_left.bind (run row12717Orientation.signs 32 0x327663949643643063203210649721a660a296a160a1a671647161a06120749575a4a954a07360a272a1708121a061a77495748371838173a073708187a3a943a843a043))).map Grid.toRows)
private def box12717_1_gram3_run0 : Option (Grid 12) := box12717_1_gram3_run0Rows.map Grid.ofRows
private theorem box12717_1_gram3_run0_eq : (box12717_1_gram2_left.bind (run row12717Orientation.signs 32 0x327663949643643063203210649721a660a296a160a1a671647161a06120749575a4a954a07360a272a1708121a061a77495748371838173a073708187a3a943a843a043)) = box12717_1_gram3_run0 := by decide +kernel

private def box12717_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_1_gram3_run0.bind (run row12717Orientation.signs 2 0x32766394))).map Grid.toRows)
private def box12717_1_gram3_run32 : Option (Grid 12) := box12717_1_gram3_run32Rows.map Grid.ofRows
private theorem box12717_1_gram3_run32_eq : (box12717_1_gram3_run0.bind (run row12717Orientation.signs 2 0x32766394)) = box12717_1_gram3_run32 := by decide +kernel

private theorem box12717_1_gram3_run : box12717_1_gram2_left.bind (run row12717Orientation.signs 34 0x327663949643643063203210649721a660a296a160a1a671647161a06120749575a4a954a07360a272a1708121a061a77495748371838173a073708187a3a943a843a043) = box12717_1_gram3_run32 :=
  run_from_eq row12717Orientation.signs 32 2 0x327663949643643063203210649721a660a296a160a1a671647161a06120749575a4a954a07360a272a1708121a061a77495748371838173a073708187a3a943a843a043 box12717_1_gram3_run0_eq (box12717_1_gram3_run32_eq)

def box12717_1_gram3 : Tree 12 := .close 34 0x327663949643643063203210649721a660a296a160a1a671647161a06120749575a4a954a07360a272a1708121a061a77495748371838173a073708187a3a943a843a043
private theorem box12717_1_gram3_checked : box12717_1_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box12717_1_gram3_run (by decide +kernel)

private def box12717_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_1_gram2_right.bind (run row12717Orientation.signs 7 0x93a791a796b3a95393a763a7a953))).map Grid.toRows)
private def box12717_1_gram4_run0 : Option (Grid 12) := box12717_1_gram4_run0Rows.map Grid.ofRows
private theorem box12717_1_gram4_run0_eq : (box12717_1_gram2_right.bind (run row12717Orientation.signs 7 0x93a791a796b3a95393a763a7a953)) = box12717_1_gram4_run0 := by decide +kernel

private theorem box12717_1_gram4_run : box12717_1_gram2_right.bind (run row12717Orientation.signs 7 0x93a791a796b3a95393a763a7a953) = box12717_1_gram4_run0 :=
  box12717_1_gram4_run0_eq

private def box12717_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_1_gram4_run0 0 0 3 4 (39559033126855) false).map Grid.toRows)
private def box12717_1_gram4_left : Option (Grid 12) := box12717_1_gram4_leftRows.map Grid.ofRows
private theorem box12717_1_gram4_left_eq : splitChild? row12717Orientation.signs box12717_1_gram4_run0 0 0 3 4 (39559033126855) false = box12717_1_gram4_left := by decide +kernel

private def box12717_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_1_gram4_run0 0 0 3 4 (39559033126855) true).map Grid.toRows)
private def box12717_1_gram4_right : Option (Grid 12) := box12717_1_gram4_rightRows.map Grid.ofRows
private theorem box12717_1_gram4_right_eq : splitChild? row12717Orientation.signs box12717_1_gram4_run0 0 0 3 4 (39559033126855) true = box12717_1_gram4_right := by decide +kernel

private def box12717_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_1_gram4_left.bind (run row12717Orientation.signs 27 0x604363a26032643161a06380864032406120421064b9647360a221a07430a054b493a073b39893a750847093a9539043804390814031))).map Grid.toRows)
private def box12717_1_gram5_run0 : Option (Grid 12) := box12717_1_gram5_run0Rows.map Grid.ofRows
private theorem box12717_1_gram5_run0_eq : (box12717_1_gram4_left.bind (run row12717Orientation.signs 27 0x604363a26032643161a06380864032406120421064b9647360a221a07430a054b493a073b39893a750847093a9539043804390814031)) = box12717_1_gram5_run0 := by decide +kernel

private theorem box12717_1_gram5_run : box12717_1_gram4_left.bind (run row12717Orientation.signs 27 0x604363a26032643161a06380864032406120421064b9647360a221a07430a054b493a073b39893a750847093a9539043804390814031) = box12717_1_gram5_run0 :=
  box12717_1_gram5_run0_eq

def box12717_1_gram5 : Tree 12 := .close 27 0x604363a26032643161a06380864032406120421064b9647360a221a07430a054b493a073b39893a750847093a9539043804390814031
private theorem box12717_1_gram5_checked : box12717_1_gram5.checkToFrom row12717Orientation.signs (fun _ => false) box12717_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box12717_1_gram5_run (by decide +kernel)

private def box12717_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_1_gram4_right.bind (run row12717Orientation.signs 4 0xa197a95495439143))).map Grid.toRows)
private def box12717_1_gram6_run0 : Option (Grid 12) := box12717_1_gram6_run0Rows.map Grid.ofRows
private theorem box12717_1_gram6_run0_eq : (box12717_1_gram4_right.bind (run row12717Orientation.signs 4 0xa197a95495439143)) = box12717_1_gram6_run0 := by decide +kernel

private theorem box12717_1_gram6_run : box12717_1_gram4_right.bind (run row12717Orientation.signs 4 0xa197a95495439143) = box12717_1_gram6_run0 :=
  box12717_1_gram6_run0_eq

def box12717_1_gram6 : Tree 12 := .close 4 0xa197a95495439143
private theorem box12717_1_gram6_checked : box12717_1_gram6.checkToFrom row12717Orientation.signs (fun _ => false) box12717_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box12717_1_gram6_run (by decide +kernel)

def box12717_1_gram4 : Tree 12 := .split 7 0x93a791a796b3a95393a763a7a953 3 4 (39559033126855) box12717_1_gram5 box12717_1_gram6
private theorem box12717_1_gram4_checked : box12717_1_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box12717_1_gram4_run box12717_1_gram4_left_eq box12717_1_gram4_right_eq box12717_1_gram5_checked box12717_1_gram6_checked

def box12717_1_gram2 : Tree 12 := .split 5 0x90419843914381434031 3 10 (-158265958901298) box12717_1_gram3 box12717_1_gram4
private theorem box12717_1_gram2_checked : box12717_1_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12717_1_gram2_run box12717_1_gram2_left_eq box12717_1_gram2_right_eq box12717_1_gram3_checked box12717_1_gram4_checked

private def box12717_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_1_gram1_right.bind (run row12717Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12717_1_gram7_run0 : Option (Grid 12) := box12717_1_gram7_run0Rows.map Grid.ofRows
private theorem box12717_1_gram7_run0_eq : (box12717_1_gram1_right.bind (run row12717Orientation.signs 2 0x43204031)) = box12717_1_gram7_run0 := by decide +kernel

private theorem box12717_1_gram7_run : box12717_1_gram1_right.bind (run row12717Orientation.signs 2 0x43204031) = box12717_1_gram7_run0 :=
  box12717_1_gram7_run0_eq

def box12717_1_gram7 : Tree 12 := .close 2 0x43204031
private theorem box12717_1_gram7_checked : box12717_1_gram7.checkToFrom row12717Orientation.signs (fun _ => false) box12717_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box12717_1_gram7_run (by decide +kernel)

def box12717_1_gram1 : Tree 12 := .split 0 0x0 3 4 (64437332024071) box12717_1_gram2 box12717_1_gram7
private theorem box12717_1_gram1_checked : box12717_1_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_1_gram1_run box12717_1_gram1_left_eq box12717_1_gram1_right_eq box12717_1_gram2_checked box12717_1_gram7_checked

private def box12717_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_1_gram0_right.bind (run row12717Orientation.signs 4 0x3120327663a263a7))).map Grid.toRows)
private def box12717_1_gram8_run0 : Option (Grid 12) := box12717_1_gram8_run0Rows.map Grid.ofRows
private theorem box12717_1_gram8_run0_eq : (box12717_1_gram0_right.bind (run row12717Orientation.signs 4 0x3120327663a263a7)) = box12717_1_gram8_run0 := by decide +kernel

private theorem box12717_1_gram8_run : box12717_1_gram0_right.bind (run row12717Orientation.signs 4 0x3120327663a263a7) = box12717_1_gram8_run0 :=
  box12717_1_gram8_run0_eq

def box12717_1_gram8 : Tree 12 := .close 4 0x3120327663a263a7
private theorem box12717_1_gram8_checked : box12717_1_gram8.checkToFrom row12717Orientation.signs (fun _ => false) box12717_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box12717_1_gram8_run (by decide +kernel)

def box12717_1_gram0 : Tree 12 := .split 7 0x321043955394954372a121303210 3 10 (-112005162850217) box12717_1_gram1 box12717_1_gram8
private theorem box12717_1_gram0_checked : box12717_1_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_1_start = true :=
  Tree.checkToFrom_split_eq box12717_1_gram0_run box12717_1_gram0_left_eq box12717_1_gram0_right_eq box12717_1_gram1_checked box12717_1_gram8_checked

def box12717_1 : CoherenceTree 12 := .box box12717_1_gram0

theorem box12717_1_checked : box12717_1.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12717_1_gram0)
    box12717_1_start_eq box12717_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
