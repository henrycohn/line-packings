module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27704 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27704_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27704Pattern row27704Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27704_0_start : Option (Grid 12) := box27704_0_startRows.map Grid.ofRows
private theorem box27704_0_start_eq : (some (angleStart row27704Pattern row27704Cuts (203787883138514, 204157319045446))) = box27704_0_start := by decide +kernel

private def box27704_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_start.bind (run row27704Orientation.signs 5 0x32102130321095b665b3))).map Grid.toRows)
private def box27704_0_gram0_run0 : Option (Grid 12) := box27704_0_gram0_run0Rows.map Grid.ofRows
private theorem box27704_0_gram0_run0_eq : (box27704_0_start.bind (run row27704Orientation.signs 5 0x32102130321095b665b3)) = box27704_0_gram0_run0 := by decide +kernel

private theorem box27704_0_gram0_run : box27704_0_start.bind (run row27704Orientation.signs 5 0x32102130321095b665b3) = box27704_0_gram0_run0 :=
  box27704_0_gram0_run0_eq

private def box27704_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram0_run0 0 0 0 8 (111320701832466) false).map Grid.toRows)
private def box27704_0_gram0_left : Option (Grid 12) := box27704_0_gram0_leftRows.map Grid.ofRows
private theorem box27704_0_gram0_left_eq : splitChild? row27704Orientation.signs box27704_0_gram0_run0 0 0 0 8 (111320701832466) false = box27704_0_gram0_left := by decide +kernel

private def box27704_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram0_run0 0 0 0 8 (111320701832466) true).map Grid.toRows)
private def box27704_0_gram0_right : Option (Grid 12) := box27704_0_gram0_rightRows.map Grid.ofRows
private theorem box27704_0_gram0_right_eq : splitChild? row27704Orientation.signs box27704_0_gram0_run0 0 0 0 8 (111320701832466) true = box27704_0_gram0_right := by decide +kernel

private theorem box27704_0_gram1_run : box27704_0_gram0_left.bind (run row27704Orientation.signs 0 0x0) = box27704_0_gram0_left :=
  run_from_zero row27704Orientation.signs 0 box27704_0_gram0_left

private def box27704_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram0_left 0 0 2 3 (81041264451234) false).map Grid.toRows)
private def box27704_0_gram1_left : Option (Grid 12) := box27704_0_gram1_leftRows.map Grid.ofRows
private theorem box27704_0_gram1_left_eq : splitChild? row27704Orientation.signs box27704_0_gram0_left 0 0 2 3 (81041264451234) false = box27704_0_gram1_left := by decide +kernel

private def box27704_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram0_left 0 0 2 3 (81041264451234) true).map Grid.toRows)
private def box27704_0_gram1_right : Option (Grid 12) := box27704_0_gram1_rightRows.map Grid.ofRows
private theorem box27704_0_gram1_right_eq : splitChild? row27704Orientation.signs box27704_0_gram0_left 0 0 2 3 (81041264451234) true = box27704_0_gram1_right := by decide +kernel

private def box27704_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram1_left.bind (run row27704Orientation.signs 4 0x526382b652b6b263))).map Grid.toRows)
private def box27704_0_gram2_run0 : Option (Grid 12) := box27704_0_gram2_run0Rows.map Grid.ofRows
private theorem box27704_0_gram2_run0_eq : (box27704_0_gram1_left.bind (run row27704Orientation.signs 4 0x526382b652b6b263)) = box27704_0_gram2_run0 := by decide +kernel

private theorem box27704_0_gram2_run : box27704_0_gram1_left.bind (run row27704Orientation.signs 4 0x526382b652b6b263) = box27704_0_gram2_run0 :=
  box27704_0_gram2_run0_eq

private def box27704_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram2_run0 0 0 0 8 (64902393225976) false).map Grid.toRows)
private def box27704_0_gram2_left : Option (Grid 12) := box27704_0_gram2_leftRows.map Grid.ofRows
private theorem box27704_0_gram2_left_eq : splitChild? row27704Orientation.signs box27704_0_gram2_run0 0 0 0 8 (64902393225976) false = box27704_0_gram2_left := by decide +kernel

private def box27704_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram2_run0 0 0 0 8 (64902393225976) true).map Grid.toRows)
private def box27704_0_gram2_right : Option (Grid 12) := box27704_0_gram2_rightRows.map Grid.ofRows
private theorem box27704_0_gram2_right_eq : splitChild? row27704Orientation.signs box27704_0_gram2_run0 0 0 0 8 (64902393225976) true = box27704_0_gram2_right := by decide +kernel

private def box27704_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram2_left.bind (run row27704Orientation.signs 16 0x9540a081954185415410a1b5ba8140818490b132408150218490918021808230))).map Grid.toRows)
private def box27704_0_gram3_run0 : Option (Grid 12) := box27704_0_gram3_run0Rows.map Grid.ofRows
private theorem box27704_0_gram3_run0_eq : (box27704_0_gram2_left.bind (run row27704Orientation.signs 16 0x9540a081954185415410a1b5ba8140818490b132408150218490918021808230)) = box27704_0_gram3_run0 := by decide +kernel

private theorem box27704_0_gram3_run : box27704_0_gram2_left.bind (run row27704Orientation.signs 16 0x9540a081954185415410a1b5ba8140818490b132408150218490918021808230) = box27704_0_gram3_run0 :=
  box27704_0_gram3_run0_eq

private def box27704_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram3_run0 0 0 2 3 (47325571262572) false).map Grid.toRows)
private def box27704_0_gram3_left : Option (Grid 12) := box27704_0_gram3_leftRows.map Grid.ofRows
private theorem box27704_0_gram3_left_eq : splitChild? row27704Orientation.signs box27704_0_gram3_run0 0 0 2 3 (47325571262572) false = box27704_0_gram3_left := by decide +kernel

private def box27704_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram3_run0 0 0 2 3 (47325571262572) true).map Grid.toRows)
private def box27704_0_gram3_right : Option (Grid 12) := box27704_0_gram3_rightRows.map Grid.ofRows
private theorem box27704_0_gram3_right_eq : splitChild? row27704Orientation.signs box27704_0_gram3_run0 0 0 2 3 (47325571262572) true = box27704_0_gram3_right := by decide +kernel

private def box27704_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram3_left.bind (run row27704Orientation.signs 12 0x40b5b084b482b032b481b45182b552b3b263b13252818230))).map Grid.toRows)
private def box27704_0_gram4_run0 : Option (Grid 12) := box27704_0_gram4_run0Rows.map Grid.ofRows
private theorem box27704_0_gram4_run0_eq : (box27704_0_gram3_left.bind (run row27704Orientation.signs 12 0x40b5b084b482b032b481b45182b552b3b263b13252818230)) = box27704_0_gram4_run0 := by decide +kernel

private theorem box27704_0_gram4_run : box27704_0_gram3_left.bind (run row27704Orientation.signs 12 0x40b5b084b482b032b481b45182b552b3b263b13252818230) = box27704_0_gram4_run0 :=
  box27704_0_gram4_run0_eq

def box27704_0_gram4 : Tree 12 := .close 12 0x40b5b084b482b032b481b45182b552b3b263b13252818230
private theorem box27704_0_gram4_checked : box27704_0_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box27704_0_gram4_run (by decide +kernel)

private def box27704_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram3_right.bind (run row27704Orientation.signs 20 0x84b24281b4518241824042a78253b132a2518541a4905410a1b5a095b263b132a051952150212130))).map Grid.toRows)
private def box27704_0_gram5_run0 : Option (Grid 12) := box27704_0_gram5_run0Rows.map Grid.ofRows
private theorem box27704_0_gram5_run0_eq : (box27704_0_gram3_right.bind (run row27704Orientation.signs 20 0x84b24281b4518241824042a78253b132a2518541a4905410a1b5a095b263b132a051952150212130)) = box27704_0_gram5_run0 := by decide +kernel

private theorem box27704_0_gram5_run : box27704_0_gram3_right.bind (run row27704Orientation.signs 20 0x84b24281b4518241824042a78253b132a2518541a4905410a1b5a095b263b132a051952150212130) = box27704_0_gram5_run0 :=
  box27704_0_gram5_run0_eq

def box27704_0_gram5 : Tree 12 := .close 20 0x84b24281b4518241824042a78253b132a2518541a4905410a1b5a095b263b132a051952150212130
private theorem box27704_0_gram5_checked : box27704_0_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box27704_0_gram5_run (by decide +kernel)

def box27704_0_gram3 : Tree 12 := .split 16 0x9540a081954185415410a1b5ba8140818490b132408150218490918021808230 2 3 (47325571262572) box27704_0_gram4 box27704_0_gram5
private theorem box27704_0_gram3_checked : box27704_0_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_0_gram3_run box27704_0_gram3_left_eq box27704_0_gram3_right_eq box27704_0_gram4_checked box27704_0_gram5_checked

private def box27704_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram2_right.bind (run row27704Orientation.signs 2 0x90838130))).map Grid.toRows)
private def box27704_0_gram6_run0 : Option (Grid 12) := box27704_0_gram6_run0Rows.map Grid.ofRows
private theorem box27704_0_gram6_run0_eq : (box27704_0_gram2_right.bind (run row27704Orientation.signs 2 0x90838130)) = box27704_0_gram6_run0 := by decide +kernel

private theorem box27704_0_gram6_run : box27704_0_gram2_right.bind (run row27704Orientation.signs 2 0x90838130) = box27704_0_gram6_run0 :=
  box27704_0_gram6_run0_eq

private def box27704_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram6_run0 0 0 2 3 (47325571262572) false).map Grid.toRows)
private def box27704_0_gram6_left : Option (Grid 12) := box27704_0_gram6_leftRows.map Grid.ofRows
private theorem box27704_0_gram6_left_eq : splitChild? row27704Orientation.signs box27704_0_gram6_run0 0 0 2 3 (47325571262572) false = box27704_0_gram6_left := by decide +kernel

private def box27704_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram6_run0 0 0 2 3 (47325571262572) true).map Grid.toRows)
private def box27704_0_gram6_right : Option (Grid 12) := box27704_0_gram6_rightRows.map Grid.ofRows
private theorem box27704_0_gram6_right_eq : splitChild? row27704Orientation.signs box27704_0_gram6_run0 0 0 2 3 (47325571262572) true = box27704_0_gram6_right := by decide +kernel

private def box27704_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram6_left.bind (run row27704Orientation.signs 32 0x84212180824042a782b4b482b432b481a4814281a251b45042a7a1b5b132ba81a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b132823052302130))).map Grid.toRows)
private def box27704_0_gram7_run0 : Option (Grid 12) := box27704_0_gram7_run0Rows.map Grid.ofRows
private theorem box27704_0_gram7_run0_eq : (box27704_0_gram6_left.bind (run row27704Orientation.signs 32 0x84212180824042a782b4b482b432b481a4814281a251b45042a7a1b5b132ba81a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b132823052302130)) = box27704_0_gram7_run0 := by decide +kernel

private def box27704_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram7_run0.bind (run row27704Orientation.signs 2 0x84212180))).map Grid.toRows)
private def box27704_0_gram7_run32 : Option (Grid 12) := box27704_0_gram7_run32Rows.map Grid.ofRows
private theorem box27704_0_gram7_run32_eq : (box27704_0_gram7_run0.bind (run row27704Orientation.signs 2 0x84212180)) = box27704_0_gram7_run32 := by decide +kernel

private theorem box27704_0_gram7_run : box27704_0_gram6_left.bind (run row27704Orientation.signs 34 0x84212180824042a782b4b482b432b481a4814281a251b45042a7a1b5b132ba81a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b132823052302130) = box27704_0_gram7_run32 :=
  run_from_eq row27704Orientation.signs 32 2 0x84212180824042a782b4b482b432b481a4814281a251b45042a7a1b5b132ba81a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b132823052302130 box27704_0_gram7_run0_eq (box27704_0_gram7_run32_eq)

def box27704_0_gram7 : Tree 12 := .close 34 0x84212180824042a782b4b482b432b481a4814281a251b45042a7a1b5b132ba81a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b132823052302130
private theorem box27704_0_gram7_checked : box27704_0_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27704_0_gram7_run (by decide +kernel)

private def box27704_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram6_right.bind (run row27704Orientation.signs 13 0x92809240824042a7a481a281a1b5ba819283b132428182302130))).map Grid.toRows)
private def box27704_0_gram8_run0 : Option (Grid 12) := box27704_0_gram8_run0Rows.map Grid.ofRows
private theorem box27704_0_gram8_run0_eq : (box27704_0_gram6_right.bind (run row27704Orientation.signs 13 0x92809240824042a7a481a281a1b5ba819283b132428182302130)) = box27704_0_gram8_run0 := by decide +kernel

private theorem box27704_0_gram8_run : box27704_0_gram6_right.bind (run row27704Orientation.signs 13 0x92809240824042a7a481a281a1b5ba819283b132428182302130) = box27704_0_gram8_run0 :=
  box27704_0_gram8_run0_eq

def box27704_0_gram8 : Tree 12 := .close 13 0x92809240824042a7a481a281a1b5ba819283b132428182302130
private theorem box27704_0_gram8_checked : box27704_0_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box27704_0_gram8_run (by decide +kernel)

def box27704_0_gram6 : Tree 12 := .split 2 0x90838130 2 3 (47325571262572) box27704_0_gram7 box27704_0_gram8
private theorem box27704_0_gram6_checked : box27704_0_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_0_gram6_run box27704_0_gram6_left_eq box27704_0_gram6_right_eq box27704_0_gram7_checked box27704_0_gram8_checked

def box27704_0_gram2 : Tree 12 := .split 4 0x526382b652b6b263 0 8 (64902393225976) box27704_0_gram3 box27704_0_gram6
private theorem box27704_0_gram2_checked : box27704_0_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_0_gram2_run box27704_0_gram2_left_eq box27704_0_gram2_right_eq box27704_0_gram3_checked box27704_0_gram6_checked

private def box27704_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram1_right.bind (run row27704Orientation.signs 27 0x5261a25121303210a1b5b1326132ba81b2635263b132213061203210b2636053502121303210b2655263523121303210213032102130))).map Grid.toRows)
private def box27704_0_gram9_run0 : Option (Grid 12) := box27704_0_gram9_run0Rows.map Grid.ofRows
private theorem box27704_0_gram9_run0_eq : (box27704_0_gram1_right.bind (run row27704Orientation.signs 27 0x5261a25121303210a1b5b1326132ba81b2635263b132213061203210b2636053502121303210b2655263523121303210213032102130)) = box27704_0_gram9_run0 := by decide +kernel

private theorem box27704_0_gram9_run : box27704_0_gram1_right.bind (run row27704Orientation.signs 27 0x5261a25121303210a1b5b1326132ba81b2635263b132213061203210b2636053502121303210b2655263523121303210213032102130) = box27704_0_gram9_run0 :=
  box27704_0_gram9_run0_eq

private def box27704_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram9_run0 0 0 0 8 (64902393225976) false).map Grid.toRows)
private def box27704_0_gram9_left : Option (Grid 12) := box27704_0_gram9_leftRows.map Grid.ofRows
private theorem box27704_0_gram9_left_eq : splitChild? row27704Orientation.signs box27704_0_gram9_run0 0 0 0 8 (64902393225976) false = box27704_0_gram9_left := by decide +kernel

private def box27704_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram9_run0 0 0 0 8 (64902393225976) true).map Grid.toRows)
private def box27704_0_gram9_right : Option (Grid 12) := box27704_0_gram9_rightRows.map Grid.ofRows
private theorem box27704_0_gram9_right_eq : splitChild? row27704Orientation.signs box27704_0_gram9_run0 0 0 0 8 (64902393225976) true = box27704_0_gram9_right := by decide +kernel

private def box27704_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram9_left.bind (run row27704Orientation.signs 29 0x21a8a1b582b4a274a472ba21a49042a7a095a274b48142814081b451a490849095405410a0814081a251a0519541952154215021849091808230))).map Grid.toRows)
private def box27704_0_gram10_run0 : Option (Grid 12) := box27704_0_gram10_run0Rows.map Grid.ofRows
private theorem box27704_0_gram10_run0_eq : (box27704_0_gram9_left.bind (run row27704Orientation.signs 29 0x21a8a1b582b4a274a472ba21a49042a7a095a274b48142814081b451a490849095405410a0814081a251a0519541952154215021849091808230)) = box27704_0_gram10_run0 := by decide +kernel

private theorem box27704_0_gram10_run : box27704_0_gram9_left.bind (run row27704Orientation.signs 29 0x21a8a1b582b4a274a472ba21a49042a7a095a274b48142814081b451a490849095405410a0814081a251a0519541952154215021849091808230) = box27704_0_gram10_run0 :=
  box27704_0_gram10_run0_eq

def box27704_0_gram10 : Tree 12 := .close 29 0x21a8a1b582b4a274a472ba21a49042a7a095a274b48142814081b451a490849095405410a0814081a251a0519541952154215021849091808230
private theorem box27704_0_gram10_checked : box27704_0_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box27704_0_gram10_run (by decide +kernel)

private def box27704_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram9_right.bind (run row27704Orientation.signs 16 0x42a7a281a490a280a09595409541542190834281a051a0215021918082308130))).map Grid.toRows)
private def box27704_0_gram11_run0 : Option (Grid 12) := box27704_0_gram11_run0Rows.map Grid.ofRows
private theorem box27704_0_gram11_run0_eq : (box27704_0_gram9_right.bind (run row27704Orientation.signs 16 0x42a7a281a490a280a09595409541542190834281a051a0215021918082308130)) = box27704_0_gram11_run0 := by decide +kernel

private theorem box27704_0_gram11_run : box27704_0_gram9_right.bind (run row27704Orientation.signs 16 0x42a7a281a490a280a09595409541542190834281a051a0215021918082308130) = box27704_0_gram11_run0 :=
  box27704_0_gram11_run0_eq

def box27704_0_gram11 : Tree 12 := .close 16 0x42a7a281a490a280a09595409541542190834281a051a0215021918082308130
private theorem box27704_0_gram11_checked : box27704_0_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box27704_0_gram11_run (by decide +kernel)

def box27704_0_gram9 : Tree 12 := .split 27 0x5261a25121303210a1b5b1326132ba81b2635263b132213061203210b2636053502121303210b2655263523121303210213032102130 0 8 (64902393225976) box27704_0_gram10 box27704_0_gram11
private theorem box27704_0_gram9_checked : box27704_0_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_0_gram9_run box27704_0_gram9_left_eq box27704_0_gram9_right_eq box27704_0_gram10_checked box27704_0_gram11_checked

def box27704_0_gram1 : Tree 12 := .split 0 0x0 2 3 (81041264451234) box27704_0_gram2 box27704_0_gram9
private theorem box27704_0_gram1_checked : box27704_0_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_0_gram1_run box27704_0_gram1_left_eq box27704_0_gram1_right_eq box27704_0_gram2_checked box27704_0_gram9_checked

private theorem box27704_0_gram12_run : box27704_0_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_0_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_0_gram0_right

private def box27704_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram0_right 0 0 2 3 (81041264451234) false).map Grid.toRows)
private def box27704_0_gram12_left : Option (Grid 12) := box27704_0_gram12_leftRows.map Grid.ofRows
private theorem box27704_0_gram12_left_eq : splitChild? row27704Orientation.signs box27704_0_gram0_right 0 0 2 3 (81041264451234) false = box27704_0_gram12_left := by decide +kernel

private def box27704_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram0_right 0 0 2 3 (81041264451234) true).map Grid.toRows)
private def box27704_0_gram12_right : Option (Grid 12) := box27704_0_gram12_rightRows.map Grid.ofRows
private theorem box27704_0_gram12_right_eq : splitChild? row27704Orientation.signs box27704_0_gram0_right 0 0 2 3 (81041264451234) true = box27704_0_gram12_right := by decide +kernel

private def box27704_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram12_left.bind (run row27704Orientation.signs 2 0x52b6b263))).map Grid.toRows)
private def box27704_0_gram13_run0 : Option (Grid 12) := box27704_0_gram13_run0Rows.map Grid.ofRows
private theorem box27704_0_gram13_run0_eq : (box27704_0_gram12_left.bind (run row27704Orientation.signs 2 0x52b6b263)) = box27704_0_gram13_run0 := by decide +kernel

private theorem box27704_0_gram13_run : box27704_0_gram12_left.bind (run row27704Orientation.signs 2 0x52b6b263) = box27704_0_gram13_run0 :=
  box27704_0_gram13_run0_eq

private def box27704_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram13_run0 0 0 0 8 (157739010438956) false).map Grid.toRows)
private def box27704_0_gram13_left : Option (Grid 12) := box27704_0_gram13_leftRows.map Grid.ofRows
private theorem box27704_0_gram13_left_eq : splitChild? row27704Orientation.signs box27704_0_gram13_run0 0 0 0 8 (157739010438956) false = box27704_0_gram13_left := by decide +kernel

private def box27704_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram13_run0 0 0 0 8 (157739010438956) true).map Grid.toRows)
private def box27704_0_gram13_right : Option (Grid 12) := box27704_0_gram13_rightRows.map Grid.ofRows
private theorem box27704_0_gram13_right_eq : splitChild? row27704Orientation.signs box27704_0_gram13_run0 0 0 0 8 (157739010438956) true = box27704_0_gram13_right := by decide +kernel

private def box27704_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram13_left.bind (run row27704Orientation.signs 1 0x8130))).map Grid.toRows)
private def box27704_0_gram14_run0 : Option (Grid 12) := box27704_0_gram14_run0Rows.map Grid.ofRows
private theorem box27704_0_gram14_run0_eq : (box27704_0_gram13_left.bind (run row27704Orientation.signs 1 0x8130)) = box27704_0_gram14_run0 := by decide +kernel

private theorem box27704_0_gram14_run : box27704_0_gram13_left.bind (run row27704Orientation.signs 1 0x8130) = box27704_0_gram14_run0 :=
  box27704_0_gram14_run0_eq

private def box27704_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram14_run0 0 0 2 3 (47325571262572) false).map Grid.toRows)
private def box27704_0_gram14_left : Option (Grid 12) := box27704_0_gram14_leftRows.map Grid.ofRows
private theorem box27704_0_gram14_left_eq : splitChild? row27704Orientation.signs box27704_0_gram14_run0 0 0 2 3 (47325571262572) false = box27704_0_gram14_left := by decide +kernel

private def box27704_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram14_run0 0 0 2 3 (47325571262572) true).map Grid.toRows)
private def box27704_0_gram14_right : Option (Grid 12) := box27704_0_gram14_rightRows.map Grid.ofRows
private theorem box27704_0_gram14_right_eq : splitChild? row27704Orientation.signs box27704_0_gram14_run0 0 0 2 3 (47325571262572) true = box27704_0_gram14_right := by decide +kernel

private def box27704_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram14_left.bind (run row27704Orientation.signs 30 0x10b8b042b432423142a743b2a481a251b45042a7a1b5b132ba81b481a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b1322130))).map Grid.toRows)
private def box27704_0_gram15_run0 : Option (Grid 12) := box27704_0_gram15_run0Rows.map Grid.ofRows
private theorem box27704_0_gram15_run0_eq : (box27704_0_gram14_left.bind (run row27704Orientation.signs 30 0x10b8b042b432423142a743b2a481a251b45042a7a1b5b132ba81b481a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b1322130)) = box27704_0_gram15_run0 := by decide +kernel

private theorem box27704_0_gram15_run : box27704_0_gram14_left.bind (run row27704Orientation.signs 30 0x10b8b042b432423142a743b2a481a251b45042a7a1b5b132ba81b481a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b1322130) = box27704_0_gram15_run0 :=
  box27704_0_gram15_run0_eq

def box27704_0_gram15 : Tree 12 := .close 30 0x10b8b042b432423142a743b2a481a251b45042a7a1b5b132ba81b481a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b1322130
private theorem box27704_0_gram15_checked : box27704_0_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box27704_0_gram15_run (by decide +kernel)

private def box27704_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram14_right.bind (run row27704Orientation.signs 12 0x42a7a472a481a281a1b5a283ba81428182b3b13282302130))).map Grid.toRows)
private def box27704_0_gram16_run0 : Option (Grid 12) := box27704_0_gram16_run0Rows.map Grid.ofRows
private theorem box27704_0_gram16_run0_eq : (box27704_0_gram14_right.bind (run row27704Orientation.signs 12 0x42a7a472a481a281a1b5a283ba81428182b3b13282302130)) = box27704_0_gram16_run0 := by decide +kernel

private theorem box27704_0_gram16_run : box27704_0_gram14_right.bind (run row27704Orientation.signs 12 0x42a7a472a481a281a1b5a283ba81428182b3b13282302130) = box27704_0_gram16_run0 :=
  box27704_0_gram16_run0_eq

def box27704_0_gram16 : Tree 12 := .close 12 0x42a7a472a481a281a1b5a283ba81428182b3b13282302130
private theorem box27704_0_gram16_checked : box27704_0_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box27704_0_gram16_run (by decide +kernel)

def box27704_0_gram14 : Tree 12 := .split 1 0x8130 2 3 (47325571262572) box27704_0_gram15 box27704_0_gram16
private theorem box27704_0_gram14_checked : box27704_0_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box27704_0_gram14_run box27704_0_gram14_left_eq box27704_0_gram14_right_eq box27704_0_gram15_checked box27704_0_gram16_checked

private def box27704_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram13_right.bind (run row27704Orientation.signs 6 0xa4909140b083a08390839180))).map Grid.toRows)
private def box27704_0_gram17_run0 : Option (Grid 12) := box27704_0_gram17_run0Rows.map Grid.ofRows
private theorem box27704_0_gram17_run0_eq : (box27704_0_gram13_right.bind (run row27704Orientation.signs 6 0xa4909140b083a08390839180)) = box27704_0_gram17_run0 := by decide +kernel

private theorem box27704_0_gram17_run : box27704_0_gram13_right.bind (run row27704Orientation.signs 6 0xa4909140b083a08390839180) = box27704_0_gram17_run0 :=
  box27704_0_gram17_run0_eq

private def box27704_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram17_run0 0 0 2 3 (47325571262572) false).map Grid.toRows)
private def box27704_0_gram17_left : Option (Grid 12) := box27704_0_gram17_leftRows.map Grid.ofRows
private theorem box27704_0_gram17_left_eq : splitChild? row27704Orientation.signs box27704_0_gram17_run0 0 0 2 3 (47325571262572) false = box27704_0_gram17_left := by decide +kernel

private def box27704_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_0_gram17_run0 0 0 2 3 (47325571262572) true).map Grid.toRows)
private def box27704_0_gram17_right : Option (Grid 12) := box27704_0_gram17_rightRows.map Grid.ofRows
private theorem box27704_0_gram17_right_eq : splitChild? row27704Orientation.signs box27704_0_gram17_run0 0 0 2 3 (47325571262572) true = box27704_0_gram17_right := by decide +kernel

private def box27704_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram17_left.bind (run row27704Orientation.signs 32 0x10939083914343b2b450b410541042a780b350b3b083b263b053b132a481a281a25153b082b0b490b980b350a1b550b32153b053b1325032ba81b05182b352b3b263b13252302130))).map Grid.toRows)
private def box27704_0_gram18_run0 : Option (Grid 12) := box27704_0_gram18_run0Rows.map Grid.ofRows
private theorem box27704_0_gram18_run0_eq : (box27704_0_gram17_left.bind (run row27704Orientation.signs 32 0x10939083914343b2b450b410541042a780b350b3b083b263b053b132a481a281a25153b082b0b490b980b350a1b550b32153b053b1325032ba81b05182b352b3b263b13252302130)) = box27704_0_gram18_run0 := by decide +kernel

private def box27704_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram18_run0.bind (run row27704Orientation.signs 4 0x10939083914343b2))).map Grid.toRows)
private def box27704_0_gram18_run32 : Option (Grid 12) := box27704_0_gram18_run32Rows.map Grid.ofRows
private theorem box27704_0_gram18_run32_eq : (box27704_0_gram18_run0.bind (run row27704Orientation.signs 4 0x10939083914343b2)) = box27704_0_gram18_run32 := by decide +kernel

private theorem box27704_0_gram18_run : box27704_0_gram17_left.bind (run row27704Orientation.signs 36 0x10939083914343b2b450b410541042a780b350b3b083b263b053b132a481a281a25153b082b0b490b980b350a1b550b32153b053b1325032ba81b05182b352b3b263b13252302130) = box27704_0_gram18_run32 :=
  run_from_eq row27704Orientation.signs 32 4 0x10939083914343b2b450b410541042a780b350b3b083b263b053b132a481a281a25153b082b0b490b980b350a1b550b32153b053b1325032ba81b05182b352b3b263b13252302130 box27704_0_gram18_run0_eq (box27704_0_gram18_run32_eq)

def box27704_0_gram18 : Tree 12 := .close 36 0x10939083914343b2b450b410541042a780b350b3b083b263b053b132a481a281a25153b082b0b490b980b350a1b550b32153b053b1325032ba81b05182b352b3b263b13252302130
private theorem box27704_0_gram18_checked : box27704_0_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box27704_0_gram18_run (by decide +kernel)

private def box27704_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram17_right.bind (run row27704Orientation.signs 5 0x10939132928182302130))).map Grid.toRows)
private def box27704_0_gram19_run0 : Option (Grid 12) := box27704_0_gram19_run0Rows.map Grid.ofRows
private theorem box27704_0_gram19_run0_eq : (box27704_0_gram17_right.bind (run row27704Orientation.signs 5 0x10939132928182302130)) = box27704_0_gram19_run0 := by decide +kernel

private theorem box27704_0_gram19_run : box27704_0_gram17_right.bind (run row27704Orientation.signs 5 0x10939132928182302130) = box27704_0_gram19_run0 :=
  box27704_0_gram19_run0_eq

def box27704_0_gram19 : Tree 12 := .close 5 0x10939132928182302130
private theorem box27704_0_gram19_checked : box27704_0_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box27704_0_gram19_run (by decide +kernel)

def box27704_0_gram17 : Tree 12 := .split 6 0xa4909140b083a08390839180 2 3 (47325571262572) box27704_0_gram18 box27704_0_gram19
private theorem box27704_0_gram17_checked : box27704_0_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box27704_0_gram17_run box27704_0_gram17_left_eq box27704_0_gram17_right_eq box27704_0_gram18_checked box27704_0_gram19_checked

def box27704_0_gram13 : Tree 12 := .split 2 0x52b6b263 0 8 (157739010438956) box27704_0_gram14 box27704_0_gram17
private theorem box27704_0_gram13_checked : box27704_0_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram12_left = true :=
  Tree.checkToFrom_split_eq box27704_0_gram13_run box27704_0_gram13_left_eq box27704_0_gram13_right_eq box27704_0_gram14_checked box27704_0_gram17_checked

private def box27704_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram12_right.bind (run row27704Orientation.signs 32 0xa274a472a2814231a490a290438082302130321042a7a1b582b3a283a0839083ba92a192a382a082b932b132913281328032a4902130321082b3b283a2839283a0832130321082302130))).map Grid.toRows)
private def box27704_0_gram20_run0 : Option (Grid 12) := box27704_0_gram20_run0Rows.map Grid.ofRows
private theorem box27704_0_gram20_run0_eq : (box27704_0_gram12_right.bind (run row27704Orientation.signs 32 0xa274a472a2814231a490a290438082302130321042a7a1b582b3a283a0839083ba92a192a382a082b932b132913281328032a4902130321082b3b283a2839283a0832130321082302130)) = box27704_0_gram20_run0 := by decide +kernel

private def box27704_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_0_gram20_run0.bind (run row27704Orientation.signs 5 0xa274a472a2814231a490))).map Grid.toRows)
private def box27704_0_gram20_run32 : Option (Grid 12) := box27704_0_gram20_run32Rows.map Grid.ofRows
private theorem box27704_0_gram20_run32_eq : (box27704_0_gram20_run0.bind (run row27704Orientation.signs 5 0xa274a472a2814231a490)) = box27704_0_gram20_run32 := by decide +kernel

private theorem box27704_0_gram20_run : box27704_0_gram12_right.bind (run row27704Orientation.signs 37 0xa274a472a2814231a490a290438082302130321042a7a1b582b3a283a0839083ba92a192a382a082b932b132913281328032a4902130321082b3b283a2839283a0832130321082302130) = box27704_0_gram20_run32 :=
  run_from_eq row27704Orientation.signs 32 5 0xa274a472a2814231a490a290438082302130321042a7a1b582b3a283a0839083ba92a192a382a082b932b132913281328032a4902130321082b3b283a2839283a0832130321082302130 box27704_0_gram20_run0_eq (box27704_0_gram20_run32_eq)

def box27704_0_gram20 : Tree 12 := .close 37 0xa274a472a2814231a490a290438082302130321042a7a1b582b3a283a0839083ba92a192a382a082b932b132913281328032a4902130321082b3b283a2839283a0832130321082302130
private theorem box27704_0_gram20_checked : box27704_0_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box27704_0_gram20_run (by decide +kernel)

def box27704_0_gram12 : Tree 12 := .split 0 0x0 2 3 (81041264451234) box27704_0_gram13 box27704_0_gram20
private theorem box27704_0_gram12_checked : box27704_0_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_0_gram12_run box27704_0_gram12_left_eq box27704_0_gram12_right_eq box27704_0_gram13_checked box27704_0_gram20_checked

def box27704_0_gram0 : Tree 12 := .split 5 0x32102130321095b665b3 0 8 (111320701832466) box27704_0_gram1 box27704_0_gram12
private theorem box27704_0_gram0_checked : box27704_0_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_0_start = true :=
  Tree.checkToFrom_split_eq box27704_0_gram0_run box27704_0_gram0_left_eq box27704_0_gram0_right_eq box27704_0_gram1_checked box27704_0_gram12_checked

def box27704_0 : CoherenceTree 12 := .box box27704_0_gram0

theorem box27704_0_checked : box27704_0.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27704_0_gram0)
    box27704_0_start_eq box27704_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
