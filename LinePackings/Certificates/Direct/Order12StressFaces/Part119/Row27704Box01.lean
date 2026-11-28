module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27704 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27704_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27704Pattern row27704Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27704_1_start : Option (Grid 12) := box27704_1_startRows.map Grid.ofRows
private theorem box27704_1_start_eq : (some (angleStart row27704Pattern row27704Cuts (204157319045446, 204526754952379))) = box27704_1_start := by decide +kernel

private def box27704_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_start.bind (run row27704Orientation.signs 6 0x321021303210213086b365b3))).map Grid.toRows)
private def box27704_1_gram0_run0 : Option (Grid 12) := box27704_1_gram0_run0Rows.map Grid.ofRows
private theorem box27704_1_gram0_run0_eq : (box27704_1_start.bind (run row27704Orientation.signs 6 0x321021303210213086b365b3)) = box27704_1_gram0_run0 := by decide +kernel

private theorem box27704_1_gram0_run : box27704_1_start.bind (run row27704Orientation.signs 6 0x321021303210213086b365b3) = box27704_1_gram0_run0 :=
  box27704_1_gram0_run0_eq

private def box27704_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram0_run0 0 0 0 8 (112005162850217) false).map Grid.toRows)
private def box27704_1_gram0_left : Option (Grid 12) := box27704_1_gram0_leftRows.map Grid.ofRows
private theorem box27704_1_gram0_left_eq : splitChild? row27704Orientation.signs box27704_1_gram0_run0 0 0 0 8 (112005162850217) false = box27704_1_gram0_left := by decide +kernel

private def box27704_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram0_run0 0 0 0 8 (112005162850217) true).map Grid.toRows)
private def box27704_1_gram0_right : Option (Grid 12) := box27704_1_gram0_rightRows.map Grid.ofRows
private theorem box27704_1_gram0_right_eq : splitChild? row27704Orientation.signs box27704_1_gram0_run0 0 0 0 8 (112005162850217) true = box27704_1_gram0_right := by decide +kernel

private theorem box27704_1_gram1_run : box27704_1_gram0_left.bind (run row27704Orientation.signs 0 0x0) = box27704_1_gram0_left :=
  run_from_zero row27704Orientation.signs 0 box27704_1_gram0_left

private def box27704_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram0_left 0 0 2 3 (81845624984238) false).map Grid.toRows)
private def box27704_1_gram1_left : Option (Grid 12) := box27704_1_gram1_leftRows.map Grid.ofRows
private theorem box27704_1_gram1_left_eq : splitChild? row27704Orientation.signs box27704_1_gram0_left 0 0 2 3 (81845624984238) false = box27704_1_gram1_left := by decide +kernel

private def box27704_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram0_left 0 0 2 3 (81845624984238) true).map Grid.toRows)
private def box27704_1_gram1_right : Option (Grid 12) := box27704_1_gram1_rightRows.map Grid.ofRows
private theorem box27704_1_gram1_right_eq : splitChild? row27704Orientation.signs box27704_1_gram0_left 0 0 2 3 (81845624984238) true = box27704_1_gram1_right := by decide +kernel

private def box27704_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram1_left.bind (run row27704Orientation.signs 4 0x526382b652b6b263))).map Grid.toRows)
private def box27704_1_gram2_run0 : Option (Grid 12) := box27704_1_gram2_run0Rows.map Grid.ofRows
private theorem box27704_1_gram2_run0_eq : (box27704_1_gram1_left.bind (run row27704Orientation.signs 4 0x526382b652b6b263)) = box27704_1_gram2_run0 := by decide +kernel

private theorem box27704_1_gram2_run : box27704_1_gram1_left.bind (run row27704Orientation.signs 4 0x526382b652b6b263) = box27704_1_gram2_run0 :=
  box27704_1_gram2_run0_eq

private def box27704_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram2_run0 0 0 0 8 (65744366799136) false).map Grid.toRows)
private def box27704_1_gram2_left : Option (Grid 12) := box27704_1_gram2_leftRows.map Grid.ofRows
private theorem box27704_1_gram2_left_eq : splitChild? row27704Orientation.signs box27704_1_gram2_run0 0 0 0 8 (65744366799136) false = box27704_1_gram2_left := by decide +kernel

private def box27704_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram2_run0 0 0 0 8 (65744366799136) true).map Grid.toRows)
private def box27704_1_gram2_right : Option (Grid 12) := box27704_1_gram2_rightRows.map Grid.ofRows
private theorem box27704_1_gram2_right_eq : splitChild? row27704Orientation.signs box27704_1_gram2_run0 0 0 0 8 (65744366799136) true = box27704_1_gram2_right := by decide +kernel

private def box27704_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram2_left.bind (run row27704Orientation.signs 20 0x504195405410a08140819541504184905410a1b5ba8140818490b132408150218490918021808230))).map Grid.toRows)
private def box27704_1_gram3_run0 : Option (Grid 12) := box27704_1_gram3_run0Rows.map Grid.ofRows
private theorem box27704_1_gram3_run0_eq : (box27704_1_gram2_left.bind (run row27704Orientation.signs 20 0x504195405410a08140819541504184905410a1b5ba8140818490b132408150218490918021808230)) = box27704_1_gram3_run0 := by decide +kernel

private theorem box27704_1_gram3_run : box27704_1_gram2_left.bind (run row27704Orientation.signs 20 0x504195405410a08140819541504184905410a1b5ba8140818490b132408150218490918021808230) = box27704_1_gram3_run0 :=
  box27704_1_gram3_run0_eq

private def box27704_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram3_run0 0 0 2 3 (48263179606939) false).map Grid.toRows)
private def box27704_1_gram3_left : Option (Grid 12) := box27704_1_gram3_leftRows.map Grid.ofRows
private theorem box27704_1_gram3_left_eq : splitChild? row27704Orientation.signs box27704_1_gram3_run0 0 0 2 3 (48263179606939) false = box27704_1_gram3_left := by decide +kernel

private def box27704_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram3_run0 0 0 2 3 (48263179606939) true).map Grid.toRows)
private def box27704_1_gram3_right : Option (Grid 12) := box27704_1_gram3_rightRows.map Grid.ofRows
private theorem box27704_1_gram3_right_eq : splitChild? row27704Orientation.signs box27704_1_gram3_run0 0 0 2 3 (48263179606939) true = box27704_1_gram3_right := by decide +kernel

private def box27704_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram3_left.bind (run row27704Orientation.signs 28 0xa472a481a251214042b842a7a1b5ba858253ba328532b132b451a2518541a49054802180a28782b6a1b552b3b2638532b132a05182302130))).map Grid.toRows)
private def box27704_1_gram4_run0 : Option (Grid 12) := box27704_1_gram4_run0Rows.map Grid.ofRows
private theorem box27704_1_gram4_run0_eq : (box27704_1_gram3_left.bind (run row27704Orientation.signs 28 0xa472a481a251214042b842a7a1b5ba858253ba328532b132b451a2518541a49054802180a28782b6a1b552b3b2638532b132a05182302130)) = box27704_1_gram4_run0 := by decide +kernel

private theorem box27704_1_gram4_run : box27704_1_gram3_left.bind (run row27704Orientation.signs 28 0xa472a481a251214042b842a7a1b5ba858253ba328532b132b451a2518541a49054802180a28782b6a1b552b3b2638532b132a05182302130) = box27704_1_gram4_run0 :=
  box27704_1_gram4_run0_eq

def box27704_1_gram4 : Tree 12 := .close 28 0xa472a481a251214042b842a7a1b5ba858253ba328532b132b451a2518541a49054802180a28782b6a1b552b3b2638532b132a05182302130
private theorem box27704_1_gram4_checked : box27704_1_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box27704_1_gram4_run (by decide +kernel)

private def box27704_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram3_right.bind (run row27704Orientation.signs 31 0x842042a782b4b482b4814281b451a251a49042a7a1b5a0958253b132ba81a081a25185419521a49095405410a1b5a095b263b132a0519231952150212130))).map Grid.toRows)
private def box27704_1_gram5_run0 : Option (Grid 12) := box27704_1_gram5_run0Rows.map Grid.ofRows
private theorem box27704_1_gram5_run0_eq : (box27704_1_gram3_right.bind (run row27704Orientation.signs 31 0x842042a782b4b482b4814281b451a251a49042a7a1b5a0958253b132ba81a081a25185419521a49095405410a1b5a095b263b132a0519231952150212130)) = box27704_1_gram5_run0 := by decide +kernel

private theorem box27704_1_gram5_run : box27704_1_gram3_right.bind (run row27704Orientation.signs 31 0x842042a782b4b482b4814281b451a251a49042a7a1b5a0958253b132ba81a081a25185419521a49095405410a1b5a095b263b132a0519231952150212130) = box27704_1_gram5_run0 :=
  box27704_1_gram5_run0_eq

def box27704_1_gram5 : Tree 12 := .close 31 0x842042a782b4b482b4814281b451a251a49042a7a1b5a0958253b132ba81a081a25185419521a49095405410a1b5a095b263b132a0519231952150212130
private theorem box27704_1_gram5_checked : box27704_1_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box27704_1_gram5_run (by decide +kernel)

def box27704_1_gram3 : Tree 12 := .split 20 0x504195405410a08140819541504184905410a1b5ba8140818490b132408150218490918021808230 2 3 (48263179606939) box27704_1_gram4 box27704_1_gram5
private theorem box27704_1_gram3_checked : box27704_1_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_1_gram3_run box27704_1_gram3_left_eq box27704_1_gram3_right_eq box27704_1_gram4_checked box27704_1_gram5_checked

private def box27704_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram2_right.bind (run row27704Orientation.signs 2 0x90838130))).map Grid.toRows)
private def box27704_1_gram6_run0 : Option (Grid 12) := box27704_1_gram6_run0Rows.map Grid.ofRows
private theorem box27704_1_gram6_run0_eq : (box27704_1_gram2_right.bind (run row27704Orientation.signs 2 0x90838130)) = box27704_1_gram6_run0 := by decide +kernel

private theorem box27704_1_gram6_run : box27704_1_gram2_right.bind (run row27704Orientation.signs 2 0x90838130) = box27704_1_gram6_run0 :=
  box27704_1_gram6_run0_eq

private def box27704_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram6_run0 0 0 2 3 (48263179606939) false).map Grid.toRows)
private def box27704_1_gram6_left : Option (Grid 12) := box27704_1_gram6_leftRows.map Grid.ofRows
private theorem box27704_1_gram6_left_eq : splitChild? row27704Orientation.signs box27704_1_gram6_run0 0 0 2 3 (48263179606939) false = box27704_1_gram6_left := by decide +kernel

private def box27704_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram6_run0 0 0 2 3 (48263179606939) true).map Grid.toRows)
private def box27704_1_gram6_right : Option (Grid 12) := box27704_1_gram6_rightRows.map Grid.ofRows
private theorem box27704_1_gram6_right_eq : splitChild? row27704Orientation.signs box27704_1_gram6_run0 0 0 2 3 (48263179606939) true = box27704_1_gram6_right := by decide +kernel

private def box27704_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram6_left.bind (run row27704Orientation.signs 32 0x52a7a27475637382a4728742764273424281218042a782b464b243b2b482a481a25142a7a1b5ba81b481a4814281a251b4508250a1b5b132ba81b451854054102153b053b132b0325032b05152b3b263b132823052302130))).map Grid.toRows)
private def box27704_1_gram7_run0 : Option (Grid 12) := box27704_1_gram7_run0Rows.map Grid.ofRows
private theorem box27704_1_gram7_run0_eq : (box27704_1_gram6_left.bind (run row27704Orientation.signs 32 0x52a7a27475637382a4728742764273424281218042a782b464b243b2b482a481a25142a7a1b5ba81b481a4814281a251b4508250a1b5b132ba81b451854054102153b053b132b0325032b05152b3b263b132823052302130)) = box27704_1_gram7_run0 := by decide +kernel

private def box27704_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram7_run0.bind (run row27704Orientation.signs 12 0x52a7a27475637382a4728742764273424281218042a782b4))).map Grid.toRows)
private def box27704_1_gram7_run32 : Option (Grid 12) := box27704_1_gram7_run32Rows.map Grid.ofRows
private theorem box27704_1_gram7_run32_eq : (box27704_1_gram7_run0.bind (run row27704Orientation.signs 12 0x52a7a27475637382a4728742764273424281218042a782b4)) = box27704_1_gram7_run32 := by decide +kernel

private theorem box27704_1_gram7_run : box27704_1_gram6_left.bind (run row27704Orientation.signs 44 0x52a7a27475637382a4728742764273424281218042a782b464b243b2b482a481a25142a7a1b5ba81b481a4814281a251b4508250a1b5b132ba81b451854054102153b053b132b0325032b05152b3b263b132823052302130) = box27704_1_gram7_run32 :=
  run_from_eq row27704Orientation.signs 32 12 0x52a7a27475637382a4728742764273424281218042a782b464b243b2b482a481a25142a7a1b5ba81b481a4814281a251b4508250a1b5b132ba81b451854054102153b053b132b0325032b05152b3b263b132823052302130 box27704_1_gram7_run0_eq (box27704_1_gram7_run32_eq)

def box27704_1_gram7 : Tree 12 := .close 44 0x52a7a27475637382a4728742764273424281218042a782b464b243b2b482a481a25142a7a1b5ba81b481a4814281a251b4508250a1b5b132ba81b451854054102153b053b132b0325032b05152b3b263b132823052302130
private theorem box27704_1_gram7_checked : box27704_1_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27704_1_gram7_run (by decide +kernel)

private def box27704_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram6_right.bind (run row27704Orientation.signs 22 0x807487a270828042a28187418241842142a7a481a281a490a1b5b132ba81a051a1b5b263b132502182302130))).map Grid.toRows)
private def box27704_1_gram8_run0 : Option (Grid 12) := box27704_1_gram8_run0Rows.map Grid.ofRows
private theorem box27704_1_gram8_run0_eq : (box27704_1_gram6_right.bind (run row27704Orientation.signs 22 0x807487a270828042a28187418241842142a7a481a281a490a1b5b132ba81a051a1b5b263b132502182302130)) = box27704_1_gram8_run0 := by decide +kernel

private theorem box27704_1_gram8_run : box27704_1_gram6_right.bind (run row27704Orientation.signs 22 0x807487a270828042a28187418241842142a7a481a281a490a1b5b132ba81a051a1b5b263b132502182302130) = box27704_1_gram8_run0 :=
  box27704_1_gram8_run0_eq

def box27704_1_gram8 : Tree 12 := .close 22 0x807487a270828042a28187418241842142a7a481a281a490a1b5b132ba81a051a1b5b263b132502182302130
private theorem box27704_1_gram8_checked : box27704_1_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27704_1_gram8_run (by decide +kernel)

def box27704_1_gram6 : Tree 12 := .split 2 0x90838130 2 3 (48263179606939) box27704_1_gram7 box27704_1_gram8
private theorem box27704_1_gram6_checked : box27704_1_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27704_1_gram6_run box27704_1_gram6_left_eq box27704_1_gram6_right_eq box27704_1_gram7_checked box27704_1_gram8_checked

def box27704_1_gram2 : Tree 12 := .split 4 0x526382b652b6b263 0 8 (65744366799136) box27704_1_gram3 box27704_1_gram6
private theorem box27704_1_gram2_checked : box27704_1_gram2.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27704_1_gram2_run box27704_1_gram2_left_eq box27704_1_gram2_right_eq box27704_1_gram3_checked box27704_1_gram6_checked

private def box27704_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram1_right.bind (run row27704Orientation.signs 25 0xa1b5ba815261b263b132613221303210b2632130612032106053502121303210b26552635231213032102130321042812130))).map Grid.toRows)
private def box27704_1_gram9_run0 : Option (Grid 12) := box27704_1_gram9_run0Rows.map Grid.ofRows
private theorem box27704_1_gram9_run0_eq : (box27704_1_gram1_right.bind (run row27704Orientation.signs 25 0xa1b5ba815261b263b132613221303210b2632130612032106053502121303210b26552635231213032102130321042812130)) = box27704_1_gram9_run0 := by decide +kernel

private theorem box27704_1_gram9_run : box27704_1_gram1_right.bind (run row27704Orientation.signs 25 0xa1b5ba815261b263b132613221303210b2632130612032106053502121303210b26552635231213032102130321042812130) = box27704_1_gram9_run0 :=
  box27704_1_gram9_run0_eq

private def box27704_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram9_run0 0 0 0 8 (65744366799136) false).map Grid.toRows)
private def box27704_1_gram9_left : Option (Grid 12) := box27704_1_gram9_leftRows.map Grid.ofRows
private theorem box27704_1_gram9_left_eq : splitChild? row27704Orientation.signs box27704_1_gram9_run0 0 0 0 8 (65744366799136) false = box27704_1_gram9_left := by decide +kernel

private def box27704_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram9_run0 0 0 0 8 (65744366799136) true).map Grid.toRows)
private def box27704_1_gram9_right : Option (Grid 12) := box27704_1_gram9_rightRows.map Grid.ofRows
private theorem box27704_1_gram9_right_eq : splitChild? row27704Orientation.signs box27704_1_gram9_run0 0 0 0 8 (65744366799136) true = box27704_1_gram9_right := by decide +kernel

private def box27704_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram9_left.bind (run row27704Orientation.signs 32 0xa184a472a152814282a1a2814281a490849052a742a7a1b5a095a274a4727562764242814081ba21a021a4908490954042a7a095a2744281408164519521a490849095405410a0814081a251a0519541923154215021849091808230))).map Grid.toRows)
private def box27704_1_gram10_run0 : Option (Grid 12) := box27704_1_gram10_run0Rows.map Grid.ofRows
private theorem box27704_1_gram10_run0_eq : (box27704_1_gram9_left.bind (run row27704Orientation.signs 32 0xa184a472a152814282a1a2814281a490849052a742a7a1b5a095a274a4727562764242814081ba21a021a4908490954042a7a095a2744281408164519521a490849095405410a0814081a251a0519541923154215021849091808230)) = box27704_1_gram10_run0 := by decide +kernel

private def box27704_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram10_run0.bind (run row27704Orientation.signs 14 0xa184a472a152814282a1a2814281a490849052a742a7a1b5a095a274))).map Grid.toRows)
private def box27704_1_gram10_run32 : Option (Grid 12) := box27704_1_gram10_run32Rows.map Grid.ofRows
private theorem box27704_1_gram10_run32_eq : (box27704_1_gram10_run0.bind (run row27704Orientation.signs 14 0xa184a472a152814282a1a2814281a490849052a742a7a1b5a095a274)) = box27704_1_gram10_run32 := by decide +kernel

private theorem box27704_1_gram10_run : box27704_1_gram9_left.bind (run row27704Orientation.signs 46 0xa184a472a152814282a1a2814281a490849052a742a7a1b5a095a274a4727562764242814081ba21a021a4908490954042a7a095a2744281408164519521a490849095405410a0814081a251a0519541923154215021849091808230) = box27704_1_gram10_run32 :=
  run_from_eq row27704Orientation.signs 32 14 0xa184a472a152814282a1a2814281a490849052a742a7a1b5a095a274a4727562764242814081ba21a021a4908490954042a7a095a2744281408164519521a490849095405410a0814081a251a0519541923154215021849091808230 box27704_1_gram10_run0_eq (box27704_1_gram10_run32_eq)

def box27704_1_gram10 : Tree 12 := .close 46 0xa184a472a152814282a1a2814281a490849052a742a7a1b5a095a274a4727562764242814081ba21a021a4908490954042a7a095a2744281408164519521a490849095405410a0814081a251a0519541923154215021849091808230
private theorem box27704_1_gram10_checked : box27704_1_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box27704_1_gram10_run (by decide +kernel)

private def box27704_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram9_right.bind (run row27704Orientation.signs 4 0xa4909083a251a021))).map Grid.toRows)
private def box27704_1_gram11_run0 : Option (Grid 12) := box27704_1_gram11_run0Rows.map Grid.ofRows
private theorem box27704_1_gram11_run0_eq : (box27704_1_gram9_right.bind (run row27704Orientation.signs 4 0xa4909083a251a021)) = box27704_1_gram11_run0 := by decide +kernel

private theorem box27704_1_gram11_run : box27704_1_gram9_right.bind (run row27704Orientation.signs 4 0xa4909083a251a021) = box27704_1_gram11_run0 :=
  box27704_1_gram11_run0_eq

private def box27704_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram11_run0 0 0 0 8 (88874764824676) false).map Grid.toRows)
private def box27704_1_gram11_left : Option (Grid 12) := box27704_1_gram11_leftRows.map Grid.ofRows
private theorem box27704_1_gram11_left_eq : splitChild? row27704Orientation.signs box27704_1_gram11_run0 0 0 0 8 (88874764824676) false = box27704_1_gram11_left := by decide +kernel

private def box27704_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram11_run0 0 0 0 8 (88874764824676) true).map Grid.toRows)
private def box27704_1_gram11_right : Option (Grid 12) := box27704_1_gram11_rightRows.map Grid.ofRows
private theorem box27704_1_gram11_right_eq : splitChild? row27704Orientation.signs box27704_1_gram11_run0 0 0 0 8 (88874764824676) true = box27704_1_gram11_right := by decide +kernel

private def box27704_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram11_left.bind (run row27704Orientation.signs 8 0xa274a472a481a2814281849082308130))).map Grid.toRows)
private def box27704_1_gram12_run0 : Option (Grid 12) := box27704_1_gram12_run0Rows.map Grid.ofRows
private theorem box27704_1_gram12_run0_eq : (box27704_1_gram11_left.bind (run row27704Orientation.signs 8 0xa274a472a481a2814281849082308130)) = box27704_1_gram12_run0 := by decide +kernel

private theorem box27704_1_gram12_run : box27704_1_gram11_left.bind (run row27704Orientation.signs 8 0xa274a472a481a2814281849082308130) = box27704_1_gram12_run0 :=
  box27704_1_gram12_run0_eq

def box27704_1_gram12 : Tree 12 := .close 8 0xa274a472a481a2814281849082308130
private theorem box27704_1_gram12_checked : box27704_1_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box27704_1_gram12_run (by decide +kernel)

private def box27704_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram11_right.bind (run row27704Orientation.signs 7 0xa274a472a481a281428182308130))).map Grid.toRows)
private def box27704_1_gram13_run0 : Option (Grid 12) := box27704_1_gram13_run0Rows.map Grid.ofRows
private theorem box27704_1_gram13_run0_eq : (box27704_1_gram11_right.bind (run row27704Orientation.signs 7 0xa274a472a481a281428182308130)) = box27704_1_gram13_run0 := by decide +kernel

private theorem box27704_1_gram13_run : box27704_1_gram11_right.bind (run row27704Orientation.signs 7 0xa274a472a481a281428182308130) = box27704_1_gram13_run0 :=
  box27704_1_gram13_run0_eq

def box27704_1_gram13 : Tree 12 := .close 7 0xa274a472a481a281428182308130
private theorem box27704_1_gram13_checked : box27704_1_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box27704_1_gram13_run (by decide +kernel)

def box27704_1_gram11 : Tree 12 := .split 4 0xa4909083a251a021 0 8 (88874764824676) box27704_1_gram12 box27704_1_gram13
private theorem box27704_1_gram11_checked : box27704_1_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box27704_1_gram11_run box27704_1_gram11_left_eq box27704_1_gram11_right_eq box27704_1_gram12_checked box27704_1_gram13_checked

def box27704_1_gram9 : Tree 12 := .split 25 0xa1b5ba815261b263b132613221303210b2632130612032106053502121303210b26552635231213032102130321042812130 0 8 (65744366799136) box27704_1_gram10 box27704_1_gram11
private theorem box27704_1_gram9_checked : box27704_1_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_1_gram9_run box27704_1_gram9_left_eq box27704_1_gram9_right_eq box27704_1_gram10_checked box27704_1_gram11_checked

def box27704_1_gram1 : Tree 12 := .split 0 0x0 2 3 (81845624984238) box27704_1_gram2 box27704_1_gram9
private theorem box27704_1_gram1_checked : box27704_1_gram1.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27704_1_gram1_run box27704_1_gram1_left_eq box27704_1_gram1_right_eq box27704_1_gram2_checked box27704_1_gram9_checked

private theorem box27704_1_gram14_run : box27704_1_gram0_right.bind (run row27704Orientation.signs 0 0x0) = box27704_1_gram0_right :=
  run_from_zero row27704Orientation.signs 0 box27704_1_gram0_right

private def box27704_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram0_right 0 0 2 3 (81845624984238) false).map Grid.toRows)
private def box27704_1_gram14_left : Option (Grid 12) := box27704_1_gram14_leftRows.map Grid.ofRows
private theorem box27704_1_gram14_left_eq : splitChild? row27704Orientation.signs box27704_1_gram0_right 0 0 2 3 (81845624984238) false = box27704_1_gram14_left := by decide +kernel

private def box27704_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram0_right 0 0 2 3 (81845624984238) true).map Grid.toRows)
private def box27704_1_gram14_right : Option (Grid 12) := box27704_1_gram14_rightRows.map Grid.ofRows
private theorem box27704_1_gram14_right_eq : splitChild? row27704Orientation.signs box27704_1_gram0_right 0 0 2 3 (81845624984238) true = box27704_1_gram14_right := by decide +kernel

private def box27704_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram14_left.bind (run row27704Orientation.signs 2 0x52b6b263))).map Grid.toRows)
private def box27704_1_gram15_run0 : Option (Grid 12) := box27704_1_gram15_run0Rows.map Grid.ofRows
private theorem box27704_1_gram15_run0_eq : (box27704_1_gram14_left.bind (run row27704Orientation.signs 2 0x52b6b263)) = box27704_1_gram15_run0 := by decide +kernel

private theorem box27704_1_gram15_run : box27704_1_gram14_left.bind (run row27704Orientation.signs 2 0x52b6b263) = box27704_1_gram15_run0 :=
  box27704_1_gram15_run0_eq

private def box27704_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram15_run0 0 0 0 8 (158265958901298) false).map Grid.toRows)
private def box27704_1_gram15_left : Option (Grid 12) := box27704_1_gram15_leftRows.map Grid.ofRows
private theorem box27704_1_gram15_left_eq : splitChild? row27704Orientation.signs box27704_1_gram15_run0 0 0 0 8 (158265958901298) false = box27704_1_gram15_left := by decide +kernel

private def box27704_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram15_run0 0 0 0 8 (158265958901298) true).map Grid.toRows)
private def box27704_1_gram15_right : Option (Grid 12) := box27704_1_gram15_rightRows.map Grid.ofRows
private theorem box27704_1_gram15_right_eq : splitChild? row27704Orientation.signs box27704_1_gram15_run0 0 0 0 8 (158265958901298) true = box27704_1_gram15_right := by decide +kernel

private def box27704_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram15_left.bind (run row27704Orientation.signs 3 0xa490a0838130))).map Grid.toRows)
private def box27704_1_gram16_run0 : Option (Grid 12) := box27704_1_gram16_run0Rows.map Grid.ofRows
private theorem box27704_1_gram16_run0_eq : (box27704_1_gram15_left.bind (run row27704Orientation.signs 3 0xa490a0838130)) = box27704_1_gram16_run0 := by decide +kernel

private theorem box27704_1_gram16_run : box27704_1_gram15_left.bind (run row27704Orientation.signs 3 0xa490a0838130) = box27704_1_gram16_run0 :=
  box27704_1_gram16_run0_eq

private def box27704_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram16_run0 0 0 2 3 (48263179606939) false).map Grid.toRows)
private def box27704_1_gram16_left : Option (Grid 12) := box27704_1_gram16_leftRows.map Grid.ofRows
private theorem box27704_1_gram16_left_eq : splitChild? row27704Orientation.signs box27704_1_gram16_run0 0 0 2 3 (48263179606939) false = box27704_1_gram16_left := by decide +kernel

private def box27704_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram16_run0 0 0 2 3 (48263179606939) true).map Grid.toRows)
private def box27704_1_gram16_right : Option (Grid 12) := box27704_1_gram16_rightRows.map Grid.ofRows
private theorem box27704_1_gram16_right_eq : splitChild? row27704Orientation.signs box27704_1_gram16_run0 0 0 2 3 (48263179606939) true = box27704_1_gram16_right := by decide +kernel

private def box27704_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram16_left.bind (run row27704Orientation.signs 32 0xb042b240b42042a7a481a251a1b5ba32a341a27443b2a47242b0b450a274a472b432403154b042a7a27443b2a472b432a481a251423142a7a1b543b2ba81b481a481a25142a7a1b5b132ba81a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b13252302130))).map Grid.toRows)
private def box27704_1_gram17_run0 : Option (Grid 12) := box27704_1_gram17_run0Rows.map Grid.ofRows
private theorem box27704_1_gram17_run0_eq : (box27704_1_gram16_left.bind (run row27704Orientation.signs 32 0xb042b240b42042a7a481a251a1b5ba32a341a27443b2a47242b0b450a274a472b432403154b042a7a27443b2a472b432a481a251423142a7a1b543b2ba81b481a481a25142a7a1b5b132ba81a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b13252302130)) = box27704_1_gram17_run0 := by decide +kernel

private def box27704_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram17_run0.bind (run row27704Orientation.signs 23 0xb042b240b42042a7a481a251a1b5ba32a341a27443b2a47242b0b450a274a472b432403154b042a7a27443b2a472))).map Grid.toRows)
private def box27704_1_gram17_run32 : Option (Grid 12) := box27704_1_gram17_run32Rows.map Grid.ofRows
private theorem box27704_1_gram17_run32_eq : (box27704_1_gram17_run0.bind (run row27704Orientation.signs 23 0xb042b240b42042a7a481a251a1b5ba32a341a27443b2a47242b0b450a274a472b432403154b042a7a27443b2a472)) = box27704_1_gram17_run32 := by decide +kernel

private theorem box27704_1_gram17_run : box27704_1_gram16_left.bind (run row27704Orientation.signs 55 0xb042b240b42042a7a481a251a1b5ba32a341a27443b2a47242b0b450a274a472b432403154b042a7a27443b2a472b432a481a251423142a7a1b543b2ba81b481a481a25142a7a1b5b132ba81a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b13252302130) = box27704_1_gram17_run32 :=
  run_from_eq row27704Orientation.signs 32 23 0xb042b240b42042a7a481a251a1b5ba32a341a27443b2a47242b0b450a274a472b432403154b042a7a27443b2a472b432a481a251423142a7a1b543b2ba81b481a481a25142a7a1b5b132ba81a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b13252302130 box27704_1_gram17_run0_eq (box27704_1_gram17_run32_eq)

def box27704_1_gram17 : Tree 12 := .close 55 0xb042b240b42042a7a481a251a1b5ba32a341a27443b2a47242b0b450a274a472b432403154b042a7a27443b2a472b432a481a251423142a7a1b543b2ba81b481a481a25142a7a1b5b132ba81a481b451a2515410a1b52153b053b132b0325032ba81b05152b3b263b13252302130
private theorem box27704_1_gram17_checked : box27704_1_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box27704_1_gram17_run (by decide +kernel)

private def box27704_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram16_right.bind (run row27704Orientation.signs 12 0x42a7a472a481a281a1b5a283ba81428182b3b13282302130))).map Grid.toRows)
private def box27704_1_gram18_run0 : Option (Grid 12) := box27704_1_gram18_run0Rows.map Grid.ofRows
private theorem box27704_1_gram18_run0_eq : (box27704_1_gram16_right.bind (run row27704Orientation.signs 12 0x42a7a472a481a281a1b5a283ba81428182b3b13282302130)) = box27704_1_gram18_run0 := by decide +kernel

private theorem box27704_1_gram18_run : box27704_1_gram16_right.bind (run row27704Orientation.signs 12 0x42a7a472a481a281a1b5a283ba81428182b3b13282302130) = box27704_1_gram18_run0 :=
  box27704_1_gram18_run0_eq

def box27704_1_gram18 : Tree 12 := .close 12 0x42a7a472a481a281a1b5a283ba81428182b3b13282302130
private theorem box27704_1_gram18_checked : box27704_1_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box27704_1_gram18_run (by decide +kernel)

def box27704_1_gram16 : Tree 12 := .split 3 0xa490a0838130 2 3 (48263179606939) box27704_1_gram17 box27704_1_gram18
private theorem box27704_1_gram16_checked : box27704_1_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box27704_1_gram16_run box27704_1_gram16_left_eq box27704_1_gram16_right_eq box27704_1_gram17_checked box27704_1_gram18_checked

private def box27704_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram15_right.bind (run row27704Orientation.signs 6 0xa4909140b083a08390839180))).map Grid.toRows)
private def box27704_1_gram19_run0 : Option (Grid 12) := box27704_1_gram19_run0Rows.map Grid.ofRows
private theorem box27704_1_gram19_run0_eq : (box27704_1_gram15_right.bind (run row27704Orientation.signs 6 0xa4909140b083a08390839180)) = box27704_1_gram19_run0 := by decide +kernel

private theorem box27704_1_gram19_run : box27704_1_gram15_right.bind (run row27704Orientation.signs 6 0xa4909140b083a08390839180) = box27704_1_gram19_run0 :=
  box27704_1_gram19_run0_eq

private def box27704_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram19_run0 0 0 2 3 (48263179606939) false).map Grid.toRows)
private def box27704_1_gram19_left : Option (Grid 12) := box27704_1_gram19_leftRows.map Grid.ofRows
private theorem box27704_1_gram19_left_eq : splitChild? row27704Orientation.signs box27704_1_gram19_run0 0 0 2 3 (48263179606939) false = box27704_1_gram19_left := by decide +kernel

private def box27704_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_1_gram19_run0 0 0 2 3 (48263179606939) true).map Grid.toRows)
private def box27704_1_gram19_right : Option (Grid 12) := box27704_1_gram19_rightRows.map Grid.ofRows
private theorem box27704_1_gram19_right_eq : splitChild? row27704Orientation.signs box27704_1_gram19_run0 0 0 2 3 (48263179606939) true = box27704_1_gram19_right := by decide +kernel

private def box27704_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram19_left.bind (run row27704Orientation.signs 32 0xb420b41042a74093b083908343b2a481a28182b0b490b980b450b3508130541042a7a1b580b350b3b083b053b132ba81a481a251b350a1b550b32153b053b1325032ba81b451b05182b352b3b263b1322130))).map Grid.toRows)
private def box27704_1_gram20_run0 : Option (Grid 12) := box27704_1_gram20_run0Rows.map Grid.ofRows
private theorem box27704_1_gram20_run0_eq : (box27704_1_gram19_left.bind (run row27704Orientation.signs 32 0xb420b41042a74093b083908343b2a481a28182b0b490b980b450b3508130541042a7a1b580b350b3b083b053b132ba81a481a251b350a1b550b32153b053b1325032ba81b451b05182b352b3b263b1322130)) = box27704_1_gram20_run0 := by decide +kernel

private def box27704_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram20_run0.bind (run row27704Orientation.signs 9 0xb420b41042a74093b083908343b2a481a281))).map Grid.toRows)
private def box27704_1_gram20_run32 : Option (Grid 12) := box27704_1_gram20_run32Rows.map Grid.ofRows
private theorem box27704_1_gram20_run32_eq : (box27704_1_gram20_run0.bind (run row27704Orientation.signs 9 0xb420b41042a74093b083908343b2a481a281)) = box27704_1_gram20_run32 := by decide +kernel

private theorem box27704_1_gram20_run : box27704_1_gram19_left.bind (run row27704Orientation.signs 41 0xb420b41042a74093b083908343b2a481a28182b0b490b980b450b3508130541042a7a1b580b350b3b083b053b132ba81a481a251b350a1b550b32153b053b1325032ba81b451b05182b352b3b263b1322130) = box27704_1_gram20_run32 :=
  run_from_eq row27704Orientation.signs 32 9 0xb420b41042a74093b083908343b2a481a28182b0b490b980b450b3508130541042a7a1b580b350b3b083b053b132ba81a481a251b350a1b550b32153b053b1325032ba81b451b05182b352b3b263b1322130 box27704_1_gram20_run0_eq (box27704_1_gram20_run32_eq)

def box27704_1_gram20 : Tree 12 := .close 41 0xb420b41042a74093b083908343b2a481a28182b0b490b980b450b3508130541042a7a1b580b350b3b083b053b132ba81a481a251b350a1b550b32153b053b1325032ba81b451b05182b352b3b263b1322130
private theorem box27704_1_gram20_checked : box27704_1_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box27704_1_gram20_run (by decide +kernel)

private def box27704_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram19_right.bind (run row27704Orientation.signs 5 0x10939132928182302130))).map Grid.toRows)
private def box27704_1_gram21_run0 : Option (Grid 12) := box27704_1_gram21_run0Rows.map Grid.ofRows
private theorem box27704_1_gram21_run0_eq : (box27704_1_gram19_right.bind (run row27704Orientation.signs 5 0x10939132928182302130)) = box27704_1_gram21_run0 := by decide +kernel

private theorem box27704_1_gram21_run : box27704_1_gram19_right.bind (run row27704Orientation.signs 5 0x10939132928182302130) = box27704_1_gram21_run0 :=
  box27704_1_gram21_run0_eq

def box27704_1_gram21 : Tree 12 := .close 5 0x10939132928182302130
private theorem box27704_1_gram21_checked : box27704_1_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box27704_1_gram21_run (by decide +kernel)

def box27704_1_gram19 : Tree 12 := .split 6 0xa4909140b083a08390839180 2 3 (48263179606939) box27704_1_gram20 box27704_1_gram21
private theorem box27704_1_gram19_checked : box27704_1_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box27704_1_gram19_run box27704_1_gram19_left_eq box27704_1_gram19_right_eq box27704_1_gram20_checked box27704_1_gram21_checked

def box27704_1_gram15 : Tree 12 := .split 2 0x52b6b263 0 8 (158265958901298) box27704_1_gram16 box27704_1_gram19
private theorem box27704_1_gram15_checked : box27704_1_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box27704_1_gram15_run box27704_1_gram15_left_eq box27704_1_gram15_right_eq box27704_1_gram16_checked box27704_1_gram19_checked

private def box27704_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram14_right.bind (run row27704Orientation.signs 32 0x208682a5a27452b3b2838563a472a281428142318621a490a290438082302130321052a8a1b582b3a08390838563ba92b982a182a082b1328132803286212130321061b582b3b283a2839283b132b28121303210523182302130))).map Grid.toRows)
private def box27704_1_gram22_run0 : Option (Grid 12) := box27704_1_gram22_run0Rows.map Grid.ofRows
private theorem box27704_1_gram22_run0_eq : (box27704_1_gram14_right.bind (run row27704Orientation.signs 32 0x208682a5a27452b3b2838563a472a281428142318621a490a290438082302130321052a8a1b582b3a08390838563ba92b982a182a082b1328132803286212130321061b582b3b283a2839283b132b28121303210523182302130)) = box27704_1_gram22_run0 := by decide +kernel

private def box27704_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_1_gram22_run0.bind (run row27704Orientation.signs 13 0x208682a5a27452b3b2838563a472a281428142318621a490a290))).map Grid.toRows)
private def box27704_1_gram22_run32 : Option (Grid 12) := box27704_1_gram22_run32Rows.map Grid.ofRows
private theorem box27704_1_gram22_run32_eq : (box27704_1_gram22_run0.bind (run row27704Orientation.signs 13 0x208682a5a27452b3b2838563a472a281428142318621a490a290)) = box27704_1_gram22_run32 := by decide +kernel

private theorem box27704_1_gram22_run : box27704_1_gram14_right.bind (run row27704Orientation.signs 45 0x208682a5a27452b3b2838563a472a281428142318621a490a290438082302130321052a8a1b582b3a08390838563ba92b982a182a082b1328132803286212130321061b582b3b283a2839283b132b28121303210523182302130) = box27704_1_gram22_run32 :=
  run_from_eq row27704Orientation.signs 32 13 0x208682a5a27452b3b2838563a472a281428142318621a490a290438082302130321052a8a1b582b3a08390838563ba92b982a182a082b1328132803286212130321061b582b3b283a2839283b132b28121303210523182302130 box27704_1_gram22_run0_eq (box27704_1_gram22_run32_eq)

def box27704_1_gram22 : Tree 12 := .close 45 0x208682a5a27452b3b2838563a472a281428142318621a490a290438082302130321052a8a1b582b3a08390838563ba92b982a182a082b1328132803286212130321061b582b3b283a2839283b132b28121303210523182302130
private theorem box27704_1_gram22_checked : box27704_1_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box27704_1_gram22_run (by decide +kernel)

def box27704_1_gram14 : Tree 12 := .split 0 0x0 2 3 (81845624984238) box27704_1_gram15 box27704_1_gram22
private theorem box27704_1_gram14_checked : box27704_1_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27704_1_gram14_run box27704_1_gram14_left_eq box27704_1_gram14_right_eq box27704_1_gram15_checked box27704_1_gram22_checked

def box27704_1_gram0 : Tree 12 := .split 6 0x321021303210213086b365b3 0 8 (112005162850217) box27704_1_gram1 box27704_1_gram14
private theorem box27704_1_gram0_checked : box27704_1_gram0.checkToFrom row27704Orientation.signs (fun _ => false) box27704_1_start = true :=
  Tree.checkToFrom_split_eq box27704_1_gram0_run box27704_1_gram0_left_eq box27704_1_gram0_right_eq box27704_1_gram1_checked box27704_1_gram14_checked

def box27704_1 : CoherenceTree 12 := .box box27704_1_gram0

theorem box27704_1_checked : box27704_1.withAngles row27704Pattern row27704Orientation.signs row27704Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27704Pattern) (s := row27704Orientation.signs) (cuts := row27704Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27704_1_gram0)
    box27704_1_start_eq box27704_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
