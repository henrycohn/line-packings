module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9445 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9445_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9445Pattern row9445Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box9445_1_start : Option (Grid 12) := box9445_1_startRows.map Grid.ofRows
private theorem box9445_1_start_eq : (some (angleStart row9445Pattern row9445Cuts (205265626766245, 206743370393976))) = box9445_1_start := by decide +kernel

private def box9445_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_1_start.bind (run row9445Orientation.signs 7 0x4031326085ba9674908343616031))).map Grid.toRows)
private def box9445_1_gram0_run0 : Option (Grid 12) := box9445_1_gram0_run0Rows.map Grid.ofRows
private theorem box9445_1_gram0_run0_eq : (box9445_1_start.bind (run row9445Orientation.signs 7 0x4031326085ba9674908343616031)) = box9445_1_gram0_run0 := by decide +kernel

private theorem box9445_1_gram0_run : box9445_1_start.bind (run row9445Orientation.signs 7 0x4031326085ba9674908343616031) = box9445_1_gram0_run0 :=
  box9445_1_gram0_run0_eq

private def box9445_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_1_gram0_run0 0 0 6 9 (-124930100096451) false).map Grid.toRows)
private def box9445_1_gram0_left : Option (Grid 12) := box9445_1_gram0_leftRows.map Grid.ofRows
private theorem box9445_1_gram0_left_eq : splitChild? row9445Orientation.signs box9445_1_gram0_run0 0 0 6 9 (-124930100096451) false = box9445_1_gram0_left := by decide +kernel

private def box9445_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_1_gram0_run0 0 0 6 9 (-124930100096451) true).map Grid.toRows)
private def box9445_1_gram0_right : Option (Grid 12) := box9445_1_gram0_rightRows.map Grid.ofRows
private theorem box9445_1_gram0_right_eq : splitChild? row9445Orientation.signs box9445_1_gram0_run0 0 0 6 9 (-124930100096451) true = box9445_1_gram0_right := by decide +kernel

private def box9445_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_1_gram0_left.bind (run row9445Orientation.signs 4 0x97b676b996b776b9))).map Grid.toRows)
private def box9445_1_gram1_run0 : Option (Grid 12) := box9445_1_gram1_run0Rows.map Grid.ofRows
private theorem box9445_1_gram1_run0_eq : (box9445_1_gram0_left.bind (run row9445Orientation.signs 4 0x97b676b996b776b9)) = box9445_1_gram1_run0 := by decide +kernel

private theorem box9445_1_gram1_run : box9445_1_gram0_left.bind (run row9445Orientation.signs 4 0x97b676b996b776b9) = box9445_1_gram1_run0 :=
  box9445_1_gram1_run0_eq

def box9445_1_gram1 : Tree 12 := .close 4 0x97b676b996b776b9
private theorem box9445_1_gram1_checked : box9445_1_gram1.checkToFrom row9445Orientation.signs (fun _ => false) box9445_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box9445_1_gram1_run (by decide +kernel)

private def box9445_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_1_gram0_right.bind (run row9445Orientation.signs 8 0x40314310403143104031431040314310))).map Grid.toRows)
private def box9445_1_gram2_run0 : Option (Grid 12) := box9445_1_gram2_run0Rows.map Grid.ofRows
private theorem box9445_1_gram2_run0_eq : (box9445_1_gram0_right.bind (run row9445Orientation.signs 8 0x40314310403143104031431040314310)) = box9445_1_gram2_run0 := by decide +kernel

private theorem box9445_1_gram2_run : box9445_1_gram0_right.bind (run row9445Orientation.signs 8 0x40314310403143104031431040314310) = box9445_1_gram2_run0 :=
  box9445_1_gram2_run0_eq

private def box9445_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_1_gram2_run0 0 0 6 9 (-84023464947689) false).map Grid.toRows)
private def box9445_1_gram2_left : Option (Grid 12) := box9445_1_gram2_leftRows.map Grid.ofRows
private theorem box9445_1_gram2_left_eq : splitChild? row9445Orientation.signs box9445_1_gram2_run0 0 0 6 9 (-84023464947689) false = box9445_1_gram2_left := by decide +kernel

private def box9445_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_1_gram2_run0 0 0 6 9 (-84023464947689) true).map Grid.toRows)
private def box9445_1_gram2_right : Option (Grid 12) := box9445_1_gram2_rightRows.map Grid.ofRows
private theorem box9445_1_gram2_right_eq : splitChild? row9445Orientation.signs box9445_1_gram2_run0 0 0 6 9 (-84023464947689) true = box9445_1_gram2_right := by decide +kernel

private def box9445_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_1_gram2_left.bind (run row9445Orientation.signs 32 0x329893b782a772b68296b376b2a592a5a295a27492634263726132616321213032106174716321636132326121303210b598b3986174716321633240213043103210639893b7b3764376217672a4a27461747263716340313240213085bab598b398639893b7b376437687b976b9a9b8b39863989864))).map Grid.toRows)
private def box9445_1_gram3_run0 : Option (Grid 12) := box9445_1_gram3_run0Rows.map Grid.ofRows
private theorem box9445_1_gram3_run0_eq : (box9445_1_gram2_left.bind (run row9445Orientation.signs 32 0x329893b782a772b68296b376b2a592a5a295a27492634263726132616321213032106174716321636132326121303210b598b3986174716321633240213043103210639893b7b3764376217672a4a27461747263716340313240213085bab598b398639893b7b376437687b976b9a9b8b39863989864)) = box9445_1_gram3_run0 := by decide +kernel

private def box9445_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_1_gram3_run0.bind (run row9445Orientation.signs 27 0x329893b782a772b68296b376b2a592a5a295a27492634263726132616321213032106174716321636132326121303210b598b3986174))).map Grid.toRows)
private def box9445_1_gram3_run32 : Option (Grid 12) := box9445_1_gram3_run32Rows.map Grid.ofRows
private theorem box9445_1_gram3_run32_eq : (box9445_1_gram3_run0.bind (run row9445Orientation.signs 27 0x329893b782a772b68296b376b2a592a5a295a27492634263726132616321213032106174716321636132326121303210b598b3986174)) = box9445_1_gram3_run32 := by decide +kernel

private theorem box9445_1_gram3_run : box9445_1_gram2_left.bind (run row9445Orientation.signs 59 0x329893b782a772b68296b376b2a592a5a295a27492634263726132616321213032106174716321636132326121303210b598b3986174716321633240213043103210639893b7b3764376217672a4a27461747263716340313240213085bab598b398639893b7b376437687b976b9a9b8b39863989864) = box9445_1_gram3_run32 :=
  run_from_eq row9445Orientation.signs 32 27 0x329893b782a772b68296b376b2a592a5a295a27492634263726132616321213032106174716321636132326121303210b598b3986174716321633240213043103210639893b7b3764376217672a4a27461747263716340313240213085bab598b398639893b7b376437687b976b9a9b8b39863989864 box9445_1_gram3_run0_eq (box9445_1_gram3_run32_eq)

def box9445_1_gram3 : Tree 12 := .close 59 0x329893b782a772b68296b376b2a592a5a295a27492634263726132616321213032106174716321636132326121303210b598b3986174716321633240213043103210639893b7b3764376217672a4a27461747263716340313240213085bab598b398639893b7b376437687b976b9a9b8b39863989864
private theorem box9445_1_gram3_checked : box9445_1_gram3.checkToFrom row9445Orientation.signs (fun _ => false) box9445_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box9445_1_gram3_run (by decide +kernel)

private def box9445_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_1_gram2_right.bind (run row9445Orientation.signs 32 0x764374926392937243727241432142802130321072a887968296809692a5a2959085a274926371632163506260327261824021303210a9b865986398609893b7b896908572a4a2749864876472637163216350624031324021304310b3986398509893b7b37643769674904160314031324074b96598b3986398b4964376769498649164))).map Grid.toRows)
private def box9445_1_gram4_run0 : Option (Grid 12) := box9445_1_gram4_run0Rows.map Grid.ofRows
private theorem box9445_1_gram4_run0_eq : (box9445_1_gram2_right.bind (run row9445Orientation.signs 32 0x764374926392937243727241432142802130321072a887968296809692a5a2959085a274926371632163506260327261824021303210a9b865986398609893b7b896908572a4a2749864876472637163216350624031324021304310b3986398509893b7b37643769674904160314031324074b96598b3986398b4964376769498649164)) = box9445_1_gram4_run0 := by decide +kernel

private def box9445_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_1_gram4_run0.bind (run row9445Orientation.signs 32 0x764374926392937243727241432142802130321072a887968296809692a5a2959085a274926371632163506260327261824021303210a9b865986398609893b7b8969085))).map Grid.toRows)
private def box9445_1_gram4_run32 : Option (Grid 12) := box9445_1_gram4_run32Rows.map Grid.ofRows
private theorem box9445_1_gram4_run32_eq : (box9445_1_gram4_run0.bind (run row9445Orientation.signs 32 0x764374926392937243727241432142802130321072a887968296809692a5a2959085a274926371632163506260327261824021303210a9b865986398609893b7b8969085)) = box9445_1_gram4_run32 := by decide +kernel

private def box9445_1_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_1_gram4_run32.bind (run row9445Orientation.signs 2 0x76437492))).map Grid.toRows)
private def box9445_1_gram4_run64 : Option (Grid 12) := box9445_1_gram4_run64Rows.map Grid.ofRows
private theorem box9445_1_gram4_run64_eq : (box9445_1_gram4_run32.bind (run row9445Orientation.signs 2 0x76437492)) = box9445_1_gram4_run64 := by decide +kernel

private theorem box9445_1_gram4_run : box9445_1_gram2_right.bind (run row9445Orientation.signs 66 0x764374926392937243727241432142802130321072a887968296809692a5a2959085a274926371632163506260327261824021303210a9b865986398609893b7b896908572a4a2749864876472637163216350624031324021304310b3986398509893b7b37643769674904160314031324074b96598b3986398b4964376769498649164) = box9445_1_gram4_run64 :=
  run_from_eq row9445Orientation.signs 32 34 0x764374926392937243727241432142802130321072a887968296809692a5a2959085a274926371632163506260327261824021303210a9b865986398609893b7b896908572a4a2749864876472637163216350624031324021304310b3986398509893b7b37643769674904160314031324074b96598b3986398b4964376769498649164 box9445_1_gram4_run0_eq (run_from_eq row9445Orientation.signs 32 2 0x764374926392937243727241432142802130321072a887968296809692a5a2959085a274926371632163506260327261824021303210a9b865986398609893b7b8969085 box9445_1_gram4_run32_eq (box9445_1_gram4_run64_eq))

def box9445_1_gram4 : Tree 12 := .close 66 0x764374926392937243727241432142802130321072a887968296809692a5a2959085a274926371632163506260327261824021303210a9b865986398609893b7b896908572a4a2749864876472637163216350624031324021304310b3986398509893b7b37643769674904160314031324074b96598b3986398b4964376769498649164
private theorem box9445_1_gram4_checked : box9445_1_gram4.checkToFrom row9445Orientation.signs (fun _ => false) box9445_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box9445_1_gram4_run (by decide +kernel)

def box9445_1_gram2 : Tree 12 := .split 8 0x40314310403143104031431040314310 6 9 (-84023464947689) box9445_1_gram3 box9445_1_gram4
private theorem box9445_1_gram2_checked : box9445_1_gram2.checkToFrom row9445Orientation.signs (fun _ => false) box9445_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box9445_1_gram2_run box9445_1_gram2_left_eq box9445_1_gram2_right_eq box9445_1_gram3_checked box9445_1_gram4_checked

def box9445_1_gram0 : Tree 12 := .split 7 0x4031326085ba9674908343616031 6 9 (-124930100096451) box9445_1_gram1 box9445_1_gram2
private theorem box9445_1_gram0_checked : box9445_1_gram0.checkToFrom row9445Orientation.signs (fun _ => false) box9445_1_start = true :=
  Tree.checkToFrom_split_eq box9445_1_gram0_run box9445_1_gram0_left_eq box9445_1_gram0_right_eq box9445_1_gram1_checked box9445_1_gram2_checked

def box9445_1 : CoherenceTree 12 := .box box9445_1_gram0

theorem box9445_1_checked : box9445_1.withAngles row9445Pattern row9445Orientation.signs row9445Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9445Pattern) (s := row9445Orientation.signs) (cuts := row9445Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box9445_1_gram0)
    box9445_1_start_eq box9445_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
