module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box13.Bounds

/-! # Gram checks for row 17606 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17606_13_gram1_run : box17606_13_gram0_left.bind (run row17606Orientation.signs 0 0x0) = box17606_13_gram0_left :=
  run_from_zero row17606Orientation.signs 0 box17606_13_gram0_left

private def box17606_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram0_left 0 0 1 5 (120321873988820) false).map Grid.toRows)
private def box17606_13_gram1_left : Option (Grid 12) := box17606_13_gram1_leftRows.map Grid.ofRows
private theorem box17606_13_gram1_left_eq : splitChild? row17606Orientation.signs box17606_13_gram0_left 0 0 1 5 (120321873988820) false = box17606_13_gram1_left := by decide +kernel

private def box17606_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram0_left 0 0 1 5 (120321873988820) true).map Grid.toRows)
private def box17606_13_gram1_right : Option (Grid 12) := box17606_13_gram1_rightRows.map Grid.ofRows
private theorem box17606_13_gram1_right_eq : splitChild? row17606Orientation.signs box17606_13_gram0_left 0 0 1 5 (120321873988820) true = box17606_13_gram1_right := by decide +kernel

private theorem box17606_13_gram2_run : box17606_13_gram1_left.bind (run row17606Orientation.signs 0 0x0) = box17606_13_gram1_left :=
  run_from_zero row17606Orientation.signs 0 box17606_13_gram1_left

private def box17606_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram1_left 0 0 0 5 (76002818065444) false).map Grid.toRows)
private def box17606_13_gram2_left : Option (Grid 12) := box17606_13_gram2_leftRows.map Grid.ofRows
private theorem box17606_13_gram2_left_eq : splitChild? row17606Orientation.signs box17606_13_gram1_left 0 0 0 5 (76002818065444) false = box17606_13_gram2_left := by decide +kernel

private def box17606_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram1_left 0 0 0 5 (76002818065444) true).map Grid.toRows)
private def box17606_13_gram2_right : Option (Grid 12) := box17606_13_gram2_rightRows.map Grid.ofRows
private theorem box17606_13_gram2_right_eq : splitChild? row17606Orientation.signs box17606_13_gram1_left 0 0 0 5 (76002818065444) true = box17606_13_gram2_right := by decide +kernel

private def box17606_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram2_left.bind (run row17606Orientation.signs 14 0x213051203210425321305310321051202130321082b1213032102150))).map Grid.toRows)
private def box17606_13_gram3_run0 : Option (Grid 12) := box17606_13_gram3_run0Rows.map Grid.ofRows
private theorem box17606_13_gram3_run0_eq : (box17606_13_gram2_left.bind (run row17606Orientation.signs 14 0x213051203210425321305310321051202130321082b1213032102150)) = box17606_13_gram3_run0 := by decide +kernel

private theorem box17606_13_gram3_run : box17606_13_gram2_left.bind (run row17606Orientation.signs 14 0x213051203210425321305310321051202130321082b1213032102150) = box17606_13_gram3_run0 :=
  box17606_13_gram3_run0_eq

private def box17606_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram3_run0 0 0 1 5 (70251550488007) false).map Grid.toRows)
private def box17606_13_gram3_left : Option (Grid 12) := box17606_13_gram3_leftRows.map Grid.ofRows
private theorem box17606_13_gram3_left_eq : splitChild? row17606Orientation.signs box17606_13_gram3_run0 0 0 1 5 (70251550488007) false = box17606_13_gram3_left := by decide +kernel

private def box17606_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram3_run0 0 0 1 5 (70251550488007) true).map Grid.toRows)
private def box17606_13_gram3_right : Option (Grid 12) := box17606_13_gram3_rightRows.map Grid.ofRows
private theorem box17606_13_gram3_right_eq : splitChild? row17606Orientation.signs box17606_13_gram3_run0 0 0 1 5 (70251550488007) true = box17606_13_gram3_right := by decide +kernel

private def box17606_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram3_left.bind (run row17606Orientation.signs 11 0x9853985195609150956292659583985385b185215310))).map Grid.toRows)
private def box17606_13_gram4_run0 : Option (Grid 12) := box17606_13_gram4_run0Rows.map Grid.ofRows
private theorem box17606_13_gram4_run0_eq : (box17606_13_gram3_left.bind (run row17606Orientation.signs 11 0x9853985195609150956292659583985385b185215310)) = box17606_13_gram4_run0 := by decide +kernel

private theorem box17606_13_gram4_run : box17606_13_gram3_left.bind (run row17606Orientation.signs 11 0x9853985195609150956292659583985385b185215310) = box17606_13_gram4_run0 :=
  box17606_13_gram4_run0_eq

def box17606_13_gram4 : Tree 12 := .close 11 0x9853985195609150956292659583985385b185215310
private theorem box17606_13_gram4_checked : box17606_13_gram4.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box17606_13_gram4_run (by decide +kernel)

private def box17606_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram3_right.bind (run row17606Orientation.signs 25 0x50969586869395839853865395436352605285b185215321432150219460213053203210b154425342514051402121505310))).map Grid.toRows)
private def box17606_13_gram5_run0 : Option (Grid 12) := box17606_13_gram5_run0Rows.map Grid.ofRows
private theorem box17606_13_gram5_run0_eq : (box17606_13_gram3_right.bind (run row17606Orientation.signs 25 0x50969586869395839853865395436352605285b185215321432150219460213053203210b154425342514051402121505310)) = box17606_13_gram5_run0 := by decide +kernel

private theorem box17606_13_gram5_run : box17606_13_gram3_right.bind (run row17606Orientation.signs 25 0x50969586869395839853865395436352605285b185215321432150219460213053203210b154425342514051402121505310) = box17606_13_gram5_run0 :=
  box17606_13_gram5_run0_eq

def box17606_13_gram5 : Tree 12 := .close 25 0x50969586869395839853865395436352605285b185215321432150219460213053203210b154425342514051402121505310
private theorem box17606_13_gram5_checked : box17606_13_gram5.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram3_right = true :=
  Tree.checkToFrom_close_eq box17606_13_gram5_run (by decide +kernel)

def box17606_13_gram3 : Tree 12 := .split 14 0x213051203210425321305310321051202130321082b1213032102150 1 5 (70251550488007) box17606_13_gram4 box17606_13_gram5
private theorem box17606_13_gram3_checked : box17606_13_gram3.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box17606_13_gram3_run box17606_13_gram3_left_eq box17606_13_gram3_right_eq box17606_13_gram4_checked box17606_13_gram5_checked

private def box17606_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram2_right.bind (run row17606Orientation.signs 2 0x40316052))).map Grid.toRows)
private def box17606_13_gram6_run0 : Option (Grid 12) := box17606_13_gram6_run0Rows.map Grid.ofRows
private theorem box17606_13_gram6_run0_eq : (box17606_13_gram2_right.bind (run row17606Orientation.signs 2 0x40316052)) = box17606_13_gram6_run0 := by decide +kernel

private theorem box17606_13_gram6_run : box17606_13_gram2_right.bind (run row17606Orientation.signs 2 0x40316052) = box17606_13_gram6_run0 :=
  box17606_13_gram6_run0_eq

private def box17606_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram6_run0 0 0 1 5 (76002818065444) false).map Grid.toRows)
private def box17606_13_gram6_left : Option (Grid 12) := box17606_13_gram6_leftRows.map Grid.ofRows
private theorem box17606_13_gram6_left_eq : splitChild? row17606Orientation.signs box17606_13_gram6_run0 0 0 1 5 (76002818065444) false = box17606_13_gram6_left := by decide +kernel

private def box17606_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram6_run0 0 0 1 5 (76002818065444) true).map Grid.toRows)
private def box17606_13_gram6_right : Option (Grid 12) := box17606_13_gram6_rightRows.map Grid.ofRows
private theorem box17606_13_gram6_right_eq : splitChild? row17606Orientation.signs box17606_13_gram6_run0 0 0 1 5 (76002818065444) true = box17606_13_gram6_right := by decide +kernel

private def box17606_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram6_left.bind (run row17606Orientation.signs 32 0x90659583605285b19051534150414031852153909560915021505140431085939043605282b15341504140319560946021509540531043104031946043104051))).map Grid.toRows)
private def box17606_13_gram7_run0 : Option (Grid 12) := box17606_13_gram7_run0Rows.map Grid.ofRows
private theorem box17606_13_gram7_run0_eq : (box17606_13_gram6_left.bind (run row17606Orientation.signs 32 0x90659583605285b19051534150414031852153909560915021505140431085939043605282b15341504140319560946021509540531043104031946043104051)) = box17606_13_gram7_run0 := by decide +kernel

private theorem box17606_13_gram7_run : box17606_13_gram6_left.bind (run row17606Orientation.signs 32 0x90659583605285b19051534150414031852153909560915021505140431085939043605282b15341504140319560946021509540531043104031946043104051) = box17606_13_gram7_run0 :=
  box17606_13_gram7_run0_eq

def box17606_13_gram7 : Tree 12 := .close 32 0x90659583605285b19051534150414031852153909560915021505140431085939043605282b15341504140319560946021509540531043104031946043104051
private theorem box17606_13_gram7_checked : box17606_13_gram7.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box17606_13_gram7_run (by decide +kernel)

private def box17606_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram6_right.bind (run row17606Orientation.signs 4 0x82b121303210b154))).map Grid.toRows)
private def box17606_13_gram8_run0 : Option (Grid 12) := box17606_13_gram8_run0Rows.map Grid.ofRows
private theorem box17606_13_gram8_run0_eq : (box17606_13_gram6_right.bind (run row17606Orientation.signs 4 0x82b121303210b154)) = box17606_13_gram8_run0 := by decide +kernel

private theorem box17606_13_gram8_run : box17606_13_gram6_right.bind (run row17606Orientation.signs 4 0x82b121303210b154) = box17606_13_gram8_run0 :=
  box17606_13_gram8_run0_eq

private def box17606_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram8_run0 0 0 0 5 (98162346027132) false).map Grid.toRows)
private def box17606_13_gram8_left : Option (Grid 12) := box17606_13_gram8_leftRows.map Grid.ofRows
private theorem box17606_13_gram8_left_eq : splitChild? row17606Orientation.signs box17606_13_gram8_run0 0 0 0 5 (98162346027132) false = box17606_13_gram8_left := by decide +kernel

private def box17606_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram8_run0 0 0 0 5 (98162346027132) true).map Grid.toRows)
private def box17606_13_gram8_right : Option (Grid 12) := box17606_13_gram8_rightRows.map Grid.ofRows
private theorem box17606_13_gram8_right_eq : splitChild? row17606Orientation.signs box17606_13_gram8_run0 0 0 0 5 (98162346027132) true = box17606_13_gram8_right := by decide +kernel

private def box17606_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram8_left.bind (run row17606Orientation.signs 11 0x90859853803285b18521956021303210605221505310))).map Grid.toRows)
private def box17606_13_gram9_run0 : Option (Grid 12) := box17606_13_gram9_run0Rows.map Grid.ofRows
private theorem box17606_13_gram9_run0_eq : (box17606_13_gram8_left.bind (run row17606Orientation.signs 11 0x90859853803285b18521956021303210605221505310)) = box17606_13_gram9_run0 := by decide +kernel

private theorem box17606_13_gram9_run : box17606_13_gram8_left.bind (run row17606Orientation.signs 11 0x90859853803285b18521956021303210605221505310) = box17606_13_gram9_run0 :=
  box17606_13_gram9_run0_eq

def box17606_13_gram9 : Tree 12 := .close 11 0x90859853803285b18521956021303210605221505310
private theorem box17606_13_gram9_checked : box17606_13_gram9.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box17606_13_gram9_run (by decide +kernel)

private def box17606_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram8_right.bind (run row17606Orientation.signs 18 0x854151b8519884b5819591859853859095609853956280519260605285b1852121505310))).map Grid.toRows)
private def box17606_13_gram10_run0 : Option (Grid 12) := box17606_13_gram10_run0Rows.map Grid.ofRows
private theorem box17606_13_gram10_run0_eq : (box17606_13_gram8_right.bind (run row17606Orientation.signs 18 0x854151b8519884b5819591859853859095609853956280519260605285b1852121505310)) = box17606_13_gram10_run0 := by decide +kernel

private theorem box17606_13_gram10_run : box17606_13_gram8_right.bind (run row17606Orientation.signs 18 0x854151b8519884b5819591859853859095609853956280519260605285b1852121505310) = box17606_13_gram10_run0 :=
  box17606_13_gram10_run0_eq

def box17606_13_gram10 : Tree 12 := .close 18 0x854151b8519884b5819591859853859095609853956280519260605285b1852121505310
private theorem box17606_13_gram10_checked : box17606_13_gram10.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box17606_13_gram10_run (by decide +kernel)

def box17606_13_gram8 : Tree 12 := .split 4 0x82b121303210b154 0 5 (98162346027132) box17606_13_gram9 box17606_13_gram10
private theorem box17606_13_gram8_checked : box17606_13_gram8.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box17606_13_gram8_run box17606_13_gram8_left_eq box17606_13_gram8_right_eq box17606_13_gram9_checked box17606_13_gram10_checked

def box17606_13_gram6 : Tree 12 := .split 2 0x40316052 1 5 (76002818065444) box17606_13_gram7 box17606_13_gram8
private theorem box17606_13_gram6_checked : box17606_13_gram6.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box17606_13_gram6_run box17606_13_gram6_left_eq box17606_13_gram6_right_eq box17606_13_gram7_checked box17606_13_gram8_checked

def box17606_13_gram2 : Tree 12 := .split 0 0x0 0 5 (76002818065444) box17606_13_gram3 box17606_13_gram6
private theorem box17606_13_gram2_checked : box17606_13_gram2.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box17606_13_gram2_run box17606_13_gram2_left_eq box17606_13_gram2_right_eq box17606_13_gram3_checked box17606_13_gram6_checked

private def box17606_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram1_right.bind (run row17606Orientation.signs 10 0x21303210b1542130512032102130321021502130))).map Grid.toRows)
private def box17606_13_gram11_run0 : Option (Grid 12) := box17606_13_gram11_run0Rows.map Grid.ofRows
private theorem box17606_13_gram11_run0_eq : (box17606_13_gram1_right.bind (run row17606Orientation.signs 10 0x21303210b1542130512032102130321021502130)) = box17606_13_gram11_run0 := by decide +kernel

private theorem box17606_13_gram11_run : box17606_13_gram1_right.bind (run row17606Orientation.signs 10 0x21303210b1542130512032102130321021502130) = box17606_13_gram11_run0 :=
  box17606_13_gram11_run0_eq

private def box17606_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram11_run0 0 0 0 5 (84236147875275) false).map Grid.toRows)
private def box17606_13_gram11_left : Option (Grid 12) := box17606_13_gram11_leftRows.map Grid.ofRows
private theorem box17606_13_gram11_left_eq : splitChild? row17606Orientation.signs box17606_13_gram11_run0 0 0 0 5 (84236147875275) false = box17606_13_gram11_left := by decide +kernel

private def box17606_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram11_run0 0 0 0 5 (84236147875275) true).map Grid.toRows)
private def box17606_13_gram11_right : Option (Grid 12) := box17606_13_gram11_rightRows.map Grid.ofRows
private theorem box17606_13_gram11_right_eq : splitChild? row17606Orientation.signs box17606_13_gram11_run0 0 0 0 5 (84236147875275) true = box17606_13_gram11_right := by decide +kernel

private def box17606_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram11_left.bind (run row17606Orientation.signs 14 0xb054b08380727052b34282b142514051b32150212150213051203210))).map Grid.toRows)
private def box17606_13_gram12_run0 : Option (Grid 12) := box17606_13_gram12_run0Rows.map Grid.ofRows
private theorem box17606_13_gram12_run0_eq : (box17606_13_gram11_left.bind (run row17606Orientation.signs 14 0xb054b08380727052b34282b142514051b32150212150213051203210)) = box17606_13_gram12_run0 := by decide +kernel

private theorem box17606_13_gram12_run : box17606_13_gram11_left.bind (run row17606Orientation.signs 14 0xb054b08380727052b34282b142514051b32150212150213051203210) = box17606_13_gram12_run0 :=
  box17606_13_gram12_run0_eq

def box17606_13_gram12 : Tree 12 := .close 14 0xb054b08380727052b34282b142514051b32150212150213051203210
private theorem box17606_13_gram12_checked : box17606_13_gram12.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box17606_13_gram12_run (by decide +kernel)

private def box17606_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram11_right.bind (run row17606Orientation.signs 13 0x512095609540213053203210946021303210605282b140512150))).map Grid.toRows)
private def box17606_13_gram13_run0 : Option (Grid 12) := box17606_13_gram13_run0Rows.map Grid.ofRows
private theorem box17606_13_gram13_run0_eq : (box17606_13_gram11_right.bind (run row17606Orientation.signs 13 0x512095609540213053203210946021303210605282b140512150)) = box17606_13_gram13_run0 := by decide +kernel

private theorem box17606_13_gram13_run : box17606_13_gram11_right.bind (run row17606Orientation.signs 13 0x512095609540213053203210946021303210605282b140512150) = box17606_13_gram13_run0 :=
  box17606_13_gram13_run0_eq

private def box17606_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram13_run0 0 0 1 5 (143936878570951) false).map Grid.toRows)
private def box17606_13_gram13_left : Option (Grid 12) := box17606_13_gram13_leftRows.map Grid.ofRows
private theorem box17606_13_gram13_left_eq : splitChild? row17606Orientation.signs box17606_13_gram13_run0 0 0 1 5 (143936878570951) false = box17606_13_gram13_left := by decide +kernel

private def box17606_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_13_gram13_run0 0 0 1 5 (143936878570951) true).map Grid.toRows)
private def box17606_13_gram13_right : Option (Grid 12) := box17606_13_gram13_rightRows.map Grid.ofRows
private theorem box17606_13_gram13_right_eq : splitChild? row17606Orientation.signs box17606_13_gram13_run0 0 0 1 5 (143936878570951) true = box17606_13_gram13_right := by decide +kernel

private def box17606_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram13_left.bind (run row17606Orientation.signs 8 0x81b585908095b154985385b185215310))).map Grid.toRows)
private def box17606_13_gram14_run0 : Option (Grid 12) := box17606_13_gram14_run0Rows.map Grid.ofRows
private theorem box17606_13_gram14_run0_eq : (box17606_13_gram13_left.bind (run row17606Orientation.signs 8 0x81b585908095b154985385b185215310)) = box17606_13_gram14_run0 := by decide +kernel

private theorem box17606_13_gram14_run : box17606_13_gram13_left.bind (run row17606Orientation.signs 8 0x81b585908095b154985385b185215310) = box17606_13_gram14_run0 :=
  box17606_13_gram14_run0_eq

def box17606_13_gram14 : Tree 12 := .close 8 0x81b585908095b154985385b185215310
private theorem box17606_13_gram14_checked : box17606_13_gram14.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box17606_13_gram14_run (by decide +kernel)

private def box17606_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_13_gram13_right.bind (run row17606Orientation.signs 19 0x21b882a7a8959853a543a24385b1425153214321213053203210a395b1544251852121505310))).map Grid.toRows)
private def box17606_13_gram15_run0 : Option (Grid 12) := box17606_13_gram15_run0Rows.map Grid.ofRows
private theorem box17606_13_gram15_run0_eq : (box17606_13_gram13_right.bind (run row17606Orientation.signs 19 0x21b882a7a8959853a543a24385b1425153214321213053203210a395b1544251852121505310)) = box17606_13_gram15_run0 := by decide +kernel

private theorem box17606_13_gram15_run : box17606_13_gram13_right.bind (run row17606Orientation.signs 19 0x21b882a7a8959853a543a24385b1425153214321213053203210a395b1544251852121505310) = box17606_13_gram15_run0 :=
  box17606_13_gram15_run0_eq

def box17606_13_gram15 : Tree 12 := .close 19 0x21b882a7a8959853a543a24385b1425153214321213053203210a395b1544251852121505310
private theorem box17606_13_gram15_checked : box17606_13_gram15.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box17606_13_gram15_run (by decide +kernel)

def box17606_13_gram13 : Tree 12 := .split 13 0x512095609540213053203210946021303210605282b140512150 1 5 (143936878570951) box17606_13_gram14 box17606_13_gram15
private theorem box17606_13_gram13_checked : box17606_13_gram13.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box17606_13_gram13_run box17606_13_gram13_left_eq box17606_13_gram13_right_eq box17606_13_gram14_checked box17606_13_gram15_checked

def box17606_13_gram11 : Tree 12 := .split 10 0x21303210b1542130512032102130321021502130 0 5 (84236147875275) box17606_13_gram12 box17606_13_gram13
private theorem box17606_13_gram11_checked : box17606_13_gram11.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box17606_13_gram11_run box17606_13_gram11_left_eq box17606_13_gram11_right_eq box17606_13_gram12_checked box17606_13_gram13_checked

def box17606_13_gram1 : Tree 12 := .split 0 0x0 1 5 (120321873988820) box17606_13_gram2 box17606_13_gram11
theorem box17606_13_gram1_checked : box17606_13_gram1.checkToFrom row17606Orientation.signs (fun _ => false) box17606_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box17606_13_gram1_run box17606_13_gram1_left_eq box17606_13_gram1_right_eq box17606_13_gram2_checked box17606_13_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
