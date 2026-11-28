module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28797Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28797Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28797 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28797_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28797Pattern row28797Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box28797_2_start : Option (Grid 12) := box28797_2_startRows.map Grid.ofRows
private theorem box28797_2_start_eq : (some (angleStart row28797Pattern row28797Cuts (206743370393976, 207482242207841))) = box28797_2_start := by decide +kernel

private def box28797_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_2_start.bind (run row28797Orientation.signs 30 0x423121903210a1549273954380435481928132812190923052103210a49784939273b853914350435481428132812190947092702170924071407130))).map Grid.toRows)
private def box28797_2_gram0_run0 : Option (Grid 12) := box28797_2_gram0_run0Rows.map Grid.ofRows
private theorem box28797_2_gram0_run0_eq : (box28797_2_start.bind (run row28797Orientation.signs 30 0x423121903210a1549273954380435481928132812190923052103210a49784939273b853914350435481428132812190947092702170924071407130)) = box28797_2_gram0_run0 := by decide +kernel

private theorem box28797_2_gram0_run : box28797_2_start.bind (run row28797Orientation.signs 30 0x423121903210a1549273954380435481928132812190923052103210a49784939273b853914350435481428132812190947092702170924071407130) = box28797_2_gram0_run0 :=
  box28797_2_gram0_run0_eq

private def box28797_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_2_gram0_run0 0 0 2 4 (-93190700670968) false).map Grid.toRows)
private def box28797_2_gram0_left : Option (Grid 12) := box28797_2_gram0_leftRows.map Grid.ofRows
private theorem box28797_2_gram0_left_eq : splitChild? row28797Orientation.signs box28797_2_gram0_run0 0 0 2 4 (-93190700670968) false = box28797_2_gram0_left := by decide +kernel

private def box28797_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_2_gram0_run0 0 0 2 4 (-93190700670968) true).map Grid.toRows)
private def box28797_2_gram0_right : Option (Grid 12) := box28797_2_gram0_rightRows.map Grid.ofRows
private theorem box28797_2_gram0_right_eq : splitChild? row28797Orientation.signs box28797_2_gram0_run0 0 0 2 4 (-93190700670968) true = box28797_2_gram0_right := by decide +kernel

private def box28797_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_2_gram0_left.bind (run row28797Orientation.signs 4 0xb8a9ba9161747642))).map Grid.toRows)
private def box28797_2_gram1_run0 : Option (Grid 12) := box28797_2_gram1_run0Rows.map Grid.ofRows
private theorem box28797_2_gram1_run0_eq : (box28797_2_gram0_left.bind (run row28797Orientation.signs 4 0xb8a9ba9161747642)) = box28797_2_gram1_run0 := by decide +kernel

private theorem box28797_2_gram1_run : box28797_2_gram0_left.bind (run row28797Orientation.signs 4 0xb8a9ba9161747642) = box28797_2_gram1_run0 :=
  box28797_2_gram1_run0_eq

private def box28797_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_2_gram1_run0 0 0 2 4 (-116941300968219) false).map Grid.toRows)
private def box28797_2_gram1_left : Option (Grid 12) := box28797_2_gram1_leftRows.map Grid.ofRows
private theorem box28797_2_gram1_left_eq : splitChild? row28797Orientation.signs box28797_2_gram1_run0 0 0 2 4 (-116941300968219) false = box28797_2_gram1_left := by decide +kernel

private def box28797_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28797Orientation.signs box28797_2_gram1_run0 0 0 2 4 (-116941300968219) true).map Grid.toRows)
private def box28797_2_gram1_right : Option (Grid 12) := box28797_2_gram1_rightRows.map Grid.ofRows
private theorem box28797_2_gram1_right_eq : splitChild? row28797Orientation.signs box28797_2_gram1_run0 0 0 2 4 (-116941300968219) true = box28797_2_gram1_right := by decide +kernel

private def box28797_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_2_gram1_left.bind (run row28797Orientation.signs 32 0x61b5b192b291658192819861b2619261962196b5b18565842184617495439143716276424281b8618621842194707140b165658421846174708286727162874276428142548187418421))).map Grid.toRows)
private def box28797_2_gram2_run0 : Option (Grid 12) := box28797_2_gram2_run0Rows.map Grid.ofRows
private theorem box28797_2_gram2_run0_eq : (box28797_2_gram1_left.bind (run row28797Orientation.signs 32 0x61b5b192b291658192819861b2619261962196b5b18565842184617495439143716276424281b8618621842194707140b165658421846174708286727162874276428142548187418421)) = box28797_2_gram2_run0 := by decide +kernel

private def box28797_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_2_gram2_run0.bind (run row28797Orientation.signs 5 0x61b5b192b29165819281))).map Grid.toRows)
private def box28797_2_gram2_run32 : Option (Grid 12) := box28797_2_gram2_run32Rows.map Grid.ofRows
private theorem box28797_2_gram2_run32_eq : (box28797_2_gram2_run0.bind (run row28797Orientation.signs 5 0x61b5b192b29165819281)) = box28797_2_gram2_run32 := by decide +kernel

private theorem box28797_2_gram2_run : box28797_2_gram1_left.bind (run row28797Orientation.signs 37 0x61b5b192b291658192819861b2619261962196b5b18565842184617495439143716276424281b8618621842194707140b165658421846174708286727162874276428142548187418421) = box28797_2_gram2_run32 :=
  run_from_eq row28797Orientation.signs 32 5 0x61b5b192b291658192819861b2619261962196b5b18565842184617495439143716276424281b8618621842194707140b165658421846174708286727162874276428142548187418421 box28797_2_gram2_run0_eq (box28797_2_gram2_run32_eq)

def box28797_2_gram2 : Tree 12 := .close 37 0x61b5b192b291658192819861b2619261962196b5b18565842184617495439143716276424281b8618621842194707140b165658421846174708286727162874276428142548187418421
private theorem box28797_2_gram2_checked : box28797_2_gram2.checkToFrom row28797Orientation.signs (fun _ => false) box28797_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box28797_2_gram2_run (by decide +kernel)

private def box28797_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_2_gram1_right.bind (run row28797Orientation.signs 32 0xb192b152b29192819861b2619261526165b995b696b5b1856174954391436581b86196218621947071402130321065b9b16561749273764270429681658192815281862132402140))).map Grid.toRows)
private def box28797_2_gram3_run0 : Option (Grid 12) := box28797_2_gram3_run0Rows.map Grid.ofRows
private theorem box28797_2_gram3_run0_eq : (box28797_2_gram1_right.bind (run row28797Orientation.signs 32 0xb192b152b29192819861b2619261526165b995b696b5b1856174954391436581b86196218621947071402130321065b9b16561749273764270429681658192815281862132402140)) = box28797_2_gram3_run0 := by decide +kernel

private def box28797_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_2_gram3_run0.bind (run row28797Orientation.signs 4 0xb192b152b2919281))).map Grid.toRows)
private def box28797_2_gram3_run32 : Option (Grid 12) := box28797_2_gram3_run32Rows.map Grid.ofRows
private theorem box28797_2_gram3_run32_eq : (box28797_2_gram3_run0.bind (run row28797Orientation.signs 4 0xb192b152b2919281)) = box28797_2_gram3_run32 := by decide +kernel

private theorem box28797_2_gram3_run : box28797_2_gram1_right.bind (run row28797Orientation.signs 36 0xb192b152b29192819861b2619261526165b995b696b5b1856174954391436581b86196218621947071402130321065b9b16561749273764270429681658192815281862132402140) = box28797_2_gram3_run32 :=
  run_from_eq row28797Orientation.signs 32 4 0xb192b152b29192819861b2619261526165b995b696b5b1856174954391436581b86196218621947071402130321065b9b16561749273764270429681658192815281862132402140 box28797_2_gram3_run0_eq (box28797_2_gram3_run32_eq)

def box28797_2_gram3 : Tree 12 := .close 36 0xb192b152b29192819861b2619261526165b995b696b5b1856174954391436581b86196218621947071402130321065b9b16561749273764270429681658192815281862132402140
private theorem box28797_2_gram3_checked : box28797_2_gram3.checkToFrom row28797Orientation.signs (fun _ => false) box28797_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box28797_2_gram3_run (by decide +kernel)

def box28797_2_gram1 : Tree 12 := .split 4 0xb8a9ba9161747642 2 4 (-116941300968219) box28797_2_gram2 box28797_2_gram3
private theorem box28797_2_gram1_checked : box28797_2_gram1.checkToFrom row28797Orientation.signs (fun _ => false) box28797_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box28797_2_gram1_run box28797_2_gram1_left_eq box28797_2_gram1_right_eq box28797_2_gram2_checked box28797_2_gram3_checked

private def box28797_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28797_2_gram0_right.bind (run row28797Orientation.signs 16 0x3042423121909240324032109083914394728042928132414231982121909240))).map Grid.toRows)
private def box28797_2_gram4_run0 : Option (Grid 12) := box28797_2_gram4_run0Rows.map Grid.ofRows
private theorem box28797_2_gram4_run0_eq : (box28797_2_gram0_right.bind (run row28797Orientation.signs 16 0x3042423121909240324032109083914394728042928132414231982121909240)) = box28797_2_gram4_run0 := by decide +kernel

private theorem box28797_2_gram4_run : box28797_2_gram0_right.bind (run row28797Orientation.signs 16 0x3042423121909240324032109083914394728042928132414231982121909240) = box28797_2_gram4_run0 :=
  box28797_2_gram4_run0_eq

def box28797_2_gram4 : Tree 12 := .close 16 0x3042423121909240324032109083914394728042928132414231982121909240
private theorem box28797_2_gram4_checked : box28797_2_gram4.checkToFrom row28797Orientation.signs (fun _ => false) box28797_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box28797_2_gram4_run (by decide +kernel)

def box28797_2_gram0 : Tree 12 := .split 30 0x423121903210a1549273954380435481928132812190923052103210a49784939273b853914350435481428132812190947092702170924071407130 2 4 (-93190700670968) box28797_2_gram1 box28797_2_gram4
private theorem box28797_2_gram0_checked : box28797_2_gram0.checkToFrom row28797Orientation.signs (fun _ => false) box28797_2_start = true :=
  Tree.checkToFrom_split_eq box28797_2_gram0_run box28797_2_gram0_left_eq box28797_2_gram0_right_eq box28797_2_gram1_checked box28797_2_gram4_checked

def box28797_2 : CoherenceTree 12 := .box box28797_2_gram0

theorem box28797_2_checked : box28797_2.withAngles row28797Pattern row28797Orientation.signs row28797Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28797Pattern) (s := row28797Orientation.signs) (cuts := row28797Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box28797_2_gram0)
    box28797_2_start_eq box28797_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
