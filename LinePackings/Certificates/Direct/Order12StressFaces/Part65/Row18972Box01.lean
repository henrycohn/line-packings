module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18972 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18972_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18972Pattern row18972Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box18972_1_start : Option (Grid 12) := box18972_1_startRows.map Grid.ofRows
private theorem box18972_1_start_eq : (some (angleStart row18972Pattern row18972Cuts (206743370393976, 207482242207841))) = box18972_1_start := by decide +kernel

private def box18972_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_1_start.bind (run row18972Orientation.signs 15 0x2130a39721534251321093a7a39772a5437591b421535471326021303210))).map Grid.toRows)
private def box18972_1_gram0_run0 : Option (Grid 12) := box18972_1_gram0_run0Rows.map Grid.ofRows
private theorem box18972_1_gram0_run0_eq : (box18972_1_start.bind (run row18972Orientation.signs 15 0x2130a39721534251321093a7a39772a5437591b421535471326021303210)) = box18972_1_gram0_run0 := by decide +kernel

private theorem box18972_1_gram0_run : box18972_1_start.bind (run row18972Orientation.signs 15 0x2130a39721534251321093a7a39772a5437591b421535471326021303210) = box18972_1_gram0_run0 :=
  box18972_1_gram0_run0_eq

private def box18972_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_1_gram0_run0 0 0 1 10 (125305422755917) false).map Grid.toRows)
private def box18972_1_gram0_left : Option (Grid 12) := box18972_1_gram0_leftRows.map Grid.ofRows
private theorem box18972_1_gram0_left_eq : splitChild? row18972Orientation.signs box18972_1_gram0_run0 0 0 1 10 (125305422755917) false = box18972_1_gram0_left := by decide +kernel

private def box18972_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_1_gram0_run0 0 0 1 10 (125305422755917) true).map Grid.toRows)
private def box18972_1_gram0_right : Option (Grid 12) := box18972_1_gram0_rightRows.map Grid.ofRows
private theorem box18972_1_gram0_right_eq : splitChild? row18972Orientation.signs box18972_1_gram0_run0 0 0 1 10 (125305422755917) true = box18972_1_gram0_right := by decide +kernel

private def box18972_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_1_gram0_left.bind (run row18972Orientation.signs 32 0x72412130321074a972a9429692a39263a432a4b1427143212130321093a7a3974296b1a5647592a3769392637253a362a15265322130321093a7a397a3622130321093a74231a3212130321021a5a15221303210))).map Grid.toRows)
private def box18972_1_gram1_run0 : Option (Grid 12) := box18972_1_gram1_run0Rows.map Grid.ofRows
private theorem box18972_1_gram1_run0_eq : (box18972_1_gram0_left.bind (run row18972Orientation.signs 32 0x72412130321074a972a9429692a39263a432a4b1427143212130321093a7a3974296b1a5647592a3769392637253a362a15265322130321093a7a397a3622130321093a74231a3212130321021a5a15221303210)) = box18972_1_gram1_run0 := by decide +kernel

private def box18972_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_1_gram1_run0.bind (run row18972Orientation.signs 10 0x72412130321074a972a9429692a39263a432a4b1))).map Grid.toRows)
private def box18972_1_gram1_run32 : Option (Grid 12) := box18972_1_gram1_run32Rows.map Grid.ofRows
private theorem box18972_1_gram1_run32_eq : (box18972_1_gram1_run0.bind (run row18972Orientation.signs 10 0x72412130321074a972a9429692a39263a432a4b1)) = box18972_1_gram1_run32 := by decide +kernel

private theorem box18972_1_gram1_run : box18972_1_gram0_left.bind (run row18972Orientation.signs 42 0x72412130321074a972a9429692a39263a432a4b1427143212130321093a7a3974296b1a5647592a3769392637253a362a15265322130321093a7a397a3622130321093a74231a3212130321021a5a15221303210) = box18972_1_gram1_run32 :=
  run_from_eq row18972Orientation.signs 32 10 0x72412130321074a972a9429692a39263a432a4b1427143212130321093a7a3974296b1a5647592a3769392637253a362a15265322130321093a7a397a3622130321093a74231a3212130321021a5a15221303210 box18972_1_gram1_run0_eq (box18972_1_gram1_run32_eq)

def box18972_1_gram1 : Tree 12 := .close 42 0x72412130321074a972a9429692a39263a432a4b1427143212130321093a7a3974296b1a5647592a3769392637253a362a15265322130321093a7a397a3622130321093a74231a3212130321021a5a15221303210
private theorem box18972_1_gram1_checked : box18972_1_gram1.checkToFrom row18972Orientation.signs (fun _ => false) box18972_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box18972_1_gram1_run (by decide +kernel)

private def box18972_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_1_gram0_right.bind (run row18972Orientation.signs 12 0x213032102153213032102153213032102153a35121303210))).map Grid.toRows)
private def box18972_1_gram2_run0 : Option (Grid 12) := box18972_1_gram2_run0Rows.map Grid.ofRows
private theorem box18972_1_gram2_run0_eq : (box18972_1_gram0_right.bind (run row18972Orientation.signs 12 0x213032102153213032102153213032102153a35121303210)) = box18972_1_gram2_run0 := by decide +kernel

private theorem box18972_1_gram2_run : box18972_1_gram0_right.bind (run row18972Orientation.signs 12 0x213032102153213032102153213032102153a35121303210) = box18972_1_gram2_run0 :=
  box18972_1_gram2_run0_eq

private def box18972_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_1_gram2_run0 0 0 3 10 (-74758704129954) false).map Grid.toRows)
private def box18972_1_gram2_left : Option (Grid 12) := box18972_1_gram2_leftRows.map Grid.ofRows
private theorem box18972_1_gram2_left_eq : splitChild? row18972Orientation.signs box18972_1_gram2_run0 0 0 3 10 (-74758704129954) false = box18972_1_gram2_left := by decide +kernel

private def box18972_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_1_gram2_run0 0 0 3 10 (-74758704129954) true).map Grid.toRows)
private def box18972_1_gram2_right : Option (Grid 12) := box18972_1_gram2_rightRows.map Grid.ofRows
private theorem box18972_1_gram2_right_eq : splitChild? row18972Orientation.signs box18972_1_gram2_run0 0 0 3 10 (-74758704129954) true = box18972_1_gram2_right := by decide +kernel

private def box18972_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_1_gram2_left.bind (run row18972Orientation.signs 27 0x312021a6a165619491a3a693a29392636532a361321093a7a39721a661a5647591b4619491a376936453653293a7b1a565a361a3a132))).map Grid.toRows)
private def box18972_1_gram3_run0 : Option (Grid 12) := box18972_1_gram3_run0Rows.map Grid.ofRows
private theorem box18972_1_gram3_run0_eq : (box18972_1_gram2_left.bind (run row18972Orientation.signs 27 0x312021a6a165619491a3a693a29392636532a361321093a7a39721a661a5647591b4619491a376936453653293a7b1a565a361a3a132)) = box18972_1_gram3_run0 := by decide +kernel

private theorem box18972_1_gram3_run : box18972_1_gram2_left.bind (run row18972Orientation.signs 27 0x312021a6a165619491a3a693a29392636532a361321093a7a39721a661a5647591b4619491a376936453653293a7b1a565a361a3a132) = box18972_1_gram3_run0 :=
  box18972_1_gram3_run0_eq

def box18972_1_gram3 : Tree 12 := .close 27 0x312021a6a165619491a3a693a29392636532a361321093a7a39721a661a5647591b4619491a376936453653293a7b1a565a361a3a132
private theorem box18972_1_gram3_checked : box18972_1_gram3.checkToFrom row18972Orientation.signs (fun _ => false) box18972_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box18972_1_gram3_run (by decide +kernel)

private def box18972_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_1_gram2_right.bind (run row18972Orientation.signs 29 0x43212130321043a993a732a64296a47676956475a36595a392a39263a6326532532121303210937576a395a3956321535321213093a732a665a3))).map Grid.toRows)
private def box18972_1_gram4_run0 : Option (Grid 12) := box18972_1_gram4_run0Rows.map Grid.ofRows
private theorem box18972_1_gram4_run0_eq : (box18972_1_gram2_right.bind (run row18972Orientation.signs 29 0x43212130321043a993a732a64296a47676956475a36595a392a39263a6326532532121303210937576a395a3956321535321213093a732a665a3)) = box18972_1_gram4_run0 := by decide +kernel

private theorem box18972_1_gram4_run : box18972_1_gram2_right.bind (run row18972Orientation.signs 29 0x43212130321043a993a732a64296a47676956475a36595a392a39263a6326532532121303210937576a395a3956321535321213093a732a665a3) = box18972_1_gram4_run0 :=
  box18972_1_gram4_run0_eq

def box18972_1_gram4 : Tree 12 := .close 29 0x43212130321043a993a732a64296a47676956475a36595a392a39263a6326532532121303210937576a395a3956321535321213093a732a665a3
private theorem box18972_1_gram4_checked : box18972_1_gram4.checkToFrom row18972Orientation.signs (fun _ => false) box18972_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box18972_1_gram4_run (by decide +kernel)

def box18972_1_gram2 : Tree 12 := .split 12 0x213032102153213032102153213032102153a35121303210 3 10 (-74758704129954) box18972_1_gram3 box18972_1_gram4
private theorem box18972_1_gram2_checked : box18972_1_gram2.checkToFrom row18972Orientation.signs (fun _ => false) box18972_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box18972_1_gram2_run box18972_1_gram2_left_eq box18972_1_gram2_right_eq box18972_1_gram3_checked box18972_1_gram4_checked

def box18972_1_gram0 : Tree 12 := .split 15 0x2130a39721534251321093a7a39772a5437591b421535471326021303210 1 10 (125305422755917) box18972_1_gram1 box18972_1_gram2
private theorem box18972_1_gram0_checked : box18972_1_gram0.checkToFrom row18972Orientation.signs (fun _ => false) box18972_1_start = true :=
  Tree.checkToFrom_split_eq box18972_1_gram0_run box18972_1_gram0_left_eq box18972_1_gram0_right_eq box18972_1_gram1_checked box18972_1_gram2_checked

def box18972_1 : CoherenceTree 12 := .box box18972_1_gram0

theorem box18972_1_checked : box18972_1.withAngles row18972Pattern row18972Orientation.signs row18972Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18972Pattern) (s := row18972Orientation.signs) (cuts := row18972Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box18972_1_gram0)
    box18972_1_start_eq box18972_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
