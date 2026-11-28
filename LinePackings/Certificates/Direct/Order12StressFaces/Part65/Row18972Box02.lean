module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18972Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18972 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18972_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18972Pattern row18972Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box18972_2_start : Option (Grid 12) := box18972_2_startRows.map Grid.ofRows
private theorem box18972_2_start_eq : (some (angleStart row18972Pattern row18972Cuts (207482242207841, 207851678114774))) = box18972_2_start := by decide +kernel

private def box18972_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_2_start.bind (run row18972Orientation.signs 22 0x4231213061203210a39721536032435142512130321093a7a39772a5a1757653215354714371326021303210))).map Grid.toRows)
private def box18972_2_gram0_run0 : Option (Grid 12) := box18972_2_gram0_run0Rows.map Grid.ofRows
private theorem box18972_2_gram0_run0_eq : (box18972_2_start.bind (run row18972Orientation.signs 22 0x4231213061203210a39721536032435142512130321093a7a39772a5a1757653215354714371326021303210)) = box18972_2_gram0_run0 := by decide +kernel

private theorem box18972_2_gram0_run : box18972_2_start.bind (run row18972Orientation.signs 22 0x4231213061203210a39721536032435142512130321093a7a39772a5a1757653215354714371326021303210) = box18972_2_gram0_run0 :=
  box18972_2_gram0_run0_eq

private def box18972_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_2_gram0_run0 0 0 1 10 (127770748699361) false).map Grid.toRows)
private def box18972_2_gram0_left : Option (Grid 12) := box18972_2_gram0_leftRows.map Grid.ofRows
private theorem box18972_2_gram0_left_eq : splitChild? row18972Orientation.signs box18972_2_gram0_run0 0 0 1 10 (127770748699361) false = box18972_2_gram0_left := by decide +kernel

private def box18972_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_2_gram0_run0 0 0 1 10 (127770748699361) true).map Grid.toRows)
private def box18972_2_gram0_right : Option (Grid 12) := box18972_2_gram0_rightRows.map Grid.ofRows
private theorem box18972_2_gram0_right_eq : splitChild? row18972Orientation.signs box18972_2_gram0_run0 0 0 1 10 (127770748699361) true = box18972_2_gram0_right := by decide +kernel

private def box18972_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_2_gram0_left.bind (run row18972Orientation.signs 32 0x714343727142743242717241432174a9429692a39263a432a4b143212130321093a7a3974296b1a5647592a39263a362a152653242712130321093a7a3977253a3622130321093a7a3212130321021a5a15221303210))).map Grid.toRows)
private def box18972_2_gram1_run0 : Option (Grid 12) := box18972_2_gram1_run0Rows.map Grid.ofRows
private theorem box18972_2_gram1_run0_eq : (box18972_2_gram0_left.bind (run row18972Orientation.signs 32 0x714343727142743242717241432174a9429692a39263a432a4b143212130321093a7a3974296b1a5647592a39263a362a152653242712130321093a7a3977253a3622130321093a7a3212130321021a5a15221303210)) = box18972_2_gram1_run0 := by decide +kernel

private def box18972_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_2_gram1_run0.bind (run row18972Orientation.signs 11 0x714343727142743242717241432174a9429692a39263))).map Grid.toRows)
private def box18972_2_gram1_run32 : Option (Grid 12) := box18972_2_gram1_run32Rows.map Grid.ofRows
private theorem box18972_2_gram1_run32_eq : (box18972_2_gram1_run0.bind (run row18972Orientation.signs 11 0x714343727142743242717241432174a9429692a39263)) = box18972_2_gram1_run32 := by decide +kernel

private theorem box18972_2_gram1_run : box18972_2_gram0_left.bind (run row18972Orientation.signs 43 0x714343727142743242717241432174a9429692a39263a432a4b143212130321093a7a3974296b1a5647592a39263a362a152653242712130321093a7a3977253a3622130321093a7a3212130321021a5a15221303210) = box18972_2_gram1_run32 :=
  run_from_eq row18972Orientation.signs 32 11 0x714343727142743242717241432174a9429692a39263a432a4b143212130321093a7a3974296b1a5647592a39263a362a152653242712130321093a7a3977253a3622130321093a7a3212130321021a5a15221303210 box18972_2_gram1_run0_eq (box18972_2_gram1_run32_eq)

def box18972_2_gram1 : Tree 12 := .close 43 0x714343727142743242717241432174a9429692a39263a432a4b143212130321093a7a3974296b1a5647592a39263a362a152653242712130321093a7a3977253a3622130321093a7a3212130321021a5a15221303210
private theorem box18972_2_gram1_checked : box18972_2_gram1.checkToFrom row18972Orientation.signs (fun _ => false) box18972_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box18972_2_gram1_run (by decide +kernel)

private def box18972_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_2_gram0_right.bind (run row18972Orientation.signs 19 0x321021536532213032106194215321303210647591b421536532213032102153a35121303210))).map Grid.toRows)
private def box18972_2_gram2_run0 : Option (Grid 12) := box18972_2_gram2_run0Rows.map Grid.ofRows
private theorem box18972_2_gram2_run0_eq : (box18972_2_gram0_right.bind (run row18972Orientation.signs 19 0x321021536532213032106194215321303210647591b421536532213032102153a35121303210)) = box18972_2_gram2_run0 := by decide +kernel

private theorem box18972_2_gram2_run : box18972_2_gram0_right.bind (run row18972Orientation.signs 19 0x321021536532213032106194215321303210647591b421536532213032102153a35121303210) = box18972_2_gram2_run0 :=
  box18972_2_gram2_run0_eq

private def box18972_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_2_gram2_run0 0 0 3 10 (-72437193726945) false).map Grid.toRows)
private def box18972_2_gram2_left : Option (Grid 12) := box18972_2_gram2_leftRows.map Grid.ofRows
private theorem box18972_2_gram2_left_eq : splitChild? row18972Orientation.signs box18972_2_gram2_run0 0 0 3 10 (-72437193726945) false = box18972_2_gram2_left := by decide +kernel

private def box18972_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18972Orientation.signs box18972_2_gram2_run0 0 0 3 10 (-72437193726945) true).map Grid.toRows)
private def box18972_2_gram2_right : Option (Grid 12) := box18972_2_gram2_rightRows.map Grid.ofRows
private theorem box18972_2_gram2_right_eq : splitChild? row18972Orientation.signs box18972_2_gram2_run0 0 0 3 10 (-72437193726945) true = box18972_2_gram2_right := by decide +kernel

private def box18972_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_2_gram2_left.bind (run row18972Orientation.signs 15 0xa632a361326163212130321021a6a165619491a3a693643193a761a5a132))).map Grid.toRows)
private def box18972_2_gram3_run0 : Option (Grid 12) := box18972_2_gram3_run0Rows.map Grid.ofRows
private theorem box18972_2_gram3_run0_eq : (box18972_2_gram2_left.bind (run row18972Orientation.signs 15 0xa632a361326163212130321021a6a165619491a3a693643193a761a5a132)) = box18972_2_gram3_run0 := by decide +kernel

private theorem box18972_2_gram3_run : box18972_2_gram2_left.bind (run row18972Orientation.signs 15 0xa632a361326163212130321021a6a165619491a3a693643193a761a5a132) = box18972_2_gram3_run0 :=
  box18972_2_gram3_run0_eq

def box18972_2_gram3 : Tree 12 := .close 15 0xa632a361326163212130321021a6a165619491a3a693643193a761a5a132
private theorem box18972_2_gram3_checked : box18972_2_gram3.checkToFrom row18972Orientation.signs (fun _ => false) box18972_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box18972_2_gram3_run (by decide +kernel)

private def box18972_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_2_gram2_right.bind (run row18972Orientation.signs 32 0xba41b421a4212130321032a64296b2a5b1a5a1656174217492a3a26392637263a632653264714271b241321076a94296a47661a5769564759375b26595a392a3926372532153a632653221303210b6a5937595a395632153213093a732a676a365a3))).map Grid.toRows)
private def box18972_2_gram4_run0 : Option (Grid 12) := box18972_2_gram4_run0Rows.map Grid.ofRows
private theorem box18972_2_gram4_run0_eq : (box18972_2_gram2_right.bind (run row18972Orientation.signs 32 0xba41b421a4212130321032a64296b2a5b1a5a1656174217492a3a26392637263a632653264714271b241321076a94296a47661a5769564759375b26595a392a3926372532153a632653221303210b6a5937595a395632153213093a732a676a365a3)) = box18972_2_gram4_run0 := by decide +kernel

private def box18972_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18972_2_gram4_run0.bind (run row18972Orientation.signs 17 0xba41b421a4212130321032a64296b2a5b1a5a1656174217492a3a26392637263a632))).map Grid.toRows)
private def box18972_2_gram4_run32 : Option (Grid 12) := box18972_2_gram4_run32Rows.map Grid.ofRows
private theorem box18972_2_gram4_run32_eq : (box18972_2_gram4_run0.bind (run row18972Orientation.signs 17 0xba41b421a4212130321032a64296b2a5b1a5a1656174217492a3a26392637263a632)) = box18972_2_gram4_run32 := by decide +kernel

private theorem box18972_2_gram4_run : box18972_2_gram2_right.bind (run row18972Orientation.signs 49 0xba41b421a4212130321032a64296b2a5b1a5a1656174217492a3a26392637263a632653264714271b241321076a94296a47661a5769564759375b26595a392a3926372532153a632653221303210b6a5937595a395632153213093a732a676a365a3) = box18972_2_gram4_run32 :=
  run_from_eq row18972Orientation.signs 32 17 0xba41b421a4212130321032a64296b2a5b1a5a1656174217492a3a26392637263a632653264714271b241321076a94296a47661a5769564759375b26595a392a3926372532153a632653221303210b6a5937595a395632153213093a732a676a365a3 box18972_2_gram4_run0_eq (box18972_2_gram4_run32_eq)

def box18972_2_gram4 : Tree 12 := .close 49 0xba41b421a4212130321032a64296b2a5b1a5a1656174217492a3a26392637263a632653264714271b241321076a94296a47661a5769564759375b26595a392a3926372532153a632653221303210b6a5937595a395632153213093a732a676a365a3
private theorem box18972_2_gram4_checked : box18972_2_gram4.checkToFrom row18972Orientation.signs (fun _ => false) box18972_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box18972_2_gram4_run (by decide +kernel)

def box18972_2_gram2 : Tree 12 := .split 19 0x321021536532213032106194215321303210647591b421536532213032102153a35121303210 3 10 (-72437193726945) box18972_2_gram3 box18972_2_gram4
private theorem box18972_2_gram2_checked : box18972_2_gram2.checkToFrom row18972Orientation.signs (fun _ => false) box18972_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box18972_2_gram2_run box18972_2_gram2_left_eq box18972_2_gram2_right_eq box18972_2_gram3_checked box18972_2_gram4_checked

def box18972_2_gram0 : Tree 12 := .split 22 0x4231213061203210a39721536032435142512130321093a7a39772a5a1757653215354714371326021303210 1 10 (127770748699361) box18972_2_gram1 box18972_2_gram2
private theorem box18972_2_gram0_checked : box18972_2_gram0.checkToFrom row18972Orientation.signs (fun _ => false) box18972_2_start = true :=
  Tree.checkToFrom_split_eq box18972_2_gram0_run box18972_2_gram0_left_eq box18972_2_gram0_right_eq box18972_2_gram1_checked box18972_2_gram2_checked

def box18972_2 : CoherenceTree 12 := .box box18972_2_gram0

theorem box18972_2_checked : box18972_2.withAngles row18972Pattern row18972Orientation.signs row18972Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18972Pattern) (s := row18972Orientation.signs) (cuts := row18972Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box18972_2_gram0)
    box18972_2_start_eq box18972_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
