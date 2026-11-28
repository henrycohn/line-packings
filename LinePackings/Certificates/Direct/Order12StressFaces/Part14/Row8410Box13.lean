module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8410Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8410 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8410_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8410Pattern row8410Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box8410_13_start : Option (Grid 12) := box8410_13_startRows.map Grid.ofRows
private theorem box8410_13_start_eq : (some (angleStart row8410Pattern row8410Cuts (208590549928640, 208959985835573))) = box8410_13_start := by decide +kernel

private def box8410_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_13_start.bind (run row8410Orientation.signs 32 0x74a9b5a872a8b285a2857285b475a865a465a265826542654031321087ba95ba64b965a8b5a685a682a672a5b685a685a285a865a265714343712130b5a865a8b5a685a6b685a86571434371a4b965a853a7b5a682a6b685a685b194))).map Grid.toRows)
private def box8410_13_gram0_run0 : Option (Grid 12) := box8410_13_gram0_run0Rows.map Grid.ofRows
private theorem box8410_13_gram0_run0_eq : (box8410_13_start.bind (run row8410Orientation.signs 32 0x74a9b5a872a8b285a2857285b475a865a465a265826542654031321087ba95ba64b965a8b5a685a682a672a5b685a685a285a865a265714343712130b5a865a8b5a685a6b685a86571434371a4b965a853a7b5a682a6b685a685b194)) = box8410_13_gram0_run0 := by decide +kernel

private def box8410_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_13_gram0_run0.bind (run row8410Orientation.signs 14 0x74a9b5a872a8b285a2857285b475a865a465a2658265426540313210))).map Grid.toRows)
private def box8410_13_gram0_run32 : Option (Grid 12) := box8410_13_gram0_run32Rows.map Grid.ofRows
private theorem box8410_13_gram0_run32_eq : (box8410_13_gram0_run0.bind (run row8410Orientation.signs 14 0x74a9b5a872a8b285a2857285b475a865a465a2658265426540313210)) = box8410_13_gram0_run32 := by decide +kernel

private theorem box8410_13_gram0_run : box8410_13_start.bind (run row8410Orientation.signs 46 0x74a9b5a872a8b285a2857285b475a865a465a265826542654031321087ba95ba64b965a8b5a685a682a672a5b685a685a285a865a265714343712130b5a865a8b5a685a6b685a86571434371a4b965a853a7b5a682a6b685a685b194) = box8410_13_gram0_run32 :=
  run_from_eq row8410Orientation.signs 32 14 0x74a9b5a872a8b285a2857285b475a865a465a265826542654031321087ba95ba64b965a8b5a685a682a672a5b685a685a285a865a265714343712130b5a865a8b5a685a6b685a86571434371a4b965a853a7b5a682a6b685a685b194 box8410_13_gram0_run0_eq (box8410_13_gram0_run32_eq)

private def box8410_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_13_gram0_run32 0 0 1 11 (91477511593797) false).map Grid.toRows)
private def box8410_13_gram0_left : Option (Grid 12) := box8410_13_gram0_leftRows.map Grid.ofRows
private theorem box8410_13_gram0_left_eq : splitChild? row8410Orientation.signs box8410_13_gram0_run32 0 0 1 11 (91477511593797) false = box8410_13_gram0_left := by decide +kernel

private def box8410_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_13_gram0_run32 0 0 1 11 (91477511593797) true).map Grid.toRows)
private def box8410_13_gram0_right : Option (Grid 12) := box8410_13_gram0_rightRows.map Grid.ofRows
private theorem box8410_13_gram0_right_eq : splitChild? row8410Orientation.signs box8410_13_gram0_run32 0 0 1 11 (91477511593797) true = box8410_13_gram0_right := by decide +kernel

private def box8410_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_13_gram0_left.bind (run row8410Orientation.signs 13 0x72417231427032702170724032404320407550747031715451b9))).map Grid.toRows)
private def box8410_13_gram1_run0 : Option (Grid 12) := box8410_13_gram1_run0Rows.map Grid.ofRows
private theorem box8410_13_gram1_run0_eq : (box8410_13_gram0_left.bind (run row8410Orientation.signs 13 0x72417231427032702170724032404320407550747031715451b9)) = box8410_13_gram1_run0 := by decide +kernel

private theorem box8410_13_gram1_run : box8410_13_gram0_left.bind (run row8410Orientation.signs 13 0x72417231427032702170724032404320407550747031715451b9) = box8410_13_gram1_run0 :=
  box8410_13_gram1_run0_eq

def box8410_13_gram1 : Tree 12 := .close 13 0x72417231427032702170724032404320407550747031715451b9
private theorem box8410_13_gram1_checked : box8410_13_gram1.checkToFrom row8410Orientation.signs (fun _ => false) box8410_13_gram0_left = true :=
  Tree.checkToFrom_close_eq box8410_13_gram1_run (by decide +kernel)

private theorem box8410_13_gram2_run : box8410_13_gram0_right.bind (run row8410Orientation.signs 0 0x0) = box8410_13_gram0_right :=
  run_from_zero row8410Orientation.signs 0 box8410_13_gram0_right

private def box8410_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_13_gram0_right 0 0 1 11 (150218748714685) false).map Grid.toRows)
private def box8410_13_gram2_left : Option (Grid 12) := box8410_13_gram2_leftRows.map Grid.ofRows
private theorem box8410_13_gram2_left_eq : splitChild? row8410Orientation.signs box8410_13_gram0_right 0 0 1 11 (150218748714685) false = box8410_13_gram2_left := by decide +kernel

private def box8410_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_13_gram0_right 0 0 1 11 (150218748714685) true).map Grid.toRows)
private def box8410_13_gram2_right : Option (Grid 12) := box8410_13_gram2_rightRows.map Grid.ofRows
private theorem box8410_13_gram2_right_eq : splitChild? row8410Orientation.signs box8410_13_gram0_right 0 0 1 11 (150218748714685) true = box8410_13_gram2_right := by decide +kernel

private def box8410_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_13_gram2_left.bind (run row8410Orientation.signs 8 0x405242704075507470314031437171b9))).map Grid.toRows)
private def box8410_13_gram3_run0 : Option (Grid 12) := box8410_13_gram3_run0Rows.map Grid.ofRows
private theorem box8410_13_gram3_run0_eq : (box8410_13_gram2_left.bind (run row8410Orientation.signs 8 0x405242704075507470314031437171b9)) = box8410_13_gram3_run0 := by decide +kernel

private theorem box8410_13_gram3_run : box8410_13_gram2_left.bind (run row8410Orientation.signs 8 0x405242704075507470314031437171b9) = box8410_13_gram3_run0 :=
  box8410_13_gram3_run0_eq

def box8410_13_gram3 : Tree 12 := .close 8 0x405242704075507470314031437171b9
private theorem box8410_13_gram3_checked : box8410_13_gram3.checkToFrom row8410Orientation.signs (fun _ => false) box8410_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box8410_13_gram3_run (by decide +kernel)

private def box8410_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_13_gram2_right.bind (run row8410Orientation.signs 5 0x213043a993b793bab341))).map Grid.toRows)
private def box8410_13_gram4_run0 : Option (Grid 12) := box8410_13_gram4_run0Rows.map Grid.ofRows
private theorem box8410_13_gram4_run0_eq : (box8410_13_gram2_right.bind (run row8410Orientation.signs 5 0x213043a993b793bab341)) = box8410_13_gram4_run0 := by decide +kernel

private theorem box8410_13_gram4_run : box8410_13_gram2_right.bind (run row8410Orientation.signs 5 0x213043a993b793bab341) = box8410_13_gram4_run0 :=
  box8410_13_gram4_run0_eq

private def box8410_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_13_gram4_run0 0 0 4 11 (71631826675965) false).map Grid.toRows)
private def box8410_13_gram4_left : Option (Grid 12) := box8410_13_gram4_leftRows.map Grid.ofRows
private theorem box8410_13_gram4_left_eq : splitChild? row8410Orientation.signs box8410_13_gram4_run0 0 0 4 11 (71631826675965) false = box8410_13_gram4_left := by decide +kernel

private def box8410_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8410Orientation.signs box8410_13_gram4_run0 0 0 4 11 (71631826675965) true).map Grid.toRows)
private def box8410_13_gram4_right : Option (Grid 12) := box8410_13_gram4_rightRows.map Grid.ofRows
private theorem box8410_13_gram4_right_eq : splitChild? row8410Orientation.signs box8410_13_gram4_run0 0 0 4 11 (71631826675965) true = box8410_13_gram4_right := by decide +kernel

private def box8410_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_13_gram4_left.bind (run row8410Orientation.signs 5 0xb43143a9a4b793b7b341))).map Grid.toRows)
private def box8410_13_gram5_run0 : Option (Grid 12) := box8410_13_gram5_run0Rows.map Grid.ofRows
private theorem box8410_13_gram5_run0_eq : (box8410_13_gram4_left.bind (run row8410Orientation.signs 5 0xb43143a9a4b793b7b341)) = box8410_13_gram5_run0 := by decide +kernel

private theorem box8410_13_gram5_run : box8410_13_gram4_left.bind (run row8410Orientation.signs 5 0xb43143a9a4b793b7b341) = box8410_13_gram5_run0 :=
  box8410_13_gram5_run0_eq

def box8410_13_gram5 : Tree 12 := .close 5 0xb43143a9a4b793b7b341
private theorem box8410_13_gram5_checked : box8410_13_gram5.checkToFrom row8410Orientation.signs (fun _ => false) box8410_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box8410_13_gram5_run (by decide +kernel)

private def box8410_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8410_13_gram4_right.bind (run row8410Orientation.signs 22 0x754343a243b1b34153413241b431a4b942b975a974a943a993b753b7518787b5a49595b481b4b59443b1b341))).map Grid.toRows)
private def box8410_13_gram6_run0 : Option (Grid 12) := box8410_13_gram6_run0Rows.map Grid.ofRows
private theorem box8410_13_gram6_run0_eq : (box8410_13_gram4_right.bind (run row8410Orientation.signs 22 0x754343a243b1b34153413241b431a4b942b975a974a943a993b753b7518787b5a49595b481b4b59443b1b341)) = box8410_13_gram6_run0 := by decide +kernel

private theorem box8410_13_gram6_run : box8410_13_gram4_right.bind (run row8410Orientation.signs 22 0x754343a243b1b34153413241b431a4b942b975a974a943a993b753b7518787b5a49595b481b4b59443b1b341) = box8410_13_gram6_run0 :=
  box8410_13_gram6_run0_eq

def box8410_13_gram6 : Tree 12 := .close 22 0x754343a243b1b34153413241b431a4b942b975a974a943a993b753b7518787b5a49595b481b4b59443b1b341
private theorem box8410_13_gram6_checked : box8410_13_gram6.checkToFrom row8410Orientation.signs (fun _ => false) box8410_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box8410_13_gram6_run (by decide +kernel)

def box8410_13_gram4 : Tree 12 := .split 5 0x213043a993b793bab341 4 11 (71631826675965) box8410_13_gram5 box8410_13_gram6
private theorem box8410_13_gram4_checked : box8410_13_gram4.checkToFrom row8410Orientation.signs (fun _ => false) box8410_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box8410_13_gram4_run box8410_13_gram4_left_eq box8410_13_gram4_right_eq box8410_13_gram5_checked box8410_13_gram6_checked

def box8410_13_gram2 : Tree 12 := .split 0 0x0 1 11 (150218748714685) box8410_13_gram3 box8410_13_gram4
private theorem box8410_13_gram2_checked : box8410_13_gram2.checkToFrom row8410Orientation.signs (fun _ => false) box8410_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box8410_13_gram2_run box8410_13_gram2_left_eq box8410_13_gram2_right_eq box8410_13_gram3_checked box8410_13_gram4_checked

def box8410_13_gram0 : Tree 12 := .split 46 0x74a9b5a872a8b285a2857285b475a865a465a265826542654031321087ba95ba64b965a8b5a685a682a672a5b685a685a285a865a265714343712130b5a865a8b5a685a6b685a86571434371a4b965a853a7b5a682a6b685a685b194 1 11 (91477511593797) box8410_13_gram1 box8410_13_gram2
private theorem box8410_13_gram0_checked : box8410_13_gram0.checkToFrom row8410Orientation.signs (fun _ => false) box8410_13_start = true :=
  Tree.checkToFrom_split_eq box8410_13_gram0_run box8410_13_gram0_left_eq box8410_13_gram0_right_eq box8410_13_gram1_checked box8410_13_gram2_checked

def box8410_13 : CoherenceTree 12 := .box box8410_13_gram0

theorem box8410_13_checked : box8410_13.withAngles row8410Pattern row8410Orientation.signs row8410Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8410Pattern) (s := row8410Orientation.signs) (cuts := row8410Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box8410_13_gram0)
    box8410_13_start_eq box8410_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
