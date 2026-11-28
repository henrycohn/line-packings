module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13224Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13224 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13224_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13224Pattern row13224Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box13224_2_start : Option (Grid 12) := box13224_2_startRows.map Grid.ofRows
private theorem box13224_2_start_eq : (some (angleStart row13224Pattern row13224Cuts (206004498580110, 206373934487043))) = box13224_2_start := by decide +kernel

private def box13224_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_2_start.bind (run row13224Orientation.signs 29 0x7095506265979085608476a196715371613084a95197a8946084a86484a951b7a894a864603290417631403175b984a943a661a4a86464a36173))).map Grid.toRows)
private def box13224_2_gram0_run0 : Option (Grid 12) := box13224_2_gram0_run0Rows.map Grid.ofRows
private theorem box13224_2_gram0_run0_eq : (box13224_2_start.bind (run row13224Orientation.signs 29 0x7095506265979085608476a196715371613084a95197a8946084a86484a951b7a894a864603290417631403175b984a943a661a4a86464a36173)) = box13224_2_gram0_run0 := by decide +kernel

private theorem box13224_2_gram0_run : box13224_2_start.bind (run row13224Orientation.signs 29 0x7095506265979085608476a196715371613084a95197a8946084a86484a951b7a894a864603290417631403175b984a943a661a4a86464a36173) = box13224_2_gram0_run0 :=
  box13224_2_gram0_run0_eq

private def box13224_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_2_gram0_run0 0 0 3 9 (117323881033843) false).map Grid.toRows)
private def box13224_2_gram0_left : Option (Grid 12) := box13224_2_gram0_leftRows.map Grid.ofRows
private theorem box13224_2_gram0_left_eq : splitChild? row13224Orientation.signs box13224_2_gram0_run0 0 0 3 9 (117323881033843) false = box13224_2_gram0_left := by decide +kernel

private def box13224_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_2_gram0_run0 0 0 3 9 (117323881033843) true).map Grid.toRows)
private def box13224_2_gram0_right : Option (Grid 12) := box13224_2_gram0_rightRows.map Grid.ofRows
private theorem box13224_2_gram0_right_eq : splitChild? row13224Orientation.signs box13224_2_gram0_run0 0 0 3 9 (117323881033843) true = box13224_2_gram0_right := by decide +kernel

private def box13224_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_2_gram0_left.bind (run row13224Orientation.signs 21 0x907590435062657143614061903160316130639893b7b395b375517376a16130539896a4964360323260))).map Grid.toRows)
private def box13224_2_gram1_run0 : Option (Grid 12) := box13224_2_gram1_run0Rows.map Grid.ofRows
private theorem box13224_2_gram1_run0_eq : (box13224_2_gram0_left.bind (run row13224Orientation.signs 21 0x907590435062657143614061903160316130639893b7b395b375517376a16130539896a4964360323260)) = box13224_2_gram1_run0 := by decide +kernel

private theorem box13224_2_gram1_run : box13224_2_gram0_left.bind (run row13224Orientation.signs 21 0x907590435062657143614061903160316130639893b7b395b375517376a16130539896a4964360323260) = box13224_2_gram1_run0 :=
  box13224_2_gram1_run0_eq

def box13224_2_gram1 : Tree 12 := .close 21 0x907590435062657143614061903160316130639893b7b395b375517376a16130539896a4964360323260
private theorem box13224_2_gram1_checked : box13224_2_gram1.checkToFrom row13224Orientation.signs (fun _ => false) box13224_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box13224_2_gram1_run (by decide +kernel)

private def box13224_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_2_gram0_right.bind (run row13224Orientation.signs 26 0x84a9a89472307061603276a1326061306084a86484a9a894a8646032326084a9a8946084a8646032326084a9a894a86484a9a894))).map Grid.toRows)
private def box13224_2_gram2_run0 : Option (Grid 12) := box13224_2_gram2_run0Rows.map Grid.ofRows
private theorem box13224_2_gram2_run0_eq : (box13224_2_gram0_right.bind (run row13224Orientation.signs 26 0x84a9a89472307061603276a1326061306084a86484a9a894a8646032326084a9a8946084a8646032326084a9a894a86484a9a894)) = box13224_2_gram2_run0 := by decide +kernel

private theorem box13224_2_gram2_run : box13224_2_gram0_right.bind (run row13224Orientation.signs 26 0x84a9a89472307061603276a1326061306084a86484a9a894a8646032326084a9a8946084a8646032326084a9a894a86484a9a894) = box13224_2_gram2_run0 :=
  box13224_2_gram2_run0_eq

private def box13224_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_2_gram2_run0 0 0 3 4 (70261709108308) false).map Grid.toRows)
private def box13224_2_gram2_left : Option (Grid 12) := box13224_2_gram2_leftRows.map Grid.ofRows
private theorem box13224_2_gram2_left_eq : splitChild? row13224Orientation.signs box13224_2_gram2_run0 0 0 3 4 (70261709108308) false = box13224_2_gram2_left := by decide +kernel

private def box13224_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13224Orientation.signs box13224_2_gram2_run0 0 0 3 4 (70261709108308) true).map Grid.toRows)
private def box13224_2_gram2_right : Option (Grid 12) := box13224_2_gram2_rightRows.map Grid.ofRows
private theorem box13224_2_gram2_right_eq : splitChild? row13224Orientation.signs box13224_2_gram2_run0 0 0 3 4 (70261709108308) true = box13224_2_gram2_right := by decide +kernel

private def box13224_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_2_gram2_left.bind (run row13224Orientation.signs 20 0x602121602150613021303210217672635062603276a1603132606130213065976384608440614031))).map Grid.toRows)
private def box13224_2_gram3_run0 : Option (Grid 12) := box13224_2_gram3_run0Rows.map Grid.ofRows
private theorem box13224_2_gram3_run0_eq : (box13224_2_gram2_left.bind (run row13224Orientation.signs 20 0x602121602150613021303210217672635062603276a1603132606130213065976384608440614031)) = box13224_2_gram3_run0 := by decide +kernel

private theorem box13224_2_gram3_run : box13224_2_gram2_left.bind (run row13224Orientation.signs 20 0x602121602150613021303210217672635062603276a1603132606130213065976384608440614031) = box13224_2_gram3_run0 :=
  box13224_2_gram3_run0_eq

def box13224_2_gram3 : Tree 12 := .close 20 0x602121602150613021303210217672635062603276a1603132606130213065976384608440614031
private theorem box13224_2_gram3_checked : box13224_2_gram3.checkToFrom row13224Orientation.signs (fun _ => false) box13224_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box13224_2_gram3_run (by decide +kernel)

private def box13224_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13224_2_gram2_right.bind (run row13224Orientation.signs 5 0x64316130632060844031))).map Grid.toRows)
private def box13224_2_gram4_run0 : Option (Grid 12) := box13224_2_gram4_run0Rows.map Grid.ofRows
private theorem box13224_2_gram4_run0_eq : (box13224_2_gram2_right.bind (run row13224Orientation.signs 5 0x64316130632060844031)) = box13224_2_gram4_run0 := by decide +kernel

private theorem box13224_2_gram4_run : box13224_2_gram2_right.bind (run row13224Orientation.signs 5 0x64316130632060844031) = box13224_2_gram4_run0 :=
  box13224_2_gram4_run0_eq

def box13224_2_gram4 : Tree 12 := .close 5 0x64316130632060844031
private theorem box13224_2_gram4_checked : box13224_2_gram4.checkToFrom row13224Orientation.signs (fun _ => false) box13224_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box13224_2_gram4_run (by decide +kernel)

def box13224_2_gram2 : Tree 12 := .split 26 0x84a9a89472307061603276a1326061306084a86484a9a894a8646032326084a9a8946084a8646032326084a9a894a86484a9a894 3 4 (70261709108308) box13224_2_gram3 box13224_2_gram4
private theorem box13224_2_gram2_checked : box13224_2_gram2.checkToFrom row13224Orientation.signs (fun _ => false) box13224_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box13224_2_gram2_run box13224_2_gram2_left_eq box13224_2_gram2_right_eq box13224_2_gram3_checked box13224_2_gram4_checked

def box13224_2_gram0 : Tree 12 := .split 29 0x7095506265979085608476a196715371613084a95197a8946084a86484a951b7a894a864603290417631403175b984a943a661a4a86464a36173 3 9 (117323881033843) box13224_2_gram1 box13224_2_gram2
private theorem box13224_2_gram0_checked : box13224_2_gram0.checkToFrom row13224Orientation.signs (fun _ => false) box13224_2_start = true :=
  Tree.checkToFrom_split_eq box13224_2_gram0_run box13224_2_gram0_left_eq box13224_2_gram0_right_eq box13224_2_gram1_checked box13224_2_gram2_checked

def box13224_2 : CoherenceTree 12 := .box box13224_2_gram0

theorem box13224_2_checked : box13224_2.withAngles row13224Pattern row13224Orientation.signs row13224Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13224Pattern) (s := row13224Orientation.signs) (cuts := row13224Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box13224_2_gram0)
    box13224_2_start_eq box13224_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
