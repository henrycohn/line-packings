module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29689Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29689 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29689_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29689Pattern row29689Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box29689_2_start : Option (Grid 12) := box29689_2_startRows.map Grid.ofRows
private theorem box29689_2_start_eq : (some (angleStart row29689Pattern row29689Cuts (205265626766245, 205635062673177))) = box29689_2_start := by decide +kernel

private def box29689_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_2_start.bind (run row29689Orientation.signs 9 0x3210216061a4a470706260a260a781949653))).map Grid.toRows)
private def box29689_2_gram0_run0 : Option (Grid 12) := box29689_2_gram0_run0Rows.map Grid.ofRows
private theorem box29689_2_gram0_run0_eq : (box29689_2_start.bind (run row29689Orientation.signs 9 0x3210216061a4a470706260a260a781949653)) = box29689_2_gram0_run0 := by decide +kernel

private theorem box29689_2_gram0_run : box29689_2_start.bind (run row29689Orientation.signs 9 0x3210216061a4a470706260a260a781949653) = box29689_2_gram0_run0 :=
  box29689_2_gram0_run0_eq

private def box29689_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_2_gram0_run0 0 0 2 3 (81668379676329) false).map Grid.toRows)
private def box29689_2_gram0_left : Option (Grid 12) := box29689_2_gram0_leftRows.map Grid.ofRows
private theorem box29689_2_gram0_left_eq : splitChild? row29689Orientation.signs box29689_2_gram0_run0 0 0 2 3 (81668379676329) false = box29689_2_gram0_left := by decide +kernel

private def box29689_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_2_gram0_run0 0 0 2 3 (81668379676329) true).map Grid.toRows)
private def box29689_2_gram0_right : Option (Grid 12) := box29689_2_gram0_rightRows.map Grid.ofRows
private theorem box29689_2_gram0_right_eq : splitChild? row29689Orientation.signs box29689_2_gram0_run0 0 0 2 3 (81668379676329) true = box29689_2_gram0_right := by decide +kernel

private def box29689_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_2_gram0_left.bind (run row29689Orientation.signs 1 0x5263))).map Grid.toRows)
private def box29689_2_gram1_run0 : Option (Grid 12) := box29689_2_gram1_run0Rows.map Grid.ofRows
private theorem box29689_2_gram1_run0_eq : (box29689_2_gram0_left.bind (run row29689Orientation.signs 1 0x5263)) = box29689_2_gram1_run0 := by decide +kernel

private theorem box29689_2_gram1_run : box29689_2_gram0_left.bind (run row29689Orientation.signs 1 0x5263) = box29689_2_gram1_run0 :=
  box29689_2_gram1_run0_eq

private def box29689_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_2_gram1_run0 0 0 2 3 (49786659802119) false).map Grid.toRows)
private def box29689_2_gram1_left : Option (Grid 12) := box29689_2_gram1_leftRows.map Grid.ofRows
private theorem box29689_2_gram1_left_eq : splitChild? row29689Orientation.signs box29689_2_gram1_run0 0 0 2 3 (49786659802119) false = box29689_2_gram1_left := by decide +kernel

private def box29689_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29689Orientation.signs box29689_2_gram1_run0 0 0 2 3 (49786659802119) true).map Grid.toRows)
private def box29689_2_gram1_right : Option (Grid 12) := box29689_2_gram1_rightRows.map Grid.ofRows
private theorem box29689_2_gram1_right_eq : splitChild? row29689Orientation.signs box29689_2_gram1_run0 0 0 2 3 (49786659802119) true = box29689_2_gram1_right := by decide +kernel

private def box29689_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_2_gram1_left.bind (run row29689Orientation.signs 32 0x7054509354915031532195b775a654a652a6948697a3a5329651a931964095b7948697a35263965361a2a13240a1965190515031a9215321502121a095b797a35263a953975373a263a261a27362a532a13292302130))).map Grid.toRows)
private def box29689_2_gram2_run0 : Option (Grid 12) := box29689_2_gram2_run0Rows.map Grid.ofRows
private theorem box29689_2_gram2_run0_eq : (box29689_2_gram1_left.bind (run row29689Orientation.signs 32 0x7054509354915031532195b775a654a652a6948697a3a5329651a931964095b7948697a35263965361a2a13240a1965190515031a9215321502121a095b797a35263a953975373a263a261a27362a532a13292302130)) = box29689_2_gram2_run0 := by decide +kernel

private def box29689_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_2_gram2_run0.bind (run row29689Orientation.signs 11 0x7054509354915031532195b775a654a652a6948697a3))).map Grid.toRows)
private def box29689_2_gram2_run32 : Option (Grid 12) := box29689_2_gram2_run32Rows.map Grid.ofRows
private theorem box29689_2_gram2_run32_eq : (box29689_2_gram2_run0.bind (run row29689Orientation.signs 11 0x7054509354915031532195b775a654a652a6948697a3)) = box29689_2_gram2_run32 := by decide +kernel

private theorem box29689_2_gram2_run : box29689_2_gram1_left.bind (run row29689Orientation.signs 43 0x7054509354915031532195b775a654a652a6948697a3a5329651a931964095b7948697a35263965361a2a13240a1965190515031a9215321502121a095b797a35263a953975373a263a261a27362a532a13292302130) = box29689_2_gram2_run32 :=
  run_from_eq row29689Orientation.signs 32 11 0x7054509354915031532195b775a654a652a6948697a3a5329651a931964095b7948697a35263965361a2a13240a1965190515031a9215321502121a095b797a35263a953975373a263a261a27362a532a13292302130 box29689_2_gram2_run0_eq (box29689_2_gram2_run32_eq)

def box29689_2_gram2 : Tree 12 := .close 43 0x7054509354915031532195b775a654a652a6948697a3a5329651a931964095b7948697a35263965361a2a13240a1965190515031a9215321502121a095b797a35263a953975373a263a261a27362a532a13292302130
private theorem box29689_2_gram2_checked : box29689_2_gram2.checkToFrom row29689Orientation.signs (fun _ => false) box29689_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box29689_2_gram2_run (by decide +kernel)

private def box29689_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_2_gram1_right.bind (run row29689Orientation.signs 32 0x9654965394826472547275629632953242a154915291928194519251429895b754a652a69486928481649653647294a1a4709740429895b775a6948697a39653948294a142a140a19651a921a5215321a47095b752a697a392a140a19681a9219621a5219521a4708164526373a263a261a27362a132a0322130))).map Grid.toRows)
private def box29689_2_gram3_run0 : Option (Grid 12) := box29689_2_gram3_run0Rows.map Grid.ofRows
private theorem box29689_2_gram3_run0_eq : (box29689_2_gram1_right.bind (run row29689Orientation.signs 32 0x9654965394826472547275629632953242a154915291928194519251429895b754a652a69486928481649653647294a1a4709740429895b775a6948697a39653948294a142a140a19651a921a5215321a47095b752a697a392a140a19681a9219621a5219521a4708164526373a263a261a27362a132a0322130)) = box29689_2_gram3_run0 := by decide +kernel

private def box29689_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_2_gram3_run0.bind (run row29689Orientation.signs 29 0x9654965394826472547275629632953242a154915291928194519251429895b754a652a69486928481649653647294a1a4709740429895b775a6))).map Grid.toRows)
private def box29689_2_gram3_run32 : Option (Grid 12) := box29689_2_gram3_run32Rows.map Grid.ofRows
private theorem box29689_2_gram3_run32_eq : (box29689_2_gram3_run0.bind (run row29689Orientation.signs 29 0x9654965394826472547275629632953242a154915291928194519251429895b754a652a69486928481649653647294a1a4709740429895b775a6)) = box29689_2_gram3_run32 := by decide +kernel

private theorem box29689_2_gram3_run : box29689_2_gram1_right.bind (run row29689Orientation.signs 61 0x9654965394826472547275629632953242a154915291928194519251429895b754a652a69486928481649653647294a1a4709740429895b775a6948697a39653948294a142a140a19651a921a5215321a47095b752a697a392a140a19681a9219621a5219521a4708164526373a263a261a27362a132a0322130) = box29689_2_gram3_run32 :=
  run_from_eq row29689Orientation.signs 32 29 0x9654965394826472547275629632953242a154915291928194519251429895b754a652a69486928481649653647294a1a4709740429895b775a6948697a39653948294a142a140a19651a921a5215321a47095b752a697a392a140a19681a9219621a5219521a4708164526373a263a261a27362a132a0322130 box29689_2_gram3_run0_eq (box29689_2_gram3_run32_eq)

def box29689_2_gram3 : Tree 12 := .close 61 0x9654965394826472547275629632953242a154915291928194519251429895b754a652a69486928481649653647294a1a4709740429895b775a6948697a39653948294a142a140a19651a921a5215321a47095b752a697a392a140a19681a9219621a5219521a4708164526373a263a261a27362a132a0322130
private theorem box29689_2_gram3_checked : box29689_2_gram3.checkToFrom row29689Orientation.signs (fun _ => false) box29689_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box29689_2_gram3_run (by decide +kernel)

def box29689_2_gram1 : Tree 12 := .split 1 0x5263 2 3 (49786659802119) box29689_2_gram2 box29689_2_gram3
private theorem box29689_2_gram1_checked : box29689_2_gram1.checkToFrom row29689Orientation.signs (fun _ => false) box29689_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box29689_2_gram1_run box29689_2_gram1_left_eq box29689_2_gram1_right_eq box29689_2_gram2_checked box29689_2_gram3_checked

private def box29689_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_2_gram0_right.bind (run row29689Orientation.signs 32 0x9572928197b095b790b7b09797b5b075816497a397637563526373a263a261a273629532a132903292a19681928152315031a921952153215021213032108164526361a2a162a1322130))).map Grid.toRows)
private def box29689_2_gram4_run0 : Option (Grid 12) := box29689_2_gram4_run0Rows.map Grid.ofRows
private theorem box29689_2_gram4_run0_eq : (box29689_2_gram0_right.bind (run row29689Orientation.signs 32 0x9572928197b095b790b7b09797b5b075816497a397637563526373a263a261a273629532a132903292a19681928152315031a921952153215021213032108164526361a2a162a1322130)) = box29689_2_gram4_run0 := by decide +kernel

private def box29689_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29689_2_gram4_run0.bind (run row29689Orientation.signs 5 0x9572928197b095b790b7))).map Grid.toRows)
private def box29689_2_gram4_run32 : Option (Grid 12) := box29689_2_gram4_run32Rows.map Grid.ofRows
private theorem box29689_2_gram4_run32_eq : (box29689_2_gram4_run0.bind (run row29689Orientation.signs 5 0x9572928197b095b790b7)) = box29689_2_gram4_run32 := by decide +kernel

private theorem box29689_2_gram4_run : box29689_2_gram0_right.bind (run row29689Orientation.signs 37 0x9572928197b095b790b7b09797b5b075816497a397637563526373a263a261a273629532a132903292a19681928152315031a921952153215021213032108164526361a2a162a1322130) = box29689_2_gram4_run32 :=
  run_from_eq row29689Orientation.signs 32 5 0x9572928197b095b790b7b09797b5b075816497a397637563526373a263a261a273629532a132903292a19681928152315031a921952153215021213032108164526361a2a162a1322130 box29689_2_gram4_run0_eq (box29689_2_gram4_run32_eq)

def box29689_2_gram4 : Tree 12 := .close 37 0x9572928197b095b790b7b09797b5b075816497a397637563526373a263a261a273629532a132903292a19681928152315031a921952153215021213032108164526361a2a162a1322130
private theorem box29689_2_gram4_checked : box29689_2_gram4.checkToFrom row29689Orientation.signs (fun _ => false) box29689_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box29689_2_gram4_run (by decide +kernel)

def box29689_2_gram0 : Tree 12 := .split 9 0x3210216061a4a470706260a260a781949653 2 3 (81668379676329) box29689_2_gram1 box29689_2_gram4
private theorem box29689_2_gram0_checked : box29689_2_gram0.checkToFrom row29689Orientation.signs (fun _ => false) box29689_2_start = true :=
  Tree.checkToFrom_split_eq box29689_2_gram0_run box29689_2_gram0_left_eq box29689_2_gram0_right_eq box29689_2_gram1_checked box29689_2_gram4_checked

def box29689_2 : CoherenceTree 12 := .box box29689_2_gram0

theorem box29689_2_checked : box29689_2.withAngles row29689Pattern row29689Orientation.signs row29689Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29689Pattern) (s := row29689Orientation.signs) (cuts := row29689Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box29689_2_gram0)
    box29689_2_start_eq box29689_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
