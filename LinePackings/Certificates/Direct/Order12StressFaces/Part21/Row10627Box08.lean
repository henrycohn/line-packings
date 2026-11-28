module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10627 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10627_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10627Pattern row10627Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box10627_8_start : Option (Grid 12) := box10627_8_startRows.map Grid.ofRows
private theorem box10627_8_start_eq : (some (angleStart row10627Pattern row10627Cuts (207482242207841, 207851678114774))) = box10627_8_start := by decide +kernel

private def box10627_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_8_start.bind (run row10627Orientation.signs 32 0xa2b5ba85403143804310605240314380431032105062605240314380213043103210403143802130431032105062605240314380213043103210403121304310a08350626052403143803210))).map Grid.toRows)
private def box10627_8_gram0_run0 : Option (Grid 12) := box10627_8_gram0_run0Rows.map Grid.ofRows
private theorem box10627_8_gram0_run0_eq : (box10627_8_start.bind (run row10627Orientation.signs 32 0xa2b5ba85403143804310605240314380431032105062605240314380213043103210403143802130431032105062605240314380213043103210403121304310a08350626052403143803210)) = box10627_8_gram0_run0 := by decide +kernel

private def box10627_8_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_8_gram0_run0.bind (run row10627Orientation.signs 6 0xa2b5ba854031438043106052))).map Grid.toRows)
private def box10627_8_gram0_run32 : Option (Grid 12) := box10627_8_gram0_run32Rows.map Grid.ofRows
private theorem box10627_8_gram0_run32_eq : (box10627_8_gram0_run0.bind (run row10627Orientation.signs 6 0xa2b5ba854031438043106052)) = box10627_8_gram0_run32 := by decide +kernel

private theorem box10627_8_gram0_run : box10627_8_start.bind (run row10627Orientation.signs 38 0xa2b5ba85403143804310605240314380431032105062605240314380213043103210403143802130431032105062605240314380213043103210403121304310a08350626052403143803210) = box10627_8_gram0_run32 :=
  run_from_eq row10627Orientation.signs 32 6 0xa2b5ba85403143804310605240314380431032105062605240314380213043103210403143802130431032105062605240314380213043103210403121304310a08350626052403143803210 box10627_8_gram0_run0_eq (box10627_8_gram0_run32_eq)

private def box10627_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_8_gram0_run32 0 0 4 5 (116128698489512) false).map Grid.toRows)
private def box10627_8_gram0_left : Option (Grid 12) := box10627_8_gram0_leftRows.map Grid.ofRows
private theorem box10627_8_gram0_left_eq : splitChild? row10627Orientation.signs box10627_8_gram0_run32 0 0 4 5 (116128698489512) false = box10627_8_gram0_left := by decide +kernel

private def box10627_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_8_gram0_run32 0 0 4 5 (116128698489512) true).map Grid.toRows)
private def box10627_8_gram0_right : Option (Grid 12) := box10627_8_gram0_rightRows.map Grid.ofRows
private theorem box10627_8_gram0_right_eq : splitChild? row10627Orientation.signs box10627_8_gram0_run32 0 0 4 5 (116128698489512) true = box10627_8_gram0_right := by decide +kernel

private def box10627_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_8_gram0_left.bind (run row10627Orientation.signs 27 0x85b6403186a043804310a052403143804310a2b5ba8540314380431085b6403186a043804310a05240314310a2b5ba8585b686a0a052))).map Grid.toRows)
private def box10627_8_gram1_run0 : Option (Grid 12) := box10627_8_gram1_run0Rows.map Grid.ofRows
private theorem box10627_8_gram1_run0_eq : (box10627_8_gram0_left.bind (run row10627Orientation.signs 27 0x85b6403186a043804310a052403143804310a2b5ba8540314380431085b6403186a043804310a05240314310a2b5ba8585b686a0a052)) = box10627_8_gram1_run0 := by decide +kernel

private theorem box10627_8_gram1_run : box10627_8_gram0_left.bind (run row10627Orientation.signs 27 0x85b6403186a043804310a052403143804310a2b5ba8540314380431085b6403186a043804310a05240314310a2b5ba8585b686a0a052) = box10627_8_gram1_run0 :=
  box10627_8_gram1_run0_eq

private def box10627_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_8_gram1_run0 0 0 4 6 (-116128698489512) false).map Grid.toRows)
private def box10627_8_gram1_left : Option (Grid 12) := box10627_8_gram1_leftRows.map Grid.ofRows
private theorem box10627_8_gram1_left_eq : splitChild? row10627Orientation.signs box10627_8_gram1_run0 0 0 4 6 (-116128698489512) false = box10627_8_gram1_left := by decide +kernel

private def box10627_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_8_gram1_run0 0 0 4 6 (-116128698489512) true).map Grid.toRows)
private def box10627_8_gram1_right : Option (Grid 12) := box10627_8_gram1_rightRows.map Grid.ofRows
private theorem box10627_8_gram1_right_eq : splitChild? row10627Orientation.signs box10627_8_gram1_run0 0 0 4 6 (-116128698489512) true = box10627_8_gram1_right := by decide +kernel

private def box10627_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_8_gram1_left.bind (run row10627Orientation.signs 32 0x508686b560528650854085b686b55062605260a885b686b585b686b586a050626052506260a885b686b5a05285b686b5a2b5ba8585b686b585b686b585b686a4))).map Grid.toRows)
private def box10627_8_gram2_run0 : Option (Grid 12) := box10627_8_gram2_run0Rows.map Grid.ofRows
private theorem box10627_8_gram2_run0_eq : (box10627_8_gram1_left.bind (run row10627Orientation.signs 32 0x508686b560528650854085b686b55062605260a885b686b585b686b586a050626052506260a885b686b5a05285b686b5a2b5ba8585b686b585b686b585b686a4)) = box10627_8_gram2_run0 := by decide +kernel

private theorem box10627_8_gram2_run : box10627_8_gram1_left.bind (run row10627Orientation.signs 32 0x508686b560528650854085b686b55062605260a885b686b585b686b586a050626052506260a885b686b5a05285b686b5a2b5ba8585b686b585b686b585b686a4) = box10627_8_gram2_run0 :=
  box10627_8_gram2_run0_eq

def box10627_8_gram2 : Tree 12 := .close 32 0x508686b560528650854085b686b55062605260a885b686b585b686b586a050626052506260a885b686b5a05285b686b5a2b5ba8585b686b585b686b585b686a4
private theorem box10627_8_gram2_checked : box10627_8_gram2.checkToFrom row10627Orientation.signs (fun _ => false) box10627_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box10627_8_gram2_run (by decide +kernel)

private def box10627_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_8_gram1_right.bind (run row10627Orientation.signs 32 0x50848054506260525480856060a886b55062a052605260a885b686b5a2b5ba855062a052864060a885b686b5a2b5ba85a0524031438085b6a2b5ba85403186404310))).map Grid.toRows)
private def box10627_8_gram3_run0 : Option (Grid 12) := box10627_8_gram3_run0Rows.map Grid.ofRows
private theorem box10627_8_gram3_run0_eq : (box10627_8_gram1_right.bind (run row10627Orientation.signs 32 0x50848054506260525480856060a886b55062a052605260a885b686b5a2b5ba855062a052864060a885b686b5a2b5ba85a0524031438085b6a2b5ba85403186404310)) = box10627_8_gram3_run0 := by decide +kernel

private def box10627_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_8_gram3_run0.bind (run row10627Orientation.signs 1 0x5084))).map Grid.toRows)
private def box10627_8_gram3_run32 : Option (Grid 12) := box10627_8_gram3_run32Rows.map Grid.ofRows
private theorem box10627_8_gram3_run32_eq : (box10627_8_gram3_run0.bind (run row10627Orientation.signs 1 0x5084)) = box10627_8_gram3_run32 := by decide +kernel

private theorem box10627_8_gram3_run : box10627_8_gram1_right.bind (run row10627Orientation.signs 33 0x50848054506260525480856060a886b55062a052605260a885b686b5a2b5ba855062a052864060a885b686b5a2b5ba85a0524031438085b6a2b5ba85403186404310) = box10627_8_gram3_run32 :=
  run_from_eq row10627Orientation.signs 32 1 0x50848054506260525480856060a886b55062a052605260a885b686b5a2b5ba855062a052864060a885b686b5a2b5ba85a0524031438085b6a2b5ba85403186404310 box10627_8_gram3_run0_eq (box10627_8_gram3_run32_eq)

def box10627_8_gram3 : Tree 12 := .close 33 0x50848054506260525480856060a886b55062a052605260a885b686b5a2b5ba855062a052864060a885b686b5a2b5ba85a0524031438085b6a2b5ba85403186404310
private theorem box10627_8_gram3_checked : box10627_8_gram3.checkToFrom row10627Orientation.signs (fun _ => false) box10627_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box10627_8_gram3_run (by decide +kernel)

def box10627_8_gram1 : Tree 12 := .split 27 0x85b6403186a043804310a052403143804310a2b5ba8540314380431085b6403186a043804310a05240314310a2b5ba8585b686a0a052 4 6 (-116128698489512) box10627_8_gram2 box10627_8_gram3
private theorem box10627_8_gram1_checked : box10627_8_gram1.checkToFrom row10627Orientation.signs (fun _ => false) box10627_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box10627_8_gram1_run box10627_8_gram1_left_eq box10627_8_gram1_right_eq box10627_8_gram2_checked box10627_8_gram3_checked

private def box10627_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_8_gram0_right.bind (run row10627Orientation.signs 7 0x40834320421042a5403143804310))).map Grid.toRows)
private def box10627_8_gram4_run0 : Option (Grid 12) := box10627_8_gram4_run0Rows.map Grid.ofRows
private theorem box10627_8_gram4_run0_eq : (box10627_8_gram0_right.bind (run row10627Orientation.signs 7 0x40834320421042a5403143804310)) = box10627_8_gram4_run0 := by decide +kernel

private theorem box10627_8_gram4_run : box10627_8_gram0_right.bind (run row10627Orientation.signs 7 0x40834320421042a5403143804310) = box10627_8_gram4_run0 :=
  box10627_8_gram4_run0_eq

def box10627_8_gram4 : Tree 12 := .close 7 0x40834320421042a5403143804310
private theorem box10627_8_gram4_checked : box10627_8_gram4.checkToFrom row10627Orientation.signs (fun _ => false) box10627_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box10627_8_gram4_run (by decide +kernel)

def box10627_8_gram0 : Tree 12 := .split 38 0xa2b5ba85403143804310605240314380431032105062605240314380213043103210403143802130431032105062605240314380213043103210403121304310a08350626052403143803210 4 5 (116128698489512) box10627_8_gram1 box10627_8_gram4
private theorem box10627_8_gram0_checked : box10627_8_gram0.checkToFrom row10627Orientation.signs (fun _ => false) box10627_8_start = true :=
  Tree.checkToFrom_split_eq box10627_8_gram0_run box10627_8_gram0_left_eq box10627_8_gram0_right_eq box10627_8_gram1_checked box10627_8_gram4_checked

def box10627_8 : CoherenceTree 12 := .box box10627_8_gram0

theorem box10627_8_checked : box10627_8.withAngles row10627Pattern row10627Orientation.signs row10627Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10627Pattern) (s := row10627Orientation.signs) (cuts := row10627Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10627_8_gram0)
    box10627_8_start_eq box10627_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
