module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part21.Row10627Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10627 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10627_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10627Pattern row10627Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box10627_9_start : Option (Grid 12) := box10627_9_startRows.map Grid.ofRows
private theorem box10627_9_start_eq : (some (angleStart row10627Pattern row10627Cuts (207851678114774, 208221114021707))) = box10627_9_start := by decide +kernel

private def box10627_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_9_start.bind (run row10627Orientation.signs 32 0x40314380431060524031438043103210403143802130431032104031438021304310321040314380213043103210a2b5ba85506260524031438021304310a08350626052403143803210))).map Grid.toRows)
private def box10627_9_gram0_run0 : Option (Grid 12) := box10627_9_gram0_run0Rows.map Grid.ofRows
private theorem box10627_9_gram0_run0_eq : (box10627_9_start.bind (run row10627Orientation.signs 32 0x40314380431060524031438043103210403143802130431032104031438021304310321040314380213043103210a2b5ba85506260524031438021304310a08350626052403143803210)) = box10627_9_gram0_run0 := by decide +kernel

private def box10627_9_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_9_gram0_run0.bind (run row10627Orientation.signs 5 0x40314380431060524031))).map Grid.toRows)
private def box10627_9_gram0_run32 : Option (Grid 12) := box10627_9_gram0_run32Rows.map Grid.ofRows
private theorem box10627_9_gram0_run32_eq : (box10627_9_gram0_run0.bind (run row10627Orientation.signs 5 0x40314380431060524031)) = box10627_9_gram0_run32 := by decide +kernel

private theorem box10627_9_gram0_run : box10627_9_start.bind (run row10627Orientation.signs 37 0x40314380431060524031438043103210403143802130431032104031438021304310321040314380213043103210a2b5ba85506260524031438021304310a08350626052403143803210) = box10627_9_gram0_run32 :=
  run_from_eq row10627Orientation.signs 32 5 0x40314380431060524031438043103210403143802130431032104031438021304310321040314380213043103210a2b5ba85506260524031438021304310a08350626052403143803210 box10627_9_gram0_run0_eq (box10627_9_gram0_run32_eq)

private def box10627_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_9_gram0_run32 0 0 4 5 (116858542213402) false).map Grid.toRows)
private def box10627_9_gram0_left : Option (Grid 12) := box10627_9_gram0_leftRows.map Grid.ofRows
private theorem box10627_9_gram0_left_eq : splitChild? row10627Orientation.signs box10627_9_gram0_run32 0 0 4 5 (116858542213402) false = box10627_9_gram0_left := by decide +kernel

private def box10627_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_9_gram0_run32 0 0 4 5 (116858542213402) true).map Grid.toRows)
private def box10627_9_gram0_right : Option (Grid 12) := box10627_9_gram0_rightRows.map Grid.ofRows
private theorem box10627_9_gram0_right_eq : splitChild? row10627Orientation.signs box10627_9_gram0_run32 0 0 4 5 (116858542213402) true = box10627_9_gram0_right := by decide +kernel

private def box10627_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_9_gram0_left.bind (run row10627Orientation.signs 10 0x403186a043804310a052a2b5ba8585b686a0a052))).map Grid.toRows)
private def box10627_9_gram1_run0 : Option (Grid 12) := box10627_9_gram1_run0Rows.map Grid.ofRows
private theorem box10627_9_gram1_run0_eq : (box10627_9_gram0_left.bind (run row10627Orientation.signs 10 0x403186a043804310a052a2b5ba8585b686a0a052)) = box10627_9_gram1_run0 := by decide +kernel

private theorem box10627_9_gram1_run : box10627_9_gram0_left.bind (run row10627Orientation.signs 10 0x403186a043804310a052a2b5ba8585b686a0a052) = box10627_9_gram1_run0 :=
  box10627_9_gram1_run0_eq

private def box10627_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_9_gram1_run0 0 0 4 6 (-116858542213403) false).map Grid.toRows)
private def box10627_9_gram1_left : Option (Grid 12) := box10627_9_gram1_leftRows.map Grid.ofRows
private theorem box10627_9_gram1_left_eq : splitChild? row10627Orientation.signs box10627_9_gram1_run0 0 0 4 6 (-116858542213403) false = box10627_9_gram1_left := by decide +kernel

private def box10627_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10627Orientation.signs box10627_9_gram1_run0 0 0 4 6 (-116858542213403) true).map Grid.toRows)
private def box10627_9_gram1_right : Option (Grid 12) := box10627_9_gram1_rightRows.map Grid.ofRows
private theorem box10627_9_gram1_right_eq : splitChild? row10627Orientation.signs box10627_9_gram1_run0 0 0 4 6 (-116858542213403) true = box10627_9_gram1_right := by decide +kernel

private def box10627_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_9_gram1_left.bind (run row10627Orientation.signs 32 0x86b58654548085608650854060a886b550626052548060a885b686b55062a0526052865085b65062605286a060a886b5a2b5ba855062a052605260a885b686b5a2b5ba85506260a885b686b5a05285b686b5a2b5ba8585b686b585b686a4))).map Grid.toRows)
private def box10627_9_gram2_run0 : Option (Grid 12) := box10627_9_gram2_run0Rows.map Grid.ofRows
private theorem box10627_9_gram2_run0_eq : (box10627_9_gram1_left.bind (run row10627Orientation.signs 32 0x86b58654548085608650854060a886b550626052548060a885b686b55062a0526052865085b65062605286a060a886b5a2b5ba855062a052605260a885b686b5a2b5ba85506260a885b686b5a05285b686b5a2b5ba8585b686b585b686a4)) = box10627_9_gram2_run0 := by decide +kernel

private def box10627_9_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_9_gram2_run0.bind (run row10627Orientation.signs 15 0x86b58654548085608650854060a886b550626052548060a885b686b55062))).map Grid.toRows)
private def box10627_9_gram2_run32 : Option (Grid 12) := box10627_9_gram2_run32Rows.map Grid.ofRows
private theorem box10627_9_gram2_run32_eq : (box10627_9_gram2_run0.bind (run row10627Orientation.signs 15 0x86b58654548085608650854060a886b550626052548060a885b686b55062)) = box10627_9_gram2_run32 := by decide +kernel

private theorem box10627_9_gram2_run : box10627_9_gram1_left.bind (run row10627Orientation.signs 47 0x86b58654548085608650854060a886b550626052548060a885b686b55062a0526052865085b65062605286a060a886b5a2b5ba855062a052605260a885b686b5a2b5ba85506260a885b686b5a05285b686b5a2b5ba8585b686b585b686a4) = box10627_9_gram2_run32 :=
  run_from_eq row10627Orientation.signs 32 15 0x86b58654548085608650854060a886b550626052548060a885b686b55062a0526052865085b65062605286a060a886b5a2b5ba855062a052605260a885b686b5a2b5ba85506260a885b686b5a05285b686b5a2b5ba8585b686b585b686a4 box10627_9_gram2_run0_eq (box10627_9_gram2_run32_eq)

def box10627_9_gram2 : Tree 12 := .close 47 0x86b58654548085608650854060a886b550626052548060a885b686b55062a0526052865085b65062605286a060a886b5a2b5ba855062a052605260a885b686b5a2b5ba85506260a885b686b5a05285b686b5a2b5ba8585b686b585b686a4
private theorem box10627_9_gram2_checked : box10627_9_gram2.checkToFrom row10627Orientation.signs (fun _ => false) box10627_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box10627_9_gram2_run (by decide +kernel)

private def box10627_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_9_gram1_right.bind (run row10627Orientation.signs 24 0x408686b560528650854060845062605260a885b686b55062a05260a885b686b5a2b5ba85864085b64031438086404310))).map Grid.toRows)
private def box10627_9_gram3_run0 : Option (Grid 12) := box10627_9_gram3_run0Rows.map Grid.ofRows
private theorem box10627_9_gram3_run0_eq : (box10627_9_gram1_right.bind (run row10627Orientation.signs 24 0x408686b560528650854060845062605260a885b686b55062a05260a885b686b5a2b5ba85864085b64031438086404310)) = box10627_9_gram3_run0 := by decide +kernel

private theorem box10627_9_gram3_run : box10627_9_gram1_right.bind (run row10627Orientation.signs 24 0x408686b560528650854060845062605260a885b686b55062a05260a885b686b5a2b5ba85864085b64031438086404310) = box10627_9_gram3_run0 :=
  box10627_9_gram3_run0_eq

def box10627_9_gram3 : Tree 12 := .close 24 0x408686b560528650854060845062605260a885b686b55062a05260a885b686b5a2b5ba85864085b64031438086404310
private theorem box10627_9_gram3_checked : box10627_9_gram3.checkToFrom row10627Orientation.signs (fun _ => false) box10627_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box10627_9_gram3_run (by decide +kernel)

def box10627_9_gram1 : Tree 12 := .split 10 0x403186a043804310a052a2b5ba8585b686a0a052 4 6 (-116858542213403) box10627_9_gram2 box10627_9_gram3
private theorem box10627_9_gram1_checked : box10627_9_gram1.checkToFrom row10627Orientation.signs (fun _ => false) box10627_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box10627_9_gram1_run box10627_9_gram1_left_eq box10627_9_gram1_right_eq box10627_9_gram2_checked box10627_9_gram3_checked

private def box10627_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10627_9_gram0_right.bind (run row10627Orientation.signs 7 0x40834320421042a5403143804310))).map Grid.toRows)
private def box10627_9_gram4_run0 : Option (Grid 12) := box10627_9_gram4_run0Rows.map Grid.ofRows
private theorem box10627_9_gram4_run0_eq : (box10627_9_gram0_right.bind (run row10627Orientation.signs 7 0x40834320421042a5403143804310)) = box10627_9_gram4_run0 := by decide +kernel

private theorem box10627_9_gram4_run : box10627_9_gram0_right.bind (run row10627Orientation.signs 7 0x40834320421042a5403143804310) = box10627_9_gram4_run0 :=
  box10627_9_gram4_run0_eq

def box10627_9_gram4 : Tree 12 := .close 7 0x40834320421042a5403143804310
private theorem box10627_9_gram4_checked : box10627_9_gram4.checkToFrom row10627Orientation.signs (fun _ => false) box10627_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box10627_9_gram4_run (by decide +kernel)

def box10627_9_gram0 : Tree 12 := .split 37 0x40314380431060524031438043103210403143802130431032104031438021304310321040314380213043103210a2b5ba85506260524031438021304310a08350626052403143803210 4 5 (116858542213402) box10627_9_gram1 box10627_9_gram4
private theorem box10627_9_gram0_checked : box10627_9_gram0.checkToFrom row10627Orientation.signs (fun _ => false) box10627_9_start = true :=
  Tree.checkToFrom_split_eq box10627_9_gram0_run box10627_9_gram0_left_eq box10627_9_gram0_right_eq box10627_9_gram1_checked box10627_9_gram4_checked

def box10627_9 : CoherenceTree 12 := .box box10627_9_gram0

theorem box10627_9_checked : box10627_9.withAngles row10627Pattern row10627Orientation.signs row10627Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10627Pattern) (s := row10627Orientation.signs) (cuts := row10627Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box10627_9_gram0)
    box10627_9_start_eq box10627_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
