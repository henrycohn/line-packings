module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13176Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13176 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13176_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13176Pattern row13176Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box13176_8_start : Option (Grid 12) := box13176_8_startRows.map Grid.ofRows
private theorem box13176_8_start_eq : (some (angleStart row13176Pattern row13176Cuts (207851678114774, 208221114021707))) = box13176_8_start := by decide +kernel

private def box13176_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_8_start.bind (run row13176Orientation.signs 31 0x7054a25142514051213061baa154327076a5847561b465a4b1745174b0547054908386b964b993b854b754a7b1a751a7a9b6a8b597b451b4a17487b3a072))).map Grid.toRows)
private def box13176_8_gram0_run0 : Option (Grid 12) := box13176_8_gram0_run0Rows.map Grid.ofRows
private theorem box13176_8_gram0_run0_eq : (box13176_8_start.bind (run row13176Orientation.signs 31 0x7054a25142514051213061baa154327076a5847561b465a4b1745174b0547054908386b964b993b854b754a7b1a751a7a9b6a8b597b451b4a17487b3a072)) = box13176_8_gram0_run0 := by decide +kernel

private theorem box13176_8_gram0_run : box13176_8_start.bind (run row13176Orientation.signs 31 0x7054a25142514051213061baa154327076a5847561b465a4b1745174b0547054908386b964b993b854b754a7b1a751a7a9b6a8b597b451b4a17487b3a072) = box13176_8_gram0_run0 :=
  box13176_8_gram0_run0_eq

private def box13176_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_8_gram0_run0 0 0 1 6 (23799486039084) false).map Grid.toRows)
private def box13176_8_gram0_left : Option (Grid 12) := box13176_8_gram0_leftRows.map Grid.ofRows
private theorem box13176_8_gram0_left_eq : splitChild? row13176Orientation.signs box13176_8_gram0_run0 0 0 1 6 (23799486039084) false = box13176_8_gram0_left := by decide +kernel

private def box13176_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_8_gram0_run0 0 0 1 6 (23799486039084) true).map Grid.toRows)
private def box13176_8_gram0_right : Option (Grid 12) := box13176_8_gram0_rightRows.map Grid.ofRows
private theorem box13176_8_gram0_right_eq : splitChild? row13176Orientation.signs box13176_8_gram0_run0 0 0 1 6 (23799486039084) true = box13176_8_gram0_right := by decide +kernel

private def box13176_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_8_gram0_left.bind (run row13176Orientation.signs 30 0x654165212130321061a851a821a8649881a6a28684a582a581a5a875847582655174718386a165a1a861a85187b681a681a5a865617476a165a16451))).map Grid.toRows)
private def box13176_8_gram1_run0 : Option (Grid 12) := box13176_8_gram1_run0Rows.map Grid.ofRows
private theorem box13176_8_gram1_run0_eq : (box13176_8_gram0_left.bind (run row13176Orientation.signs 30 0x654165212130321061a851a821a8649881a6a28684a582a581a5a875847582655174718386a165a1a861a85187b681a681a5a865617476a165a16451)) = box13176_8_gram1_run0 := by decide +kernel

private theorem box13176_8_gram1_run : box13176_8_gram0_left.bind (run row13176Orientation.signs 30 0x654165212130321061a851a821a8649881a6a28684a582a581a5a875847582655174718386a165a1a861a85187b681a681a5a865617476a165a16451) = box13176_8_gram1_run0 :=
  box13176_8_gram1_run0_eq

def box13176_8_gram1 : Tree 12 := .close 30 0x654165212130321061a851a821a8649881a6a28684a582a581a5a875847582655174718386a165a1a861a85187b681a681a5a865617476a165a16451
private theorem box13176_8_gram1_checked : box13176_8_gram1.checkToFrom row13176Orientation.signs (fun _ => false) box13176_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box13176_8_gram1_run (by decide +kernel)

private def box13176_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_8_gram0_right.bind (run row13176Orientation.signs 5 0x97b642a6a27676a164a1))).map Grid.toRows)
private def box13176_8_gram2_run0 : Option (Grid 12) := box13176_8_gram2_run0Rows.map Grid.ofRows
private theorem box13176_8_gram2_run0_eq : (box13176_8_gram0_right.bind (run row13176Orientation.signs 5 0x97b642a6a27676a164a1)) = box13176_8_gram2_run0 := by decide +kernel

private theorem box13176_8_gram2_run : box13176_8_gram0_right.bind (run row13176Orientation.signs 5 0x97b642a6a27676a164a1) = box13176_8_gram2_run0 :=
  box13176_8_gram2_run0_eq

private def box13176_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_8_gram2_run0 0 0 0 9 (-58060970106286) false).map Grid.toRows)
private def box13176_8_gram2_left : Option (Grid 12) := box13176_8_gram2_leftRows.map Grid.ofRows
private theorem box13176_8_gram2_left_eq : splitChild? row13176Orientation.signs box13176_8_gram2_run0 0 0 0 9 (-58060970106286) false = box13176_8_gram2_left := by decide +kernel

private def box13176_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_8_gram2_run0 0 0 0 9 (-58060970106286) true).map Grid.toRows)
private def box13176_8_gram2_right : Option (Grid 12) := box13176_8_gram2_rightRows.map Grid.ofRows
private theorem box13176_8_gram2_right_eq : splitChild? row13176Orientation.signs box13176_8_gram2_run0 0 0 0 9 (-58060970106286) true = box13176_8_gram2_right := by decide +kernel

private def box13176_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_8_gram2_left.bind (run row13176Orientation.signs 1 0xb093))).map Grid.toRows)
private def box13176_8_gram3_run0 : Option (Grid 12) := box13176_8_gram3_run0Rows.map Grid.ofRows
private theorem box13176_8_gram3_run0_eq : (box13176_8_gram2_left.bind (run row13176Orientation.signs 1 0xb093)) = box13176_8_gram3_run0 := by decide +kernel

private theorem box13176_8_gram3_run : box13176_8_gram2_left.bind (run row13176Orientation.signs 1 0xb093) = box13176_8_gram3_run0 :=
  box13176_8_gram3_run0_eq

private def box13176_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_8_gram3_run0 0 0 2 4 (-33189593842036) false).map Grid.toRows)
private def box13176_8_gram3_left : Option (Grid 12) := box13176_8_gram3_leftRows.map Grid.ofRows
private theorem box13176_8_gram3_left_eq : splitChild? row13176Orientation.signs box13176_8_gram3_run0 0 0 2 4 (-33189593842036) false = box13176_8_gram3_left := by decide +kernel

private def box13176_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13176Orientation.signs box13176_8_gram3_run0 0 0 2 4 (-33189593842036) true).map Grid.toRows)
private def box13176_8_gram3_right : Option (Grid 12) := box13176_8_gram3_rightRows.map Grid.ofRows
private theorem box13176_8_gram3_right_eq : splitChild? row13176Orientation.signs box13176_8_gram3_run0 0 0 2 4 (-33189593842036) true = box13176_8_gram3_right := by decide +kernel

private def box13176_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_8_gram3_left.bind (run row13176Orientation.signs 9 0x328082b932b992b692a6928682b5b254a254))).map Grid.toRows)
private def box13176_8_gram4_run0 : Option (Grid 12) := box13176_8_gram4_run0Rows.map Grid.ofRows
private theorem box13176_8_gram4_run0_eq : (box13176_8_gram3_left.bind (run row13176Orientation.signs 9 0x328082b932b992b692a6928682b5b254a254)) = box13176_8_gram4_run0 := by decide +kernel

private theorem box13176_8_gram4_run : box13176_8_gram3_left.bind (run row13176Orientation.signs 9 0x328082b932b992b692a6928682b5b254a254) = box13176_8_gram4_run0 :=
  box13176_8_gram4_run0_eq

def box13176_8_gram4 : Tree 12 := .close 9 0x328082b932b992b692a6928682b5b254a254
private theorem box13176_8_gram4_checked : box13176_8_gram4.checkToFrom row13176Orientation.signs (fun _ => false) box13176_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box13176_8_gram4_run (by decide +kernel)

private def box13176_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_8_gram3_right.bind (run row13176Orientation.signs 7 0xa261a25121306120321060b82154))).map Grid.toRows)
private def box13176_8_gram5_run0 : Option (Grid 12) := box13176_8_gram5_run0Rows.map Grid.ofRows
private theorem box13176_8_gram5_run0_eq : (box13176_8_gram3_right.bind (run row13176Orientation.signs 7 0xa261a25121306120321060b82154)) = box13176_8_gram5_run0 := by decide +kernel

private theorem box13176_8_gram5_run : box13176_8_gram3_right.bind (run row13176Orientation.signs 7 0xa261a25121306120321060b82154) = box13176_8_gram5_run0 :=
  box13176_8_gram5_run0_eq

def box13176_8_gram5 : Tree 12 := .close 7 0xa261a25121306120321060b82154
private theorem box13176_8_gram5_checked : box13176_8_gram5.checkToFrom row13176Orientation.signs (fun _ => false) box13176_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box13176_8_gram5_run (by decide +kernel)

def box13176_8_gram3 : Tree 12 := .split 1 0xb093 2 4 (-33189593842036) box13176_8_gram4 box13176_8_gram5
private theorem box13176_8_gram3_checked : box13176_8_gram3.checkToFrom row13176Orientation.signs (fun _ => false) box13176_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box13176_8_gram3_run box13176_8_gram3_left_eq box13176_8_gram3_right_eq box13176_8_gram4_checked box13176_8_gram5_checked

private def box13176_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_8_gram2_right.bind (run row13176Orientation.signs 32 0xa210219792a6a296a086a9859785928595a4a9849184a974a8548254a054718397436052a251504121304310a9b865a8409881a5b875a8758475875440713270874070938490974090b860b8b07440717093))).map Grid.toRows)
private def box13176_8_gram6_run0 : Option (Grid 12) := box13176_8_gram6_run0Rows.map Grid.ofRows
private theorem box13176_8_gram6_run0_eq : (box13176_8_gram2_right.bind (run row13176Orientation.signs 32 0xa210219792a6a296a086a9859785928595a4a9849184a974a8548254a054718397436052a251504121304310a9b865a8409881a5b875a8758475875440713270874070938490974090b860b8b07440717093)) = box13176_8_gram6_run0 := by decide +kernel

private def box13176_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13176_8_gram6_run0.bind (run row13176Orientation.signs 9 0xa210219792a6a296a086a9859785928595a4))).map Grid.toRows)
private def box13176_8_gram6_run32 : Option (Grid 12) := box13176_8_gram6_run32Rows.map Grid.ofRows
private theorem box13176_8_gram6_run32_eq : (box13176_8_gram6_run0.bind (run row13176Orientation.signs 9 0xa210219792a6a296a086a9859785928595a4)) = box13176_8_gram6_run32 := by decide +kernel

private theorem box13176_8_gram6_run : box13176_8_gram2_right.bind (run row13176Orientation.signs 41 0xa210219792a6a296a086a9859785928595a4a9849184a974a8548254a054718397436052a251504121304310a9b865a8409881a5b875a8758475875440713270874070938490974090b860b8b07440717093) = box13176_8_gram6_run32 :=
  run_from_eq row13176Orientation.signs 32 9 0xa210219792a6a296a086a9859785928595a4a9849184a974a8548254a054718397436052a251504121304310a9b865a8409881a5b875a8758475875440713270874070938490974090b860b8b07440717093 box13176_8_gram6_run0_eq (box13176_8_gram6_run32_eq)

def box13176_8_gram6 : Tree 12 := .close 41 0xa210219792a6a296a086a9859785928595a4a9849184a974a8548254a054718397436052a251504121304310a9b865a8409881a5b875a8758475875440713270874070938490974090b860b8b07440717093
private theorem box13176_8_gram6_checked : box13176_8_gram6.checkToFrom row13176Orientation.signs (fun _ => false) box13176_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box13176_8_gram6_run (by decide +kernel)

def box13176_8_gram2 : Tree 12 := .split 5 0x97b642a6a27676a164a1 0 9 (-58060970106286) box13176_8_gram3 box13176_8_gram6
private theorem box13176_8_gram2_checked : box13176_8_gram2.checkToFrom row13176Orientation.signs (fun _ => false) box13176_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box13176_8_gram2_run box13176_8_gram2_left_eq box13176_8_gram2_right_eq box13176_8_gram3_checked box13176_8_gram6_checked

def box13176_8_gram0 : Tree 12 := .split 31 0x7054a25142514051213061baa154327076a5847561b465a4b1745174b0547054908386b964b993b854b754a7b1a751a7a9b6a8b597b451b4a17487b3a072 1 6 (23799486039084) box13176_8_gram1 box13176_8_gram2
private theorem box13176_8_gram0_checked : box13176_8_gram0.checkToFrom row13176Orientation.signs (fun _ => false) box13176_8_start = true :=
  Tree.checkToFrom_split_eq box13176_8_gram0_run box13176_8_gram0_left_eq box13176_8_gram0_right_eq box13176_8_gram1_checked box13176_8_gram2_checked

def box13176_8 : CoherenceTree 12 := .box box13176_8_gram0

theorem box13176_8_checked : box13176_8.withAngles row13176Pattern row13176Orientation.signs row13176Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13176Pattern) (s := row13176Orientation.signs) (cuts := row13176Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box13176_8_gram0)
    box13176_8_start_eq box13176_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
