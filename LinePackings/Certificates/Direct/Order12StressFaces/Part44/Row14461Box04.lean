module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14461 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14461_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14461Pattern row14461Cuts (207482242207841, 208221114021707)))).map Grid.toRows)
private def box14461_4_start : Option (Grid 12) := box14461_4_startRows.map Grid.ofRows
private theorem box14461_4_start_eq : (some (angleStart row14461Pattern row14461Cuts (207482242207841, 208221114021707))) = box14461_4_start := by decide +kernel

private def box14461_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_4_start.bind (run row14461Orientation.signs 32 0x72b96194a1848643b04354a8a8b7a5b76497b097b387b6a46094ba84748375b8b89764978490b9402130431075b37483b0434081b041849032604310b387b187768340818490b897b697b097b893438140817230))).map Grid.toRows)
private def box14461_4_gram0_run0 : Option (Grid 12) := box14461_4_gram0_run0Rows.map Grid.ofRows
private theorem box14461_4_gram0_run0_eq : (box14461_4_start.bind (run row14461Orientation.signs 32 0x72b96194a1848643b04354a8a8b7a5b76497b097b387b6a46094ba84748375b8b89764978490b9402130431075b37483b0434081b041849032604310b387b187768340818490b897b697b097b893438140817230)) = box14461_4_gram0_run0 := by decide +kernel

private def box14461_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_4_gram0_run0.bind (run row14461Orientation.signs 10 0x72b96194a1848643b04354a8a8b7a5b76497b097))).map Grid.toRows)
private def box14461_4_gram0_run32 : Option (Grid 12) := box14461_4_gram0_run32Rows.map Grid.ofRows
private theorem box14461_4_gram0_run32_eq : (box14461_4_gram0_run0.bind (run row14461Orientation.signs 10 0x72b96194a1848643b04354a8a8b7a5b76497b097)) = box14461_4_gram0_run32 := by decide +kernel

private theorem box14461_4_gram0_run : box14461_4_start.bind (run row14461Orientation.signs 42 0x72b96194a1848643b04354a8a8b7a5b76497b097b387b6a46094ba84748375b8b89764978490b9402130431075b37483b0434081b041849032604310b387b187768340818490b897b697b097b893438140817230) = box14461_4_gram0_run32 :=
  run_from_eq row14461Orientation.signs 32 10 0x72b96194a1848643b04354a8a8b7a5b76497b097b387b6a46094ba84748375b8b89764978490b9402130431075b37483b0434081b041849032604310b387b187768340818490b897b697b097b893438140817230 box14461_4_gram0_run0_eq (box14461_4_gram0_run32_eq)

private def box14461_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14461Orientation.signs box14461_4_gram0_run32 0 0 2 4 (-27156350213075) false).map Grid.toRows)
private def box14461_4_gram0_left : Option (Grid 12) := box14461_4_gram0_leftRows.map Grid.ofRows
private theorem box14461_4_gram0_left_eq : splitChild? row14461Orientation.signs box14461_4_gram0_run32 0 0 2 4 (-27156350213075) false = box14461_4_gram0_left := by decide +kernel

private def box14461_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14461Orientation.signs box14461_4_gram0_run32 0 0 2 4 (-27156350213075) true).map Grid.toRows)
private def box14461_4_gram0_right : Option (Grid 12) := box14461_4_gram0_rightRows.map Grid.ofRows
private theorem box14461_4_gram0_right_eq : splitChild? row14461Orientation.signs box14461_4_gram0_run32 0 0 2 4 (-27156350213075) true = box14461_4_gram0_right := by decide +kernel

private def box14461_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_4_gram0_left.bind (run row14461Orientation.signs 32 0x42a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a284869776a1613082b55084603232b0b897b285825465b354b342b0b9402140))).map Grid.toRows)
private def box14461_4_gram1_run0 : Option (Grid 12) := box14461_4_gram1_run0Rows.map Grid.ofRows
private theorem box14461_4_gram1_run0_eq : (box14461_4_gram0_left.bind (run row14461Orientation.signs 32 0x42a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a284869776a1613082b55084603232b0b897b285825465b354b342b0b9402140)) = box14461_4_gram1_run0 := by decide +kernel

private def box14461_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_4_gram1_run0.bind (run row14461Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box14461_4_gram1_run32 : Option (Grid 12) := box14461_4_gram1_run32Rows.map Grid.ofRows
private theorem box14461_4_gram1_run32_eq : (box14461_4_gram1_run0.bind (run row14461Orientation.signs 1 0x42a6)) = box14461_4_gram1_run32 := by decide +kernel

private theorem box14461_4_gram1_run : box14461_4_gram0_left.bind (run row14461Orientation.signs 33 0x42a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a284869776a1613082b55084603232b0b897b285825465b354b342b0b9402140) = box14461_4_gram1_run32 :=
  run_from_eq row14461Orientation.signs 32 1 0x42a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a284869776a1613082b55084603232b0b897b285825465b354b342b0b9402140 box14461_4_gram1_run0_eq (box14461_4_gram1_run32_eq)

private def box14461_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14461Orientation.signs box14461_4_gram1_run32 0 0 1 6 (-24189957698067) false).map Grid.toRows)
private def box14461_4_gram1_left : Option (Grid 12) := box14461_4_gram1_leftRows.map Grid.ofRows
private theorem box14461_4_gram1_left_eq : splitChild? row14461Orientation.signs box14461_4_gram1_run32 0 0 1 6 (-24189957698067) false = box14461_4_gram1_left := by decide +kernel

private def box14461_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14461Orientation.signs box14461_4_gram1_run32 0 0 1 6 (-24189957698067) true).map Grid.toRows)
private def box14461_4_gram1_right : Option (Grid 12) := box14461_4_gram1_rightRows.map Grid.ofRows
private theorem box14461_4_gram1_right_eq : splitChild? row14461Orientation.signs box14461_4_gram1_run32 0 0 1 6 (-24189957698067) true = box14461_4_gram1_right := by decide +kernel

private def box14461_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_4_gram1_left.bind (run row14461Orientation.signs 31 0xb085b0438043506243b060b9b08565b3b653506265323240652060b9b697639742a6a28465b3506276a1648160b9b6978697619742a6a28486a176a16481))).map Grid.toRows)
private def box14461_4_gram2_run0 : Option (Grid 12) := box14461_4_gram2_run0Rows.map Grid.ofRows
private theorem box14461_4_gram2_run0_eq : (box14461_4_gram1_left.bind (run row14461Orientation.signs 31 0xb085b0438043506243b060b9b08565b3b653506265323240652060b9b697639742a6a28465b3506276a1648160b9b6978697619742a6a28486a176a16481)) = box14461_4_gram2_run0 := by decide +kernel

private theorem box14461_4_gram2_run : box14461_4_gram1_left.bind (run row14461Orientation.signs 31 0xb085b0438043506243b060b9b08565b3b653506265323240652060b9b697639742a6a28465b3506276a1648160b9b6978697619742a6a28486a176a16481) = box14461_4_gram2_run0 :=
  box14461_4_gram2_run0_eq

def box14461_4_gram2 : Tree 12 := .close 31 0xb085b0438043506243b060b9b08565b3b653506265323240652060b9b697639742a6a28465b3506276a1648160b9b6978697619742a6a28486a176a16481
private theorem box14461_4_gram2_checked : box14461_4_gram2.checkToFrom row14461Orientation.signs (fun _ => false) box14461_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box14461_4_gram2_run (by decide +kernel)

private def box14461_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_4_gram1_right.bind (run row14461Orientation.signs 11 0x31202176726376a132616120321060b92176b6a46431))).map Grid.toRows)
private def box14461_4_gram3_run0 : Option (Grid 12) := box14461_4_gram3_run0Rows.map Grid.ofRows
private theorem box14461_4_gram3_run0_eq : (box14461_4_gram1_right.bind (run row14461Orientation.signs 11 0x31202176726376a132616120321060b92176b6a46431)) = box14461_4_gram3_run0 := by decide +kernel

private theorem box14461_4_gram3_run : box14461_4_gram1_right.bind (run row14461Orientation.signs 11 0x31202176726376a132616120321060b92176b6a46431) = box14461_4_gram3_run0 :=
  box14461_4_gram3_run0_eq

def box14461_4_gram3 : Tree 12 := .close 11 0x31202176726376a132616120321060b92176b6a46431
private theorem box14461_4_gram3_checked : box14461_4_gram3.checkToFrom row14461Orientation.signs (fun _ => false) box14461_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box14461_4_gram3_run (by decide +kernel)

def box14461_4_gram1 : Tree 12 := .split 33 0x42a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a28442a6a284869776a1613082b55084603232b0b897b285825465b354b342b0b9402140 1 6 (-24189957698067) box14461_4_gram2 box14461_4_gram3
private theorem box14461_4_gram1_checked : box14461_4_gram1.checkToFrom row14461Orientation.signs (fun _ => false) box14461_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box14461_4_gram1_run box14461_4_gram1_left_eq box14461_4_gram1_right_eq box14461_4_gram2_checked box14461_4_gram3_checked

private def box14461_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_4_gram0_right.bind (run row14461Orientation.signs 8 0x2084825454b342b3b253324043204210))).map Grid.toRows)
private def box14461_4_gram4_run0 : Option (Grid 12) := box14461_4_gram4_run0Rows.map Grid.ofRows
private theorem box14461_4_gram4_run0_eq : (box14461_4_gram0_right.bind (run row14461Orientation.signs 8 0x2084825454b342b3b253324043204210)) = box14461_4_gram4_run0 := by decide +kernel

private theorem box14461_4_gram4_run : box14461_4_gram0_right.bind (run row14461Orientation.signs 8 0x2084825454b342b3b253324043204210) = box14461_4_gram4_run0 :=
  box14461_4_gram4_run0_eq

def box14461_4_gram4 : Tree 12 := .close 8 0x2084825454b342b3b253324043204210
private theorem box14461_4_gram4_checked : box14461_4_gram4.checkToFrom row14461Orientation.signs (fun _ => false) box14461_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box14461_4_gram4_run (by decide +kernel)

def box14461_4_gram0 : Tree 12 := .split 42 0x72b96194a1848643b04354a8a8b7a5b76497b097b387b6a46094ba84748375b8b89764978490b9402130431075b37483b0434081b041849032604310b387b187768340818490b897b697b097b893438140817230 2 4 (-27156350213075) box14461_4_gram1 box14461_4_gram4
private theorem box14461_4_gram0_checked : box14461_4_gram0.checkToFrom row14461Orientation.signs (fun _ => false) box14461_4_start = true :=
  Tree.checkToFrom_split_eq box14461_4_gram0_run box14461_4_gram0_left_eq box14461_4_gram0_right_eq box14461_4_gram1_checked box14461_4_gram4_checked

def box14461_4 : CoherenceTree 12 := .box box14461_4_gram0

theorem box14461_4_checked : box14461_4.withAngles row14461Pattern row14461Orientation.signs row14461Cuts
    (fun _ _ => false) (207482242207841, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14461Pattern) (s := row14461Orientation.signs) (cuts := row14461Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 208221114021707)) (t := box14461_4_gram0)
    box14461_4_start_eq box14461_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
