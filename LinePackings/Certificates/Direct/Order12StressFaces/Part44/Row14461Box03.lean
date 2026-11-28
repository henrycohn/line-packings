module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part44.Row14461Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14461 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14461_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14461Pattern row14461Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box14461_3_start : Option (Grid 12) := box14461_3_startRows.map Grid.ofRows
private theorem box14461_3_start_eq : (some (angleStart row14461Pattern row14461Cuts (206743370393976, 207482242207841))) = box14461_3_start := by decide +kernel

private def box14461_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_3_start.bind (run row14461Orientation.signs 32 0xa8b7b8976497b38782b5ba84a184508454b3748380433260b9402130431060b9a8b7b897b097b387b6a4ba84408184903260b940b8976497b0977483b043804360323260b940431054a8a8b7a5b7ba8475b3b04360434081b04184904310b387b1874081849075b8b897b697b097b89343814081))).map Grid.toRows)
private def box14461_3_gram0_run0 : Option (Grid 12) := box14461_3_gram0_run0Rows.map Grid.ofRows
private theorem box14461_3_gram0_run0_eq : (box14461_3_start.bind (run row14461Orientation.signs 32 0xa8b7b8976497b38782b5ba84a184508454b3748380433260b9402130431060b9a8b7b897b097b387b6a4ba84408184903260b940b8976497b0977483b043804360323260b940431054a8a8b7a5b7ba8475b3b04360434081b04184904310b387b1874081849075b8b897b697b097b89343814081)) = box14461_3_gram0_run0 := by decide +kernel

private def box14461_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_3_gram0_run0.bind (run row14461Orientation.signs 26 0xa8b7b8976497b38782b5ba84a184508454b3748380433260b9402130431060b9a8b7b897b097b387b6a4ba84408184903260b940))).map Grid.toRows)
private def box14461_3_gram0_run32 : Option (Grid 12) := box14461_3_gram0_run32Rows.map Grid.ofRows
private theorem box14461_3_gram0_run32_eq : (box14461_3_gram0_run0.bind (run row14461Orientation.signs 26 0xa8b7b8976497b38782b5ba84a184508454b3748380433260b9402130431060b9a8b7b897b097b387b6a4ba84408184903260b940)) = box14461_3_gram0_run32 := by decide +kernel

private theorem box14461_3_gram0_run : box14461_3_start.bind (run row14461Orientation.signs 58 0xa8b7b8976497b38782b5ba84a184508454b3748380433260b9402130431060b9a8b7b897b097b387b6a4ba84408184903260b940b8976497b0977483b043804360323260b940431054a8a8b7a5b7ba8475b3b04360434081b04184904310b387b1874081849075b8b897b697b097b89343814081) = box14461_3_gram0_run32 :=
  run_from_eq row14461Orientation.signs 32 26 0xa8b7b8976497b38782b5ba84a184508454b3748380433260b9402130431060b9a8b7b897b097b387b6a4ba84408184903260b940b8976497b0977483b043804360323260b940431054a8a8b7a5b7ba8475b3b04360434081b04184904310b387b1874081849075b8b897b697b097b89343814081 box14461_3_gram0_run0_eq (box14461_3_gram0_run32_eq)

private def box14461_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14461Orientation.signs box14461_3_gram0_run32 0 0 2 4 (-31927453239877) false).map Grid.toRows)
private def box14461_3_gram0_left : Option (Grid 12) := box14461_3_gram0_leftRows.map Grid.ofRows
private theorem box14461_3_gram0_left_eq : splitChild? row14461Orientation.signs box14461_3_gram0_run32 0 0 2 4 (-31927453239877) false = box14461_3_gram0_left := by decide +kernel

private def box14461_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14461Orientation.signs box14461_3_gram0_run32 0 0 2 4 (-31927453239877) true).map Grid.toRows)
private def box14461_3_gram0_right : Option (Grid 12) := box14461_3_gram0_rightRows.map Grid.ofRows
private theorem box14461_3_gram0_right_eq : splitChild? row14461Orientation.signs box14461_3_gram0_run32 0 0 2 4 (-31927453239877) true = box14461_3_gram0_right := by decide +kernel

private def box14461_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_3_gram0_left.bind (run row14461Orientation.signs 32 0x432032b992b642a6a296b285b6a4ba84a2844263b65365326432a9718490b940924082403240b897b0974296408192b08490b9406420431060b9b09792a64296a28465b3b2539143b043804360324081a97192b08490b94032404310a8b7b097b38792a642a682b5b285b6a4ba84a284a1848254b0434081a97142b08490))).map Grid.toRows)
private def box14461_3_gram1_run0 : Option (Grid 12) := box14461_3_gram1_run0Rows.map Grid.ofRows
private theorem box14461_3_gram1_run0_eq : (box14461_3_gram0_left.bind (run row14461Orientation.signs 32 0x432032b992b642a6a296b285b6a4ba84a2844263b65365326432a9718490b940924082403240b897b0974296408192b08490b9406420431060b9b09792a64296a28465b3b2539143b043804360324081a97192b08490b94032404310a8b7b097b38792a642a682b5b285b6a4ba84a284a1848254b0434081a97142b08490)) = box14461_3_gram1_run0 := by decide +kernel

private def box14461_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_3_gram1_run0.bind (run row14461Orientation.signs 31 0x432032b992b642a6a296b285b6a4ba84a2844263b65365326432a9718490b940924082403240b897b0974296408192b08490b9406420431060b9b09792a6))).map Grid.toRows)
private def box14461_3_gram1_run32 : Option (Grid 12) := box14461_3_gram1_run32Rows.map Grid.ofRows
private theorem box14461_3_gram1_run32_eq : (box14461_3_gram1_run0.bind (run row14461Orientation.signs 31 0x432032b992b642a6a296b285b6a4ba84a2844263b65365326432a9718490b940924082403240b897b0974296408192b08490b9406420431060b9b09792a6)) = box14461_3_gram1_run32 := by decide +kernel

private theorem box14461_3_gram1_run : box14461_3_gram0_left.bind (run row14461Orientation.signs 63 0x432032b992b642a6a296b285b6a4ba84a2844263b65365326432a9718490b940924082403240b897b0974296408192b08490b9406420431060b9b09792a64296a28465b3b2539143b043804360324081a97192b08490b94032404310a8b7b097b38792a642a682b5b285b6a4ba84a284a1848254b0434081a97142b08490) = box14461_3_gram1_run32 :=
  run_from_eq row14461Orientation.signs 32 31 0x432032b992b642a6a296b285b6a4ba84a2844263b65365326432a9718490b940924082403240b897b0974296408192b08490b9406420431060b9b09792a64296a28465b3b2539143b043804360324081a97192b08490b94032404310a8b7b097b38792a642a682b5b285b6a4ba84a284a1848254b0434081a97142b08490 box14461_3_gram1_run0_eq (box14461_3_gram1_run32_eq)

def box14461_3_gram1 : Tree 12 := .close 63 0x432032b992b642a6a296b285b6a4ba84a2844263b65365326432a9718490b940924082403240b897b0974296408192b08490b9406420431060b9b09792a64296a28465b3b2539143b043804360324081a97192b08490b94032404310a8b7b097b38792a642a682b5b285b6a4ba84a284a1848254b0434081a97142b08490
private theorem box14461_3_gram1_checked : box14461_3_gram1.checkToFrom row14461Orientation.signs (fun _ => false) box14461_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box14461_3_gram1_run (by decide +kernel)

private def box14461_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14461_3_gram0_right.bind (run row14461Orientation.signs 18 0x205454b342b350b340b3b253b053b0435342504242814231324021402130542043204210))).map Grid.toRows)
private def box14461_3_gram2_run0 : Option (Grid 12) := box14461_3_gram2_run0Rows.map Grid.ofRows
private theorem box14461_3_gram2_run0_eq : (box14461_3_gram0_right.bind (run row14461Orientation.signs 18 0x205454b342b350b340b3b253b053b0435342504242814231324021402130542043204210)) = box14461_3_gram2_run0 := by decide +kernel

private theorem box14461_3_gram2_run : box14461_3_gram0_right.bind (run row14461Orientation.signs 18 0x205454b342b350b340b3b253b053b0435342504242814231324021402130542043204210) = box14461_3_gram2_run0 :=
  box14461_3_gram2_run0_eq

def box14461_3_gram2 : Tree 12 := .close 18 0x205454b342b350b340b3b253b053b0435342504242814231324021402130542043204210
private theorem box14461_3_gram2_checked : box14461_3_gram2.checkToFrom row14461Orientation.signs (fun _ => false) box14461_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box14461_3_gram2_run (by decide +kernel)

def box14461_3_gram0 : Tree 12 := .split 58 0xa8b7b8976497b38782b5ba84a184508454b3748380433260b9402130431060b9a8b7b897b097b387b6a4ba84408184903260b940b8976497b0977483b043804360323260b940431054a8a8b7a5b7ba8475b3b04360434081b04184904310b387b1874081849075b8b897b697b097b89343814081 2 4 (-31927453239877) box14461_3_gram1 box14461_3_gram2
private theorem box14461_3_gram0_checked : box14461_3_gram0.checkToFrom row14461Orientation.signs (fun _ => false) box14461_3_start = true :=
  Tree.checkToFrom_split_eq box14461_3_gram0_run box14461_3_gram0_left_eq box14461_3_gram0_right_eq box14461_3_gram1_checked box14461_3_gram2_checked

def box14461_3 : CoherenceTree 12 := .box box14461_3_gram0

theorem box14461_3_checked : box14461_3.withAngles row14461Pattern row14461Orientation.signs row14461Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14461Pattern) (s := row14461Orientation.signs) (cuts := row14461Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box14461_3_gram0)
    box14461_3_start_eq box14461_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
