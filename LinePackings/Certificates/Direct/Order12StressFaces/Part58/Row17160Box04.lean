module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17160Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17160 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17160_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17160Pattern row17160Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box17160_4_start : Option (Grid 12) := box17160_4_startRows.map Grid.ofRows
private theorem box17160_4_start_eq : (some (angleStart row17160Pattern row17160Cuts (206743370393976, 207112806300908))) = box17160_4_start := by decide +kernel

private def box17160_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_4_start.bind (run row17160Orientation.signs 32 0x74a6a276a672a681a27661a4a164a672a276a672a681a27661a4a164a672a681a27661a4a672a276a672a681a27661a4a672a681a27661a4a672a681a27661a4a672a276a672a276a68161848264))).map Grid.toRows)
private def box17160_4_gram0_run0 : Option (Grid 12) := box17160_4_gram0_run0Rows.map Grid.ofRows
private theorem box17160_4_gram0_run0_eq : (box17160_4_start.bind (run row17160Orientation.signs 32 0x74a6a276a672a681a27661a4a164a672a276a672a681a27661a4a164a672a681a27661a4a672a276a672a681a27661a4a672a681a27661a4a672a681a27661a4a672a276a672a276a68161848264)) = box17160_4_gram0_run0 := by decide +kernel

private def box17160_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_4_gram0_run0.bind (run row17160Orientation.signs 7 0x74a6a276a672a681a27661a4a164))).map Grid.toRows)
private def box17160_4_gram0_run32 : Option (Grid 12) := box17160_4_gram0_run32Rows.map Grid.ofRows
private theorem box17160_4_gram0_run32_eq : (box17160_4_gram0_run0.bind (run row17160Orientation.signs 7 0x74a6a276a672a681a27661a4a164)) = box17160_4_gram0_run32 := by decide +kernel

private theorem box17160_4_gram0_run : box17160_4_start.bind (run row17160Orientation.signs 39 0x74a6a276a672a681a27661a4a164a672a276a672a681a27661a4a164a672a681a27661a4a672a276a672a681a27661a4a672a681a27661a4a672a681a27661a4a672a276a672a276a68161848264) = box17160_4_gram0_run32 :=
  run_from_eq row17160Orientation.signs 32 7 0x74a6a276a672a681a27661a4a164a672a276a672a681a27661a4a164a672a681a27661a4a672a276a672a681a27661a4a672a681a27661a4a672a681a27661a4a672a276a672a276a68161848264 box17160_4_gram0_run0_eq (box17160_4_gram0_run32_eq)

private def box17160_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_4_gram0_run32 0 0 4 7 (-141968501847039) false).map Grid.toRows)
private def box17160_4_gram0_left : Option (Grid 12) := box17160_4_gram0_leftRows.map Grid.ofRows
private theorem box17160_4_gram0_left_eq : splitChild? row17160Orientation.signs box17160_4_gram0_run32 0 0 4 7 (-141968501847039) false = box17160_4_gram0_left := by decide +kernel

private def box17160_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_4_gram0_run32 0 0 4 7 (-141968501847039) true).map Grid.toRows)
private def box17160_4_gram0_right : Option (Grid 12) := box17160_4_gram0_rightRows.map Grid.ofRows
private theorem box17160_4_gram0_right_eq : splitChild? row17160Orientation.signs box17160_4_gram0_run32 0 0 4 7 (-141968501847039) true = box17160_4_gram0_right := by decide +kernel

private def box17160_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_4_gram0_left.bind (run row17160Orientation.signs 2 0x21404021))).map Grid.toRows)
private def box17160_4_gram1_run0 : Option (Grid 12) := box17160_4_gram1_run0Rows.map Grid.ofRows
private theorem box17160_4_gram1_run0_eq : (box17160_4_gram0_left.bind (run row17160Orientation.signs 2 0x21404021)) = box17160_4_gram1_run0 := by decide +kernel

private theorem box17160_4_gram1_run : box17160_4_gram0_left.bind (run row17160Orientation.signs 2 0x21404021) = box17160_4_gram1_run0 :=
  box17160_4_gram1_run0_eq

private def box17160_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_4_gram1_run0 0 0 4 7 (-174540654073974) false).map Grid.toRows)
private def box17160_4_gram1_left : Option (Grid 12) := box17160_4_gram1_leftRows.map Grid.ofRows
private theorem box17160_4_gram1_left_eq : splitChild? row17160Orientation.signs box17160_4_gram1_run0 0 0 4 7 (-174540654073974) false = box17160_4_gram1_left := by decide +kernel

private def box17160_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17160Orientation.signs box17160_4_gram1_run0 0 0 4 7 (-174540654073974) true).map Grid.toRows)
private def box17160_4_gram1_right : Option (Grid 12) := box17160_4_gram1_rightRows.map Grid.ofRows
private theorem box17160_4_gram1_right_eq : splitChild? row17160Orientation.signs box17160_4_gram1_run0 0 0 4 7 (-174540654073974) true = box17160_4_gram1_right := by decide +kernel

private def box17160_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_4_gram1_left.bind (run row17160Orientation.signs 32 0x82a4a27482545472759854b785975497948797b67486847642b58795b975b7a4b6a4b2a4a67475627462654287a1a681857165b751b75197918797b6a27642b5b975b6a4b1a471a4a16487a1a68171a871b6b1a6b2764276b7a4b6a471a461a4a67487647164))).map Grid.toRows)
private def box17160_4_gram2_run0 : Option (Grid 12) := box17160_4_gram2_run0Rows.map Grid.ofRows
private theorem box17160_4_gram2_run0_eq : (box17160_4_gram1_left.bind (run row17160Orientation.signs 32 0x82a4a27482545472759854b785975497948797b67486847642b58795b975b7a4b6a4b2a4a67475627462654287a1a681857165b751b75197918797b6a27642b5b975b6a4b1a471a4a16487a1a68171a871b6b1a6b2764276b7a4b6a471a461a4a67487647164)) = box17160_4_gram2_run0 := by decide +kernel

private def box17160_4_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_4_gram2_run0.bind (run row17160Orientation.signs 19 0x82a4a27482545472759854b785975497948797b67486847642b58795b975b7a4b6a4b2a4a674))).map Grid.toRows)
private def box17160_4_gram2_run32 : Option (Grid 12) := box17160_4_gram2_run32Rows.map Grid.ofRows
private theorem box17160_4_gram2_run32_eq : (box17160_4_gram2_run0.bind (run row17160Orientation.signs 19 0x82a4a27482545472759854b785975497948797b67486847642b58795b975b7a4b6a4b2a4a674)) = box17160_4_gram2_run32 := by decide +kernel

private theorem box17160_4_gram2_run : box17160_4_gram1_left.bind (run row17160Orientation.signs 51 0x82a4a27482545472759854b785975497948797b67486847642b58795b975b7a4b6a4b2a4a67475627462654287a1a681857165b751b75197918797b6a27642b5b975b6a4b1a471a4a16487a1a68171a871b6b1a6b2764276b7a4b6a471a461a4a67487647164) = box17160_4_gram2_run32 :=
  run_from_eq row17160Orientation.signs 32 19 0x82a4a27482545472759854b785975497948797b67486847642b58795b975b7a4b6a4b2a4a67475627462654287a1a681857165b751b75197918797b6a27642b5b975b6a4b1a471a4a16487a1a68171a871b6b1a6b2764276b7a4b6a471a461a4a67487647164 box17160_4_gram2_run0_eq (box17160_4_gram2_run32_eq)

def box17160_4_gram2 : Tree 12 := .close 51 0x82a4a27482545472759854b785975497948797b67486847642b58795b975b7a4b6a4b2a4a67475627462654287a1a681857165b751b75197918797b6a27642b5b975b6a4b1a471a4a16487a1a68171a871b6b1a6b2764276b7a4b6a471a461a4a67487647164
private theorem box17160_4_gram2_checked : box17160_4_gram2.checkToFrom row17160Orientation.signs (fun _ => false) box17160_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box17160_4_gram2_run (by decide +kernel)

private def box17160_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_4_gram1_right.bind (run row17160Orientation.signs 32 0xb25454b2543243212130321042b52184b25482542130321054bab27642b5a5b4b6a421848254a672a642a542854282a185b954b782a7b276a276b6a454b2a6727562a64265b7b276a276b6a4b2a4a672a64265424276b975b7a48764))).map Grid.toRows)
private def box17160_4_gram3_run0 : Option (Grid 12) := box17160_4_gram3_run0Rows.map Grid.ofRows
private theorem box17160_4_gram3_run0_eq : (box17160_4_gram1_right.bind (run row17160Orientation.signs 32 0xb25454b2543243212130321042b52184b25482542130321054bab27642b5a5b4b6a421848254a672a642a542854282a185b954b782a7b276a276b6a454b2a6727562a64265b7b276a276b6a4b2a4a672a64265424276b975b7a48764)) = box17160_4_gram3_run0 := by decide +kernel

private def box17160_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_4_gram3_run0.bind (run row17160Orientation.signs 14 0xb25454b2543243212130321042b52184b25482542130321054bab276))).map Grid.toRows)
private def box17160_4_gram3_run32 : Option (Grid 12) := box17160_4_gram3_run32Rows.map Grid.ofRows
private theorem box17160_4_gram3_run32_eq : (box17160_4_gram3_run0.bind (run row17160Orientation.signs 14 0xb25454b2543243212130321042b52184b25482542130321054bab276)) = box17160_4_gram3_run32 := by decide +kernel

private theorem box17160_4_gram3_run : box17160_4_gram1_right.bind (run row17160Orientation.signs 46 0xb25454b2543243212130321042b52184b25482542130321054bab27642b5a5b4b6a421848254a672a642a542854282a185b954b782a7b276a276b6a454b2a6727562a64265b7b276a276b6a4b2a4a672a64265424276b975b7a48764) = box17160_4_gram3_run32 :=
  run_from_eq row17160Orientation.signs 32 14 0xb25454b2543243212130321042b52184b25482542130321054bab27642b5a5b4b6a421848254a672a642a542854282a185b954b782a7b276a276b6a454b2a6727562a64265b7b276a276b6a4b2a4a672a64265424276b975b7a48764 box17160_4_gram3_run0_eq (box17160_4_gram3_run32_eq)

def box17160_4_gram3 : Tree 12 := .close 46 0xb25454b2543243212130321042b52184b25482542130321054bab27642b5a5b4b6a421848254a672a642a542854282a185b954b782a7b276a276b6a454b2a6727562a64265b7b276a276b6a4b2a4a672a64265424276b975b7a48764
private theorem box17160_4_gram3_checked : box17160_4_gram3.checkToFrom row17160Orientation.signs (fun _ => false) box17160_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box17160_4_gram3_run (by decide +kernel)

def box17160_4_gram1 : Tree 12 := .split 2 0x21404021 4 7 (-174540654073974) box17160_4_gram2 box17160_4_gram3
private theorem box17160_4_gram1_checked : box17160_4_gram1.checkToFrom row17160Orientation.signs (fun _ => false) box17160_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17160_4_gram1_run box17160_4_gram1_left_eq box17160_4_gram1_right_eq box17160_4_gram2_checked box17160_4_gram3_checked

private def box17160_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17160_4_gram0_right.bind (run row17160Orientation.signs 8 0x42a7a276a672a64242a7a276a674a672))).map Grid.toRows)
private def box17160_4_gram4_run0 : Option (Grid 12) := box17160_4_gram4_run0Rows.map Grid.ofRows
private theorem box17160_4_gram4_run0_eq : (box17160_4_gram0_right.bind (run row17160Orientation.signs 8 0x42a7a276a672a64242a7a276a674a672)) = box17160_4_gram4_run0 := by decide +kernel

private theorem box17160_4_gram4_run : box17160_4_gram0_right.bind (run row17160Orientation.signs 8 0x42a7a276a672a64242a7a276a674a672) = box17160_4_gram4_run0 :=
  box17160_4_gram4_run0_eq

def box17160_4_gram4 : Tree 12 := .close 8 0x42a7a276a672a64242a7a276a674a672
private theorem box17160_4_gram4_checked : box17160_4_gram4.checkToFrom row17160Orientation.signs (fun _ => false) box17160_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box17160_4_gram4_run (by decide +kernel)

def box17160_4_gram0 : Tree 12 := .split 39 0x74a6a276a672a681a27661a4a164a672a276a672a681a27661a4a164a672a681a27661a4a672a276a672a681a27661a4a672a681a27661a4a672a681a27661a4a672a276a672a276a68161848264 4 7 (-141968501847039) box17160_4_gram1 box17160_4_gram4
private theorem box17160_4_gram0_checked : box17160_4_gram0.checkToFrom row17160Orientation.signs (fun _ => false) box17160_4_start = true :=
  Tree.checkToFrom_split_eq box17160_4_gram0_run box17160_4_gram0_left_eq box17160_4_gram0_right_eq box17160_4_gram1_checked box17160_4_gram4_checked

def box17160_4 : CoherenceTree 12 := .box box17160_4_gram0

theorem box17160_4_checked : box17160_4.withAngles row17160Pattern row17160Orientation.signs row17160Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17160Pattern) (s := row17160Orientation.signs) (cuts := row17160Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box17160_4_gram0)
    box17160_4_start_eq box17160_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
