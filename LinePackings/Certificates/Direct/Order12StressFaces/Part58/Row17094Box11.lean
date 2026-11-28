module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17094 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17094_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17094Pattern row17094Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box17094_11_start : Option (Grid 12) := box17094_11_startRows.map Grid.ofRows
private theorem box17094_11_start_eq : (some (angleStart row17094Pattern row17094Cuts (209329421742506, 209698857649439))) = box17094_11_start := by decide +kernel

private def box17094_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_11_start.bind (run row17094Orientation.signs 2 0xa6b79460))).map Grid.toRows)
private def box17094_11_gram0_run0 : Option (Grid 12) := box17094_11_gram0_run0Rows.map Grid.ofRows
private theorem box17094_11_gram0_run0_eq : (box17094_11_start.bind (run row17094Orientation.signs 2 0xa6b79460)) = box17094_11_gram0_run0 := by decide +kernel

private theorem box17094_11_gram0_run : box17094_11_start.bind (run row17094Orientation.signs 2 0xa6b79460) = box17094_11_gram0_run0 :=
  box17094_11_gram0_run0_eq

private def box17094_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_11_gram0_run0 0 0 4 7 (-133844419259797) false).map Grid.toRows)
private def box17094_11_gram0_left : Option (Grid 12) := box17094_11_gram0_leftRows.map Grid.ofRows
private theorem box17094_11_gram0_left_eq : splitChild? row17094Orientation.signs box17094_11_gram0_run0 0 0 4 7 (-133844419259797) false = box17094_11_gram0_left := by decide +kernel

private def box17094_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_11_gram0_run0 0 0 4 7 (-133844419259797) true).map Grid.toRows)
private def box17094_11_gram0_right : Option (Grid 12) := box17094_11_gram0_rightRows.map Grid.ofRows
private theorem box17094_11_gram0_right_eq : splitChild? row17094Orientation.signs box17094_11_gram0_run0 0 0 4 7 (-133844419259797) true = box17094_11_gram0_right := by decide +kernel

private theorem box17094_11_gram1_run : box17094_11_gram0_left.bind (run row17094Orientation.signs 0 0x0) = box17094_11_gram0_left :=
  run_from_zero row17094Orientation.signs 0 box17094_11_gram0_left

private def box17094_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_11_gram0_left 0 0 4 7 (-171771638454618) false).map Grid.toRows)
private def box17094_11_gram1_left : Option (Grid 12) := box17094_11_gram1_leftRows.map Grid.ofRows
private theorem box17094_11_gram1_left_eq : splitChild? row17094Orientation.signs box17094_11_gram0_left 0 0 4 7 (-171771638454618) false = box17094_11_gram1_left := by decide +kernel

private def box17094_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_11_gram0_left 0 0 4 7 (-171771638454618) true).map Grid.toRows)
private def box17094_11_gram1_right : Option (Grid 12) := box17094_11_gram1_rightRows.map Grid.ofRows
private theorem box17094_11_gram1_right_eq : splitChild? row17094Orientation.signs box17094_11_gram0_left 0 0 4 7 (-171771638454618) true = box17094_11_gram1_right := by decide +kernel

private def box17094_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_11_gram1_left.bind (run row17094Orientation.signs 4 0x87a2a27661a4a674))).map Grid.toRows)
private def box17094_11_gram2_run0 : Option (Grid 12) := box17094_11_gram2_run0Rows.map Grid.ofRows
private theorem box17094_11_gram2_run0_eq : (box17094_11_gram1_left.bind (run row17094Orientation.signs 4 0x87a2a27661a4a674)) = box17094_11_gram2_run0 := by decide +kernel

private theorem box17094_11_gram2_run : box17094_11_gram1_left.bind (run row17094Orientation.signs 4 0x87a2a27661a4a674) = box17094_11_gram2_run0 :=
  box17094_11_gram2_run0_eq

private def box17094_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_11_gram2_run0 0 0 4 7 (-190735248052029) false).map Grid.toRows)
private def box17094_11_gram2_left : Option (Grid 12) := box17094_11_gram2_leftRows.map Grid.ofRows
private theorem box17094_11_gram2_left_eq : splitChild? row17094Orientation.signs box17094_11_gram2_run0 0 0 4 7 (-190735248052029) false = box17094_11_gram2_left := by decide +kernel

private def box17094_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_11_gram2_run0 0 0 4 7 (-190735248052029) true).map Grid.toRows)
private def box17094_11_gram2_right : Option (Grid 12) := box17094_11_gram2_rightRows.map Grid.ofRows
private theorem box17094_11_gram2_right_eq : splitChild? row17094Orientation.signs box17094_11_gram2_run0 0 0 4 7 (-190735248052029) true = box17094_11_gram2_right := by decide +kernel

private def box17094_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_11_gram2_left.bind (run row17094Orientation.signs 32 0x846286ba84ba86b9b698b8a7b89797b6829692b58795b98592648264b2547562654298ba87ba86ba84ba54ba86b9a5b9b8a7b8979487a9b697b692768795b985a98598759475a5b4a584756284ba65b7b8a7b8975497948797b68795b985987584bab8a7b89797b687958695b98598757562654298b765b7b8a7b89742b58795756287a198b765b797b6b276b6a47164b8a2654287a1a6b7b2764276b7a4b6a471a461a4a6747164))).map Grid.toRows)
private def box17094_11_gram3_run0 : Option (Grid 12) := box17094_11_gram3_run0Rows.map Grid.ofRows
private theorem box17094_11_gram3_run0_eq : (box17094_11_gram2_left.bind (run row17094Orientation.signs 32 0x846286ba84ba86b9b698b8a7b89797b6829692b58795b98592648264b2547562654298ba87ba86ba84ba54ba86b9a5b9b8a7b8979487a9b697b692768795b985a98598759475a5b4a584756284ba65b7b8a7b8975497948797b68795b985987584bab8a7b89797b687958695b98598757562654298b765b7b8a7b89742b58795756287a198b765b797b6b276b6a47164b8a2654287a1a6b7b2764276b7a4b6a471a461a4a6747164)) = box17094_11_gram3_run0 := by decide +kernel

private def box17094_11_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_11_gram3_run0.bind (run row17094Orientation.signs 32 0x846286ba84ba86b9b698b8a7b89797b6829692b58795b98592648264b2547562654298ba87ba86ba84ba54ba86b9a5b9b8a7b8979487a9b697b692768795b985a98598759475a5b4a584756284ba65b7b8a7b8975497948797b68795b985987584bab8a7b89797b6))).map Grid.toRows)
private def box17094_11_gram3_run32 : Option (Grid 12) := box17094_11_gram3_run32Rows.map Grid.ofRows
private theorem box17094_11_gram3_run32_eq : (box17094_11_gram3_run0.bind (run row17094Orientation.signs 32 0x846286ba84ba86b9b698b8a7b89797b6829692b58795b98592648264b2547562654298ba87ba86ba84ba54ba86b9a5b9b8a7b8979487a9b697b692768795b985a98598759475a5b4a584756284ba65b7b8a7b8975497948797b68795b985987584bab8a7b89797b6)) = box17094_11_gram3_run32 := by decide +kernel

private def box17094_11_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_11_gram3_run32.bind (run row17094Orientation.signs 20 0x846286ba84ba86b9b698b8a7b89797b6829692b58795b98592648264b2547562654298ba87ba86ba))).map Grid.toRows)
private def box17094_11_gram3_run64 : Option (Grid 12) := box17094_11_gram3_run64Rows.map Grid.ofRows
private theorem box17094_11_gram3_run64_eq : (box17094_11_gram3_run32.bind (run row17094Orientation.signs 20 0x846286ba84ba86b9b698b8a7b89797b6829692b58795b98592648264b2547562654298ba87ba86ba)) = box17094_11_gram3_run64 := by decide +kernel

private theorem box17094_11_gram3_run : box17094_11_gram2_left.bind (run row17094Orientation.signs 84 0x846286ba84ba86b9b698b8a7b89797b6829692b58795b98592648264b2547562654298ba87ba86ba84ba54ba86b9a5b9b8a7b8979487a9b697b692768795b985a98598759475a5b4a584756284ba65b7b8a7b8975497948797b68795b985987584bab8a7b89797b687958695b98598757562654298b765b7b8a7b89742b58795756287a198b765b797b6b276b6a47164b8a2654287a1a6b7b2764276b7a4b6a471a461a4a6747164) = box17094_11_gram3_run64 :=
  run_from_eq row17094Orientation.signs 32 52 0x846286ba84ba86b9b698b8a7b89797b6829692b58795b98592648264b2547562654298ba87ba86ba84ba54ba86b9a5b9b8a7b8979487a9b697b692768795b985a98598759475a5b4a584756284ba65b7b8a7b8975497948797b68795b985987584bab8a7b89797b687958695b98598757562654298b765b7b8a7b89742b58795756287a198b765b797b6b276b6a47164b8a2654287a1a6b7b2764276b7a4b6a471a461a4a6747164 box17094_11_gram3_run0_eq (run_from_eq row17094Orientation.signs 32 20 0x846286ba84ba86b9b698b8a7b89797b6829692b58795b98592648264b2547562654298ba87ba86ba84ba54ba86b9a5b9b8a7b8979487a9b697b692768795b985a98598759475a5b4a584756284ba65b7b8a7b8975497948797b68795b985987584bab8a7b89797b6 box17094_11_gram3_run32_eq (box17094_11_gram3_run64_eq))

def box17094_11_gram3 : Tree 12 := .close 84 0x846286ba84ba86b9b698b8a7b89797b6829692b58795b98592648264b2547562654298ba87ba86ba84ba54ba86b9a5b9b8a7b8979487a9b697b692768795b985a98598759475a5b4a584756284ba65b7b8a7b8975497948797b68795b985987584bab8a7b89797b687958695b98598757562654298b765b7b8a7b89742b58795756287a198b765b797b6b276b6a47164b8a2654287a1a6b7b2764276b7a4b6a471a461a4a6747164
private theorem box17094_11_gram3_checked : box17094_11_gram3.checkToFrom row17094Orientation.signs (fun _ => false) box17094_11_gram2_left = true :=
  Tree.checkToFrom_close_eq box17094_11_gram3_run (by decide +kernel)

private def box17094_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_11_gram2_right.bind (run row17094Orientation.signs 13 0x42b5b2a4a274746242b5b2a442b5b2a4a27442b5b2a4a2744276))).map Grid.toRows)
private def box17094_11_gram4_run0 : Option (Grid 12) := box17094_11_gram4_run0Rows.map Grid.ofRows
private theorem box17094_11_gram4_run0_eq : (box17094_11_gram2_right.bind (run row17094Orientation.signs 13 0x42b5b2a4a274746242b5b2a442b5b2a4a27442b5b2a4a2744276)) = box17094_11_gram4_run0 := by decide +kernel

private theorem box17094_11_gram4_run : box17094_11_gram2_right.bind (run row17094Orientation.signs 13 0x42b5b2a4a274746242b5b2a442b5b2a4a27442b5b2a4a2744276) = box17094_11_gram4_run0 :=
  box17094_11_gram4_run0_eq

def box17094_11_gram4 : Tree 12 := .close 13 0x42b5b2a4a274746242b5b2a442b5b2a4a27442b5b2a4a2744276
private theorem box17094_11_gram4_checked : box17094_11_gram4.checkToFrom row17094Orientation.signs (fun _ => false) box17094_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box17094_11_gram4_run (by decide +kernel)

def box17094_11_gram2 : Tree 12 := .split 4 0x87a2a27661a4a674 4 7 (-190735248052029) box17094_11_gram3 box17094_11_gram4
private theorem box17094_11_gram2_checked : box17094_11_gram2.checkToFrom row17094Orientation.signs (fun _ => false) box17094_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box17094_11_gram2_run box17094_11_gram2_left_eq box17094_11_gram2_right_eq box17094_11_gram3_checked box17094_11_gram4_checked

private def box17094_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_11_gram1_right.bind (run row17094Orientation.signs 32 0x42b5b2a4a264a672a27642b5b2a4a672a642a27642b5a672b276a276b6a4a672a642a276a672a642a276a672a642a276a672a276a672a642a2764276b7a4a674))).map Grid.toRows)
private def box17094_11_gram5_run0 : Option (Grid 12) := box17094_11_gram5_run0Rows.map Grid.ofRows
private theorem box17094_11_gram5_run0_eq : (box17094_11_gram1_right.bind (run row17094Orientation.signs 32 0x42b5b2a4a264a672a27642b5b2a4a672a642a27642b5a672b276a276b6a4a672a642a276a672a642a276a672a642a276a672a276a672a642a2764276b7a4a674)) = box17094_11_gram5_run0 := by decide +kernel

private theorem box17094_11_gram5_run : box17094_11_gram1_right.bind (run row17094Orientation.signs 32 0x42b5b2a4a264a672a27642b5b2a4a672a642a27642b5a672b276a276b6a4a672a642a276a672a642a276a672a642a276a672a276a672a642a2764276b7a4a674) = box17094_11_gram5_run0 :=
  box17094_11_gram5_run0_eq

def box17094_11_gram5 : Tree 12 := .close 32 0x42b5b2a4a264a672a27642b5b2a4a672a642a27642b5a672b276a276b6a4a672a642a276a672a642a276a672a642a276a672a276a672a642a2764276b7a4a674
private theorem box17094_11_gram5_checked : box17094_11_gram5.checkToFrom row17094Orientation.signs (fun _ => false) box17094_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box17094_11_gram5_run (by decide +kernel)

def box17094_11_gram1 : Tree 12 := .split 0 0x0 4 7 (-171771638454618) box17094_11_gram2 box17094_11_gram5
private theorem box17094_11_gram1_checked : box17094_11_gram1.checkToFrom row17094Orientation.signs (fun _ => false) box17094_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box17094_11_gram1_run box17094_11_gram1_left_eq box17094_11_gram1_right_eq box17094_11_gram2_checked box17094_11_gram5_checked

private def box17094_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_11_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674))).map Grid.toRows)
private def box17094_11_gram6_run0 : Option (Grid 12) := box17094_11_gram6_run0Rows.map Grid.ofRows
private theorem box17094_11_gram6_run0_eq : (box17094_11_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674)) = box17094_11_gram6_run0 := by decide +kernel

private theorem box17094_11_gram6_run : box17094_11_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674) = box17094_11_gram6_run0 :=
  box17094_11_gram6_run0_eq

def box17094_11_gram6 : Tree 12 := .close 2 0x62a7a674
private theorem box17094_11_gram6_checked : box17094_11_gram6.checkToFrom row17094Orientation.signs (fun _ => false) box17094_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box17094_11_gram6_run (by decide +kernel)

def box17094_11_gram0 : Tree 12 := .split 2 0xa6b79460 4 7 (-133844419259797) box17094_11_gram1 box17094_11_gram6
private theorem box17094_11_gram0_checked : box17094_11_gram0.checkToFrom row17094Orientation.signs (fun _ => false) box17094_11_start = true :=
  Tree.checkToFrom_split_eq box17094_11_gram0_run box17094_11_gram0_left_eq box17094_11_gram0_right_eq box17094_11_gram1_checked box17094_11_gram6_checked

def box17094_11 : CoherenceTree 12 := .box box17094_11_gram0

theorem box17094_11_checked : box17094_11.withAngles row17094Pattern row17094Orientation.signs row17094Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17094Pattern) (s := row17094Orientation.signs) (cuts := row17094Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box17094_11_gram0)
    box17094_11_start_eq box17094_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
