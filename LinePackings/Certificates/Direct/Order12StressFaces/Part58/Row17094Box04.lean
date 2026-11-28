module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17094 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17094_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17094Pattern row17094Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box17094_4_start : Option (Grid 12) := box17094_4_startRows.map Grid.ofRows
private theorem box17094_4_start_eq : (some (angleStart row17094Pattern row17094Cuts (206743370393976, 207112806300908))) = box17094_4_start := by decide +kernel

private def box17094_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_4_start.bind (run row17094Orientation.signs 9 0x21303210b8a2b14221303210a6b7b2762184))).map Grid.toRows)
private def box17094_4_gram0_run0 : Option (Grid 12) := box17094_4_gram0_run0Rows.map Grid.ofRows
private theorem box17094_4_gram0_run0_eq : (box17094_4_start.bind (run row17094Orientation.signs 9 0x21303210b8a2b14221303210a6b7b2762184)) = box17094_4_gram0_run0 := by decide +kernel

private theorem box17094_4_gram0_run : box17094_4_start.bind (run row17094Orientation.signs 9 0x21303210b8a2b14221303210a6b7b2762184) = box17094_4_gram0_run0 :=
  box17094_4_gram0_run0_eq

private def box17094_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_4_gram0_run0 0 0 4 7 (-129366020148848) false).map Grid.toRows)
private def box17094_4_gram0_left : Option (Grid 12) := box17094_4_gram0_leftRows.map Grid.ofRows
private theorem box17094_4_gram0_left_eq : splitChild? row17094Orientation.signs box17094_4_gram0_run0 0 0 4 7 (-129366020148848) false = box17094_4_gram0_left := by decide +kernel

private def box17094_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_4_gram0_run0 0 0 4 7 (-129366020148848) true).map Grid.toRows)
private def box17094_4_gram0_right : Option (Grid 12) := box17094_4_gram0_rightRows.map Grid.ofRows
private theorem box17094_4_gram0_right_eq : splitChild? row17094Orientation.signs box17094_4_gram0_run0 0 0 4 7 (-129366020148848) true = box17094_4_gram0_right := by decide +kernel

private def box17094_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_4_gram0_left.bind (run row17094Orientation.signs 8 0xb1a8b841b1a8b841b1a8b841b1a8b841))).map Grid.toRows)
private def box17094_4_gram1_run0 : Option (Grid 12) := box17094_4_gram1_run0Rows.map Grid.ofRows
private theorem box17094_4_gram1_run0_eq : (box17094_4_gram0_left.bind (run row17094Orientation.signs 8 0xb1a8b841b1a8b841b1a8b841b1a8b841)) = box17094_4_gram1_run0 := by decide +kernel

private theorem box17094_4_gram1_run : box17094_4_gram0_left.bind (run row17094Orientation.signs 8 0xb1a8b841b1a8b841b1a8b841b1a8b841) = box17094_4_gram1_run0 :=
  box17094_4_gram1_run0_eq

private def box17094_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_4_gram1_run0 0 0 4 7 (-168239413224878) false).map Grid.toRows)
private def box17094_4_gram1_left : Option (Grid 12) := box17094_4_gram1_leftRows.map Grid.ofRows
private theorem box17094_4_gram1_left_eq : splitChild? row17094Orientation.signs box17094_4_gram1_run0 0 0 4 7 (-168239413224878) false = box17094_4_gram1_left := by decide +kernel

private def box17094_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_4_gram1_run0 0 0 4 7 (-168239413224878) true).map Grid.toRows)
private def box17094_4_gram1_right : Option (Grid 12) := box17094_4_gram1_rightRows.map Grid.ofRows
private theorem box17094_4_gram1_right_eq : splitChild? row17094Orientation.signs box17094_4_gram1_run0 0 0 4 7 (-168239413224878) true = box17094_4_gram1_right := by decide +kernel

private def box17094_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_4_gram1_left.bind (run row17094Orientation.signs 6 0x87a1716487a2a27661a4a674))).map Grid.toRows)
private def box17094_4_gram2_run0 : Option (Grid 12) := box17094_4_gram2_run0Rows.map Grid.ofRows
private theorem box17094_4_gram2_run0_eq : (box17094_4_gram1_left.bind (run row17094Orientation.signs 6 0x87a1716487a2a27661a4a674)) = box17094_4_gram2_run0 := by decide +kernel

private theorem box17094_4_gram2_run : box17094_4_gram1_left.bind (run row17094Orientation.signs 6 0x87a1716487a2a27661a4a674) = box17094_4_gram2_run0 :=
  box17094_4_gram2_run0_eq

private def box17094_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_4_gram2_run0 0 0 4 7 (-187676109762893) false).map Grid.toRows)
private def box17094_4_gram2_left : Option (Grid 12) := box17094_4_gram2_leftRows.map Grid.ofRows
private theorem box17094_4_gram2_left_eq : splitChild? row17094Orientation.signs box17094_4_gram2_run0 0 0 4 7 (-187676109762893) false = box17094_4_gram2_left := by decide +kernel

private def box17094_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17094Orientation.signs box17094_4_gram2_run0 0 0 4 7 (-187676109762893) true).map Grid.toRows)
private def box17094_4_gram2_right : Option (Grid 12) := box17094_4_gram2_rightRows.map Grid.ofRows
private theorem box17094_4_gram2_right_eq : splitChild? row17094Orientation.signs box17094_4_gram2_run0 0 0 4 7 (-187676109762893) true = box17094_4_gram2_right := by decide +kernel

private def box17094_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_4_gram2_left.bind (run row17094Orientation.signs 16 0xb9769785b6a47562654287a198b7a6b765b797b64276b7a4b6a471a4a6747164))).map Grid.toRows)
private def box17094_4_gram3_run0 : Option (Grid 12) := box17094_4_gram3_run0Rows.map Grid.ofRows
private theorem box17094_4_gram3_run0_eq : (box17094_4_gram2_left.bind (run row17094Orientation.signs 16 0xb9769785b6a47562654287a198b7a6b765b797b64276b7a4b6a471a4a6747164)) = box17094_4_gram3_run0 := by decide +kernel

private theorem box17094_4_gram3_run : box17094_4_gram2_left.bind (run row17094Orientation.signs 16 0xb9769785b6a47562654287a198b7a6b765b797b64276b7a4b6a471a4a6747164) = box17094_4_gram3_run0 :=
  box17094_4_gram3_run0_eq

def box17094_4_gram3 : Tree 12 := .close 16 0xb9769785b6a47562654287a198b7a6b765b797b64276b7a4b6a471a4a6747164
private theorem box17094_4_gram3_checked : box17094_4_gram3.checkToFrom row17094Orientation.signs (fun _ => false) box17094_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box17094_4_gram3_run (by decide +kernel)

private def box17094_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_4_gram2_right.bind (run row17094Orientation.signs 6 0x42b5b2a442b5b2a4a2744276))).map Grid.toRows)
private def box17094_4_gram4_run0 : Option (Grid 12) := box17094_4_gram4_run0Rows.map Grid.ofRows
private theorem box17094_4_gram4_run0_eq : (box17094_4_gram2_right.bind (run row17094Orientation.signs 6 0x42b5b2a442b5b2a4a2744276)) = box17094_4_gram4_run0 := by decide +kernel

private theorem box17094_4_gram4_run : box17094_4_gram2_right.bind (run row17094Orientation.signs 6 0x42b5b2a442b5b2a4a2744276) = box17094_4_gram4_run0 :=
  box17094_4_gram4_run0_eq

def box17094_4_gram4 : Tree 12 := .close 6 0x42b5b2a442b5b2a4a2744276
private theorem box17094_4_gram4_checked : box17094_4_gram4.checkToFrom row17094Orientation.signs (fun _ => false) box17094_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box17094_4_gram4_run (by decide +kernel)

def box17094_4_gram2 : Tree 12 := .split 6 0x87a1716487a2a27661a4a674 4 7 (-187676109762893) box17094_4_gram3 box17094_4_gram4
private theorem box17094_4_gram2_checked : box17094_4_gram2.checkToFrom row17094Orientation.signs (fun _ => false) box17094_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box17094_4_gram2_run box17094_4_gram2_left_eq box17094_4_gram2_right_eq box17094_4_gram3_checked box17094_4_gram4_checked

private def box17094_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_4_gram1_right.bind (run row17094Orientation.signs 32 0xa0727042a281403121a043606340813063b9b3a882a7a09797b6a27642b58795b975b6a4a9838043a3824382a6727562a642a342a04280427042b341a041403143212130321098b765b797b6b276a276b975b6a4a9644382a6727562a64287a121307120321065b794b770b6a276b6a4218487a2a672a6426542a276427671b4b7a4a6747164))).map Grid.toRows)
private def box17094_4_gram5_run0 : Option (Grid 12) := box17094_4_gram5_run0Rows.map Grid.ofRows
private theorem box17094_4_gram5_run0_eq : (box17094_4_gram1_right.bind (run row17094Orientation.signs 32 0xa0727042a281403121a043606340813063b9b3a882a7a09797b6a27642b58795b975b6a4a9838043a3824382a6727562a642a342a04280427042b341a041403143212130321098b765b797b6b276a276b975b6a4a9644382a6727562a64287a121307120321065b794b770b6a276b6a4218487a2a672a6426542a276427671b4b7a4a6747164)) = box17094_4_gram5_run0 := by decide +kernel

private def box17094_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_4_gram5_run0.bind (run row17094Orientation.signs 32 0xa0727042a281403121a043606340813063b9b3a882a7a09797b6a27642b58795b975b6a4a9838043a3824382a6727562a642a342a04280427042b341a0414031432121303210))).map Grid.toRows)
private def box17094_4_gram5_run32 : Option (Grid 12) := box17094_4_gram5_run32Rows.map Grid.ofRows
private theorem box17094_4_gram5_run32_eq : (box17094_4_gram5_run0.bind (run row17094Orientation.signs 32 0xa0727042a281403121a043606340813063b9b3a882a7a09797b6a27642b58795b975b6a4a9838043a3824382a6727562a642a342a04280427042b341a0414031432121303210)) = box17094_4_gram5_run32 := by decide +kernel

private def box17094_4_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_4_gram5_run32.bind (run row17094Orientation.signs 3 0xa0727042a281))).map Grid.toRows)
private def box17094_4_gram5_run64 : Option (Grid 12) := box17094_4_gram5_run64Rows.map Grid.ofRows
private theorem box17094_4_gram5_run64_eq : (box17094_4_gram5_run32.bind (run row17094Orientation.signs 3 0xa0727042a281)) = box17094_4_gram5_run64 := by decide +kernel

private theorem box17094_4_gram5_run : box17094_4_gram1_right.bind (run row17094Orientation.signs 67 0xa0727042a281403121a043606340813063b9b3a882a7a09797b6a27642b58795b975b6a4a9838043a3824382a6727562a642a342a04280427042b341a041403143212130321098b765b797b6b276a276b975b6a4a9644382a6727562a64287a121307120321065b794b770b6a276b6a4218487a2a672a6426542a276427671b4b7a4a6747164) = box17094_4_gram5_run64 :=
  run_from_eq row17094Orientation.signs 32 35 0xa0727042a281403121a043606340813063b9b3a882a7a09797b6a27642b58795b975b6a4a9838043a3824382a6727562a642a342a04280427042b341a041403143212130321098b765b797b6b276a276b975b6a4a9644382a6727562a64287a121307120321065b794b770b6a276b6a4218487a2a672a6426542a276427671b4b7a4a6747164 box17094_4_gram5_run0_eq (run_from_eq row17094Orientation.signs 32 3 0xa0727042a281403121a043606340813063b9b3a882a7a09797b6a27642b58795b975b6a4a9838043a3824382a6727562a642a342a04280427042b341a0414031432121303210 box17094_4_gram5_run32_eq (box17094_4_gram5_run64_eq))

def box17094_4_gram5 : Tree 12 := .close 67 0xa0727042a281403121a043606340813063b9b3a882a7a09797b6a27642b58795b975b6a4a9838043a3824382a6727562a642a342a04280427042b341a041403143212130321098b765b797b6b276a276b975b6a4a9644382a6727562a64287a121307120321065b794b770b6a276b6a4218487a2a672a6426542a276427671b4b7a4a6747164
private theorem box17094_4_gram5_checked : box17094_4_gram5.checkToFrom row17094Orientation.signs (fun _ => false) box17094_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box17094_4_gram5_run (by decide +kernel)

def box17094_4_gram1 : Tree 12 := .split 8 0xb1a8b841b1a8b841b1a8b841b1a8b841 4 7 (-168239413224878) box17094_4_gram2 box17094_4_gram5
private theorem box17094_4_gram1_checked : box17094_4_gram1.checkToFrom row17094Orientation.signs (fun _ => false) box17094_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box17094_4_gram1_run box17094_4_gram1_left_eq box17094_4_gram1_right_eq box17094_4_gram2_checked box17094_4_gram5_checked

private def box17094_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_4_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674))).map Grid.toRows)
private def box17094_4_gram6_run0 : Option (Grid 12) := box17094_4_gram6_run0Rows.map Grid.ofRows
private theorem box17094_4_gram6_run0_eq : (box17094_4_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674)) = box17094_4_gram6_run0 := by decide +kernel

private theorem box17094_4_gram6_run : box17094_4_gram0_right.bind (run row17094Orientation.signs 2 0x62a7a674) = box17094_4_gram6_run0 :=
  box17094_4_gram6_run0_eq

def box17094_4_gram6 : Tree 12 := .close 2 0x62a7a674
private theorem box17094_4_gram6_checked : box17094_4_gram6.checkToFrom row17094Orientation.signs (fun _ => false) box17094_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box17094_4_gram6_run (by decide +kernel)

def box17094_4_gram0 : Tree 12 := .split 9 0x21303210b8a2b14221303210a6b7b2762184 4 7 (-129366020148848) box17094_4_gram1 box17094_4_gram6
private theorem box17094_4_gram0_checked : box17094_4_gram0.checkToFrom row17094Orientation.signs (fun _ => false) box17094_4_start = true :=
  Tree.checkToFrom_split_eq box17094_4_gram0_run box17094_4_gram0_left_eq box17094_4_gram0_right_eq box17094_4_gram1_checked box17094_4_gram6_checked

def box17094_4 : CoherenceTree 12 := .box box17094_4_gram0

theorem box17094_4_checked : box17094_4.withAngles row17094Pattern row17094Orientation.signs row17094Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17094Pattern) (s := row17094Orientation.signs) (cuts := row17094Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box17094_4_gram0)
    box17094_4_start_eq box17094_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
