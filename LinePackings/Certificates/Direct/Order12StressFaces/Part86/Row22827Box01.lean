module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22827Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22827 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22827_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22827Pattern row22827Cuts (204526754952379, 205265626766245)))).map Grid.toRows)
private def box22827_1_start : Option (Grid 12) := box22827_1_startRows.map Grid.ofRows
private theorem box22827_1_start_eq : (some (angleStart row22827Pattern row22827Cuts (204526754952379, 205265626766245))) = box22827_1_start := by decide +kernel

private def box22827_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_1_start.bind (run row22827Orientation.signs 32 0x85b665828532b8718510321021538032502121303210215321303210215321303210215321303210215321303210215387b121303210b3a9b175a67480642153a38273518531649032802130))).map Grid.toRows)
private def box22827_1_gram0_run0 : Option (Grid 12) := box22827_1_gram0_run0Rows.map Grid.ofRows
private theorem box22827_1_gram0_run0_eq : (box22827_1_start.bind (run row22827Orientation.signs 32 0x85b665828532b8718510321021538032502121303210215321303210215321303210215321303210215321303210215387b121303210b3a9b175a67480642153a38273518531649032802130)) = box22827_1_gram0_run0 := by decide +kernel

private def box22827_1_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_1_gram0_run0.bind (run row22827Orientation.signs 6 0x85b665828532b87185103210))).map Grid.toRows)
private def box22827_1_gram0_run32 : Option (Grid 12) := box22827_1_gram0_run32Rows.map Grid.ofRows
private theorem box22827_1_gram0_run32_eq : (box22827_1_gram0_run0.bind (run row22827Orientation.signs 6 0x85b665828532b87185103210)) = box22827_1_gram0_run32 := by decide +kernel

private theorem box22827_1_gram0_run : box22827_1_start.bind (run row22827Orientation.signs 38 0x85b665828532b8718510321021538032502121303210215321303210215321303210215321303210215321303210215387b121303210b3a9b175a67480642153a38273518531649032802130) = box22827_1_gram0_run32 :=
  run_from_eq row22827Orientation.signs 32 6 0x85b665828532b8718510321021538032502121303210215321303210215321303210215321303210215321303210215387b121303210b3a9b175a67480642153a38273518531649032802130 box22827_1_gram0_run0_eq (box22827_1_gram0_run32_eq)

private def box22827_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_1_gram0_run32 0 0 6 10 (96750531679422) false).map Grid.toRows)
private def box22827_1_gram0_left : Option (Grid 12) := box22827_1_gram0_leftRows.map Grid.ofRows
private theorem box22827_1_gram0_left_eq : splitChild? row22827Orientation.signs box22827_1_gram0_run32 0 0 6 10 (96750531679422) false = box22827_1_gram0_left := by decide +kernel

private def box22827_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22827Orientation.signs box22827_1_gram0_run32 0 0 6 10 (96750531679422) true).map Grid.toRows)
private def box22827_1_gram0_right : Option (Grid 12) := box22827_1_gram0_rightRows.map Grid.ofRows
private theorem box22827_1_gram0_right_eq : splitChild? row22827Orientation.signs box22827_1_gram0_run32 0 0 6 10 (96750531679422) true = box22827_1_gram0_right := by decide +kernel

private def box22827_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_1_gram0_left.bind (run row22827Orientation.signs 21 0x32b5b275327575b3b283b753b3a873a853b7b386a382b271a3b963b9a287b3757382b38687b56352b8a6))).map Grid.toRows)
private def box22827_1_gram1_run0 : Option (Grid 12) := box22827_1_gram1_run0Rows.map Grid.ofRows
private theorem box22827_1_gram1_run0_eq : (box22827_1_gram0_left.bind (run row22827Orientation.signs 21 0x32b5b275327575b3b283b753b3a873a853b7b386a382b271a3b963b9a287b3757382b38687b56352b8a6)) = box22827_1_gram1_run0 := by decide +kernel

private theorem box22827_1_gram1_run : box22827_1_gram0_left.bind (run row22827Orientation.signs 21 0x32b5b275327575b3b283b753b3a873a853b7b386a382b271a3b963b9a287b3757382b38687b56352b8a6) = box22827_1_gram1_run0 :=
  box22827_1_gram1_run0_eq

def box22827_1_gram1 : Tree 12 := .close 21 0x32b5b275327575b3b283b753b3a873a853b7b386a382b271a3b963b9a287b3757382b38687b56352b8a6
private theorem box22827_1_gram1_checked : box22827_1_gram1.checkToFrom row22827Orientation.signs (fun _ => false) box22827_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box22827_1_gram1_run (by decide +kernel)

private def box22827_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22827_1_gram0_right.bind (run row22827Orientation.signs 15 0x53b7b38673b563b5b37565a853b7a5b6b3867382635265a863a8a5b687b5))).map Grid.toRows)
private def box22827_1_gram2_run0 : Option (Grid 12) := box22827_1_gram2_run0Rows.map Grid.ofRows
private theorem box22827_1_gram2_run0_eq : (box22827_1_gram0_right.bind (run row22827Orientation.signs 15 0x53b7b38673b563b5b37565a853b7a5b6b3867382635265a863a8a5b687b5)) = box22827_1_gram2_run0 := by decide +kernel

private theorem box22827_1_gram2_run : box22827_1_gram0_right.bind (run row22827Orientation.signs 15 0x53b7b38673b563b5b37565a853b7a5b6b3867382635265a863a8a5b687b5) = box22827_1_gram2_run0 :=
  box22827_1_gram2_run0_eq

def box22827_1_gram2 : Tree 12 := .close 15 0x53b7b38673b563b5b37565a853b7a5b6b3867382635265a863a8a5b687b5
private theorem box22827_1_gram2_checked : box22827_1_gram2.checkToFrom row22827Orientation.signs (fun _ => false) box22827_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box22827_1_gram2_run (by decide +kernel)

def box22827_1_gram0 : Tree 12 := .split 38 0x85b665828532b8718510321021538032502121303210215321303210215321303210215321303210215321303210215387b121303210b3a9b175a67480642153a38273518531649032802130 6 10 (96750531679422) box22827_1_gram1 box22827_1_gram2
private theorem box22827_1_gram0_checked : box22827_1_gram0.checkToFrom row22827Orientation.signs (fun _ => false) box22827_1_start = true :=
  Tree.checkToFrom_split_eq box22827_1_gram0_run box22827_1_gram0_left_eq box22827_1_gram0_right_eq box22827_1_gram1_checked box22827_1_gram2_checked

def box22827_1 : CoherenceTree 12 := .box box22827_1_gram0

theorem box22827_1_checked : box22827_1.withAngles row22827Pattern row22827Orientation.signs row22827Cuts
    (fun _ _ => false) (204526754952379, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22827Pattern) (s := row22827Orientation.signs) (cuts := row22827Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 205265626766245)) (t := box22827_1_gram0)
    box22827_1_start_eq box22827_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
