module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box10.Bounds

/-! # Gram checks for row 30493 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_10_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram186_right.bind (run row30493Orientation.signs 29 0xb1a4b431b1a4b431b1a4a1b3b1a4b453543143824210a194a9845493b15384924031913031204210a398b2632153907298328632953270322130))).map Grid.toRows)
private def box30493_10_gram212_run0 : Option (Grid 12) := box30493_10_gram212_run0Rows.map Grid.ofRows
private theorem box30493_10_gram212_run0_eq : (box30493_10_gram186_right.bind (run row30493Orientation.signs 29 0xb1a4b431b1a4b431b1a4a1b3b1a4b453543143824210a194a9845493b15384924031913031204210a398b2632153907298328632953270322130)) = box30493_10_gram212_run0 := by decide +kernel

private theorem box30493_10_gram212_run : box30493_10_gram186_right.bind (run row30493Orientation.signs 29 0xb1a4b431b1a4b431b1a4a1b3b1a4b453543143824210a194a9845493b15384924031913031204210a398b2632153907298328632953270322130) = box30493_10_gram212_run0 :=
  box30493_10_gram212_run0_eq

private def box30493_10_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram212_run0 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box30493_10_gram212_left : Option (Grid 12) := box30493_10_gram212_leftRows.map Grid.ofRows
private theorem box30493_10_gram212_left_eq : splitChild? row30493Orientation.signs box30493_10_gram212_run0 0 0 3 5 (-47336463770566) false = box30493_10_gram212_left := by decide +kernel

private def box30493_10_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram212_run0 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box30493_10_gram212_right : Option (Grid 12) := box30493_10_gram212_rightRows.map Grid.ofRows
private theorem box30493_10_gram212_right_eq : splitChild? row30493Orientation.signs box30493_10_gram212_run0 0 0 3 5 (-47336463770566) true = box30493_10_gram212_right := by decide +kernel

private def box30493_10_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram212_left.bind (run row30493Orientation.signs 32 0x31b6b375b1a4b563b453615343827562635276b1b361763154317130312042104395b37582653265b1a4a1b38653715361532153438263529532703232519531b431))).map Grid.toRows)
private def box30493_10_gram213_run0 : Option (Grid 12) := box30493_10_gram213_run0Rows.map Grid.ofRows
private theorem box30493_10_gram213_run0_eq : (box30493_10_gram212_left.bind (run row30493Orientation.signs 32 0x31b6b375b1a4b563b453615343827562635276b1b361763154317130312042104395b37582653265b1a4a1b38653715361532153438263529532703232519531b431)) = box30493_10_gram213_run0 := by decide +kernel

private def box30493_10_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram213_run0.bind (run row30493Orientation.signs 1 0x31b6))).map Grid.toRows)
private def box30493_10_gram213_run32 : Option (Grid 12) := box30493_10_gram213_run32Rows.map Grid.ofRows
private theorem box30493_10_gram213_run32_eq : (box30493_10_gram213_run0.bind (run row30493Orientation.signs 1 0x31b6)) = box30493_10_gram213_run32 := by decide +kernel

private theorem box30493_10_gram213_run : box30493_10_gram212_left.bind (run row30493Orientation.signs 33 0x31b6b375b1a4b563b453615343827562635276b1b361763154317130312042104395b37582653265b1a4a1b38653715361532153438263529532703232519531b431) = box30493_10_gram213_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0x31b6b375b1a4b563b453615343827562635276b1b361763154317130312042104395b37582653265b1a4a1b38653715361532153438263529532703232519531b431 box30493_10_gram213_run0_eq (box30493_10_gram213_run32_eq)

def box30493_10_gram213 : Tree 12 := .close 33 0x31b6b375b1a4b563b453615343827562635276b1b361763154317130312042104395b37582653265b1a4a1b38653715361532153438263529532703232519531b431
private theorem box30493_10_gram213_checked : box30493_10_gram213.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram212_left = true :=
  Tree.checkToFrom_close_eq box30493_10_gram213_run (by decide +kernel)

private def box30493_10_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram212_right.bind (run row30493Orientation.signs 11 0x32b7b265b361b531b375b1a4a1b3b453615363525431))).map Grid.toRows)
private def box30493_10_gram214_run0 : Option (Grid 12) := box30493_10_gram214_run0Rows.map Grid.ofRows
private theorem box30493_10_gram214_run0_eq : (box30493_10_gram212_right.bind (run row30493Orientation.signs 11 0x32b7b265b361b531b375b1a4a1b3b453615363525431)) = box30493_10_gram214_run0 := by decide +kernel

private theorem box30493_10_gram214_run : box30493_10_gram212_right.bind (run row30493Orientation.signs 11 0x32b7b265b361b531b375b1a4a1b3b453615363525431) = box30493_10_gram214_run0 :=
  box30493_10_gram214_run0_eq

def box30493_10_gram214 : Tree 12 := .close 11 0x32b7b265b361b531b375b1a4a1b3b453615363525431
private theorem box30493_10_gram214_checked : box30493_10_gram214.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram212_right = true :=
  Tree.checkToFrom_close_eq box30493_10_gram214_run (by decide +kernel)

def box30493_10_gram212 : Tree 12 := .split 29 0xb1a4b431b1a4b431b1a4a1b3b1a4b453543143824210a194a9845493b15384924031913031204210a398b2632153907298328632953270322130 3 5 (-47336463770566) box30493_10_gram213 box30493_10_gram214
theorem box30493_10_gram212_checked : box30493_10_gram212.checkToFrom row30493Orientation.signs (fun _ => false) box30493_10_gram186_right = true :=
  Tree.checkToFrom_split_eq box30493_10_gram212_run box30493_10_gram212_left_eq box30493_10_gram212_right_eq box30493_10_gram213_checked box30493_10_gram214_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
