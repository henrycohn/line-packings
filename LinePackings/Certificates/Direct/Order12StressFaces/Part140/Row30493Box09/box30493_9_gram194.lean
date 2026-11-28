module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box09.Bounds

/-! # Gram checks for row 30493 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_9_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram172_right.bind (run row30493Orientation.signs 32 0xb1a4b431b1a4b431b1a4a1b3b431b1a4a1b3b1a4b453543143824210a18454938193b15384924031913031204210a398b263425321539072983295327032403121303120))).map Grid.toRows)
private def box30493_9_gram194_run0 : Option (Grid 12) := box30493_9_gram194_run0Rows.map Grid.ofRows
private theorem box30493_9_gram194_run0_eq : (box30493_9_gram172_right.bind (run row30493Orientation.signs 32 0xb1a4b431b1a4b431b1a4a1b3b431b1a4a1b3b1a4b453543143824210a18454938193b15384924031913031204210a398b263425321539072983295327032403121303120)) = box30493_9_gram194_run0 := by decide +kernel

private def box30493_9_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram194_run0.bind (run row30493Orientation.signs 2 0xb1a4b431))).map Grid.toRows)
private def box30493_9_gram194_run32 : Option (Grid 12) := box30493_9_gram194_run32Rows.map Grid.ofRows
private theorem box30493_9_gram194_run32_eq : (box30493_9_gram194_run0.bind (run row30493Orientation.signs 2 0xb1a4b431)) = box30493_9_gram194_run32 := by decide +kernel

private theorem box30493_9_gram194_run : box30493_9_gram172_right.bind (run row30493Orientation.signs 34 0xb1a4b431b1a4b431b1a4a1b3b431b1a4a1b3b1a4b453543143824210a18454938193b15384924031913031204210a398b263425321539072983295327032403121303120) = box30493_9_gram194_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0xb1a4b431b1a4b431b1a4a1b3b431b1a4a1b3b1a4b453543143824210a18454938193b15384924031913031204210a398b263425321539072983295327032403121303120 box30493_9_gram194_run0_eq (box30493_9_gram194_run32_eq)

private def box30493_9_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram194_run32 0 0 3 5 (-46338011280155) false).map Grid.toRows)
private def box30493_9_gram194_left : Option (Grid 12) := box30493_9_gram194_leftRows.map Grid.ofRows
private theorem box30493_9_gram194_left_eq : splitChild? row30493Orientation.signs box30493_9_gram194_run32 0 0 3 5 (-46338011280155) false = box30493_9_gram194_left := by decide +kernel

private def box30493_9_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_9_gram194_run32 0 0 3 5 (-46338011280155) true).map Grid.toRows)
private def box30493_9_gram194_right : Option (Grid 12) := box30493_9_gram194_rightRows.map Grid.ofRows
private theorem box30493_9_gram194_right_eq : splitChild? row30493Orientation.signs box30493_9_gram194_run32 0 0 3 5 (-46338011280155) true = box30493_9_gram194_right := by decide +kernel

private def box30493_9_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram194_left.bind (run row30493Orientation.signs 18 0xb0737032b371b361b061b041603140317130312071b53265b163b0637153615321536352))).map Grid.toRows)
private def box30493_9_gram195_run0 : Option (Grid 12) := box30493_9_gram195_run0Rows.map Grid.ofRows
private theorem box30493_9_gram195_run0_eq : (box30493_9_gram194_left.bind (run row30493Orientation.signs 18 0xb0737032b371b361b061b041603140317130312071b53265b163b0637153615321536352)) = box30493_9_gram195_run0 := by decide +kernel

private theorem box30493_9_gram195_run : box30493_9_gram194_left.bind (run row30493Orientation.signs 18 0xb0737032b371b361b061b041603140317130312071b53265b163b0637153615321536352) = box30493_9_gram195_run0 :=
  box30493_9_gram195_run0_eq

def box30493_9_gram195 : Tree 12 := .close 18 0xb0737032b371b361b061b041603140317130312071b53265b163b0637153615321536352
private theorem box30493_9_gram195_checked : box30493_9_gram195.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram194_left = true :=
  Tree.checkToFrom_close_eq box30493_9_gram195_run (by decide +kernel)

private def box30493_9_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_9_gram194_right.bind (run row30493Orientation.signs 11 0xb273b36132b7b375b265b1a4b45361536352b5315431))).map Grid.toRows)
private def box30493_9_gram196_run0 : Option (Grid 12) := box30493_9_gram196_run0Rows.map Grid.ofRows
private theorem box30493_9_gram196_run0_eq : (box30493_9_gram194_right.bind (run row30493Orientation.signs 11 0xb273b36132b7b375b265b1a4b45361536352b5315431)) = box30493_9_gram196_run0 := by decide +kernel

private theorem box30493_9_gram196_run : box30493_9_gram194_right.bind (run row30493Orientation.signs 11 0xb273b36132b7b375b265b1a4b45361536352b5315431) = box30493_9_gram196_run0 :=
  box30493_9_gram196_run0_eq

def box30493_9_gram196 : Tree 12 := .close 11 0xb273b36132b7b375b265b1a4b45361536352b5315431
private theorem box30493_9_gram196_checked : box30493_9_gram196.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram194_right = true :=
  Tree.checkToFrom_close_eq box30493_9_gram196_run (by decide +kernel)

def box30493_9_gram194 : Tree 12 := .split 34 0xb1a4b431b1a4b431b1a4a1b3b431b1a4a1b3b1a4b453543143824210a18454938193b15384924031913031204210a398b263425321539072983295327032403121303120 3 5 (-46338011280155) box30493_9_gram195 box30493_9_gram196
theorem box30493_9_gram194_checked : box30493_9_gram194.checkToFrom row30493Orientation.signs (fun _ => false) box30493_9_gram172_right = true :=
  Tree.checkToFrom_split_eq box30493_9_gram194_run box30493_9_gram194_left_eq box30493_9_gram194_right_eq box30493_9_gram195_checked box30493_9_gram196_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
