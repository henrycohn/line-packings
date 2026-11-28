module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box11.Bounds

/-! # Gram checks for row 30493 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_11_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram192_right.bind (run row30493Orientation.signs 17 0x5431549343824210403171303120a398a194a9848493215391529832863295322130))).map Grid.toRows)
private def box30493_11_gram220_run0 : Option (Grid 12) := box30493_11_gram220_run0Rows.map Grid.ofRows
private theorem box30493_11_gram220_run0_eq : (box30493_11_gram192_right.bind (run row30493Orientation.signs 17 0x5431549343824210403171303120a398a194a9848493215391529832863295322130)) = box30493_11_gram220_run0 := by decide +kernel

private theorem box30493_11_gram220_run : box30493_11_gram192_right.bind (run row30493Orientation.signs 17 0x5431549343824210403171303120a398a194a9848493215391529832863295322130) = box30493_11_gram220_run0 :=
  box30493_11_gram220_run0_eq

private def box30493_11_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram220_run0 0 0 3 5 (-48336613357175) false).map Grid.toRows)
private def box30493_11_gram220_left : Option (Grid 12) := box30493_11_gram220_leftRows.map Grid.ofRows
private theorem box30493_11_gram220_left_eq : splitChild? row30493Orientation.signs box30493_11_gram220_run0 0 0 3 5 (-48336613357175) false = box30493_11_gram220_left := by decide +kernel

private def box30493_11_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram220_run0 0 0 3 5 (-48336613357175) true).map Grid.toRows)
private def box30493_11_gram220_right : Option (Grid 12) := box30493_11_gram220_rightRows.map Grid.ofRows
private theorem box30493_11_gram220_right_eq : splitChild? row30493Orientation.signs box30493_11_gram220_run0 0 0 3 5 (-48336613357175) true = box30493_11_gram220_right := by decide +kernel

private def box30493_11_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram220_left.bind (run row30493Orientation.signs 31 0xb371b361712071b6b1a4a194a984b163b45361538492438253626352703276315431312042104395b3758265326586537153615321536352915295329531))).map Grid.toRows)
private def box30493_11_gram221_run0 : Option (Grid 12) := box30493_11_gram221_run0Rows.map Grid.ofRows
private theorem box30493_11_gram221_run0_eq : (box30493_11_gram220_left.bind (run row30493Orientation.signs 31 0xb371b361712071b6b1a4a194a984b163b45361538492438253626352703276315431312042104395b3758265326586537153615321536352915295329531)) = box30493_11_gram221_run0 := by decide +kernel

private theorem box30493_11_gram221_run : box30493_11_gram220_left.bind (run row30493Orientation.signs 31 0xb371b361712071b6b1a4a194a984b163b45361538492438253626352703276315431312042104395b3758265326586537153615321536352915295329531) = box30493_11_gram221_run0 :=
  box30493_11_gram221_run0_eq

def box30493_11_gram221 : Tree 12 := .close 31 0xb371b361712071b6b1a4a194a984b163b45361538492438253626352703276315431312042104395b3758265326586537153615321536352915295329531
private theorem box30493_11_gram221_checked : box30493_11_gram221.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram220_left = true :=
  Tree.checkToFrom_close_eq box30493_11_gram221_run (by decide +kernel)

private def box30493_11_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram220_right.bind (run row30493Orientation.signs 27 0xb265b273b361b531b230b375b1a46153b07275626352703276b1b531b431b3753265b1a4a1b3b0637653b453b1537153615363525431))).map Grid.toRows)
private def box30493_11_gram222_run0 : Option (Grid 12) := box30493_11_gram222_run0Rows.map Grid.ofRows
private theorem box30493_11_gram222_run0_eq : (box30493_11_gram220_right.bind (run row30493Orientation.signs 27 0xb265b273b361b531b230b375b1a46153b07275626352703276b1b531b431b3753265b1a4a1b3b0637653b453b1537153615363525431)) = box30493_11_gram222_run0 := by decide +kernel

private theorem box30493_11_gram222_run : box30493_11_gram220_right.bind (run row30493Orientation.signs 27 0xb265b273b361b531b230b375b1a46153b07275626352703276b1b531b431b3753265b1a4a1b3b0637653b453b1537153615363525431) = box30493_11_gram222_run0 :=
  box30493_11_gram222_run0_eq

def box30493_11_gram222 : Tree 12 := .close 27 0xb265b273b361b531b230b375b1a46153b07275626352703276b1b531b431b3753265b1a4a1b3b0637653b453b1537153615363525431
private theorem box30493_11_gram222_checked : box30493_11_gram222.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram220_right = true :=
  Tree.checkToFrom_close_eq box30493_11_gram222_run (by decide +kernel)

def box30493_11_gram220 : Tree 12 := .split 17 0x5431549343824210403171303120a398a194a9848493215391529832863295322130 3 5 (-48336613357175) box30493_11_gram221 box30493_11_gram222
theorem box30493_11_gram220_checked : box30493_11_gram220.checkToFrom row30493Orientation.signs (fun _ => false) box30493_11_gram192_right = true :=
  Tree.checkToFrom_split_eq box30493_11_gram220_run box30493_11_gram220_left_eq box30493_11_gram220_right_eq box30493_11_gram221_checked box30493_11_gram222_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
