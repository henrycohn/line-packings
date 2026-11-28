module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram912_left.bind (run row27686Orientation.signs 15 0x21303210a27321303210213032102130321021303210213075a132718731))).map Grid.toRows)
private def box27686_5_gram913_run0 : Option (Grid 12) := box27686_5_gram913_run0Rows.map Grid.ofRows
private theorem box27686_5_gram913_run0_eq : (box27686_5_gram912_left.bind (run row27686Orientation.signs 15 0x21303210a27321303210213032102130321021303210213075a132718731)) = box27686_5_gram913_run0 := by decide +kernel

private theorem box27686_5_gram913_run : box27686_5_gram912_left.bind (run row27686Orientation.signs 15 0x21303210a27321303210213032102130321021303210213075a132718731) = box27686_5_gram913_run0 :=
  box27686_5_gram913_run0_eq

private def box27686_5_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram913_run0 0 0 3 7 (132356016076618) false).map Grid.toRows)
private def box27686_5_gram913_left : Option (Grid 12) := box27686_5_gram913_leftRows.map Grid.ofRows
private theorem box27686_5_gram913_left_eq : splitChild? row27686Orientation.signs box27686_5_gram913_run0 0 0 3 7 (132356016076618) false = box27686_5_gram913_left := by decide +kernel

private def box27686_5_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram913_run0 0 0 3 7 (132356016076618) true).map Grid.toRows)
private def box27686_5_gram913_right : Option (Grid 12) := box27686_5_gram913_rightRows.map Grid.ofRows
private theorem box27686_5_gram913_right_eq : splitChild? row27686Orientation.signs box27686_5_gram913_run0 0 0 3 7 (132356016076618) true = box27686_5_gram913_right := by decide +kernel

private def box27686_5_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram913_left.bind (run row27686Orientation.signs 2 0x82737031))).map Grid.toRows)
private def box27686_5_gram914_run0 : Option (Grid 12) := box27686_5_gram914_run0Rows.map Grid.ofRows
private theorem box27686_5_gram914_run0_eq : (box27686_5_gram913_left.bind (run row27686Orientation.signs 2 0x82737031)) = box27686_5_gram914_run0 := by decide +kernel

private theorem box27686_5_gram914_run : box27686_5_gram913_left.bind (run row27686Orientation.signs 2 0x82737031) = box27686_5_gram914_run0 :=
  box27686_5_gram914_run0_eq

private def box27686_5_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram914_run0 0 0 1 10 (87017731008459) false).map Grid.toRows)
private def box27686_5_gram914_left : Option (Grid 12) := box27686_5_gram914_leftRows.map Grid.ofRows
private theorem box27686_5_gram914_left_eq : splitChild? row27686Orientation.signs box27686_5_gram914_run0 0 0 1 10 (87017731008459) false = box27686_5_gram914_left := by decide +kernel

private def box27686_5_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram914_run0 0 0 1 10 (87017731008459) true).map Grid.toRows)
private def box27686_5_gram914_right : Option (Grid 12) := box27686_5_gram914_rightRows.map Grid.ofRows
private theorem box27686_5_gram914_right_eq : splitChild? row27686Orientation.signs box27686_5_gram914_run0 0 0 1 10 (87017731008459) true = box27686_5_gram914_right := by decide +kernel

private def box27686_5_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram914_left.bind (run row27686Orientation.signs 3 0x81a7718387a1))).map Grid.toRows)
private def box27686_5_gram915_run0 : Option (Grid 12) := box27686_5_gram915_run0Rows.map Grid.ofRows
private theorem box27686_5_gram915_run0_eq : (box27686_5_gram914_left.bind (run row27686Orientation.signs 3 0x81a7718387a1)) = box27686_5_gram915_run0 := by decide +kernel

private theorem box27686_5_gram915_run : box27686_5_gram914_left.bind (run row27686Orientation.signs 3 0x81a7718387a1) = box27686_5_gram915_run0 :=
  box27686_5_gram915_run0_eq

def box27686_5_gram915 : Tree 12 := .close 3 0x81a7718387a1
private theorem box27686_5_gram915_checked : box27686_5_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram914_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram915_run (by decide +kernel)

private def box27686_5_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram914_right.bind (run row27686Orientation.signs 17 0x8174817387a18490983084a771838173807387a17051507387a275a182a1a471a271))).map Grid.toRows)
private def box27686_5_gram916_run0 : Option (Grid 12) := box27686_5_gram916_run0Rows.map Grid.ofRows
private theorem box27686_5_gram916_run0_eq : (box27686_5_gram914_right.bind (run row27686Orientation.signs 17 0x8174817387a18490983084a771838173807387a17051507387a275a182a1a471a271)) = box27686_5_gram916_run0 := by decide +kernel

private theorem box27686_5_gram916_run : box27686_5_gram914_right.bind (run row27686Orientation.signs 17 0x8174817387a18490983084a771838173807387a17051507387a275a182a1a471a271) = box27686_5_gram916_run0 :=
  box27686_5_gram916_run0_eq

def box27686_5_gram916 : Tree 12 := .close 17 0x8174817387a18490983084a771838173807387a17051507387a275a182a1a471a271
private theorem box27686_5_gram916_checked : box27686_5_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram914_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram916_run (by decide +kernel)

def box27686_5_gram914 : Tree 12 := .split 2 0x82737031 1 10 (87017731008459) box27686_5_gram915 box27686_5_gram916
private theorem box27686_5_gram914_checked : box27686_5_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram913_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram914_run box27686_5_gram914_left_eq box27686_5_gram914_right_eq box27686_5_gram915_checked box27686_5_gram916_checked

private def box27686_5_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram913_right.bind (run row27686Orientation.signs 6 0x81a787a5857387a187317531))).map Grid.toRows)
private def box27686_5_gram917_run0 : Option (Grid 12) := box27686_5_gram917_run0Rows.map Grid.ofRows
private theorem box27686_5_gram917_run0_eq : (box27686_5_gram913_right.bind (run row27686Orientation.signs 6 0x81a787a5857387a187317531)) = box27686_5_gram917_run0 := by decide +kernel

private theorem box27686_5_gram917_run : box27686_5_gram913_right.bind (run row27686Orientation.signs 6 0x81a787a5857387a187317531) = box27686_5_gram917_run0 :=
  box27686_5_gram917_run0_eq

def box27686_5_gram917 : Tree 12 := .close 6 0x81a787a5857387a187317531
private theorem box27686_5_gram917_checked : box27686_5_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram913_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram917_run (by decide +kernel)

def box27686_5_gram913 : Tree 12 := .split 15 0x21303210a27321303210213032102130321021303210213075a132718731 3 7 (132356016076618) box27686_5_gram914 box27686_5_gram917
theorem box27686_5_gram913_checked : box27686_5_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram912_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram913_run box27686_5_gram913_left_eq box27686_5_gram913_right_eq box27686_5_gram914_checked box27686_5_gram917_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
