module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box14.Bounds

/-! # Gram checks for row 27688 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27688_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram18_right.bind (run row27688Orientation.signs 2 0xa3873271))).map Grid.toRows)
private def box27688_14_gram80_run0 : Option (Grid 12) := box27688_14_gram80_run0Rows.map Grid.ofRows
private theorem box27688_14_gram80_run0_eq : (box27688_14_gram18_right.bind (run row27688Orientation.signs 2 0xa3873271)) = box27688_14_gram80_run0 := by decide +kernel

private theorem box27688_14_gram80_run : box27688_14_gram18_right.bind (run row27688Orientation.signs 2 0xa3873271) = box27688_14_gram80_run0 :=
  box27688_14_gram80_run0_eq

private def box27688_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram80_run0 0 0 1 7 (-93654743833776) false).map Grid.toRows)
private def box27688_14_gram80_left : Option (Grid 12) := box27688_14_gram80_leftRows.map Grid.ofRows
private theorem box27688_14_gram80_left_eq : splitChild? row27688Orientation.signs box27688_14_gram80_run0 0 0 1 7 (-93654743833776) false = box27688_14_gram80_left := by decide +kernel

private def box27688_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram80_run0 0 0 1 7 (-93654743833776) true).map Grid.toRows)
private def box27688_14_gram80_right : Option (Grid 12) := box27688_14_gram80_rightRows.map Grid.ofRows
private theorem box27688_14_gram80_right_eq : splitChild? row27688Orientation.signs box27688_14_gram80_run0 0 0 1 7 (-93654743833776) true = box27688_14_gram80_right := by decide +kernel

private def box27688_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram80_left.bind (run row27688Orientation.signs 7 0x73a575a37521213052a332717531))).map Grid.toRows)
private def box27688_14_gram81_run0 : Option (Grid 12) := box27688_14_gram81_run0Rows.map Grid.ofRows
private theorem box27688_14_gram81_run0_eq : (box27688_14_gram80_left.bind (run row27688Orientation.signs 7 0x73a575a37521213052a332717531)) = box27688_14_gram81_run0 := by decide +kernel

private theorem box27688_14_gram81_run : box27688_14_gram80_left.bind (run row27688Orientation.signs 7 0x73a575a37521213052a332717531) = box27688_14_gram81_run0 :=
  box27688_14_gram81_run0_eq

def box27688_14_gram81 : Tree 12 := .close 7 0x73a575a37521213052a332717531
private theorem box27688_14_gram81_checked : box27688_14_gram81.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram81_run (by decide +kernel)

private def box27688_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram80_right.bind (run row27688Orientation.signs 21 0x738575a385735371a387738575a385735371a3877385758385735371738575835073537175a375417031))).map Grid.toRows)
private def box27688_14_gram82_run0 : Option (Grid 12) := box27688_14_gram82_run0Rows.map Grid.ofRows
private theorem box27688_14_gram82_run0_eq : (box27688_14_gram80_right.bind (run row27688Orientation.signs 21 0x738575a385735371a387738575a385735371a3877385758385735371738575835073537175a375417031)) = box27688_14_gram82_run0 := by decide +kernel

private theorem box27688_14_gram82_run : box27688_14_gram80_right.bind (run row27688Orientation.signs 21 0x738575a385735371a387738575a385735371a3877385758385735371738575835073537175a375417031) = box27688_14_gram82_run0 :=
  box27688_14_gram82_run0_eq

private def box27688_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram82_run0 0 0 3 7 (78603575135634) false).map Grid.toRows)
private def box27688_14_gram82_left : Option (Grid 12) := box27688_14_gram82_leftRows.map Grid.ofRows
private theorem box27688_14_gram82_left_eq : splitChild? row27688Orientation.signs box27688_14_gram82_run0 0 0 3 7 (78603575135634) false = box27688_14_gram82_left := by decide +kernel

private def box27688_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_14_gram82_run0 0 0 3 7 (78603575135634) true).map Grid.toRows)
private def box27688_14_gram82_right : Option (Grid 12) := box27688_14_gram82_rightRows.map Grid.ofRows
private theorem box27688_14_gram82_right_eq : splitChild? row27688Orientation.signs box27688_14_gram82_run0 0 0 3 7 (78603575135634) true = box27688_14_gram82_right := by decide +kernel

private def box27688_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram82_left.bind (run row27688Orientation.signs 32 0xb763b3726372b73276323275b26576a35273a65363b932b752b6b26596a3b2735273a653327063b932b752b6b3a56375b26596a3b2735273a6537632705163b932b752b6b265b7a396a375a3b27352735371327063b932b752b66375b265b27352737051327052b6a6b5b3a5b5a375a3b27376b2537170513270b265b7a375a3b2735273637253717051327052b6b3a5b5a375a353717051503175a3a973b573b3a7a38753717031))).map Grid.toRows)
private def box27688_14_gram83_run0 : Option (Grid 12) := box27688_14_gram83_run0Rows.map Grid.ofRows
private theorem box27688_14_gram83_run0_eq : (box27688_14_gram82_left.bind (run row27688Orientation.signs 32 0xb763b3726372b73276323275b26576a35273a65363b932b752b6b26596a3b2735273a653327063b932b752b6b3a56375b26596a3b2735273a6537632705163b932b752b6b265b7a396a375a3b27352735371327063b932b752b66375b265b27352737051327052b6a6b5b3a5b5a375a3b27376b2537170513270b265b7a375a3b2735273637253717051327052b6b3a5b5a375a353717051503175a3a973b573b3a7a38753717031)) = box27688_14_gram83_run0 := by decide +kernel

private def box27688_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram83_run0.bind (run row27688Orientation.signs 32 0xb763b3726372b73276323275b26576a35273a65363b932b752b6b26596a3b2735273a653327063b932b752b6b3a56375b26596a3b2735273a6537632705163b932b752b6b265b7a396a375a3b27352735371327063b932b752b66375b265b27352737051327052b6))).map Grid.toRows)
private def box27688_14_gram83_run32 : Option (Grid 12) := box27688_14_gram83_run32Rows.map Grid.ofRows
private theorem box27688_14_gram83_run32_eq : (box27688_14_gram83_run0.bind (run row27688Orientation.signs 32 0xb763b3726372b73276323275b26576a35273a65363b932b752b6b26596a3b2735273a653327063b932b752b6b3a56375b26596a3b2735273a6537632705163b932b752b6b265b7a396a375a3b27352735371327063b932b752b66375b265b27352737051327052b6)) = box27688_14_gram83_run32 := by decide +kernel

private def box27688_14_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram83_run32.bind (run row27688Orientation.signs 20 0xb763b3726372b73276323275b26576a35273a65363b932b752b6b26596a3b2735273a653327063b9))).map Grid.toRows)
private def box27688_14_gram83_run64 : Option (Grid 12) := box27688_14_gram83_run64Rows.map Grid.ofRows
private theorem box27688_14_gram83_run64_eq : (box27688_14_gram83_run32.bind (run row27688Orientation.signs 20 0xb763b3726372b73276323275b26576a35273a65363b932b752b6b26596a3b2735273a653327063b9)) = box27688_14_gram83_run64 := by decide +kernel

private theorem box27688_14_gram83_run : box27688_14_gram82_left.bind (run row27688Orientation.signs 84 0xb763b3726372b73276323275b26576a35273a65363b932b752b6b26596a3b2735273a653327063b932b752b6b3a56375b26596a3b2735273a6537632705163b932b752b6b265b7a396a375a3b27352735371327063b932b752b66375b265b27352737051327052b6a6b5b3a5b5a375a3b27376b2537170513270b265b7a375a3b2735273637253717051327052b6b3a5b5a375a353717051503175a3a973b573b3a7a38753717031) = box27688_14_gram83_run64 :=
  run_from_eq row27688Orientation.signs 32 52 0xb763b3726372b73276323275b26576a35273a65363b932b752b6b26596a3b2735273a653327063b932b752b6b3a56375b26596a3b2735273a6537632705163b932b752b6b265b7a396a375a3b27352735371327063b932b752b66375b265b27352737051327052b6a6b5b3a5b5a375a3b27376b2537170513270b265b7a375a3b2735273637253717051327052b6b3a5b5a375a353717051503175a3a973b573b3a7a38753717031 box27688_14_gram83_run0_eq (run_from_eq row27688Orientation.signs 32 20 0xb763b3726372b73276323275b26576a35273a65363b932b752b6b26596a3b2735273a653327063b932b752b6b3a56375b26596a3b2735273a6537632705163b932b752b6b265b7a396a375a3b27352735371327063b932b752b66375b265b27352737051327052b6 box27688_14_gram83_run32_eq (box27688_14_gram83_run64_eq))

def box27688_14_gram83 : Tree 12 := .close 84 0xb763b3726372b73276323275b26576a35273a65363b932b752b6b26596a3b2735273a653327063b932b752b6b3a56375b26596a3b2735273a6537632705163b932b752b6b265b7a396a375a3b27352735371327063b932b752b66375b265b27352737051327052b6a6b5b3a5b5a375a3b27376b2537170513270b265b7a375a3b2735273637253717051327052b6b3a5b5a375a353717051503175a3a973b573b3a7a38753717031
private theorem box27688_14_gram83_checked : box27688_14_gram83.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram82_left = true :=
  Tree.checkToFrom_close_eq box27688_14_gram83_run (by decide +kernel)

private def box27688_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_14_gram82_right.bind (run row27688Orientation.signs 7 0xa3877385a3757583857353717531))).map Grid.toRows)
private def box27688_14_gram84_run0 : Option (Grid 12) := box27688_14_gram84_run0Rows.map Grid.ofRows
private theorem box27688_14_gram84_run0_eq : (box27688_14_gram82_right.bind (run row27688Orientation.signs 7 0xa3877385a3757583857353717531)) = box27688_14_gram84_run0 := by decide +kernel

private theorem box27688_14_gram84_run : box27688_14_gram82_right.bind (run row27688Orientation.signs 7 0xa3877385a3757583857353717531) = box27688_14_gram84_run0 :=
  box27688_14_gram84_run0_eq

def box27688_14_gram84 : Tree 12 := .close 7 0xa3877385a3757583857353717531
private theorem box27688_14_gram84_checked : box27688_14_gram84.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram82_right = true :=
  Tree.checkToFrom_close_eq box27688_14_gram84_run (by decide +kernel)

def box27688_14_gram82 : Tree 12 := .split 21 0x738575a385735371a387738575a385735371a3877385758385735371738575835073537175a375417031 3 7 (78603575135634) box27688_14_gram83 box27688_14_gram84
private theorem box27688_14_gram82_checked : box27688_14_gram82.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram82_run box27688_14_gram82_left_eq box27688_14_gram82_right_eq box27688_14_gram83_checked box27688_14_gram84_checked

def box27688_14_gram80 : Tree 12 := .split 2 0xa3873271 1 7 (-93654743833776) box27688_14_gram81 box27688_14_gram82
theorem box27688_14_gram80_checked : box27688_14_gram80.checkToFrom row27688Orientation.signs (fun _ => false) box27688_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27688_14_gram80_run box27688_14_gram80_left_eq box27688_14_gram80_right_eq box27688_14_gram81_checked box27688_14_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
