module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box06.Bounds

/-! # Gram checks for row 27773 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27773_6_gram6_run : box27773_6_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_6_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_6_gram2_right

private def box27773_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram2_right 0 0 1 2 (52976690162841) false).map Grid.toRows)
private def box27773_6_gram6_left : Option (Grid 12) := box27773_6_gram6_leftRows.map Grid.ofRows
private theorem box27773_6_gram6_left_eq : splitChild? row27773Orientation.signs box27773_6_gram2_right 0 0 1 2 (52976690162841) false = box27773_6_gram6_left := by decide +kernel

private def box27773_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram2_right 0 0 1 2 (52976690162841) true).map Grid.toRows)
private def box27773_6_gram6_right : Option (Grid 12) := box27773_6_gram6_rightRows.map Grid.ofRows
private theorem box27773_6_gram6_right_eq : splitChild? row27773Orientation.signs box27773_6_gram2_right 0 0 1 2 (52976690162841) true = box27773_6_gram6_right := by decide +kernel

private def box27773_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram6_left.bind (run row27773Orientation.signs 6 0xa2657642a271425150215210))).map Grid.toRows)
private def box27773_6_gram7_run0 : Option (Grid 12) := box27773_6_gram7_run0Rows.map Grid.ofRows
private theorem box27773_6_gram7_run0_eq : (box27773_6_gram6_left.bind (run row27773Orientation.signs 6 0xa2657642a271425150215210)) = box27773_6_gram7_run0 := by decide +kernel

private theorem box27773_6_gram7_run : box27773_6_gram6_left.bind (run row27773Orientation.signs 6 0xa2657642a271425150215210) = box27773_6_gram7_run0 :=
  box27773_6_gram7_run0_eq

private def box27773_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram7_run0 0 0 0 5 (93691765749706) false).map Grid.toRows)
private def box27773_6_gram7_left : Option (Grid 12) := box27773_6_gram7_leftRows.map Grid.ofRows
private theorem box27773_6_gram7_left_eq : splitChild? row27773Orientation.signs box27773_6_gram7_run0 0 0 0 5 (93691765749706) false = box27773_6_gram7_left := by decide +kernel

private def box27773_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram7_run0 0 0 0 5 (93691765749706) true).map Grid.toRows)
private def box27773_6_gram7_right : Option (Grid 12) := box27773_6_gram7_rightRows.map Grid.ofRows
private theorem box27773_6_gram7_right_eq : splitChild? row27773Orientation.signs box27773_6_gram7_run0 0 0 0 5 (93691765749706) true = box27773_6_gram7_right := by decide +kernel

private def box27773_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram7_left.bind (run row27773Orientation.signs 32 0x92b6b296b2a5b5649654b593b493a2839653925363826472b362a352863282714251435032502150954086a5a265b2647154905386726372a6526352853275328132a28182714251405175217321532150213250215095405210))).map Grid.toRows)
private def box27773_6_gram8_run0 : Option (Grid 12) := box27773_6_gram8_run0Rows.map Grid.ofRows
private theorem box27773_6_gram8_run0_eq : (box27773_6_gram7_left.bind (run row27773Orientation.signs 32 0x92b6b296b2a5b5649654b593b493a2839653925363826472b362a352863282714251435032502150954086a5a265b2647154905386726372a6526352853275328132a28182714251405175217321532150213250215095405210)) = box27773_6_gram8_run0 := by decide +kernel

private def box27773_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram8_run0.bind (run row27773Orientation.signs 13 0x92b6b296b2a5b5649654b593b493a2839653925363826472b362))).map Grid.toRows)
private def box27773_6_gram8_run32 : Option (Grid 12) := box27773_6_gram8_run32Rows.map Grid.ofRows
private theorem box27773_6_gram8_run32_eq : (box27773_6_gram8_run0.bind (run row27773Orientation.signs 13 0x92b6b296b2a5b5649654b593b493a2839653925363826472b362)) = box27773_6_gram8_run32 := by decide +kernel

private theorem box27773_6_gram8_run : box27773_6_gram7_left.bind (run row27773Orientation.signs 45 0x92b6b296b2a5b5649654b593b493a2839653925363826472b362a352863282714251435032502150954086a5a265b2647154905386726372a6526352853275328132a28182714251405175217321532150213250215095405210) = box27773_6_gram8_run32 :=
  run_from_eq row27773Orientation.signs 32 13 0x92b6b296b2a5b5649654b593b493a2839653925363826472b362a352863282714251435032502150954086a5a265b2647154905386726372a6526352853275328132a28182714251405175217321532150213250215095405210 box27773_6_gram8_run0_eq (box27773_6_gram8_run32_eq)

def box27773_6_gram8 : Tree 12 := .close 45 0x92b6b296b2a5b5649654b593b493a2839653925363826472b362a352863282714251435032502150954086a5a265b2647154905386726372a6526352853275328132a28182714251405175217321532150213250215095405210
private theorem box27773_6_gram8_checked : box27773_6_gram8.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram8_run (by decide +kernel)

private def box27773_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram7_right.bind (run row27773Orientation.signs 3 0xa06560524051))).map Grid.toRows)
private def box27773_6_gram9_run0 : Option (Grid 12) := box27773_6_gram9_run0Rows.map Grid.ofRows
private theorem box27773_6_gram9_run0_eq : (box27773_6_gram7_right.bind (run row27773Orientation.signs 3 0xa06560524051)) = box27773_6_gram9_run0 := by decide +kernel

private theorem box27773_6_gram9_run : box27773_6_gram7_right.bind (run row27773Orientation.signs 3 0xa06560524051) = box27773_6_gram9_run0 :=
  box27773_6_gram9_run0_eq

private def box27773_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram9_run0 0 0 1 2 (36520399124409) false).map Grid.toRows)
private def box27773_6_gram9_left : Option (Grid 12) := box27773_6_gram9_leftRows.map Grid.ofRows
private theorem box27773_6_gram9_left_eq : splitChild? row27773Orientation.signs box27773_6_gram9_run0 0 0 1 2 (36520399124409) false = box27773_6_gram9_left := by decide +kernel

private def box27773_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram9_run0 0 0 1 2 (36520399124409) true).map Grid.toRows)
private def box27773_6_gram9_right : Option (Grid 12) := box27773_6_gram9_rightRows.map Grid.ofRows
private theorem box27773_6_gram9_right_eq : splitChild? row27773Orientation.signs box27773_6_gram9_run0 0 0 1 2 (36520399124409) true = box27773_6_gram9_right := by decide +kernel

private def box27773_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27773_6_gram10_run0 : Option (Grid 12) := box27773_6_gram10_run0Rows.map Grid.ofRows
private theorem box27773_6_gram10_run0_eq : (box27773_6_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210)) = box27773_6_gram10_run0 := by decide +kernel

private theorem box27773_6_gram10_run : box27773_6_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210) = box27773_6_gram10_run0 :=
  box27773_6_gram10_run0_eq

def box27773_6_gram10 : Tree 12 := .close 3 0x647242515210
private theorem box27773_6_gram10_checked : box27773_6_gram10.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram10_run (by decide +kernel)

private def box27773_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram9_right.bind (run row27773Orientation.signs 32 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321a021a450a64073a8a2b671547532813282a1a2818271a721a3217321a021a450a64073a8a2b6715470547532813282a1a2818271a721a321a021a450a64073a8a2b660a571547532813282a1a2818271a721a321a021a450a64073a8a2b660a5813282a1a2818271a721a321a021a450a640a2b660a5813282a1a2818271a021a450a640a2b6813282a1a2818271a621a021a450a2b660a5a0658132a2818271a621a021a640b2646472637261528132a28182714251a42173215321a0213210))).map Grid.toRows)
private def box27773_6_gram11_run0 : Option (Grid 12) := box27773_6_gram11_run0Rows.map Grid.ofRows
private theorem box27773_6_gram11_run0_eq : (box27773_6_gram9_right.bind (run row27773Orientation.signs 32 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321a021a450a64073a8a2b671547532813282a1a2818271a721a3217321a021a450a64073a8a2b6715470547532813282a1a2818271a721a321a021a450a64073a8a2b660a571547532813282a1a2818271a721a321a021a450a64073a8a2b660a5813282a1a2818271a721a321a021a450a640a2b660a5813282a1a2818271a021a450a640a2b6813282a1a2818271a621a021a450a2b660a5a0658132a2818271a621a021a640b2646472637261528132a28182714251a42173215321a0213210)) = box27773_6_gram11_run0 := by decide +kernel

private def box27773_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram11_run0.bind (run row27773Orientation.signs 32 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321a021a450a64073a8a2b671547532813282a1a2818271a721a3217321a021a450a64073a8a2b6715470547532813282a1a2818271a721a321a021a450a64073a8a2b660a571547532813282a1a2818271a721a321a021a450a64073a8a2b660a5813282a1a2818271a721a321a021a450a640a2b660a5813282a1a2818271a021))).map Grid.toRows)
private def box27773_6_gram11_run32 : Option (Grid 12) := box27773_6_gram11_run32Rows.map Grid.ofRows
private theorem box27773_6_gram11_run32_eq : (box27773_6_gram11_run0.bind (run row27773Orientation.signs 32 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321a021a450a64073a8a2b671547532813282a1a2818271a721a3217321a021a450a64073a8a2b6715470547532813282a1a2818271a721a321a021a450a64073a8a2b660a571547532813282a1a2818271a721a321a021a450a64073a8a2b660a5813282a1a2818271a721a321a021a450a640a2b660a5813282a1a2818271a021)) = box27773_6_gram11_run32 := by decide +kernel

private def box27773_6_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram11_run32.bind (run row27773Orientation.signs 32 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321a021a450a64073a8a2b671547532813282a1a2818271a721a3217321a021a450a64073a8a2b6715470547532813282a1a2818271a721a321a021a450a64073a8))).map Grid.toRows)
private def box27773_6_gram11_run64 : Option (Grid 12) := box27773_6_gram11_run64Rows.map Grid.ofRows
private theorem box27773_6_gram11_run64_eq : (box27773_6_gram11_run32.bind (run row27773Orientation.signs 32 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321a021a450a64073a8a2b671547532813282a1a2818271a721a3217321a021a450a64073a8a2b6715470547532813282a1a2818271a721a321a021a450a64073a8)) = box27773_6_gram11_run64 := by decide +kernel

private def box27773_6_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram11_run64.bind (run row27773Orientation.signs 32 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321))).map Grid.toRows)
private def box27773_6_gram11_run96 : Option (Grid 12) := box27773_6_gram11_run96Rows.map Grid.ofRows
private theorem box27773_6_gram11_run96_eq : (box27773_6_gram11_run64.bind (run row27773Orientation.signs 32 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321)) = box27773_6_gram11_run96 := by decide +kernel

private def box27773_6_gram11_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram11_run96.bind (run row27773Orientation.signs 32 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8))).map Grid.toRows)
private def box27773_6_gram11_run128 : Option (Grid 12) := box27773_6_gram11_run128Rows.map Grid.ofRows
private theorem box27773_6_gram11_run128_eq : (box27773_6_gram11_run96.bind (run row27773Orientation.signs 32 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8)) = box27773_6_gram11_run128 := by decide +kernel

private def box27773_6_gram11_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram11_run128.bind (run row27773Orientation.signs 6 0x73a8a2b686a5a165715461a2))).map Grid.toRows)
private def box27773_6_gram11_run160 : Option (Grid 12) := box27773_6_gram11_run160Rows.map Grid.ofRows
private theorem box27773_6_gram11_run160_eq : (box27773_6_gram11_run128.bind (run row27773Orientation.signs 6 0x73a8a2b686a5a165715461a2)) = box27773_6_gram11_run160 := by decide +kernel

private theorem box27773_6_gram11_run : box27773_6_gram9_right.bind (run row27773Orientation.signs 166 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321a021a450a64073a8a2b671547532813282a1a2818271a721a3217321a021a450a64073a8a2b6715470547532813282a1a2818271a721a321a021a450a64073a8a2b660a571547532813282a1a2818271a721a321a021a450a64073a8a2b660a5813282a1a2818271a721a321a021a450a640a2b660a5813282a1a2818271a021a450a640a2b6813282a1a2818271a621a021a450a2b660a5a0658132a2818271a621a021a640b2646472637261528132a28182714251a42173215321a0213210) = box27773_6_gram11_run160 :=
  run_from_eq row27773Orientation.signs 32 134 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321a021a450a64073a8a2b671547532813282a1a2818271a721a3217321a021a450a64073a8a2b6715470547532813282a1a2818271a721a321a021a450a64073a8a2b660a571547532813282a1a2818271a721a321a021a450a64073a8a2b660a5813282a1a2818271a721a321a021a450a640a2b660a5813282a1a2818271a021a450a640a2b6813282a1a2818271a621a021a450a2b660a5a0658132a2818271a621a021a640b2646472637261528132a28182714251a42173215321a0213210 box27773_6_gram11_run0_eq (run_from_eq row27773Orientation.signs 32 102 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321a021a450a64073a8a2b671547532813282a1a2818271a721a3217321a021a450a64073a8a2b6715470547532813282a1a2818271a721a321a021a450a64073a8a2b660a571547532813282a1a2818271a721a321a021a450a64073a8a2b660a5813282a1a2818271a721a321a021a450a640a2b660a5813282a1a2818271a021 box27773_6_gram11_run32_eq (run_from_eq row27773Orientation.signs 32 70 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321a021a450a64073a8a2b671547532813282a1a2818271a721a3217321a021a450a64073a8a2b6715470547532813282a1a2818271a721a321a021a450a64073a8 box27773_6_gram11_run64_eq (run_from_eq row27773Orientation.signs 32 38 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321 box27773_6_gram11_run96_eq (run_from_eq row27773Orientation.signs 32 6 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8 box27773_6_gram11_run128_eq (box27773_6_gram11_run160_eq)))))

private def box27773_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram11_run160 0 0 0 5 (104569573317332) false).map Grid.toRows)
private def box27773_6_gram11_left : Option (Grid 12) := box27773_6_gram11_leftRows.map Grid.ofRows
private theorem box27773_6_gram11_left_eq : splitChild? row27773Orientation.signs box27773_6_gram11_run160 0 0 0 5 (104569573317332) false = box27773_6_gram11_left := by decide +kernel

private def box27773_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram11_run160 0 0 0 5 (104569573317332) true).map Grid.toRows)
private def box27773_6_gram11_right : Option (Grid 12) := box27773_6_gram11_rightRows.map Grid.ofRows
private theorem box27773_6_gram11_right_eq : splitChild? row27773Orientation.signs box27773_6_gram11_run160 0 0 0 5 (104569573317332) true = box27773_6_gram11_right := by decide +kernel

private def box27773_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram11_left.bind (run row27773Orientation.signs 26 0x21a8a2b6b2a5a165a674b264b593526361a2638286726472b362763282a1a781a281827142516321532163503250954053105210))).map Grid.toRows)
private def box27773_6_gram12_run0 : Option (Grid 12) := box27773_6_gram12_run0Rows.map Grid.ofRows
private theorem box27773_6_gram12_run0_eq : (box27773_6_gram11_left.bind (run row27773Orientation.signs 26 0x21a8a2b6b2a5a165a674b264b593526361a2638286726472b362763282a1a781a281827142516321532163503250954053105210)) = box27773_6_gram12_run0 := by decide +kernel

private theorem box27773_6_gram12_run : box27773_6_gram11_left.bind (run row27773Orientation.signs 26 0x21a8a2b6b2a5a165a674b264b593526361a2638286726472b362763282a1a781a281827142516321532163503250954053105210) = box27773_6_gram12_run0 :=
  box27773_6_gram12_run0_eq

def box27773_6_gram12 : Tree 12 := .close 26 0x21a8a2b6b2a5a165a674b264b593526361a2638286726472b362763282a1a781a281827142516321532163503250954053105210
private theorem box27773_6_gram12_checked : box27773_6_gram12.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram12_run (by decide +kernel)

private def box27773_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram11_right.bind (run row27773Orientation.signs 32 0x764363a2a3826472a352763282a1a281827132714251435073a8a2b6a365a165715475635263638286727632813282a1a28182714051a721a6216321635061505310))).map Grid.toRows)
private def box27773_6_gram13_run0 : Option (Grid 12) := box27773_6_gram13_run0Rows.map Grid.ofRows
private theorem box27773_6_gram13_run0_eq : (box27773_6_gram11_right.bind (run row27773Orientation.signs 32 0x764363a2a3826472a352763282a1a281827132714251435073a8a2b6a365a165715475635263638286727632813282a1a28182714051a721a6216321635061505310)) = box27773_6_gram13_run0 := by decide +kernel

private def box27773_6_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram13_run0.bind (run row27773Orientation.signs 1 0x7643))).map Grid.toRows)
private def box27773_6_gram13_run32 : Option (Grid 12) := box27773_6_gram13_run32Rows.map Grid.ofRows
private theorem box27773_6_gram13_run32_eq : (box27773_6_gram13_run0.bind (run row27773Orientation.signs 1 0x7643)) = box27773_6_gram13_run32 := by decide +kernel

private theorem box27773_6_gram13_run : box27773_6_gram11_right.bind (run row27773Orientation.signs 33 0x764363a2a3826472a352763282a1a281827132714251435073a8a2b6a365a165715475635263638286727632813282a1a28182714051a721a6216321635061505310) = box27773_6_gram13_run32 :=
  run_from_eq row27773Orientation.signs 32 1 0x764363a2a3826472a352763282a1a281827132714251435073a8a2b6a365a165715475635263638286727632813282a1a28182714051a721a6216321635061505310 box27773_6_gram13_run0_eq (box27773_6_gram13_run32_eq)

def box27773_6_gram13 : Tree 12 := .close 33 0x764363a2a3826472a352763282a1a281827132714251435073a8a2b6a365a165715475635263638286727632813282a1a28182714051a721a6216321635061505310
private theorem box27773_6_gram13_checked : box27773_6_gram13.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram13_run (by decide +kernel)

def box27773_6_gram11 : Tree 12 := .split 166 0x73a8a2b686a5a165715461a2607285327532813282a1a2818271a7218521a32173217021a64073a8a2b6a165715461a2607270427532813282a1a2818271a721a3217321a021a450a64073a8a2b6427660a5a165715461a276327532813282a1a2818271a721a32173216321a021a450a64073a8a2b660a5715461a27532813282a1a2818271a721a3217321a021a450a64073a8a2b671547532813282a1a2818271a721a3217321a021a450a64073a8a2b6715470547532813282a1a2818271a721a321a021a450a64073a8a2b660a571547532813282a1a2818271a721a321a021a450a64073a8a2b660a5813282a1a2818271a721a321a021a450a640a2b660a5813282a1a2818271a021a450a640a2b6813282a1a2818271a621a021a450a2b660a5a0658132a2818271a621a021a640b2646472637261528132a28182714251a42173215321a0213210 0 5 (104569573317332) box27773_6_gram12 box27773_6_gram13
private theorem box27773_6_gram11_checked : box27773_6_gram11.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram11_run box27773_6_gram11_left_eq box27773_6_gram11_right_eq box27773_6_gram12_checked box27773_6_gram13_checked

def box27773_6_gram9 : Tree 12 := .split 3 0xa06560524051 1 2 (36520399124409) box27773_6_gram10 box27773_6_gram11
private theorem box27773_6_gram9_checked : box27773_6_gram9.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram9_run box27773_6_gram9_left_eq box27773_6_gram9_right_eq box27773_6_gram10_checked box27773_6_gram11_checked

def box27773_6_gram7 : Tree 12 := .split 6 0xa2657642a271425150215210 0 5 (93691765749706) box27773_6_gram8 box27773_6_gram9
private theorem box27773_6_gram7_checked : box27773_6_gram7.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27773_6_gram7_run box27773_6_gram7_left_eq box27773_6_gram7_right_eq box27773_6_gram8_checked box27773_6_gram9_checked

private theorem box27773_6_gram14_run : box27773_6_gram6_right.bind (run row27773Orientation.signs 0 0x0) = box27773_6_gram6_right :=
  run_from_zero row27773Orientation.signs 0 box27773_6_gram6_right

private def box27773_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram6_right 0 0 0 5 (92715742484436) false).map Grid.toRows)
private def box27773_6_gram14_left : Option (Grid 12) := box27773_6_gram14_leftRows.map Grid.ofRows
private theorem box27773_6_gram14_left_eq : splitChild? row27773Orientation.signs box27773_6_gram6_right 0 0 0 5 (92715742484436) false = box27773_6_gram14_left := by decide +kernel

private def box27773_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram6_right 0 0 0 5 (92715742484436) true).map Grid.toRows)
private def box27773_6_gram14_right : Option (Grid 12) := box27773_6_gram14_rightRows.map Grid.ofRows
private theorem box27773_6_gram14_right_eq : splitChild? row27773Orientation.signs box27773_6_gram6_right 0 0 0 5 (92715742484436) true = box27773_6_gram14_right := by decide +kernel

private def box27773_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram14_left.bind (run row27773Orientation.signs 7 0x4350954076427032405132505210))).map Grid.toRows)
private def box27773_6_gram15_run0 : Option (Grid 12) := box27773_6_gram15_run0Rows.map Grid.ofRows
private theorem box27773_6_gram15_run0_eq : (box27773_6_gram14_left.bind (run row27773Orientation.signs 7 0x4350954076427032405132505210)) = box27773_6_gram15_run0 := by decide +kernel

private theorem box27773_6_gram15_run : box27773_6_gram14_left.bind (run row27773Orientation.signs 7 0x4350954076427032405132505210) = box27773_6_gram15_run0 :=
  box27773_6_gram15_run0_eq

private def box27773_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram15_run0 0 0 1 2 (69432981201273) false).map Grid.toRows)
private def box27773_6_gram15_left : Option (Grid 12) := box27773_6_gram15_leftRows.map Grid.ofRows
private theorem box27773_6_gram15_left_eq : splitChild? row27773Orientation.signs box27773_6_gram15_run0 0 0 1 2 (69432981201273) false = box27773_6_gram15_left := by decide +kernel

private def box27773_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram15_run0 0 0 1 2 (69432981201273) true).map Grid.toRows)
private def box27773_6_gram15_right : Option (Grid 12) := box27773_6_gram15_rightRows.map Grid.ofRows
private theorem box27773_6_gram15_right_eq : splitChild? row27773Orientation.signs box27773_6_gram15_run0 0 0 1 2 (69432981201273) true = box27773_6_gram15_right := by decide +kernel

private def box27773_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram15_left.bind (run row27773Orientation.signs 32 0xb490a450b062a021a0839053b49263726072a2818271a321732170219540a475a265b264b064715492539053604275328032a281827142517321532152103210))).map Grid.toRows)
private def box27773_6_gram16_run0 : Option (Grid 12) := box27773_6_gram16_run0Rows.map Grid.ofRows
private theorem box27773_6_gram16_run0_eq : (box27773_6_gram15_left.bind (run row27773Orientation.signs 32 0xb490a450b062a021a0839053b49263726072a2818271a321732170219540a475a265b264b064715492539053604275328032a281827142517321532152103210)) = box27773_6_gram16_run0 := by decide +kernel

private theorem box27773_6_gram16_run : box27773_6_gram15_left.bind (run row27773Orientation.signs 32 0xb490a450b062a021a0839053b49263726072a2818271a321732170219540a475a265b264b064715492539053604275328032a281827142517321532152103210) = box27773_6_gram16_run0 :=
  box27773_6_gram16_run0_eq

private def box27773_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram16_run0 0 0 0 5 (81349923284175) false).map Grid.toRows)
private def box27773_6_gram16_left : Option (Grid 12) := box27773_6_gram16_leftRows.map Grid.ofRows
private theorem box27773_6_gram16_left_eq : splitChild? row27773Orientation.signs box27773_6_gram16_run0 0 0 0 5 (81349923284175) false = box27773_6_gram16_left := by decide +kernel

private def box27773_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram16_run0 0 0 0 5 (81349923284175) true).map Grid.toRows)
private def box27773_6_gram16_right : Option (Grid 12) := box27773_6_gram16_rightRows.map Grid.ofRows
private theorem box27773_6_gram16_right_eq : splitChild? row27773Orientation.signs box27773_6_gram16_run0 0 0 0 5 (81349923284175) true = box27773_6_gram16_right := by decide +kernel

private def box27773_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram16_left.bind (run row27773Orientation.signs 32 0xba74b7647632b7a1a781a7217321a4b0b4a0b490a450a2b6b7a5b2a5b165a065b0647154b593b193a083905364726372b362a35263526152605240514231a321435032509150a640954075205210))).map Grid.toRows)
private def box27773_6_gram17_run0 : Option (Grid 12) := box27773_6_gram17_run0Rows.map Grid.ofRows
private theorem box27773_6_gram17_run0_eq : (box27773_6_gram16_left.bind (run row27773Orientation.signs 32 0xba74b7647632b7a1a781a7217321a4b0b4a0b490a450a2b6b7a5b2a5b165a065b0647154b593b193a083905364726372b362a35263526152605240514231a321435032509150a640954075205210)) = box27773_6_gram17_run0 := by decide +kernel

private def box27773_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram17_run0.bind (run row27773Orientation.signs 7 0xba74b7647632b7a1a781a7217321))).map Grid.toRows)
private def box27773_6_gram17_run32 : Option (Grid 12) := box27773_6_gram17_run32Rows.map Grid.ofRows
private theorem box27773_6_gram17_run32_eq : (box27773_6_gram17_run0.bind (run row27773Orientation.signs 7 0xba74b7647632b7a1a781a7217321)) = box27773_6_gram17_run32 := by decide +kernel

private theorem box27773_6_gram17_run : box27773_6_gram16_left.bind (run row27773Orientation.signs 39 0xba74b7647632b7a1a781a7217321a4b0b4a0b490a450a2b6b7a5b2a5b165a065b0647154b593b193a083905364726372b362a35263526152605240514231a321435032509150a640954075205210) = box27773_6_gram17_run32 :=
  run_from_eq row27773Orientation.signs 32 7 0xba74b7647632b7a1a781a7217321a4b0b4a0b490a450a2b6b7a5b2a5b165a065b0647154b593b193a083905364726372b362a35263526152605240514231a321435032509150a640954075205210 box27773_6_gram17_run0_eq (box27773_6_gram17_run32_eq)

def box27773_6_gram17 : Tree 12 := .close 39 0xba74b7647632b7a1a781a7217321a4b0b4a0b490a450a2b6b7a5b2a5b165a065b0647154b593b193a083905364726372b362a35263526152605240514231a321435032509150a640954075205210
private theorem box27773_6_gram17_checked : box27773_6_gram17.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram17_run (by decide +kernel)

private def box27773_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram16_right.bind (run row27773Orientation.signs 32 0x21a8a2b6b276b2a5a265a165a6b4b76461a2b590b490a640a6b9a9b6a2b6b27696b4b764b0649053607276327021b490a9509650a450a6409540a065b264b064715490536472635261526052753240514231a4504350a64095405310))).map Grid.toRows)
private def box27773_6_gram18_run0 : Option (Grid 12) := box27773_6_gram18_run0Rows.map Grid.ofRows
private theorem box27773_6_gram18_run0_eq : (box27773_6_gram16_right.bind (run row27773Orientation.signs 32 0x21a8a2b6b276b2a5a265a165a6b4b76461a2b590b490a640a6b9a9b6a2b6b27696b4b764b0649053607276327021b490a9509650a450a6409540a065b264b064715490536472635261526052753240514231a4504350a64095405310)) = box27773_6_gram18_run0 := by decide +kernel

private def box27773_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram18_run0.bind (run row27773Orientation.signs 14 0x21a8a2b6b276b2a5a265a165a6b4b76461a2b590b490a640a6b9a9b6))).map Grid.toRows)
private def box27773_6_gram18_run32 : Option (Grid 12) := box27773_6_gram18_run32Rows.map Grid.ofRows
private theorem box27773_6_gram18_run32_eq : (box27773_6_gram18_run0.bind (run row27773Orientation.signs 14 0x21a8a2b6b276b2a5a265a165a6b4b76461a2b590b490a640a6b9a9b6)) = box27773_6_gram18_run32 := by decide +kernel

private theorem box27773_6_gram18_run : box27773_6_gram16_right.bind (run row27773Orientation.signs 46 0x21a8a2b6b276b2a5a265a165a6b4b76461a2b590b490a640a6b9a9b6a2b6b27696b4b764b0649053607276327021b490a9509650a450a6409540a065b264b064715490536472635261526052753240514231a4504350a64095405310) = box27773_6_gram18_run32 :=
  run_from_eq row27773Orientation.signs 32 14 0x21a8a2b6b276b2a5a265a165a6b4b76461a2b590b490a640a6b9a9b6a2b6b27696b4b764b0649053607276327021b490a9509650a450a6409540a065b264b064715490536472635261526052753240514231a4504350a64095405310 box27773_6_gram18_run0_eq (box27773_6_gram18_run32_eq)

def box27773_6_gram18 : Tree 12 := .close 46 0x21a8a2b6b276b2a5a265a165a6b4b76461a2b590b490a640a6b9a9b6a2b6b27696b4b764b0649053607276327021b490a9509650a450a6409540a065b264b064715490536472635261526052753240514231a4504350a64095405310
private theorem box27773_6_gram18_checked : box27773_6_gram18.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram18_run (by decide +kernel)

def box27773_6_gram16 : Tree 12 := .split 32 0xb490a450b062a021a0839053b49263726072a2818271a321732170219540a475a265b264b064715492539053604275328032a281827142517321532152103210 0 5 (81349923284175) box27773_6_gram17 box27773_6_gram18
private theorem box27773_6_gram16_checked : box27773_6_gram16.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box27773_6_gram16_run box27773_6_gram16_left_eq box27773_6_gram16_right_eq box27773_6_gram17_checked box27773_6_gram18_checked

private def box27773_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram15_right.bind (run row27773Orientation.signs 26 0xa083a321a265a621a265a065a640a485a08385326132a32185308430a2659053637260728032a271827173215321702152103210))).map Grid.toRows)
private def box27773_6_gram19_run0 : Option (Grid 12) := box27773_6_gram19_run0Rows.map Grid.ofRows
private theorem box27773_6_gram19_run0_eq : (box27773_6_gram15_right.bind (run row27773Orientation.signs 26 0xa083a321a265a621a265a065a640a485a08385326132a32185308430a2659053637260728032a271827173215321702152103210)) = box27773_6_gram19_run0 := by decide +kernel

private theorem box27773_6_gram19_run : box27773_6_gram15_right.bind (run row27773Orientation.signs 26 0xa083a321a265a621a265a065a640a485a08385326132a32185308430a2659053637260728032a271827173215321702152103210) = box27773_6_gram19_run0 :=
  box27773_6_gram19_run0_eq

private def box27773_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram19_run0 0 0 0 5 (81349923284175) false).map Grid.toRows)
private def box27773_6_gram19_left : Option (Grid 12) := box27773_6_gram19_leftRows.map Grid.ofRows
private theorem box27773_6_gram19_left_eq : splitChild? row27773Orientation.signs box27773_6_gram19_run0 0 0 0 5 (81349923284175) false = box27773_6_gram19_left := by decide +kernel

private def box27773_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram19_run0 0 0 0 5 (81349923284175) true).map Grid.toRows)
private def box27773_6_gram19_right : Option (Grid 12) := box27773_6_gram19_rightRows.map Grid.ofRows
private theorem box27773_6_gram19_right_eq : splitChild? row27773Orientation.signs box27773_6_gram19_run0 0 0 0 5 (81349923284175) true = box27773_6_gram19_right := by decide +kernel

private def box27773_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram19_left.bind (run row27773Orientation.signs 29 0x21a8a265a16561a2a6b9a9b6a265a2818271a9509650a6409640954060a5a0657154a0839053a3526152605275324051a621a450954053105210))).map Grid.toRows)
private def box27773_6_gram20_run0 : Option (Grid 12) := box27773_6_gram20_run0Rows.map Grid.ofRows
private theorem box27773_6_gram20_run0_eq : (box27773_6_gram19_left.bind (run row27773Orientation.signs 29 0x21a8a265a16561a2a6b9a9b6a265a2818271a9509650a6409640954060a5a0657154a0839053a3526152605275324051a621a450954053105210)) = box27773_6_gram20_run0 := by decide +kernel

private theorem box27773_6_gram20_run : box27773_6_gram19_left.bind (run row27773Orientation.signs 29 0x21a8a265a16561a2a6b9a9b6a265a2818271a9509650a6409640954060a5a0657154a0839053a3526152605275324051a621a450954053105210) = box27773_6_gram20_run0 :=
  box27773_6_gram20_run0_eq

def box27773_6_gram20 : Tree 12 := .close 29 0x21a8a265a16561a2a6b9a9b6a265a2818271a9509650a6409640954060a5a0657154a0839053a3526152605275324051a621a450954053105210
private theorem box27773_6_gram20_checked : box27773_6_gram20.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram20_run (by decide +kernel)

private def box27773_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram19_right.bind (run row27773Orientation.signs 23 0xa6b9a9b6a950a6509650a64096409540a065a0839053a35260526042425140514231a621a4504350954053105210))).map Grid.toRows)
private def box27773_6_gram21_run0 : Option (Grid 12) := box27773_6_gram21_run0Rows.map Grid.ofRows
private theorem box27773_6_gram21_run0_eq : (box27773_6_gram19_right.bind (run row27773Orientation.signs 23 0xa6b9a9b6a950a6509650a64096409540a065a0839053a35260526042425140514231a621a4504350954053105210)) = box27773_6_gram21_run0 := by decide +kernel

private theorem box27773_6_gram21_run : box27773_6_gram19_right.bind (run row27773Orientation.signs 23 0xa6b9a9b6a950a6509650a64096409540a065a0839053a35260526042425140514231a621a4504350954053105210) = box27773_6_gram21_run0 :=
  box27773_6_gram21_run0_eq

def box27773_6_gram21 : Tree 12 := .close 23 0xa6b9a9b6a950a6509650a64096409540a065a0839053a35260526042425140514231a621a4504350954053105210
private theorem box27773_6_gram21_checked : box27773_6_gram21.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram21_run (by decide +kernel)

def box27773_6_gram19 : Tree 12 := .split 26 0xa083a321a265a621a265a065a640a485a08385326132a32185308430a2659053637260728032a271827173215321702152103210 0 5 (81349923284175) box27773_6_gram20 box27773_6_gram21
private theorem box27773_6_gram19_checked : box27773_6_gram19.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram19_run box27773_6_gram19_left_eq box27773_6_gram19_right_eq box27773_6_gram20_checked box27773_6_gram21_checked

def box27773_6_gram15 : Tree 12 := .split 7 0x4350954076427032405132505210 1 2 (69432981201273) box27773_6_gram16 box27773_6_gram19
private theorem box27773_6_gram15_checked : box27773_6_gram15.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box27773_6_gram15_run box27773_6_gram15_left_eq box27773_6_gram15_right_eq box27773_6_gram16_checked box27773_6_gram19_checked

private def box27773_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram14_right.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
private def box27773_6_gram22_run0 : Option (Grid 12) := box27773_6_gram22_run0Rows.map Grid.ofRows
private theorem box27773_6_gram22_run0_eq : (box27773_6_gram14_right.bind (run row27773Orientation.signs 1 0x4051)) = box27773_6_gram22_run0 := by decide +kernel

private theorem box27773_6_gram22_run : box27773_6_gram14_right.bind (run row27773Orientation.signs 1 0x4051) = box27773_6_gram22_run0 :=
  box27773_6_gram22_run0_eq

private def box27773_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram22_run0 0 0 1 2 (69432981201273) false).map Grid.toRows)
private def box27773_6_gram22_left : Option (Grid 12) := box27773_6_gram22_leftRows.map Grid.ofRows
private theorem box27773_6_gram22_left_eq : splitChild? row27773Orientation.signs box27773_6_gram22_run0 0 0 1 2 (69432981201273) false = box27773_6_gram22_left := by decide +kernel

private def box27773_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram22_run0 0 0 1 2 (69432981201273) true).map Grid.toRows)
private def box27773_6_gram22_right : Option (Grid 12) := box27773_6_gram22_rightRows.map Grid.ofRows
private theorem box27773_6_gram22_right_eq : splitChild? row27773Orientation.signs box27773_6_gram22_run0 0 0 1 2 (69432981201273) true = box27773_6_gram22_right := by decide +kernel

private def box27773_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram22_left.bind (run row27773Orientation.signs 27 0x73a8a7217154753273a8a265a721a621a321a265a621a2656150a640a0836072a3217021a265605280327032a2818271532152103210))).map Grid.toRows)
private def box27773_6_gram23_run0 : Option (Grid 12) := box27773_6_gram23_run0Rows.map Grid.ofRows
private theorem box27773_6_gram23_run0_eq : (box27773_6_gram22_left.bind (run row27773Orientation.signs 27 0x73a8a7217154753273a8a265a721a621a321a265a621a2656150a640a0836072a3217021a265605280327032a2818271532152103210)) = box27773_6_gram23_run0 := by decide +kernel

private theorem box27773_6_gram23_run : box27773_6_gram22_left.bind (run row27773Orientation.signs 27 0x73a8a7217154753273a8a265a721a621a321a265a621a2656150a640a0836072a3217021a265605280327032a2818271532152103210) = box27773_6_gram23_run0 :=
  box27773_6_gram23_run0_eq

private def box27773_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram23_run0 0 0 0 5 (104081561684697) false).map Grid.toRows)
private def box27773_6_gram23_left : Option (Grid 12) := box27773_6_gram23_leftRows.map Grid.ofRows
private theorem box27773_6_gram23_left_eq : splitChild? row27773Orientation.signs box27773_6_gram23_run0 0 0 0 5 (104081561684697) false = box27773_6_gram23_left := by decide +kernel

private def box27773_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram23_run0 0 0 0 5 (104081561684697) true).map Grid.toRows)
private def box27773_6_gram23_right : Option (Grid 12) := box27773_6_gram23_rightRows.map Grid.ofRows
private theorem box27773_6_gram23_right_eq : splitChild? row27773Orientation.signs box27773_6_gram23_run0 0 0 0 5 (104081561684697) true = box27773_6_gram23_right := by decide +kernel

private def box27773_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram23_left.bind (run row27773Orientation.signs 14 0x105353a2a38282a1a2818271a321a2657154a1527532732153105210))).map Grid.toRows)
private def box27773_6_gram24_run0 : Option (Grid 12) := box27773_6_gram24_run0Rows.map Grid.ofRows
private theorem box27773_6_gram24_run0_eq : (box27773_6_gram23_left.bind (run row27773Orientation.signs 14 0x105353a2a38282a1a2818271a321a2657154a1527532732153105210)) = box27773_6_gram24_run0 := by decide +kernel

private theorem box27773_6_gram24_run : box27773_6_gram23_left.bind (run row27773Orientation.signs 14 0x105353a2a38282a1a2818271a321a2657154a1527532732153105210) = box27773_6_gram24_run0 :=
  box27773_6_gram24_run0_eq

def box27773_6_gram24 : Tree 12 := .close 14 0x105353a2a38282a1a2818271a321a2657154a1527532732153105210
private theorem box27773_6_gram24_checked : box27773_6_gram24.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram24_run (by decide +kernel)

private def box27773_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram23_right.bind (run row27773Orientation.signs 12 0xa182a17282a1a781a2818271a2657154a152753253105210))).map Grid.toRows)
private def box27773_6_gram25_run0 : Option (Grid 12) := box27773_6_gram25_run0Rows.map Grid.ofRows
private theorem box27773_6_gram25_run0_eq : (box27773_6_gram23_right.bind (run row27773Orientation.signs 12 0xa182a17282a1a781a2818271a2657154a152753253105210)) = box27773_6_gram25_run0 := by decide +kernel

private theorem box27773_6_gram25_run : box27773_6_gram23_right.bind (run row27773Orientation.signs 12 0xa182a17282a1a781a2818271a2657154a152753253105210) = box27773_6_gram25_run0 :=
  box27773_6_gram25_run0_eq

def box27773_6_gram25 : Tree 12 := .close 12 0xa182a17282a1a781a2818271a2657154a152753253105210
private theorem box27773_6_gram25_checked : box27773_6_gram25.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram25_run (by decide +kernel)

def box27773_6_gram23 : Tree 12 := .split 27 0x73a8a7217154753273a8a265a721a621a321a265a621a2656150a640a0836072a3217021a265605280327032a2818271532152103210 0 5 (104081561684697) box27773_6_gram24 box27773_6_gram25
private theorem box27773_6_gram23_checked : box27773_6_gram23.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box27773_6_gram23_run box27773_6_gram23_left_eq box27773_6_gram23_right_eq box27773_6_gram24_checked box27773_6_gram25_checked

private def box27773_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram22_right.bind (run row27773Orientation.signs 13 0x73a88132803282a1a721a321a265a621a2656152a27152103210))).map Grid.toRows)
private def box27773_6_gram26_run0 : Option (Grid 12) := box27773_6_gram26_run0Rows.map Grid.ofRows
private theorem box27773_6_gram26_run0_eq : (box27773_6_gram22_right.bind (run row27773Orientation.signs 13 0x73a88132803282a1a721a321a265a621a2656152a27152103210)) = box27773_6_gram26_run0 := by decide +kernel

private theorem box27773_6_gram26_run : box27773_6_gram22_right.bind (run row27773Orientation.signs 13 0x73a88132803282a1a721a321a265a621a2656152a27152103210) = box27773_6_gram26_run0 :=
  box27773_6_gram26_run0_eq

private def box27773_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram26_run0 0 0 0 5 (104081561684697) false).map Grid.toRows)
private def box27773_6_gram26_left : Option (Grid 12) := box27773_6_gram26_leftRows.map Grid.ofRows
private theorem box27773_6_gram26_left_eq : splitChild? row27773Orientation.signs box27773_6_gram26_run0 0 0 0 5 (104081561684697) false = box27773_6_gram26_left := by decide +kernel

private def box27773_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_6_gram26_run0 0 0 0 5 (104081561684697) true).map Grid.toRows)
private def box27773_6_gram26_right : Option (Grid 12) := box27773_6_gram26_rightRows.map Grid.ofRows
private theorem box27773_6_gram26_right_eq : splitChild? row27773Orientation.signs box27773_6_gram26_run0 0 0 0 5 (104081561684697) true = box27773_6_gram26_right := by decide +kernel

private def box27773_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram26_left.bind (run row27773Orientation.signs 16 0xa182a162a2818271a150615060a5a265a0657154a083a3526052753253105210))).map Grid.toRows)
private def box27773_6_gram27_run0 : Option (Grid 12) := box27773_6_gram27_run0Rows.map Grid.ofRows
private theorem box27773_6_gram27_run0_eq : (box27773_6_gram26_left.bind (run row27773Orientation.signs 16 0xa182a162a2818271a150615060a5a265a0657154a083a3526052753253105210)) = box27773_6_gram27_run0 := by decide +kernel

private theorem box27773_6_gram27_run : box27773_6_gram26_left.bind (run row27773Orientation.signs 16 0xa182a162a2818271a150615060a5a265a0657154a083a3526052753253105210) = box27773_6_gram27_run0 :=
  box27773_6_gram27_run0_eq

def box27773_6_gram27 : Tree 12 := .close 16 0xa182a162a2818271a150615060a5a265a0657154a083a3526052753253105210
private theorem box27773_6_gram27_checked : box27773_6_gram27.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box27773_6_gram27_run (by decide +kernel)

private def box27773_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_6_gram26_right.bind (run row27773Orientation.signs 24 0x731070a8a06570947154a08397539053754373a2a382803282a1a7818271a7214350a265715460527532405153105210))).map Grid.toRows)
private def box27773_6_gram28_run0 : Option (Grid 12) := box27773_6_gram28_run0Rows.map Grid.ofRows
private theorem box27773_6_gram28_run0_eq : (box27773_6_gram26_right.bind (run row27773Orientation.signs 24 0x731070a8a06570947154a08397539053754373a2a382803282a1a7818271a7214350a265715460527532405153105210)) = box27773_6_gram28_run0 := by decide +kernel

private theorem box27773_6_gram28_run : box27773_6_gram26_right.bind (run row27773Orientation.signs 24 0x731070a8a06570947154a08397539053754373a2a382803282a1a7818271a7214350a265715460527532405153105210) = box27773_6_gram28_run0 :=
  box27773_6_gram28_run0_eq

def box27773_6_gram28 : Tree 12 := .close 24 0x731070a8a06570947154a08397539053754373a2a382803282a1a7818271a7214350a265715460527532405153105210
private theorem box27773_6_gram28_checked : box27773_6_gram28.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box27773_6_gram28_run (by decide +kernel)

def box27773_6_gram26 : Tree 12 := .split 13 0x73a88132803282a1a721a321a265a621a2656152a27152103210 0 5 (104081561684697) box27773_6_gram27 box27773_6_gram28
private theorem box27773_6_gram26_checked : box27773_6_gram26.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram26_run box27773_6_gram26_left_eq box27773_6_gram26_right_eq box27773_6_gram27_checked box27773_6_gram28_checked

def box27773_6_gram22 : Tree 12 := .split 1 0x4051 1 2 (69432981201273) box27773_6_gram23 box27773_6_gram26
private theorem box27773_6_gram22_checked : box27773_6_gram22.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram22_run box27773_6_gram22_left_eq box27773_6_gram22_right_eq box27773_6_gram23_checked box27773_6_gram26_checked

def box27773_6_gram14 : Tree 12 := .split 0 0x0 0 5 (92715742484436) box27773_6_gram15 box27773_6_gram22
private theorem box27773_6_gram14_checked : box27773_6_gram14.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram14_run box27773_6_gram14_left_eq box27773_6_gram14_right_eq box27773_6_gram15_checked box27773_6_gram22_checked

def box27773_6_gram6 : Tree 12 := .split 0 0x0 1 2 (52976690162841) box27773_6_gram7 box27773_6_gram14
theorem box27773_6_gram6_checked : box27773_6_gram6.checkToFrom row27773Orientation.signs (fun _ => false) box27773_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27773_6_gram6_run box27773_6_gram6_left_eq box27773_6_gram6_right_eq box27773_6_gram7_checked box27773_6_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
