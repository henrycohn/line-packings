module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12313Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12313 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12313_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12313Pattern row12313Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12313_7_start : Option (Grid 12) := box12313_7_startRows.map Grid.ofRows
private theorem box12313_7_start_eq : (some (angleStart row12313Pattern row12313Cuts (206373934487043, 206743370393976))) = box12313_7_start := by decide +kernel

private def box12313_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_start.bind (run row12313Orientation.signs 3 0x321021303210))).map Grid.toRows)
private def box12313_7_gram0_run0 : Option (Grid 12) := box12313_7_gram0_run0Rows.map Grid.ofRows
private theorem box12313_7_gram0_run0_eq : (box12313_7_start.bind (run row12313Orientation.signs 3 0x321021303210)) = box12313_7_gram0_run0 := by decide +kernel

private theorem box12313_7_gram0_run : box12313_7_start.bind (run row12313Orientation.signs 3 0x321021303210) = box12313_7_gram0_run0 :=
  box12313_7_gram0_run0_eq

private def box12313_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram0_run0 0 0 6 11 (-113944985933378) false).map Grid.toRows)
private def box12313_7_gram0_left : Option (Grid 12) := box12313_7_gram0_leftRows.map Grid.ofRows
private theorem box12313_7_gram0_left_eq : splitChild? row12313Orientation.signs box12313_7_gram0_run0 0 0 6 11 (-113944985933378) false = box12313_7_gram0_left := by decide +kernel

private def box12313_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram0_run0 0 0 6 11 (-113944985933378) true).map Grid.toRows)
private def box12313_7_gram0_right : Option (Grid 12) := box12313_7_gram0_rightRows.map Grid.ofRows
private theorem box12313_7_gram0_right_eq : splitChild? row12313Orientation.signs box12313_7_gram0_run0 0 0 6 11 (-113944985933378) true = box12313_7_gram0_right := by decide +kernel

private def box12313_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram0_left.bind (run row12313Orientation.signs 16 0x2130328642a58295a5b263b792b6b286b682829564ba53b885b692b682b6b386))).map Grid.toRows)
private def box12313_7_gram1_run0 : Option (Grid 12) := box12313_7_gram1_run0Rows.map Grid.ofRows
private theorem box12313_7_gram1_run0_eq : (box12313_7_gram0_left.bind (run row12313Orientation.signs 16 0x2130328642a58295a5b263b792b6b286b682829564ba53b885b692b682b6b386)) = box12313_7_gram1_run0 := by decide +kernel

private theorem box12313_7_gram1_run : box12313_7_gram0_left.bind (run row12313Orientation.signs 16 0x2130328642a58295a5b263b792b6b286b682829564ba53b885b692b682b6b386) = box12313_7_gram1_run0 :=
  box12313_7_gram1_run0_eq

private def box12313_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram1_run0 0 0 9 11 (-81430220119843) false).map Grid.toRows)
private def box12313_7_gram1_left : Option (Grid 12) := box12313_7_gram1_leftRows.map Grid.ofRows
private theorem box12313_7_gram1_left_eq : splitChild? row12313Orientation.signs box12313_7_gram1_run0 0 0 9 11 (-81430220119843) false = box12313_7_gram1_left := by decide +kernel

private def box12313_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram1_run0 0 0 9 11 (-81430220119843) true).map Grid.toRows)
private def box12313_7_gram1_right : Option (Grid 12) := box12313_7_gram1_rightRows.map Grid.ofRows
private theorem box12313_7_gram1_right_eq : splitChild? row12313Orientation.signs box12313_7_gram1_run0 0 0 9 11 (-81430220119843) true = box12313_7_gram1_right := by decide +kernel

private def box12313_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram1_left.bind (run row12313Orientation.signs 24 0x6083605380a25362a0626052a042504240314396429653865086659260826032321064b993b832b892b6b29521303210))).map Grid.toRows)
private def box12313_7_gram2_run0 : Option (Grid 12) := box12313_7_gram2_run0Rows.map Grid.ofRows
private theorem box12313_7_gram2_run0_eq : (box12313_7_gram1_left.bind (run row12313Orientation.signs 24 0x6083605380a25362a0626052a042504240314396429653865086659260826032321064b993b832b892b6b29521303210)) = box12313_7_gram2_run0 := by decide +kernel

private theorem box12313_7_gram2_run : box12313_7_gram1_left.bind (run row12313Orientation.signs 24 0x6083605380a25362a0626052a042504240314396429653865086659260826032321064b993b832b892b6b29521303210) = box12313_7_gram2_run0 :=
  box12313_7_gram2_run0_eq

def box12313_7_gram2 : Tree 12 := .close 24 0x6083605380a25362a0626052a042504240314396429653865086659260826032321064b993b832b892b6b29521303210
private theorem box12313_7_gram2_checked : box12313_7_gram2.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box12313_7_gram2_run (by decide +kernel)

private def box12313_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram1_right.bind (run row12313Orientation.signs 32 0x91749162745192b674a6917561a4a1425142425161302130a1205120321074b964b932b8a7b64296b286a0865086a0768295b9857063b682608251422130321085b964b965b832b84296b2868295b9852130321085b964b9))).map Grid.toRows)
private def box12313_7_gram3_run0 : Option (Grid 12) := box12313_7_gram3_run0Rows.map Grid.ofRows
private theorem box12313_7_gram3_run0_eq : (box12313_7_gram1_right.bind (run row12313Orientation.signs 32 0x91749162745192b674a6917561a4a1425142425161302130a1205120321074b964b932b8a7b64296b286a0865086a0768295b9857063b682608251422130321085b964b965b832b84296b2868295b9852130321085b964b9)) = box12313_7_gram3_run0 := by decide +kernel

private def box12313_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram3_run0.bind (run row12313Orientation.signs 12 0x91749162745192b674a6917561a4a1425142425161302130))).map Grid.toRows)
private def box12313_7_gram3_run32 : Option (Grid 12) := box12313_7_gram3_run32Rows.map Grid.ofRows
private theorem box12313_7_gram3_run32_eq : (box12313_7_gram3_run0.bind (run row12313Orientation.signs 12 0x91749162745192b674a6917561a4a1425142425161302130)) = box12313_7_gram3_run32 := by decide +kernel

private theorem box12313_7_gram3_run : box12313_7_gram1_right.bind (run row12313Orientation.signs 44 0x91749162745192b674a6917561a4a1425142425161302130a1205120321074b964b932b8a7b64296b286a0865086a0768295b9857063b682608251422130321085b964b965b832b84296b2868295b9852130321085b964b9) = box12313_7_gram3_run32 :=
  run_from_eq row12313Orientation.signs 32 12 0x91749162745192b674a6917561a4a1425142425161302130a1205120321074b964b932b8a7b64296b286a0865086a0768295b9857063b682608251422130321085b964b965b832b84296b2868295b9852130321085b964b9 box12313_7_gram3_run0_eq (box12313_7_gram3_run32_eq)

def box12313_7_gram3 : Tree 12 := .close 44 0x91749162745192b674a6917561a4a1425142425161302130a1205120321074b964b932b8a7b64296b286a0865086a0768295b9857063b682608251422130321085b964b965b832b84296b2868295b9852130321085b964b9
private theorem box12313_7_gram3_checked : box12313_7_gram3.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box12313_7_gram3_run (by decide +kernel)

def box12313_7_gram1 : Tree 12 := .split 16 0x2130328642a58295a5b263b792b6b286b682829564ba53b885b692b682b6b386 9 11 (-81430220119843) box12313_7_gram2 box12313_7_gram3
private theorem box12313_7_gram1_checked : box12313_7_gram1.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12313_7_gram1_run box12313_7_gram1_left_eq box12313_7_gram1_right_eq box12313_7_gram2_checked box12313_7_gram3_checked

private def box12313_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6))).map Grid.toRows)
private def box12313_7_gram4_run0 : Option (Grid 12) := box12313_7_gram4_run0Rows.map Grid.ofRows
private theorem box12313_7_gram4_run0_eq : (box12313_7_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6)) = box12313_7_gram4_run0 := by decide +kernel

private theorem box12313_7_gram4_run : box12313_7_gram0_right.bind (run row12313Orientation.signs 1 0xa7b6) = box12313_7_gram4_run0 :=
  box12313_7_gram4_run0_eq

private def box12313_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram4_run0 0 0 9 11 (-113188284582429) false).map Grid.toRows)
private def box12313_7_gram4_left : Option (Grid 12) := box12313_7_gram4_leftRows.map Grid.ofRows
private theorem box12313_7_gram4_left_eq : splitChild? row12313Orientation.signs box12313_7_gram4_run0 0 0 9 11 (-113188284582429) false = box12313_7_gram4_left := by decide +kernel

private def box12313_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram4_run0 0 0 9 11 (-113188284582429) true).map Grid.toRows)
private def box12313_7_gram4_right : Option (Grid 12) := box12313_7_gram4_rightRows.map Grid.ofRows
private theorem box12313_7_gram4_right_eq : splitChild? row12313Orientation.signs box12313_7_gram4_run0 0 0 9 11 (-113188284582429) true = box12313_7_gram4_right := by decide +kernel

private def box12313_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram4_left.bind (run row12313Orientation.signs 14 0x32a993b8b97474a664b9b974a3b774a674b964a9b398a9b7b39792b5))).map Grid.toRows)
private def box12313_7_gram5_run0 : Option (Grid 12) := box12313_7_gram5_run0Rows.map Grid.ofRows
private theorem box12313_7_gram5_run0_eq : (box12313_7_gram4_left.bind (run row12313Orientation.signs 14 0x32a993b8b97474a664b9b974a3b774a674b964a9b398a9b7b39792b5)) = box12313_7_gram5_run0 := by decide +kernel

private theorem box12313_7_gram5_run : box12313_7_gram4_left.bind (run row12313Orientation.signs 14 0x32a993b8b97474a664b9b974a3b774a674b964a9b398a9b7b39792b5) = box12313_7_gram5_run0 :=
  box12313_7_gram5_run0_eq

private def box12313_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram5_run0 0 0 6 11 (-67545793703079) false).map Grid.toRows)
private def box12313_7_gram5_left : Option (Grid 12) := box12313_7_gram5_leftRows.map Grid.ofRows
private theorem box12313_7_gram5_left_eq : splitChild? row12313Orientation.signs box12313_7_gram5_run0 0 0 6 11 (-67545793703079) false = box12313_7_gram5_left := by decide +kernel

private def box12313_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram5_run0 0 0 6 11 (-67545793703079) true).map Grid.toRows)
private def box12313_7_gram5_right : Option (Grid 12) := box12313_7_gram5_rightRows.map Grid.ofRows
private theorem box12313_7_gram5_right_eq : splitChild? row12313Orientation.signs box12313_7_gram5_run0 0 0 6 11 (-67545793703079) true = box12313_7_gram5_right := by decide +kernel

private def box12313_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram5_left.bind (run row12313Orientation.signs 23 0x93b2b3a2a392b962b932a93232412130321043b7b49774a64296b2952130321064b932a9a3b7a9b6a7b692b62130))).map Grid.toRows)
private def box12313_7_gram6_run0 : Option (Grid 12) := box12313_7_gram6_run0Rows.map Grid.ofRows
private theorem box12313_7_gram6_run0_eq : (box12313_7_gram5_left.bind (run row12313Orientation.signs 23 0x93b2b3a2a392b962b932a93232412130321043b7b49774a64296b2952130321064b932a9a3b7a9b6a7b692b62130)) = box12313_7_gram6_run0 := by decide +kernel

private theorem box12313_7_gram6_run : box12313_7_gram5_left.bind (run row12313Orientation.signs 23 0x93b2b3a2a392b962b932a93232412130321043b7b49774a64296b2952130321064b932a9a3b7a9b6a7b692b62130) = box12313_7_gram6_run0 :=
  box12313_7_gram6_run0_eq

def box12313_7_gram6 : Tree 12 := .close 23 0x93b2b3a2a392b962b932a93232412130321043b7b49774a64296b2952130321064b932a9a3b7a9b6a7b692b62130
private theorem box12313_7_gram6_checked : box12313_7_gram6.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box12313_7_gram6_run (by decide +kernel)

private def box12313_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram5_right.bind (run row12313Orientation.signs 13 0x312032a882b682b5b29592a382a33210a9b7a3b7a7b682b62130))).map Grid.toRows)
private def box12313_7_gram7_run0 : Option (Grid 12) := box12313_7_gram7_run0Rows.map Grid.ofRows
private theorem box12313_7_gram7_run0_eq : (box12313_7_gram5_right.bind (run row12313Orientation.signs 13 0x312032a882b682b5b29592a382a33210a9b7a3b7a7b682b62130)) = box12313_7_gram7_run0 := by decide +kernel

private theorem box12313_7_gram7_run : box12313_7_gram5_right.bind (run row12313Orientation.signs 13 0x312032a882b682b5b29592a382a33210a9b7a3b7a7b682b62130) = box12313_7_gram7_run0 :=
  box12313_7_gram7_run0_eq

def box12313_7_gram7 : Tree 12 := .close 13 0x312032a882b682b5b29592a382a33210a9b7a3b7a7b682b62130
private theorem box12313_7_gram7_checked : box12313_7_gram7.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box12313_7_gram7_run (by decide +kernel)

def box12313_7_gram5 : Tree 12 := .split 14 0x32a993b8b97474a664b9b974a3b774a674b964a9b398a9b7b39792b5 6 11 (-67545793703079) box12313_7_gram6 box12313_7_gram7
private theorem box12313_7_gram5_checked : box12313_7_gram5.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box12313_7_gram5_run box12313_7_gram5_left_eq box12313_7_gram5_right_eq box12313_7_gram6_checked box12313_7_gram7_checked

private def box12313_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram4_right.bind (run row12313Orientation.signs 1 0x85b9))).map Grid.toRows)
private def box12313_7_gram8_run0 : Option (Grid 12) := box12313_7_gram8_run0Rows.map Grid.ofRows
private theorem box12313_7_gram8_run0_eq : (box12313_7_gram4_right.bind (run row12313Orientation.signs 1 0x85b9)) = box12313_7_gram8_run0 := by decide +kernel

private theorem box12313_7_gram8_run : box12313_7_gram4_right.bind (run row12313Orientation.signs 1 0x85b9) = box12313_7_gram8_run0 :=
  box12313_7_gram8_run0_eq

private def box12313_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram8_run0 0 0 6 11 (-67545793703079) false).map Grid.toRows)
private def box12313_7_gram8_left : Option (Grid 12) := box12313_7_gram8_leftRows.map Grid.ofRows
private theorem box12313_7_gram8_left_eq : splitChild? row12313Orientation.signs box12313_7_gram8_run0 0 0 6 11 (-67545793703079) false = box12313_7_gram8_left := by decide +kernel

private def box12313_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram8_run0 0 0 6 11 (-67545793703079) true).map Grid.toRows)
private def box12313_7_gram8_right : Option (Grid 12) := box12313_7_gram8_rightRows.map Grid.ofRows
private theorem box12313_7_gram8_right_eq : splitChild? row12313Orientation.signs box12313_7_gram8_run0 0 0 6 11 (-67545793703079) true = box12313_7_gram8_right := by decide +kernel

private def box12313_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram8_left.bind (run row12313Orientation.signs 1 0xb386))).map Grid.toRows)
private def box12313_7_gram9_run0 : Option (Grid 12) := box12313_7_gram9_run0Rows.map Grid.ofRows
private theorem box12313_7_gram9_run0_eq : (box12313_7_gram8_left.bind (run row12313Orientation.signs 1 0xb386)) = box12313_7_gram9_run0 := by decide +kernel

private theorem box12313_7_gram9_run : box12313_7_gram8_left.bind (run row12313Orientation.signs 1 0xb386) = box12313_7_gram9_run0 :=
  box12313_7_gram9_run0_eq

private def box12313_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram9_run0 0 0 9 11 (-67167443027605) false).map Grid.toRows)
private def box12313_7_gram9_left : Option (Grid 12) := box12313_7_gram9_leftRows.map Grid.ofRows
private theorem box12313_7_gram9_left_eq : splitChild? row12313Orientation.signs box12313_7_gram9_run0 0 0 9 11 (-67167443027605) false = box12313_7_gram9_left := by decide +kernel

private def box12313_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram9_run0 0 0 9 11 (-67167443027605) true).map Grid.toRows)
private def box12313_7_gram9_right : Option (Grid 12) := box12313_7_gram9_rightRows.map Grid.ofRows
private theorem box12313_7_gram9_right_eq : splitChild? row12313Orientation.signs box12313_7_gram9_run0 0 0 9 11 (-67167443027605) true = box12313_7_gram9_right := by decide +kernel

private theorem box12313_7_gram10_run : box12313_7_gram9_left.bind (run row12313Orientation.signs 0 0x0) = box12313_7_gram9_left :=
  run_from_zero row12313Orientation.signs 0 box12313_7_gram9_left

private def box12313_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram9_left 0 0 6 11 (-90745389818229) false).map Grid.toRows)
private def box12313_7_gram10_left : Option (Grid 12) := box12313_7_gram10_leftRows.map Grid.ofRows
private theorem box12313_7_gram10_left_eq : splitChild? row12313Orientation.signs box12313_7_gram9_left 0 0 6 11 (-90745389818229) false = box12313_7_gram10_left := by decide +kernel

private def box12313_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram9_left 0 0 6 11 (-90745389818229) true).map Grid.toRows)
private def box12313_7_gram10_right : Option (Grid 12) := box12313_7_gram10_rightRows.map Grid.ofRows
private theorem box12313_7_gram10_right_eq : splitChild? row12313Orientation.signs box12313_7_gram9_left 0 0 6 11 (-90745389818229) true = box12313_7_gram10_right := by decide +kernel

private def box12313_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram10_left.bind (run row12313Orientation.signs 7 0xb295a3b763b7a7b692b682b6b386))).map Grid.toRows)
private def box12313_7_gram11_run0 : Option (Grid 12) := box12313_7_gram11_run0Rows.map Grid.ofRows
private theorem box12313_7_gram11_run0_eq : (box12313_7_gram10_left.bind (run row12313Orientation.signs 7 0xb295a3b763b7a7b692b682b6b386)) = box12313_7_gram11_run0 := by decide +kernel

private theorem box12313_7_gram11_run : box12313_7_gram10_left.bind (run row12313Orientation.signs 7 0xb295a3b763b7a7b692b682b6b386) = box12313_7_gram11_run0 :=
  box12313_7_gram11_run0_eq

private def box12313_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram11_run0 0 0 9 11 (-90177863805017) false).map Grid.toRows)
private def box12313_7_gram11_left : Option (Grid 12) := box12313_7_gram11_leftRows.map Grid.ofRows
private theorem box12313_7_gram11_left_eq : splitChild? row12313Orientation.signs box12313_7_gram11_run0 0 0 9 11 (-90177863805017) false = box12313_7_gram11_left := by decide +kernel

private def box12313_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram11_run0 0 0 9 11 (-90177863805017) true).map Grid.toRows)
private def box12313_7_gram11_right : Option (Grid 12) := box12313_7_gram11_rightRows.map Grid.ofRows
private theorem box12313_7_gram11_right_eq : splitChild? row12313Orientation.signs box12313_7_gram11_run0 0 0 9 11 (-90177863805017) true = box12313_7_gram11_right := by decide +kernel

private def box12313_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram11_left.bind (run row12313Orientation.signs 18 0xa832a321213032102174a142213032b872b674a64296b2958295729585b974b964b992b6))).map Grid.toRows)
private def box12313_7_gram12_run0 : Option (Grid 12) := box12313_7_gram12_run0Rows.map Grid.ofRows
private theorem box12313_7_gram12_run0_eq : (box12313_7_gram11_left.bind (run row12313Orientation.signs 18 0xa832a321213032102174a142213032b872b674a64296b2958295729585b974b964b992b6)) = box12313_7_gram12_run0 := by decide +kernel

private theorem box12313_7_gram12_run : box12313_7_gram11_left.bind (run row12313Orientation.signs 18 0xa832a321213032102174a142213032b872b674a64296b2958295729585b974b964b992b6) = box12313_7_gram12_run0 :=
  box12313_7_gram12_run0_eq

def box12313_7_gram12 : Tree 12 := .close 18 0xa832a321213032102174a142213032b872b674a64296b2958295729585b974b964b992b6
private theorem box12313_7_gram12_checked : box12313_7_gram12.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box12313_7_gram12_run (by decide +kernel)

private def box12313_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram11_right.bind (run row12313Orientation.signs 7 0x437553b874a6829585b974b964b9))).map Grid.toRows)
private def box12313_7_gram13_run0 : Option (Grid 12) := box12313_7_gram13_run0Rows.map Grid.ofRows
private theorem box12313_7_gram13_run0_eq : (box12313_7_gram11_right.bind (run row12313Orientation.signs 7 0x437553b874a6829585b974b964b9)) = box12313_7_gram13_run0 := by decide +kernel

private theorem box12313_7_gram13_run : box12313_7_gram11_right.bind (run row12313Orientation.signs 7 0x437553b874a6829585b974b964b9) = box12313_7_gram13_run0 :=
  box12313_7_gram13_run0_eq

private def box12313_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram13_run0 0 0 6 11 (-102345187875804) false).map Grid.toRows)
private def box12313_7_gram13_left : Option (Grid 12) := box12313_7_gram13_leftRows.map Grid.ofRows
private theorem box12313_7_gram13_left_eq : splitChild? row12313Orientation.signs box12313_7_gram13_run0 0 0 6 11 (-102345187875804) false = box12313_7_gram13_left := by decide +kernel

private def box12313_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram13_run0 0 0 6 11 (-102345187875804) true).map Grid.toRows)
private def box12313_7_gram13_right : Option (Grid 12) := box12313_7_gram13_rightRows.map Grid.ofRows
private theorem box12313_7_gram13_right_eq : splitChild? row12313Orientation.signs box12313_7_gram13_run0 0 0 6 11 (-102345187875804) true = box12313_7_gram13_right := by decide +kernel

private def box12313_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram13_left.bind (run row12313Orientation.signs 31 0x51747154718381a251a2a172a542a142514242712130321087b932b887b672b687a674a64296a276b2957295213064ba64b932b8a7b692b682b672b6b386))).map Grid.toRows)
private def box12313_7_gram14_run0 : Option (Grid 12) := box12313_7_gram14_run0Rows.map Grid.ofRows
private theorem box12313_7_gram14_run0_eq : (box12313_7_gram13_left.bind (run row12313Orientation.signs 31 0x51747154718381a251a2a172a542a142514242712130321087b932b887b672b687a674a64296a276b2957295213064ba64b932b8a7b692b682b672b6b386)) = box12313_7_gram14_run0 := by decide +kernel

private theorem box12313_7_gram14_run : box12313_7_gram13_left.bind (run row12313Orientation.signs 31 0x51747154718381a251a2a172a542a142514242712130321087b932b887b672b687a674a64296a276b2957295213064ba64b932b8a7b692b682b672b6b386) = box12313_7_gram14_run0 :=
  box12313_7_gram14_run0_eq

def box12313_7_gram14 : Tree 12 := .close 31 0x51747154718381a251a2a172a542a142514242712130321087b932b887b672b687a674a64296a276b2957295213064ba64b932b8a7b692b682b672b6b386
private theorem box12313_7_gram14_checked : box12313_7_gram14.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box12313_7_gram14_run (by decide +kernel)

private def box12313_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram13_right.bind (run row12313Orientation.signs 32 0x109691b5b19561a490a4609491747453b1a240a26182a0826082615290525342a1425142a042504290415041403182a042a0a24021304310321081b921b9b197a197519751949174a082a042a0414031213043103210a1974375b1a491a440312130431053b832b8a197a8b674a64296b386b2954031431086b9a9b7a9b6a7b697b692b682b64031))).map Grid.toRows)
private def box12313_7_gram15_run0 : Option (Grid 12) := box12313_7_gram15_run0Rows.map Grid.ofRows
private theorem box12313_7_gram15_run0_eq : (box12313_7_gram13_right.bind (run row12313Orientation.signs 32 0x109691b5b19561a490a4609491747453b1a240a26182a0826082615290525342a1425142a042504290415041403182a042a0a24021304310321081b921b9b197a197519751949174a082a042a0414031213043103210a1974375b1a491a440312130431053b832b8a197a8b674a64296b386b2954031431086b9a9b7a9b6a7b697b692b682b64031)) = box12313_7_gram15_run0 := by decide +kernel

private def box12313_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram15_run0.bind (run row12313Orientation.signs 32 0x109691b5b19561a490a4609491747453b1a240a26182a0826082615290525342a1425142a042504290415041403182a042a0a24021304310321081b921b9b197a197519751949174))).map Grid.toRows)
private def box12313_7_gram15_run32 : Option (Grid 12) := box12313_7_gram15_run32Rows.map Grid.ofRows
private theorem box12313_7_gram15_run32_eq : (box12313_7_gram15_run0.bind (run row12313Orientation.signs 32 0x109691b5b19561a490a4609491747453b1a240a26182a0826082615290525342a1425142a042504290415041403182a042a0a24021304310321081b921b9b197a197519751949174)) = box12313_7_gram15_run32 := by decide +kernel

private def box12313_7_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram15_run32.bind (run row12313Orientation.signs 4 0x109691b5b19561a4))).map Grid.toRows)
private def box12313_7_gram15_run64 : Option (Grid 12) := box12313_7_gram15_run64Rows.map Grid.ofRows
private theorem box12313_7_gram15_run64_eq : (box12313_7_gram15_run32.bind (run row12313Orientation.signs 4 0x109691b5b19561a4)) = box12313_7_gram15_run64 := by decide +kernel

private theorem box12313_7_gram15_run : box12313_7_gram13_right.bind (run row12313Orientation.signs 68 0x109691b5b19561a490a4609491747453b1a240a26182a0826082615290525342a1425142a042504290415041403182a042a0a24021304310321081b921b9b197a197519751949174a082a042a0414031213043103210a1974375b1a491a440312130431053b832b8a197a8b674a64296b386b2954031431086b9a9b7a9b6a7b697b692b682b64031) = box12313_7_gram15_run64 :=
  run_from_eq row12313Orientation.signs 32 36 0x109691b5b19561a490a4609491747453b1a240a26182a0826082615290525342a1425142a042504290415041403182a042a0a24021304310321081b921b9b197a197519751949174a082a042a0414031213043103210a1974375b1a491a440312130431053b832b8a197a8b674a64296b386b2954031431086b9a9b7a9b6a7b697b692b682b64031 box12313_7_gram15_run0_eq (run_from_eq row12313Orientation.signs 32 4 0x109691b5b19561a490a4609491747453b1a240a26182a0826082615290525342a1425142a042504290415041403182a042a0a24021304310321081b921b9b197a197519751949174 box12313_7_gram15_run32_eq (box12313_7_gram15_run64_eq))

def box12313_7_gram15 : Tree 12 := .close 68 0x109691b5b19561a490a4609491747453b1a240a26182a0826082615290525342a1425142a042504290415041403182a042a0a24021304310321081b921b9b197a197519751949174a082a042a0414031213043103210a1974375b1a491a440312130431053b832b8a197a8b674a64296b386b2954031431086b9a9b7a9b6a7b697b692b682b64031
private theorem box12313_7_gram15_checked : box12313_7_gram15.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box12313_7_gram15_run (by decide +kernel)

def box12313_7_gram13 : Tree 12 := .split 7 0x437553b874a6829585b974b964b9 6 11 (-102345187875804) box12313_7_gram14 box12313_7_gram15
private theorem box12313_7_gram13_checked : box12313_7_gram13.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box12313_7_gram13_run box12313_7_gram13_left_eq box12313_7_gram13_right_eq box12313_7_gram14_checked box12313_7_gram15_checked

def box12313_7_gram11 : Tree 12 := .split 7 0xb295a3b763b7a7b692b682b6b386 9 11 (-90177863805017) box12313_7_gram12 box12313_7_gram13
private theorem box12313_7_gram11_checked : box12313_7_gram11.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box12313_7_gram11_run box12313_7_gram11_left_eq box12313_7_gram11_right_eq box12313_7_gram12_checked box12313_7_gram13_checked

private def box12313_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6))).map Grid.toRows)
private def box12313_7_gram16_run0 : Option (Grid 12) := box12313_7_gram16_run0Rows.map Grid.ofRows
private theorem box12313_7_gram16_run0_eq : (box12313_7_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6)) = box12313_7_gram16_run0 := by decide +kernel

private theorem box12313_7_gram16_run : box12313_7_gram10_right.bind (run row12313Orientation.signs 3 0x87a6a7b692b6) = box12313_7_gram16_run0 :=
  box12313_7_gram16_run0_eq

private def box12313_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram16_run0 0 0 9 11 (-90177863805017) false).map Grid.toRows)
private def box12313_7_gram16_left : Option (Grid 12) := box12313_7_gram16_leftRows.map Grid.ofRows
private theorem box12313_7_gram16_left_eq : splitChild? row12313Orientation.signs box12313_7_gram16_run0 0 0 9 11 (-90177863805017) false = box12313_7_gram16_left := by decide +kernel

private def box12313_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram16_run0 0 0 9 11 (-90177863805017) true).map Grid.toRows)
private def box12313_7_gram16_right : Option (Grid 12) := box12313_7_gram16_rightRows.map Grid.ofRows
private theorem box12313_7_gram16_right_eq : splitChild? row12313Orientation.signs box12313_7_gram16_run0 0 0 9 11 (-90177863805017) true = box12313_7_gram16_right := by decide +kernel

private def box12313_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram16_left.bind (run row12313Orientation.signs 15 0xa1422130321021303210213032a84296b295829585b964b9a3b7b39792b6))).map Grid.toRows)
private def box12313_7_gram17_run0 : Option (Grid 12) := box12313_7_gram17_run0Rows.map Grid.ofRows
private theorem box12313_7_gram17_run0_eq : (box12313_7_gram16_left.bind (run row12313Orientation.signs 15 0xa1422130321021303210213032a84296b295829585b964b9a3b7b39792b6)) = box12313_7_gram17_run0 := by decide +kernel

private theorem box12313_7_gram17_run : box12313_7_gram16_left.bind (run row12313Orientation.signs 15 0xa1422130321021303210213032a84296b295829585b964b9a3b7b39792b6) = box12313_7_gram17_run0 :=
  box12313_7_gram17_run0_eq

private def box12313_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram17_run0 0 0 6 11 (-79145591760654) false).map Grid.toRows)
private def box12313_7_gram17_left : Option (Grid 12) := box12313_7_gram17_leftRows.map Grid.ofRows
private theorem box12313_7_gram17_left_eq : splitChild? row12313Orientation.signs box12313_7_gram17_run0 0 0 6 11 (-79145591760654) false = box12313_7_gram17_left := by decide +kernel

private def box12313_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram17_run0 0 0 6 11 (-79145591760654) true).map Grid.toRows)
private def box12313_7_gram17_right : Option (Grid 12) := box12313_7_gram17_rightRows.map Grid.ofRows
private theorem box12313_7_gram17_right_eq : splitChild? row12313Orientation.signs box12313_7_gram17_run0 0 0 6 11 (-79145591760654) true = box12313_7_gram17_right := by decide +kernel

private def box12313_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram17_left.bind (run row12313Orientation.signs 28 0x917491b2b1a2a142a13274212130321032a8a2b672b642b6b4a674a64296b295b1545142a321213064b932a8a3b7a7b6a2b692b6b4a63210))).map Grid.toRows)
private def box12313_7_gram18_run0 : Option (Grid 12) := box12313_7_gram18_run0Rows.map Grid.ofRows
private theorem box12313_7_gram18_run0_eq : (box12313_7_gram17_left.bind (run row12313Orientation.signs 28 0x917491b2b1a2a142a13274212130321032a8a2b672b642b6b4a674a64296b295b1545142a321213064b932a8a3b7a7b6a2b692b6b4a63210)) = box12313_7_gram18_run0 := by decide +kernel

private theorem box12313_7_gram18_run : box12313_7_gram17_left.bind (run row12313Orientation.signs 28 0x917491b2b1a2a142a13274212130321032a8a2b672b642b6b4a674a64296b295b1545142a321213064b932a8a3b7a7b6a2b692b6b4a63210) = box12313_7_gram18_run0 :=
  box12313_7_gram18_run0_eq

def box12313_7_gram18 : Tree 12 := .close 28 0x917491b2b1a2a142a13274212130321032a8a2b672b642b6b4a674a64296b295b1545142a321213064b932a8a3b7a7b6a2b692b6b4a63210
private theorem box12313_7_gram18_checked : box12313_7_gram18.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box12313_7_gram18_run (by decide +kernel)

private def box12313_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram17_right.bind (run row12313Orientation.signs 23 0x726121306120321032a872b6b295829561a4a182a1426032a321213072ba32a8a3b763b7b397a7b697b6a2b692b6))).map Grid.toRows)
private def box12313_7_gram19_run0 : Option (Grid 12) := box12313_7_gram19_run0Rows.map Grid.ofRows
private theorem box12313_7_gram19_run0_eq : (box12313_7_gram17_right.bind (run row12313Orientation.signs 23 0x726121306120321032a872b6b295829561a4a182a1426032a321213072ba32a8a3b763b7b397a7b697b6a2b692b6)) = box12313_7_gram19_run0 := by decide +kernel

private theorem box12313_7_gram19_run : box12313_7_gram17_right.bind (run row12313Orientation.signs 23 0x726121306120321032a872b6b295829561a4a182a1426032a321213072ba32a8a3b763b7b397a7b697b6a2b692b6) = box12313_7_gram19_run0 :=
  box12313_7_gram19_run0_eq

def box12313_7_gram19 : Tree 12 := .close 23 0x726121306120321032a872b6b295829561a4a182a1426032a321213072ba32a8a3b763b7b397a7b697b6a2b692b6
private theorem box12313_7_gram19_checked : box12313_7_gram19.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box12313_7_gram19_run (by decide +kernel)

def box12313_7_gram17 : Tree 12 := .split 15 0xa1422130321021303210213032a84296b295829585b964b9a3b7b39792b6 6 11 (-79145591760654) box12313_7_gram18 box12313_7_gram19
private theorem box12313_7_gram17_checked : box12313_7_gram17.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box12313_7_gram17_run box12313_7_gram17_left_eq box12313_7_gram17_right_eq box12313_7_gram18_checked box12313_7_gram19_checked

private def box12313_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram16_right.bind (run row12313Orientation.signs 4 0x829586b985b9a9b7))).map Grid.toRows)
private def box12313_7_gram20_run0 : Option (Grid 12) := box12313_7_gram20_run0Rows.map Grid.ofRows
private theorem box12313_7_gram20_run0_eq : (box12313_7_gram16_right.bind (run row12313Orientation.signs 4 0x829586b985b9a9b7)) = box12313_7_gram20_run0 := by decide +kernel

private theorem box12313_7_gram20_run : box12313_7_gram16_right.bind (run row12313Orientation.signs 4 0x829586b985b9a9b7) = box12313_7_gram20_run0 :=
  box12313_7_gram20_run0_eq

private def box12313_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram20_run0 0 0 6 11 (-79145591760654) false).map Grid.toRows)
private def box12313_7_gram20_left : Option (Grid 12) := box12313_7_gram20_leftRows.map Grid.ofRows
private theorem box12313_7_gram20_left_eq : splitChild? row12313Orientation.signs box12313_7_gram20_run0 0 0 6 11 (-79145591760654) false = box12313_7_gram20_left := by decide +kernel

private def box12313_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram20_run0 0 0 6 11 (-79145591760654) true).map Grid.toRows)
private def box12313_7_gram20_right : Option (Grid 12) := box12313_7_gram20_rightRows.map Grid.ofRows
private theorem box12313_7_gram20_right_eq : splitChild? row12313Orientation.signs box12313_7_gram20_run0 0 0 6 11 (-79145591760654) true = box12313_7_gram20_right := by decide +kernel

private def box12313_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram20_left.bind (run row12313Orientation.signs 32 0x54212130321021b932a8b1975197a296b295917591a4519491745142927121303210a19797a674a6429642a5b1a491a421303210a5b964a932a8a197a9b6a8b68295729591a4213086b964b932a8a9b7a3b7a197a9b6a7b697b692b672b6b386))).map Grid.toRows)
private def box12313_7_gram21_run0 : Option (Grid 12) := box12313_7_gram21_run0Rows.map Grid.ofRows
private theorem box12313_7_gram21_run0_eq : (box12313_7_gram20_left.bind (run row12313Orientation.signs 32 0x54212130321021b932a8b1975197a296b295917591a4519491745142927121303210a19797a674a6429642a5b1a491a421303210a5b964a932a8a197a9b6a8b68295729591a4213086b964b932a8a9b7a3b7a197a9b6a7b697b692b672b6b386)) = box12313_7_gram21_run0 := by decide +kernel

private def box12313_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram21_run0.bind (run row12313Orientation.signs 16 0x54212130321021b932a8b1975197a296b295917591a451949174514292712130))).map Grid.toRows)
private def box12313_7_gram21_run32 : Option (Grid 12) := box12313_7_gram21_run32Rows.map Grid.ofRows
private theorem box12313_7_gram21_run32_eq : (box12313_7_gram21_run0.bind (run row12313Orientation.signs 16 0x54212130321021b932a8b1975197a296b295917591a451949174514292712130)) = box12313_7_gram21_run32 := by decide +kernel

private theorem box12313_7_gram21_run : box12313_7_gram20_left.bind (run row12313Orientation.signs 48 0x54212130321021b932a8b1975197a296b295917591a4519491745142927121303210a19797a674a6429642a5b1a491a421303210a5b964a932a8a197a9b6a8b68295729591a4213086b964b932a8a9b7a3b7a197a9b6a7b697b692b672b6b386) = box12313_7_gram21_run32 :=
  run_from_eq row12313Orientation.signs 32 16 0x54212130321021b932a8b1975197a296b295917591a4519491745142927121303210a19797a674a6429642a5b1a491a421303210a5b964a932a8a197a9b6a8b68295729591a4213086b964b932a8a9b7a3b7a197a9b6a7b697b692b672b6b386 box12313_7_gram21_run0_eq (box12313_7_gram21_run32_eq)

def box12313_7_gram21 : Tree 12 := .close 48 0x54212130321021b932a8b1975197a296b295917591a4519491745142927121303210a19797a674a6429642a5b1a491a421303210a5b964a932a8a197a9b6a8b68295729591a4213086b964b932a8a9b7a3b7a197a9b6a7b697b692b672b6b386
private theorem box12313_7_gram21_checked : box12313_7_gram21.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box12313_7_gram21_run (by decide +kernel)

private def box12313_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram20_right.bind (run row12313Orientation.signs 32 0x321021a932a8a19792b6a296b2958295917591a451a4a19491a2a1425142927121303210a19797a6a596429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b682957295213086b965b965b832a8a9b7a3b7a7b697b692b672b6))).map Grid.toRows)
private def box12313_7_gram22_run0 : Option (Grid 12) := box12313_7_gram22_run0Rows.map Grid.ofRows
private theorem box12313_7_gram22_run0_eq : (box12313_7_gram20_right.bind (run row12313Orientation.signs 32 0x321021a932a8a19792b6a296b2958295917591a451a4a19491a2a1425142927121303210a19797a6a596429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b682957295213086b965b965b832a8a9b7a3b7a7b697b692b672b6)) = box12313_7_gram22_run0 := by decide +kernel

private def box12313_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram22_run0.bind (run row12313Orientation.signs 16 0x321021a932a8a19792b6a296b2958295917591a451a4a19491a2a14251429271))).map Grid.toRows)
private def box12313_7_gram22_run32 : Option (Grid 12) := box12313_7_gram22_run32Rows.map Grid.ofRows
private theorem box12313_7_gram22_run32_eq : (box12313_7_gram22_run0.bind (run row12313Orientation.signs 16 0x321021a932a8a19792b6a296b2958295917591a451a4a19491a2a14251429271)) = box12313_7_gram22_run32 := by decide +kernel

private theorem box12313_7_gram22_run : box12313_7_gram20_right.bind (run row12313Orientation.signs 48 0x321021a932a8a19792b6a296b2958295917591a451a4a19491a2a1425142927121303210a19797a6a596429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b682957295213086b965b965b832a8a9b7a3b7a7b697b692b672b6) = box12313_7_gram22_run32 :=
  run_from_eq row12313Orientation.signs 32 16 0x321021a932a8a19792b6a296b2958295917591a451a4a19491a2a1425142927121303210a19797a6a596429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b682957295213086b965b965b832a8a9b7a3b7a7b697b692b672b6 box12313_7_gram22_run0_eq (box12313_7_gram22_run32_eq)

def box12313_7_gram22 : Tree 12 := .close 48 0x321021a932a8a19792b6a296b2958295917591a451a4a19491a2a1425142927121303210a19797a6a596429642a591a4a1322130321064a932a8a3b7b387a9b6a8b687b6a5b682957295213086b965b965b832a8a9b7a3b7a7b697b692b672b6
private theorem box12313_7_gram22_checked : box12313_7_gram22.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box12313_7_gram22_run (by decide +kernel)

def box12313_7_gram20 : Tree 12 := .split 4 0x829586b985b9a9b7 6 11 (-79145591760654) box12313_7_gram21 box12313_7_gram22
private theorem box12313_7_gram20_checked : box12313_7_gram20.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box12313_7_gram20_run box12313_7_gram20_left_eq box12313_7_gram20_right_eq box12313_7_gram21_checked box12313_7_gram22_checked

def box12313_7_gram16 : Tree 12 := .split 3 0x87a6a7b692b6 9 11 (-90177863805017) box12313_7_gram17 box12313_7_gram20
private theorem box12313_7_gram16_checked : box12313_7_gram16.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box12313_7_gram16_run box12313_7_gram16_left_eq box12313_7_gram16_right_eq box12313_7_gram17_checked box12313_7_gram20_checked

def box12313_7_gram10 : Tree 12 := .split 0 0x0 6 11 (-90745389818229) box12313_7_gram11 box12313_7_gram16
private theorem box12313_7_gram10_checked : box12313_7_gram10.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box12313_7_gram10_run box12313_7_gram10_left_eq box12313_7_gram10_right_eq box12313_7_gram11_checked box12313_7_gram16_checked

private def box12313_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram9_right.bind (run row12313Orientation.signs 11 0x85b9b98585b9b98585b9b98585b9b98585b9b98585b9))).map Grid.toRows)
private def box12313_7_gram23_run0 : Option (Grid 12) := box12313_7_gram23_run0Rows.map Grid.ofRows
private theorem box12313_7_gram23_run0_eq : (box12313_7_gram9_right.bind (run row12313Orientation.signs 11 0x85b9b98585b9b98585b9b98585b9b98585b9b98585b9)) = box12313_7_gram23_run0 := by decide +kernel

private theorem box12313_7_gram23_run : box12313_7_gram9_right.bind (run row12313Orientation.signs 11 0x85b9b98585b9b98585b9b98585b9b98585b9b98585b9) = box12313_7_gram23_run0 :=
  box12313_7_gram23_run0_eq

def box12313_7_gram23 : Tree 12 := .close 11 0x85b9b98585b9b98585b9b98585b9b98585b9b98585b9
private theorem box12313_7_gram23_checked : box12313_7_gram23.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box12313_7_gram23_run (by decide +kernel)

def box12313_7_gram9 : Tree 12 := .split 1 0xb386 9 11 (-67167443027605) box12313_7_gram10 box12313_7_gram23
private theorem box12313_7_gram9_checked : box12313_7_gram9.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box12313_7_gram9_run box12313_7_gram9_left_eq box12313_7_gram9_right_eq box12313_7_gram10_checked box12313_7_gram23_checked

private def box12313_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram8_right.bind (run row12313Orientation.signs 19 0x63b7b6a7b387a7b687b692b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6))).map Grid.toRows)
private def box12313_7_gram24_run0 : Option (Grid 12) := box12313_7_gram24_run0Rows.map Grid.ofRows
private theorem box12313_7_gram24_run0_eq : (box12313_7_gram8_right.bind (run row12313Orientation.signs 19 0x63b7b6a7b387a7b687b692b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6)) = box12313_7_gram24_run0 := by decide +kernel

private theorem box12313_7_gram24_run : box12313_7_gram8_right.bind (run row12313Orientation.signs 19 0x63b7b6a7b387a7b687b692b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6) = box12313_7_gram24_run0 :=
  box12313_7_gram24_run0_eq

private def box12313_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram24_run0 0 0 9 11 (-67167443027605) false).map Grid.toRows)
private def box12313_7_gram24_left : Option (Grid 12) := box12313_7_gram24_leftRows.map Grid.ofRows
private theorem box12313_7_gram24_left_eq : splitChild? row12313Orientation.signs box12313_7_gram24_run0 0 0 9 11 (-67167443027605) false = box12313_7_gram24_left := by decide +kernel

private def box12313_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12313Orientation.signs box12313_7_gram24_run0 0 0 9 11 (-67167443027605) true).map Grid.toRows)
private def box12313_7_gram24_right : Option (Grid 12) := box12313_7_gram24_rightRows.map Grid.ofRows
private theorem box12313_7_gram24_right_eq : splitChild? row12313Orientation.signs box12313_7_gram24_run0 0 0 9 11 (-67167443027605) true = box12313_7_gram24_right := by decide +kernel

private def box12313_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram24_left.bind (run row12313Orientation.signs 32 0x321032a82197a2b692b672b6b286b2958295917482a3718381a2a14292712130321072ba32a8a2b692b674a6429674a5b295829591a4a5b29172a13292712130321072ba64a932a8a3b7b387a9b687b692b672b6b386b295829591a4a13292712130321091a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b697b687b6b386829572952130321032a8a3b763b7b6a7b387a8b6a7b697b687b692b672b682952130321085b932a8a3b7b6a7b387a8b6a7b687b692b6b38682952130))).map Grid.toRows)
private def box12313_7_gram25_run0 : Option (Grid 12) := box12313_7_gram25_run0Rows.map Grid.ofRows
private theorem box12313_7_gram25_run0_eq : (box12313_7_gram24_left.bind (run row12313Orientation.signs 32 0x321032a82197a2b692b672b6b286b2958295917482a3718381a2a14292712130321072ba32a8a2b692b674a6429674a5b295829591a4a5b29172a13292712130321072ba64a932a8a3b7b387a9b687b692b672b6b386b295829591a4a13292712130321091a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b697b687b6b386829572952130321032a8a3b763b7b6a7b387a8b6a7b697b687b692b672b682952130321085b932a8a3b7b6a7b387a8b6a7b687b692b6b38682952130)) = box12313_7_gram25_run0 := by decide +kernel

private def box12313_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram25_run0.bind (run row12313Orientation.signs 32 0x321032a82197a2b692b672b6b286b2958295917482a3718381a2a14292712130321072ba32a8a2b692b674a6429674a5b295829591a4a5b29172a13292712130321072ba64a932a8a3b7b387a9b687b692b672b6b386b295829591a4a13292712130321091a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b697b6))).map Grid.toRows)
private def box12313_7_gram25_run32 : Option (Grid 12) := box12313_7_gram25_run32Rows.map Grid.ofRows
private theorem box12313_7_gram25_run32_eq : (box12313_7_gram25_run0.bind (run row12313Orientation.signs 32 0x321032a82197a2b692b672b6b286b2958295917482a3718381a2a14292712130321072ba32a8a2b692b674a6429674a5b295829591a4a5b29172a13292712130321072ba64a932a8a3b7b387a9b687b692b672b6b386b295829591a4a13292712130321091a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b697b6)) = box12313_7_gram25_run32 := by decide +kernel

private def box12313_7_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram25_run32.bind (run row12313Orientation.signs 31 0x321032a82197a2b692b672b6b286b2958295917482a3718381a2a14292712130321072ba32a8a2b692b674a6429674a5b295829591a4a5b29172a1329271))).map Grid.toRows)
private def box12313_7_gram25_run64 : Option (Grid 12) := box12313_7_gram25_run64Rows.map Grid.ofRows
private theorem box12313_7_gram25_run64_eq : (box12313_7_gram25_run32.bind (run row12313Orientation.signs 31 0x321032a82197a2b692b672b6b286b2958295917482a3718381a2a14292712130321072ba32a8a2b692b674a6429674a5b295829591a4a5b29172a1329271)) = box12313_7_gram25_run64 := by decide +kernel

private theorem box12313_7_gram25_run : box12313_7_gram24_left.bind (run row12313Orientation.signs 95 0x321032a82197a2b692b672b6b286b2958295917482a3718381a2a14292712130321072ba32a8a2b692b674a6429674a5b295829591a4a5b29172a13292712130321072ba64a932a8a3b7b387a9b687b692b672b6b386b295829591a4a13292712130321091a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b697b687b6b386829572952130321032a8a3b763b7b6a7b387a8b6a7b697b687b692b672b682952130321085b932a8a3b7b6a7b387a8b6a7b687b692b6b38682952130) = box12313_7_gram25_run64 :=
  run_from_eq row12313Orientation.signs 32 63 0x321032a82197a2b692b672b6b286b2958295917482a3718381a2a14292712130321072ba32a8a2b692b674a6429674a5b295829591a4a5b29172a13292712130321072ba64a932a8a3b7b387a9b687b692b672b6b386b295829591a4a13292712130321091a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b697b687b6b386829572952130321032a8a3b763b7b6a7b387a8b6a7b697b687b692b672b682952130321085b932a8a3b7b6a7b387a8b6a7b687b692b6b38682952130 box12313_7_gram25_run0_eq (run_from_eq row12313Orientation.signs 32 31 0x321032a82197a2b692b672b6b286b2958295917482a3718381a2a14292712130321072ba32a8a2b692b674a6429674a5b295829591a4a5b29172a13292712130321072ba64a932a8a3b7b387a9b687b692b672b6b386b295829591a4a13292712130321091a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b697b6 box12313_7_gram25_run32_eq (box12313_7_gram25_run64_eq))

def box12313_7_gram25 : Tree 12 := .close 95 0x321032a82197a2b692b672b6b286b2958295917482a3718381a2a14292712130321072ba32a8a2b692b674a6429674a5b295829591a4a5b29172a13292712130321072ba64a932a8a3b7b387a9b687b692b672b6b386b295829591a4a13292712130321091a4a1322130321032a8a9b7a3b763b7b6a7b387a8b6a7b697b687b6b386829572952130321032a8a3b763b7b6a7b387a8b6a7b697b687b692b672b682952130321085b932a8a3b7b6a7b387a8b6a7b687b692b6b38682952130
private theorem box12313_7_gram25_checked : box12313_7_gram25.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box12313_7_gram25_run (by decide +kernel)

private def box12313_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12313_7_gram24_right.bind (run row12313Orientation.signs 19 0x219792659174213065b974a965b832a8a3b7a9b6a8b697b672b674a68295b98585b964b9a9b7))).map Grid.toRows)
private def box12313_7_gram26_run0 : Option (Grid 12) := box12313_7_gram26_run0Rows.map Grid.ofRows
private theorem box12313_7_gram26_run0_eq : (box12313_7_gram24_right.bind (run row12313Orientation.signs 19 0x219792659174213065b974a965b832a8a3b7a9b6a8b697b672b674a68295b98585b964b9a9b7)) = box12313_7_gram26_run0 := by decide +kernel

private theorem box12313_7_gram26_run : box12313_7_gram24_right.bind (run row12313Orientation.signs 19 0x219792659174213065b974a965b832a8a3b7a9b6a8b697b672b674a68295b98585b964b9a9b7) = box12313_7_gram26_run0 :=
  box12313_7_gram26_run0_eq

def box12313_7_gram26 : Tree 12 := .close 19 0x219792659174213065b974a965b832a8a3b7a9b6a8b697b672b674a68295b98585b964b9a9b7
private theorem box12313_7_gram26_checked : box12313_7_gram26.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box12313_7_gram26_run (by decide +kernel)

def box12313_7_gram24 : Tree 12 := .split 19 0x63b7b6a7b387a7b687b692b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b6b6a7a7b687a6b6a7a7b6 9 11 (-67167443027605) box12313_7_gram25 box12313_7_gram26
private theorem box12313_7_gram24_checked : box12313_7_gram24.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box12313_7_gram24_run box12313_7_gram24_left_eq box12313_7_gram24_right_eq box12313_7_gram25_checked box12313_7_gram26_checked

def box12313_7_gram8 : Tree 12 := .split 1 0x85b9 6 11 (-67545793703079) box12313_7_gram9 box12313_7_gram24
private theorem box12313_7_gram8_checked : box12313_7_gram8.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box12313_7_gram8_run box12313_7_gram8_left_eq box12313_7_gram8_right_eq box12313_7_gram9_checked box12313_7_gram24_checked

def box12313_7_gram4 : Tree 12 := .split 1 0xa7b6 9 11 (-113188284582429) box12313_7_gram5 box12313_7_gram8
private theorem box12313_7_gram4_checked : box12313_7_gram4.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12313_7_gram4_run box12313_7_gram4_left_eq box12313_7_gram4_right_eq box12313_7_gram5_checked box12313_7_gram8_checked

def box12313_7_gram0 : Tree 12 := .split 3 0x321021303210 6 11 (-113944985933378) box12313_7_gram1 box12313_7_gram4
private theorem box12313_7_gram0_checked : box12313_7_gram0.checkToFrom row12313Orientation.signs (fun _ => false) box12313_7_start = true :=
  Tree.checkToFrom_split_eq box12313_7_gram0_run box12313_7_gram0_left_eq box12313_7_gram0_right_eq box12313_7_gram1_checked box12313_7_gram4_checked

def box12313_7 : CoherenceTree 12 := .box box12313_7_gram0

theorem box12313_7_checked : box12313_7.withAngles row12313Pattern row12313Orientation.signs row12313Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12313Pattern) (s := row12313Orientation.signs) (cuts := row12313Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12313_7_gram0)
    box12313_7_start_eq box12313_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
