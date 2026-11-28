module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box07.Bounds

/-! # Gram checks for row 18909 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram1_left.bind (run row18909Orientation.signs 3 0x639791539531))).map Grid.toRows)
private def box18909_7_gram2_run0 : Option (Grid 12) := box18909_7_gram2_run0Rows.map Grid.ofRows
private theorem box18909_7_gram2_run0_eq : (box18909_7_gram1_left.bind (run row18909Orientation.signs 3 0x639791539531)) = box18909_7_gram2_run0 := by decide +kernel

private theorem box18909_7_gram2_run : box18909_7_gram1_left.bind (run row18909Orientation.signs 3 0x639791539531) = box18909_7_gram2_run0 :=
  box18909_7_gram2_run0_eq

private def box18909_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram2_run0 0 0 1 9 (65947660331895) false).map Grid.toRows)
private def box18909_7_gram2_left : Option (Grid 12) := box18909_7_gram2_leftRows.map Grid.ofRows
private theorem box18909_7_gram2_left_eq : splitChild? row18909Orientation.signs box18909_7_gram2_run0 0 0 1 9 (65947660331895) false = box18909_7_gram2_left := by decide +kernel

private def box18909_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram2_run0 0 0 1 9 (65947660331895) true).map Grid.toRows)
private def box18909_7_gram2_right : Option (Grid 12) := box18909_7_gram2_rightRows.map Grid.ofRows
private theorem box18909_7_gram2_right_eq : splitChild? row18909Orientation.signs box18909_7_gram2_run0 0 0 1 9 (65947660331895) true = box18909_7_gram2_right := by decide +kernel

private def box18909_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram2_left.bind (run row18909Orientation.signs 2 0x54314391))).map Grid.toRows)
private def box18909_7_gram3_run0 : Option (Grid 12) := box18909_7_gram3_run0Rows.map Grid.ofRows
private theorem box18909_7_gram3_run0_eq : (box18909_7_gram2_left.bind (run row18909Orientation.signs 2 0x54314391)) = box18909_7_gram3_run0 := by decide +kernel

private theorem box18909_7_gram3_run : box18909_7_gram2_left.bind (run row18909Orientation.signs 2 0x54314391) = box18909_7_gram3_run0 :=
  box18909_7_gram3_run0_eq

private def box18909_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram3_run0 0 0 5 9 (14557006785259) false).map Grid.toRows)
private def box18909_7_gram3_left : Option (Grid 12) := box18909_7_gram3_leftRows.map Grid.ofRows
private theorem box18909_7_gram3_left_eq : splitChild? row18909Orientation.signs box18909_7_gram3_run0 0 0 5 9 (14557006785259) false = box18909_7_gram3_left := by decide +kernel

private def box18909_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram3_run0 0 0 5 9 (14557006785259) true).map Grid.toRows)
private def box18909_7_gram3_right : Option (Grid 12) := box18909_7_gram3_rightRows.map Grid.ofRows
private theorem box18909_7_gram3_right_eq : splitChild? row18909Orientation.signs box18909_7_gram3_run0 0 0 5 9 (14557006785259) true = box18909_7_gram3_right := by decide +kernel

private def box18909_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram3_left.bind (run row18909Orientation.signs 9 0x915321536052854190315031549153919351))).map Grid.toRows)
private def box18909_7_gram4_run0 : Option (Grid 12) := box18909_7_gram4_run0Rows.map Grid.ofRows
private theorem box18909_7_gram4_run0_eq : (box18909_7_gram3_left.bind (run row18909Orientation.signs 9 0x915321536052854190315031549153919351)) = box18909_7_gram4_run0 := by decide +kernel

private theorem box18909_7_gram4_run : box18909_7_gram3_left.bind (run row18909Orientation.signs 9 0x915321536052854190315031549153919351) = box18909_7_gram4_run0 :=
  box18909_7_gram4_run0_eq

private def box18909_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram4_run0 0 0 5 9 (-7785700240728) false).map Grid.toRows)
private def box18909_7_gram4_left : Option (Grid 12) := box18909_7_gram4_leftRows.map Grid.ofRows
private theorem box18909_7_gram4_left_eq : splitChild? row18909Orientation.signs box18909_7_gram4_run0 0 0 5 9 (-7785700240728) false = box18909_7_gram4_left := by decide +kernel

private def box18909_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram4_run0 0 0 5 9 (-7785700240728) true).map Grid.toRows)
private def box18909_7_gram4_right : Option (Grid 12) := box18909_7_gram4_rightRows.map Grid.ofRows
private theorem box18909_7_gram4_right_eq : splitChild? row18909Orientation.signs box18909_7_gram4_run0 0 0 5 9 (-7785700240728) true = box18909_7_gram4_right := by decide +kernel

private def box18909_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram4_left.bind (run row18909Orientation.signs 9 0x306263526052653263906593539193519051))).map Grid.toRows)
private def box18909_7_gram5_run0 : Option (Grid 12) := box18909_7_gram5_run0Rows.map Grid.ofRows
private theorem box18909_7_gram5_run0_eq : (box18909_7_gram4_left.bind (run row18909Orientation.signs 9 0x306263526052653263906593539193519051)) = box18909_7_gram5_run0 := by decide +kernel

private theorem box18909_7_gram5_run : box18909_7_gram4_left.bind (run row18909Orientation.signs 9 0x306263526052653263906593539193519051) = box18909_7_gram5_run0 :=
  box18909_7_gram5_run0_eq

def box18909_7_gram5 : Tree 12 := .close 9 0x306263526052653263906593539193519051
private theorem box18909_7_gram5_checked : box18909_7_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram5_run (by decide +kernel)

private def box18909_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram4_right.bind (run row18909Orientation.signs 32 0x5082805285418231503181508520321085b985b682b65496b296219686956195b965b265859461945463926364539253b56265325391435150313210b296b9a5639543959853925391532153615265325391a971639021303210a1952153905121303210))).map Grid.toRows)
private def box18909_7_gram6_run0 : Option (Grid 12) := box18909_7_gram6_run0Rows.map Grid.ofRows
private theorem box18909_7_gram6_run0_eq : (box18909_7_gram4_right.bind (run row18909Orientation.signs 32 0x5082805285418231503181508520321085b985b682b65496b296219686956195b965b265859461945463926364539253b56265325391435150313210b296b9a5639543959853925391532153615265325391a971639021303210a1952153905121303210)) = box18909_7_gram6_run0 := by decide +kernel

private def box18909_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram6_run0.bind (run row18909Orientation.signs 18 0x5082805285418231503181508520321085b985b682b65496b296219686956195b965b265))).map Grid.toRows)
private def box18909_7_gram6_run32 : Option (Grid 12) := box18909_7_gram6_run32Rows.map Grid.ofRows
private theorem box18909_7_gram6_run32_eq : (box18909_7_gram6_run0.bind (run row18909Orientation.signs 18 0x5082805285418231503181508520321085b985b682b65496b296219686956195b965b265)) = box18909_7_gram6_run32 := by decide +kernel

private theorem box18909_7_gram6_run : box18909_7_gram4_right.bind (run row18909Orientation.signs 50 0x5082805285418231503181508520321085b985b682b65496b296219686956195b965b265859461945463926364539253b56265325391435150313210b296b9a5639543959853925391532153615265325391a971639021303210a1952153905121303210) = box18909_7_gram6_run32 :=
  run_from_eq row18909Orientation.signs 32 18 0x5082805285418231503181508520321085b985b682b65496b296219686956195b965b265859461945463926364539253b56265325391435150313210b296b9a5639543959853925391532153615265325391a971639021303210a1952153905121303210 box18909_7_gram6_run0_eq (box18909_7_gram6_run32_eq)

def box18909_7_gram6 : Tree 12 := .close 50 0x5082805285418231503181508520321085b985b682b65496b296219686956195b965b265859461945463926364539253b56265325391435150313210b296b9a5639543959853925391532153615265325391a971639021303210a1952153905121303210
private theorem box18909_7_gram6_checked : box18909_7_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram6_run (by decide +kernel)

def box18909_7_gram4 : Tree 12 := .split 9 0x915321536052854190315031549153919351 5 9 (-7785700240728) box18909_7_gram5 box18909_7_gram6
private theorem box18909_7_gram4_checked : box18909_7_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram4_run box18909_7_gram4_left_eq box18909_7_gram4_right_eq box18909_7_gram5_checked box18909_7_gram6_checked

private theorem box18909_7_gram7_run : box18909_7_gram3_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram3_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram3_right

private def box18909_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram3_right 0 0 3 9 (-137842591027495) false).map Grid.toRows)
private def box18909_7_gram7_left : Option (Grid 12) := box18909_7_gram7_leftRows.map Grid.ofRows
private theorem box18909_7_gram7_left_eq : splitChild? row18909Orientation.signs box18909_7_gram3_right 0 0 3 9 (-137842591027495) false = box18909_7_gram7_left := by decide +kernel

private def box18909_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram3_right 0 0 3 9 (-137842591027495) true).map Grid.toRows)
private def box18909_7_gram7_right : Option (Grid 12) := box18909_7_gram7_rightRows.map Grid.ofRows
private theorem box18909_7_gram7_right_eq : splitChild? row18909Orientation.signs box18909_7_gram3_right 0 0 3 9 (-137842591027495) true = box18909_7_gram7_right := by decide +kernel

private def box18909_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram7_left.bind (run row18909Orientation.signs 5 0x93515031639753919531))).map Grid.toRows)
private def box18909_7_gram8_run0 : Option (Grid 12) := box18909_7_gram8_run0Rows.map Grid.ofRows
private theorem box18909_7_gram8_run0_eq : (box18909_7_gram7_left.bind (run row18909Orientation.signs 5 0x93515031639753919531)) = box18909_7_gram8_run0 := by decide +kernel

private theorem box18909_7_gram8_run : box18909_7_gram7_left.bind (run row18909Orientation.signs 5 0x93515031639753919531) = box18909_7_gram8_run0 :=
  box18909_7_gram8_run0_eq

private def box18909_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram8_run0 0 0 1 9 (43547130902337) false).map Grid.toRows)
private def box18909_7_gram8_left : Option (Grid 12) := box18909_7_gram8_leftRows.map Grid.ofRows
private theorem box18909_7_gram8_left_eq : splitChild? row18909Orientation.signs box18909_7_gram8_run0 0 0 1 9 (43547130902337) false = box18909_7_gram8_left := by decide +kernel

private def box18909_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram8_run0 0 0 1 9 (43547130902337) true).map Grid.toRows)
private def box18909_7_gram8_right : Option (Grid 12) := box18909_7_gram8_rightRows.map Grid.ofRows
private theorem box18909_7_gram8_right_eq : splitChild? row18909Orientation.signs box18909_7_gram8_run0 0 0 1 9 (43547130902337) true = box18909_7_gram8_right := by decide +kernel

private def box18909_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram8_left.bind (run row18909Orientation.signs 32 0x805285918291985150319280213085203210219882b6927686957263985380436532769185915391b291b961935190315031438021303210b198b986869563956195b184985392538253215381436152653285915391935140316390438021303210b498619440832153814380436052603253914391905198319031))).map Grid.toRows)
private def box18909_7_gram9_run0 : Option (Grid 12) := box18909_7_gram9_run0Rows.map Grid.ofRows
private theorem box18909_7_gram9_run0_eq : (box18909_7_gram8_left.bind (run row18909Orientation.signs 32 0x805285918291985150319280213085203210219882b6927686957263985380436532769185915391b291b961935190315031438021303210b198b986869563956195b184985392538253215381436152653285915391935140316390438021303210b498619440832153814380436052603253914391905198319031)) = box18909_7_gram9_run0 := by decide +kernel

private def box18909_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram9_run0.bind (run row18909Orientation.signs 30 0x805285918291985150319280213085203210219882b6927686957263985380436532769185915391b291b961935190315031438021303210b198b986))).map Grid.toRows)
private def box18909_7_gram9_run32 : Option (Grid 12) := box18909_7_gram9_run32Rows.map Grid.ofRows
private theorem box18909_7_gram9_run32_eq : (box18909_7_gram9_run0.bind (run row18909Orientation.signs 30 0x805285918291985150319280213085203210219882b6927686957263985380436532769185915391b291b961935190315031438021303210b198b986)) = box18909_7_gram9_run32 := by decide +kernel

private theorem box18909_7_gram9_run : box18909_7_gram8_left.bind (run row18909Orientation.signs 62 0x805285918291985150319280213085203210219882b6927686957263985380436532769185915391b291b961935190315031438021303210b198b986869563956195b184985392538253215381436152653285915391935140316390438021303210b498619440832153814380436052603253914391905198319031) = box18909_7_gram9_run32 :=
  run_from_eq row18909Orientation.signs 32 30 0x805285918291985150319280213085203210219882b6927686957263985380436532769185915391b291b961935190315031438021303210b198b986869563956195b184985392538253215381436152653285915391935140316390438021303210b498619440832153814380436052603253914391905198319031 box18909_7_gram9_run0_eq (box18909_7_gram9_run32_eq)

def box18909_7_gram9 : Tree 12 := .close 62 0x805285918291985150319280213085203210219882b6927686957263985380436532769185915391b291b961935190315031438021303210b198b986869563956195b184985392538253215381436152653285915391935140316390438021303210b498619440832153814380436052603253914391905198319031
private theorem box18909_7_gram9_checked : box18909_7_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram9_run (by decide +kernel)

private def box18909_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram8_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_7_gram10_run0 : Option (Grid 12) := box18909_7_gram10_run0Rows.map Grid.ofRows
private theorem box18909_7_gram10_run0_eq : (box18909_7_gram8_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_7_gram10_run0 := by decide +kernel

private theorem box18909_7_gram10_run : box18909_7_gram8_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_7_gram10_run0 :=
  box18909_7_gram10_run0_eq

def box18909_7_gram10 : Tree 12 := .close 1 0x9531
private theorem box18909_7_gram10_checked : box18909_7_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram10_run (by decide +kernel)

def box18909_7_gram8 : Tree 12 := .split 5 0x93515031639753919531 1 9 (43547130902337) box18909_7_gram9 box18909_7_gram10
private theorem box18909_7_gram8_checked : box18909_7_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram8_run box18909_7_gram8_left_eq box18909_7_gram8_right_eq box18909_7_gram9_checked box18909_7_gram10_checked

private theorem box18909_7_gram11_run : box18909_7_gram7_right.bind (run row18909Orientation.signs 0 0x0) = box18909_7_gram7_right :=
  run_from_zero row18909Orientation.signs 0 box18909_7_gram7_right

private def box18909_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram7_right 0 0 1 9 (43547130902337) false).map Grid.toRows)
private def box18909_7_gram11_left : Option (Grid 12) := box18909_7_gram11_leftRows.map Grid.ofRows
private theorem box18909_7_gram11_left_eq : splitChild? row18909Orientation.signs box18909_7_gram7_right 0 0 1 9 (43547130902337) false = box18909_7_gram11_left := by decide +kernel

private def box18909_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram7_right 0 0 1 9 (43547130902337) true).map Grid.toRows)
private def box18909_7_gram11_right : Option (Grid 12) := box18909_7_gram11_rightRows.map Grid.ofRows
private theorem box18909_7_gram11_right_eq : splitChild? row18909Orientation.signs box18909_7_gram7_right 0 0 1 9 (43547130902337) true = box18909_7_gram11_right := by decide +kernel

private def box18909_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram11_left.bind (run row18909Orientation.signs 16 0x9276726386536532769163956152653285918541639061948143439190519831))).map Grid.toRows)
private def box18909_7_gram12_run0 : Option (Grid 12) := box18909_7_gram12_run0Rows.map Grid.ofRows
private theorem box18909_7_gram12_run0_eq : (box18909_7_gram11_left.bind (run row18909Orientation.signs 16 0x9276726386536532769163956152653285918541639061948143439190519831)) = box18909_7_gram12_run0 := by decide +kernel

private theorem box18909_7_gram12_run : box18909_7_gram11_left.bind (run row18909Orientation.signs 16 0x9276726386536532769163956152653285918541639061948143439190519831) = box18909_7_gram12_run0 :=
  box18909_7_gram12_run0_eq

private def box18909_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram12_run0 0 0 5 9 (36899713811246) false).map Grid.toRows)
private def box18909_7_gram12_left : Option (Grid 12) := box18909_7_gram12_leftRows.map Grid.ofRows
private theorem box18909_7_gram12_left_eq : splitChild? row18909Orientation.signs box18909_7_gram12_run0 0 0 5 9 (36899713811246) false = box18909_7_gram12_left := by decide +kernel

private def box18909_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram12_run0 0 0 5 9 (36899713811246) true).map Grid.toRows)
private def box18909_7_gram12_right : Option (Grid 12) := box18909_7_gram12_rightRows.map Grid.ofRows
private theorem box18909_7_gram12_right_eq : splitChild? row18909Orientation.signs box18909_7_gram12_run0 0 0 5 9 (36899713811246) true = box18909_7_gram12_right := by decide +kernel

private def box18909_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram12_left.bind (run row18909Orientation.signs 32 0x98529842859192804280824098b682b6b29642969276869564959865b265859472639253b562653276918591425140513210b5985496b2962196b98686959865859492536532854121303210549621968695619598536453925365328591549153919051))).map Grid.toRows)
private def box18909_7_gram13_run0 : Option (Grid 12) := box18909_7_gram13_run0Rows.map Grid.ofRows
private theorem box18909_7_gram13_run0_eq : (box18909_7_gram12_left.bind (run row18909Orientation.signs 32 0x98529842859192804280824098b682b6b29642969276869564959865b265859472639253b562653276918591425140513210b5985496b2962196b98686959865859492536532854121303210549621968695619598536453925365328591549153919051)) = box18909_7_gram13_run0 := by decide +kernel

private def box18909_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram13_run0.bind (run row18909Orientation.signs 18 0x98529842859192804280824098b682b6b29642969276869564959865b265859472639253))).map Grid.toRows)
private def box18909_7_gram13_run32 : Option (Grid 12) := box18909_7_gram13_run32Rows.map Grid.ofRows
private theorem box18909_7_gram13_run32_eq : (box18909_7_gram13_run0.bind (run row18909Orientation.signs 18 0x98529842859192804280824098b682b6b29642969276869564959865b265859472639253)) = box18909_7_gram13_run32 := by decide +kernel

private theorem box18909_7_gram13_run : box18909_7_gram12_left.bind (run row18909Orientation.signs 50 0x98529842859192804280824098b682b6b29642969276869564959865b265859472639253b562653276918591425140513210b5985496b2962196b98686959865859492536532854121303210549621968695619598536453925365328591549153919051) = box18909_7_gram13_run32 :=
  run_from_eq row18909Orientation.signs 32 18 0x98529842859192804280824098b682b6b29642969276869564959865b265859472639253b562653276918591425140513210b5985496b2962196b98686959865859492536532854121303210549621968695619598536453925365328591549153919051 box18909_7_gram13_run0_eq (box18909_7_gram13_run32_eq)

def box18909_7_gram13 : Tree 12 := .close 50 0x98529842859192804280824098b682b6b29642969276869564959865b265859472639253b562653276918591425140513210b5985496b2962196b98686959865859492536532854121303210549621968695619598536453925365328591549153919051
private theorem box18909_7_gram13_checked : box18909_7_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram13_run (by decide +kernel)

private def box18909_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram12_right.bind (run row18909Orientation.signs 23 0xa195a971a195a971a195a971a195a971a195a971a195a971a1958143a9714380a195a97140518541a19561955491))).map Grid.toRows)
private def box18909_7_gram14_run0 : Option (Grid 12) := box18909_7_gram14_run0Rows.map Grid.ofRows
private theorem box18909_7_gram14_run0_eq : (box18909_7_gram12_right.bind (run row18909Orientation.signs 23 0xa195a971a195a971a195a971a195a971a195a971a195a971a1958143a9714380a195a97140518541a19561955491)) = box18909_7_gram14_run0 := by decide +kernel

private theorem box18909_7_gram14_run : box18909_7_gram12_right.bind (run row18909Orientation.signs 23 0xa195a971a195a971a195a971a195a971a195a971a195a971a1958143a9714380a195a97140518541a19561955491) = box18909_7_gram14_run0 :=
  box18909_7_gram14_run0_eq

private def box18909_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram14_run0 0 0 3 9 (-118393259435043) false).map Grid.toRows)
private def box18909_7_gram14_left : Option (Grid 12) := box18909_7_gram14_leftRows.map Grid.ofRows
private theorem box18909_7_gram14_left_eq : splitChild? row18909Orientation.signs box18909_7_gram14_run0 0 0 3 9 (-118393259435043) false = box18909_7_gram14_left := by decide +kernel

private def box18909_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_7_gram14_run0 0 0 3 9 (-118393259435043) true).map Grid.toRows)
private def box18909_7_gram14_right : Option (Grid 12) := box18909_7_gram14_rightRows.map Grid.ofRows
private theorem box18909_7_gram14_right_eq : splitChild? row18909Orientation.signs box18909_7_gram14_run0 0 0 3 9 (-118393259435043) true = box18909_7_gram14_right := by decide +kernel

private def box18909_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram14_left.bind (run row18909Orientation.signs 31 0x6594658354838563865365328591321086ba85a9a6b863975397a8b654968695639598536453215385438143653275a1a891a691859153914391a9719831))).map Grid.toRows)
private def box18909_7_gram15_run0 : Option (Grid 12) := box18909_7_gram15_run0Rows.map Grid.ofRows
private theorem box18909_7_gram15_run0_eq : (box18909_7_gram14_left.bind (run row18909Orientation.signs 31 0x6594658354838563865365328591321086ba85a9a6b863975397a8b654968695639598536453215385438143653275a1a891a691859153914391a9719831)) = box18909_7_gram15_run0 := by decide +kernel

private theorem box18909_7_gram15_run : box18909_7_gram14_left.bind (run row18909Orientation.signs 31 0x6594658354838563865365328591321086ba85a9a6b863975397a8b654968695639598536453215385438143653275a1a891a691859153914391a9719831) = box18909_7_gram15_run0 :=
  box18909_7_gram15_run0_eq

def box18909_7_gram15 : Tree 12 := .close 31 0x6594658354838563865365328591321086ba85a9a6b863975397a8b654968695639598536453215385438143653275a1a891a691859153914391a9719831
private theorem box18909_7_gram15_checked : box18909_7_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box18909_7_gram15_run (by decide +kernel)

private def box18909_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram14_right.bind (run row18909Orientation.signs 13 0xa198a8b68695986586ba85a9a8b68695a891a691a97171939853))).map Grid.toRows)
private def box18909_7_gram16_run0 : Option (Grid 12) := box18909_7_gram16_run0Rows.map Grid.ofRows
private theorem box18909_7_gram16_run0_eq : (box18909_7_gram14_right.bind (run row18909Orientation.signs 13 0xa198a8b68695986586ba85a9a8b68695a891a691a97171939853)) = box18909_7_gram16_run0 := by decide +kernel

private theorem box18909_7_gram16_run : box18909_7_gram14_right.bind (run row18909Orientation.signs 13 0xa198a8b68695986586ba85a9a8b68695a891a691a97171939853) = box18909_7_gram16_run0 :=
  box18909_7_gram16_run0_eq

def box18909_7_gram16 : Tree 12 := .close 13 0xa198a8b68695986586ba85a9a8b68695a891a691a97171939853
private theorem box18909_7_gram16_checked : box18909_7_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram16_run (by decide +kernel)

def box18909_7_gram14 : Tree 12 := .split 23 0xa195a971a195a971a195a971a195a971a195a971a195a971a1958143a9714380a195a97140518541a19561955491 3 9 (-118393259435043) box18909_7_gram15 box18909_7_gram16
private theorem box18909_7_gram14_checked : box18909_7_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram14_run box18909_7_gram14_left_eq box18909_7_gram14_right_eq box18909_7_gram15_checked box18909_7_gram16_checked

def box18909_7_gram12 : Tree 12 := .split 16 0x9276726386536532769163956152653285918541639061948143439190519831 5 9 (36899713811246) box18909_7_gram13 box18909_7_gram14
private theorem box18909_7_gram12_checked : box18909_7_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram12_run box18909_7_gram12_left_eq box18909_7_gram12_right_eq box18909_7_gram13_checked box18909_7_gram14_checked

private def box18909_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram11_right.bind (run row18909Orientation.signs 16 0x9651652121303210219661956194645392536152653263905491539143919051))).map Grid.toRows)
private def box18909_7_gram17_run0 : Option (Grid 12) := box18909_7_gram17_run0Rows.map Grid.ofRows
private theorem box18909_7_gram17_run0_eq : (box18909_7_gram11_right.bind (run row18909Orientation.signs 16 0x9651652121303210219661956194645392536152653263905491539143919051)) = box18909_7_gram17_run0 := by decide +kernel

private theorem box18909_7_gram17_run : box18909_7_gram11_right.bind (run row18909Orientation.signs 16 0x9651652121303210219661956194645392536152653263905491539143919051) = box18909_7_gram17_run0 :=
  box18909_7_gram17_run0_eq

def box18909_7_gram17 : Tree 12 := .close 16 0x9651652121303210219661956194645392536152653263905491539143919051
private theorem box18909_7_gram17_checked : box18909_7_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram17_run (by decide +kernel)

def box18909_7_gram11 : Tree 12 := .split 0 0x0 1 9 (43547130902337) box18909_7_gram12 box18909_7_gram17
private theorem box18909_7_gram11_checked : box18909_7_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram11_run box18909_7_gram11_left_eq box18909_7_gram11_right_eq box18909_7_gram12_checked box18909_7_gram17_checked

def box18909_7_gram7 : Tree 12 := .split 0 0x0 3 9 (-137842591027495) box18909_7_gram8 box18909_7_gram11
private theorem box18909_7_gram7_checked : box18909_7_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_7_gram7_run box18909_7_gram7_left_eq box18909_7_gram7_right_eq box18909_7_gram8_checked box18909_7_gram11_checked

def box18909_7_gram3 : Tree 12 := .split 2 0x54314391 5 9 (14557006785259) box18909_7_gram4 box18909_7_gram7
private theorem box18909_7_gram3_checked : box18909_7_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram3_run box18909_7_gram3_left_eq box18909_7_gram3_right_eq box18909_7_gram4_checked box18909_7_gram7_checked

private def box18909_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_7_gram2_right.bind (run row18909Orientation.signs 18 0x635464536543639265325491539143916390321092539153215390535391935190519531))).map Grid.toRows)
private def box18909_7_gram18_run0 : Option (Grid 12) := box18909_7_gram18_run0Rows.map Grid.ofRows
private theorem box18909_7_gram18_run0_eq : (box18909_7_gram2_right.bind (run row18909Orientation.signs 18 0x635464536543639265325491539143916390321092539153215390535391935190519531)) = box18909_7_gram18_run0 := by decide +kernel

private theorem box18909_7_gram18_run : box18909_7_gram2_right.bind (run row18909Orientation.signs 18 0x635464536543639265325491539143916390321092539153215390535391935190519531) = box18909_7_gram18_run0 :=
  box18909_7_gram18_run0_eq

def box18909_7_gram18 : Tree 12 := .close 18 0x635464536543639265325491539143916390321092539153215390535391935190519531
private theorem box18909_7_gram18_checked : box18909_7_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box18909_7_gram18_run (by decide +kernel)

def box18909_7_gram2 : Tree 12 := .split 3 0x639791539531 1 9 (65947660331895) box18909_7_gram3 box18909_7_gram18
theorem box18909_7_gram2_checked : box18909_7_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_7_gram2_run box18909_7_gram2_left_eq box18909_7_gram2_right_eq box18909_7_gram3_checked box18909_7_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
