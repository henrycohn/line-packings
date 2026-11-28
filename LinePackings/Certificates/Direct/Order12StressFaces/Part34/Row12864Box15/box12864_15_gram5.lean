module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12864Box15.Bounds

/-! # Gram checks for row 12864 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12864_15_gram5_run : box12864_15_gram4_left.bind (run row12864Orientation.signs 0 0x0) = box12864_15_gram4_left :=
  run_from_zero row12864Orientation.signs 0 box12864_15_gram4_left

private def box12864_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram4_left 0 0 4 6 (-74831993377562) false).map Grid.toRows)
private def box12864_15_gram5_left : Option (Grid 12) := box12864_15_gram5_leftRows.map Grid.ofRows
private theorem box12864_15_gram5_left_eq : splitChild? row12864Orientation.signs box12864_15_gram4_left 0 0 4 6 (-74831993377562) false = box12864_15_gram5_left := by decide +kernel

private def box12864_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram4_left 0 0 4 6 (-74831993377562) true).map Grid.toRows)
private def box12864_15_gram5_right : Option (Grid 12) := box12864_15_gram5_rightRows.map Grid.ofRows
private theorem box12864_15_gram5_right_eq : splitChild? row12864Orientation.signs box12864_15_gram4_left 0 0 4 6 (-74831993377562) true = box12864_15_gram5_right := by decide +kernel

private def box12864_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram5_left.bind (run row12864Orientation.signs 1 0x63b4))).map Grid.toRows)
private def box12864_15_gram6_run0 : Option (Grid 12) := box12864_15_gram6_run0Rows.map Grid.ofRows
private theorem box12864_15_gram6_run0_eq : (box12864_15_gram5_left.bind (run row12864Orientation.signs 1 0x63b4)) = box12864_15_gram6_run0 := by decide +kernel

private theorem box12864_15_gram6_run : box12864_15_gram5_left.bind (run row12864Orientation.signs 1 0x63b4) = box12864_15_gram6_run0 :=
  box12864_15_gram6_run0_eq

private def box12864_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram6_run0 0 0 5 6 (65845862757749) false).map Grid.toRows)
private def box12864_15_gram6_left : Option (Grid 12) := box12864_15_gram6_leftRows.map Grid.ofRows
private theorem box12864_15_gram6_left_eq : splitChild? row12864Orientation.signs box12864_15_gram6_run0 0 0 5 6 (65845862757749) false = box12864_15_gram6_left := by decide +kernel

private def box12864_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram6_run0 0 0 5 6 (65845862757749) true).map Grid.toRows)
private def box12864_15_gram6_right : Option (Grid 12) := box12864_15_gram6_rightRows.map Grid.ofRows
private theorem box12864_15_gram6_right_eq : splitChild? row12864Orientation.signs box12864_15_gram6_run0 0 0 5 6 (65845862757749) true = box12864_15_gram6_right := by decide +kernel

private def box12864_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram6_left.bind (run row12864Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12864_15_gram7_run0 : Option (Grid 12) := box12864_15_gram7_run0Rows.map Grid.ofRows
private theorem box12864_15_gram7_run0_eq : (box12864_15_gram6_left.bind (run row12864Orientation.signs 1 0xb652)) = box12864_15_gram7_run0 := by decide +kernel

private theorem box12864_15_gram7_run : box12864_15_gram6_left.bind (run row12864Orientation.signs 1 0xb652) = box12864_15_gram7_run0 :=
  box12864_15_gram7_run0_eq

def box12864_15_gram7 : Tree 12 := .close 1 0xb652
private theorem box12864_15_gram7_checked : box12864_15_gram7.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box12864_15_gram7_run (by decide +kernel)

private def box12864_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram6_right.bind (run row12864Orientation.signs 6 0x91a2b9879765b265a964a654))).map Grid.toRows)
private def box12864_15_gram8_run0 : Option (Grid 12) := box12864_15_gram8_run0Rows.map Grid.ofRows
private theorem box12864_15_gram8_run0_eq : (box12864_15_gram6_right.bind (run row12864Orientation.signs 6 0x91a2b9879765b265a964a654)) = box12864_15_gram8_run0 := by decide +kernel

private theorem box12864_15_gram8_run : box12864_15_gram6_right.bind (run row12864Orientation.signs 6 0x91a2b9879765b265a964a654) = box12864_15_gram8_run0 :=
  box12864_15_gram8_run0_eq

private def box12864_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram8_run0 0 0 4 6 (-97309804089542) false).map Grid.toRows)
private def box12864_15_gram8_left : Option (Grid 12) := box12864_15_gram8_leftRows.map Grid.ofRows
private theorem box12864_15_gram8_left_eq : splitChild? row12864Orientation.signs box12864_15_gram8_run0 0 0 4 6 (-97309804089542) false = box12864_15_gram8_left := by decide +kernel

private def box12864_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram8_run0 0 0 4 6 (-97309804089542) true).map Grid.toRows)
private def box12864_15_gram8_right : Option (Grid 12) := box12864_15_gram8_rightRows.map Grid.ofRows
private theorem box12864_15_gram8_right_eq : splitChild? row12864Orientation.signs box12864_15_gram8_run0 0 0 4 6 (-97309804089542) true = box12864_15_gram8_right := by decide +kernel

private def box12864_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram8_left.bind (run row12864Orientation.signs 25 0x312021b632b561b4b164b1a253622130321021b661b46194b164b1a291a22130321021a963b491a46194a964b3645364a654))).map Grid.toRows)
private def box12864_15_gram9_run0 : Option (Grid 12) := box12864_15_gram9_run0Rows.map Grid.ofRows
private theorem box12864_15_gram9_run0_eq : (box12864_15_gram8_left.bind (run row12864Orientation.signs 25 0x312021b632b561b4b164b1a253622130321021b661b46194b164b1a291a22130321021a963b491a46194a964b3645364a654)) = box12864_15_gram9_run0 := by decide +kernel

private theorem box12864_15_gram9_run : box12864_15_gram8_left.bind (run row12864Orientation.signs 25 0x312021b632b561b4b164b1a253622130321021b661b46194b164b1a291a22130321021a963b491a46194a964b3645364a654) = box12864_15_gram9_run0 :=
  box12864_15_gram9_run0_eq

def box12864_15_gram9 : Tree 12 := .close 25 0x312021b632b561b4b164b1a253622130321021b661b46194b164b1a291a22130321021a963b491a46194a964b3645364a654
private theorem box12864_15_gram9_checked : box12864_15_gram9.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box12864_15_gram9_run (by decide +kernel)

private def box12864_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram8_right.bind (run row12864Orientation.signs 3 0x91a2a964a654))).map Grid.toRows)
private def box12864_15_gram10_run0 : Option (Grid 12) := box12864_15_gram10_run0Rows.map Grid.ofRows
private theorem box12864_15_gram10_run0_eq : (box12864_15_gram8_right.bind (run row12864Orientation.signs 3 0x91a2a964a654)) = box12864_15_gram10_run0 := by decide +kernel

private theorem box12864_15_gram10_run : box12864_15_gram8_right.bind (run row12864Orientation.signs 3 0x91a2a964a654) = box12864_15_gram10_run0 :=
  box12864_15_gram10_run0_eq

private def box12864_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram10_run0 0 0 5 6 (83830608159823) false).map Grid.toRows)
private def box12864_15_gram10_left : Option (Grid 12) := box12864_15_gram10_leftRows.map Grid.ofRows
private theorem box12864_15_gram10_left_eq : splitChild? row12864Orientation.signs box12864_15_gram10_run0 0 0 5 6 (83830608159823) false = box12864_15_gram10_left := by decide +kernel

private def box12864_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram10_run0 0 0 5 6 (83830608159823) true).map Grid.toRows)
private def box12864_15_gram10_right : Option (Grid 12) := box12864_15_gram10_rightRows.map Grid.ofRows
private theorem box12864_15_gram10_right_eq : splitChild? row12864Orientation.signs box12864_15_gram10_run0 0 0 5 6 (83830608159823) true = box12864_15_gram10_right := by decide +kernel

private def box12864_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram10_left.bind (run row12864Orientation.signs 2 0xb465b265))).map Grid.toRows)
private def box12864_15_gram11_run0 : Option (Grid 12) := box12864_15_gram11_run0Rows.map Grid.ofRows
private theorem box12864_15_gram11_run0_eq : (box12864_15_gram10_left.bind (run row12864Orientation.signs 2 0xb465b265)) = box12864_15_gram11_run0 := by decide +kernel

private theorem box12864_15_gram11_run : box12864_15_gram10_left.bind (run row12864Orientation.signs 2 0xb465b265) = box12864_15_gram11_run0 :=
  box12864_15_gram11_run0_eq

private def box12864_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram11_run0 0 0 4 6 (-86070898733552) false).map Grid.toRows)
private def box12864_15_gram11_left : Option (Grid 12) := box12864_15_gram11_leftRows.map Grid.ofRows
private theorem box12864_15_gram11_left_eq : splitChild? row12864Orientation.signs box12864_15_gram11_run0 0 0 4 6 (-86070898733552) false = box12864_15_gram11_left := by decide +kernel

private def box12864_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram11_run0 0 0 4 6 (-86070898733552) true).map Grid.toRows)
private def box12864_15_gram11_right : Option (Grid 12) := box12864_15_gram11_rightRows.map Grid.ofRows
private theorem box12864_15_gram11_right_eq : splitChild? row12864Orientation.signs box12864_15_gram11_run0 0 0 4 6 (-86070898733552) true = box12864_15_gram11_right := by decide +kernel

private def box12864_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram11_left.bind (run row12864Orientation.signs 32 0x51a775b67564a164a65474b371b3b783b18351636543814343b2b362536263526152514243212130321021b6426563b461b46194b1645164b1a291a253622130321021a992b642b6a295b965b4656194b964a9649564b3645364a654))).map Grid.toRows)
private def box12864_15_gram12_run0 : Option (Grid 12) := box12864_15_gram12_run0Rows.map Grid.ofRows
private theorem box12864_15_gram12_run0_eq : (box12864_15_gram11_left.bind (run row12864Orientation.signs 32 0x51a775b67564a164a65474b371b3b783b18351636543814343b2b362536263526152514243212130321021b6426563b461b46194b1645164b1a291a253622130321021a992b642b6a295b965b4656194b964a9649564b3645364a654)) = box12864_15_gram12_run0 := by decide +kernel

private def box12864_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram12_run0.bind (run row12864Orientation.signs 14 0x51a775b67564a164a65474b371b3b783b18351636543814343b2b362))).map Grid.toRows)
private def box12864_15_gram12_run32 : Option (Grid 12) := box12864_15_gram12_run32Rows.map Grid.ofRows
private theorem box12864_15_gram12_run32_eq : (box12864_15_gram12_run0.bind (run row12864Orientation.signs 14 0x51a775b67564a164a65474b371b3b783b18351636543814343b2b362)) = box12864_15_gram12_run32 := by decide +kernel

private theorem box12864_15_gram12_run : box12864_15_gram11_left.bind (run row12864Orientation.signs 46 0x51a775b67564a164a65474b371b3b783b18351636543814343b2b362536263526152514243212130321021b6426563b461b46194b1645164b1a291a253622130321021a992b642b6a295b965b4656194b964a9649564b3645364a654) = box12864_15_gram12_run32 :=
  run_from_eq row12864Orientation.signs 32 14 0x51a775b67564a164a65474b371b3b783b18351636543814343b2b362536263526152514243212130321021b6426563b461b46194b1645164b1a291a253622130321021a992b642b6a295b965b4656194b964a9649564b3645364a654 box12864_15_gram12_run0_eq (box12864_15_gram12_run32_eq)

def box12864_15_gram12 : Tree 12 := .close 46 0x51a775b67564a164a65474b371b3b783b18351636543814343b2b362536263526152514243212130321021b6426563b461b46194b1645164b1a291a253622130321021a992b642b6a295b965b4656194b964a9649564b3645364a654
private theorem box12864_15_gram12_checked : box12864_15_gram12.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box12864_15_gram12_run (by decide +kernel)

private def box12864_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram11_right.bind (run row12864Orientation.signs 32 0x70537092509253626352703275a172a172619041321090b821b697a6a16491645362b16251626152b04290414031432140212130321021b6b16451642130321061a792b621b642656194b964b164a16491a261a792b642b6b4656194b96495645364a654))).map Grid.toRows)
private def box12864_15_gram13_run0 : Option (Grid 12) := box12864_15_gram13_run0Rows.map Grid.ofRows
private theorem box12864_15_gram13_run0_eq : (box12864_15_gram11_right.bind (run row12864Orientation.signs 32 0x70537092509253626352703275a172a172619041321090b821b697a6a16491645362b16251626152b04290414031432140212130321021b6b16451642130321061a792b621b642656194b964b164a16491a261a792b642b6b4656194b96495645364a654)) = box12864_15_gram13_run0 := by decide +kernel

private def box12864_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram13_run0.bind (run row12864Orientation.signs 18 0x70537092509253626352703275a172a172619041321090b821b697a6a16491645362b162))).map Grid.toRows)
private def box12864_15_gram13_run32 : Option (Grid 12) := box12864_15_gram13_run32Rows.map Grid.ofRows
private theorem box12864_15_gram13_run32_eq : (box12864_15_gram13_run0.bind (run row12864Orientation.signs 18 0x70537092509253626352703275a172a172619041321090b821b697a6a16491645362b162)) = box12864_15_gram13_run32 := by decide +kernel

private theorem box12864_15_gram13_run : box12864_15_gram11_right.bind (run row12864Orientation.signs 50 0x70537092509253626352703275a172a172619041321090b821b697a6a16491645362b16251626152b04290414031432140212130321021b6b16451642130321061a792b621b642656194b964b164a16491a261a792b642b6b4656194b96495645364a654) = box12864_15_gram13_run32 :=
  run_from_eq row12864Orientation.signs 32 18 0x70537092509253626352703275a172a172619041321090b821b697a6a16491645362b16251626152b04290414031432140212130321021b6b16451642130321061a792b621b642656194b964b164a16491a261a792b642b6b4656194b96495645364a654 box12864_15_gram13_run0_eq (box12864_15_gram13_run32_eq)

def box12864_15_gram13 : Tree 12 := .close 50 0x70537092509253626352703275a172a172619041321090b821b697a6a16491645362b16251626152b04290414031432140212130321021b6b16451642130321061a792b621b642656194b964b164a16491a261a792b642b6b4656194b96495645364a654
private theorem box12864_15_gram13_checked : box12864_15_gram13.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box12864_15_gram13_run (by decide +kernel)

def box12864_15_gram11 : Tree 12 := .split 2 0xb465b265 4 6 (-86070898733552) box12864_15_gram12 box12864_15_gram13
private theorem box12864_15_gram11_checked : box12864_15_gram11.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box12864_15_gram11_run box12864_15_gram11_left_eq box12864_15_gram11_right_eq box12864_15_gram12_checked box12864_15_gram13_checked

private def box12864_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram10_right.bind (run row12864Orientation.signs 4 0x6194b9879765b265))).map Grid.toRows)
private def box12864_15_gram14_run0 : Option (Grid 12) := box12864_15_gram14_run0Rows.map Grid.ofRows
private theorem box12864_15_gram14_run0_eq : (box12864_15_gram10_right.bind (run row12864Orientation.signs 4 0x6194b9879765b265)) = box12864_15_gram14_run0 := by decide +kernel

private theorem box12864_15_gram14_run : box12864_15_gram10_right.bind (run row12864Orientation.signs 4 0x6194b9879765b265) = box12864_15_gram14_run0 :=
  box12864_15_gram14_run0_eq

private def box12864_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram14_run0 0 0 4 6 (-86070898733552) false).map Grid.toRows)
private def box12864_15_gram14_left : Option (Grid 12) := box12864_15_gram14_leftRows.map Grid.ofRows
private theorem box12864_15_gram14_left_eq : splitChild? row12864Orientation.signs box12864_15_gram14_run0 0 0 4 6 (-86070898733552) false = box12864_15_gram14_left := by decide +kernel

private def box12864_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram14_run0 0 0 4 6 (-86070898733552) true).map Grid.toRows)
private def box12864_15_gram14_right : Option (Grid 12) := box12864_15_gram14_rightRows.map Grid.ofRows
private theorem box12864_15_gram14_right_eq : splitChild? row12864Orientation.signs box12864_15_gram14_run0 0 0 4 6 (-86070898733552) true = box12864_15_gram14_right := by decide +kernel

private def box12864_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram14_left.bind (run row12864Orientation.signs 9 0x53626352321021a992b6b964a9645364a654))).map Grid.toRows)
private def box12864_15_gram15_run0 : Option (Grid 12) := box12864_15_gram15_run0Rows.map Grid.ofRows
private theorem box12864_15_gram15_run0_eq : (box12864_15_gram14_left.bind (run row12864Orientation.signs 9 0x53626352321021a992b6b964a9645364a654)) = box12864_15_gram15_run0 := by decide +kernel

private theorem box12864_15_gram15_run : box12864_15_gram14_left.bind (run row12864Orientation.signs 9 0x53626352321021a992b6b964a9645364a654) = box12864_15_gram15_run0 :=
  box12864_15_gram15_run0_eq

def box12864_15_gram15 : Tree 12 := .close 9 0x53626352321021a992b6b964a9645364a654
private theorem box12864_15_gram15_checked : box12864_15_gram15.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box12864_15_gram15_run (by decide +kernel)

private def box12864_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram14_right.bind (run row12864Orientation.signs 31 0x72b172612130321021a992b6b796a2953265b964b1646354b1a261a2536261522130321021a992b6a295b965b46592656194b964a964956453645164a654))).map Grid.toRows)
private def box12864_15_gram16_run0 : Option (Grid 12) := box12864_15_gram16_run0Rows.map Grid.ofRows
private theorem box12864_15_gram16_run0_eq : (box12864_15_gram14_right.bind (run row12864Orientation.signs 31 0x72b172612130321021a992b6b796a2953265b964b1646354b1a261a2536261522130321021a992b6a295b965b46592656194b964a964956453645164a654)) = box12864_15_gram16_run0 := by decide +kernel

private theorem box12864_15_gram16_run : box12864_15_gram14_right.bind (run row12864Orientation.signs 31 0x72b172612130321021a992b6b796a2953265b964b1646354b1a261a2536261522130321021a992b6a295b965b46592656194b964a964956453645164a654) = box12864_15_gram16_run0 :=
  box12864_15_gram16_run0_eq

def box12864_15_gram16 : Tree 12 := .close 31 0x72b172612130321021a992b6b796a2953265b964b1646354b1a261a2536261522130321021a992b6a295b965b46592656194b964a964956453645164a654
private theorem box12864_15_gram16_checked : box12864_15_gram16.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box12864_15_gram16_run (by decide +kernel)

def box12864_15_gram14 : Tree 12 := .split 4 0x6194b9879765b265 4 6 (-86070898733552) box12864_15_gram15 box12864_15_gram16
private theorem box12864_15_gram14_checked : box12864_15_gram14.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box12864_15_gram14_run box12864_15_gram14_left_eq box12864_15_gram14_right_eq box12864_15_gram15_checked box12864_15_gram16_checked

def box12864_15_gram10 : Tree 12 := .split 3 0x91a2a964a654 5 6 (83830608159823) box12864_15_gram11 box12864_15_gram14
private theorem box12864_15_gram10_checked : box12864_15_gram10.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box12864_15_gram10_run box12864_15_gram10_left_eq box12864_15_gram10_right_eq box12864_15_gram11_checked box12864_15_gram14_checked

def box12864_15_gram8 : Tree 12 := .split 6 0x91a2b9879765b265a964a654 4 6 (-97309804089542) box12864_15_gram9 box12864_15_gram10
private theorem box12864_15_gram8_checked : box12864_15_gram8.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box12864_15_gram8_run box12864_15_gram8_left_eq box12864_15_gram8_right_eq box12864_15_gram9_checked box12864_15_gram10_checked

def box12864_15_gram6 : Tree 12 := .split 1 0x63b4 5 6 (65845862757749) box12864_15_gram7 box12864_15_gram8
private theorem box12864_15_gram6_checked : box12864_15_gram6.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box12864_15_gram6_run box12864_15_gram6_left_eq box12864_15_gram6_right_eq box12864_15_gram7_checked box12864_15_gram8_checked

private theorem box12864_15_gram17_run : box12864_15_gram5_right.bind (run row12864Orientation.signs 0 0x0) = box12864_15_gram5_right :=
  run_from_zero row12864Orientation.signs 0 box12864_15_gram5_right

private def box12864_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram5_right 0 0 5 6 (65845862757749) false).map Grid.toRows)
private def box12864_15_gram17_left : Option (Grid 12) := box12864_15_gram17_leftRows.map Grid.ofRows
private theorem box12864_15_gram17_left_eq : splitChild? row12864Orientation.signs box12864_15_gram5_right 0 0 5 6 (65845862757749) false = box12864_15_gram17_left := by decide +kernel

private def box12864_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram5_right 0 0 5 6 (65845862757749) true).map Grid.toRows)
private def box12864_15_gram17_right : Option (Grid 12) := box12864_15_gram17_rightRows.map Grid.ofRows
private theorem box12864_15_gram17_right_eq : splitChild? row12864Orientation.signs box12864_15_gram5_right 0 0 5 6 (65845862757749) true = box12864_15_gram17_right := by decide +kernel

private def box12864_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram17_left.bind (run row12864Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12864_15_gram18_run0 : Option (Grid 12) := box12864_15_gram18_run0Rows.map Grid.ofRows
private theorem box12864_15_gram18_run0_eq : (box12864_15_gram17_left.bind (run row12864Orientation.signs 1 0xb652)) = box12864_15_gram18_run0 := by decide +kernel

private theorem box12864_15_gram18_run : box12864_15_gram17_left.bind (run row12864Orientation.signs 1 0xb652) = box12864_15_gram18_run0 :=
  box12864_15_gram18_run0_eq

def box12864_15_gram18 : Tree 12 := .close 1 0xb652
private theorem box12864_15_gram18_checked : box12864_15_gram18.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box12864_15_gram18_run (by decide +kernel)

private def box12864_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram17_right.bind (run row12864Orientation.signs 3 0xb1a28695b265))).map Grid.toRows)
private def box12864_15_gram19_run0 : Option (Grid 12) := box12864_15_gram19_run0Rows.map Grid.ofRows
private theorem box12864_15_gram19_run0_eq : (box12864_15_gram17_right.bind (run row12864Orientation.signs 3 0xb1a28695b265)) = box12864_15_gram19_run0 := by decide +kernel

private theorem box12864_15_gram19_run : box12864_15_gram17_right.bind (run row12864Orientation.signs 3 0xb1a28695b265) = box12864_15_gram19_run0 :=
  box12864_15_gram19_run0_eq

private def box12864_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram19_run0 0 0 4 6 (-52354182665582) false).map Grid.toRows)
private def box12864_15_gram19_left : Option (Grid 12) := box12864_15_gram19_leftRows.map Grid.ofRows
private theorem box12864_15_gram19_left_eq : splitChild? row12864Orientation.signs box12864_15_gram19_run0 0 0 4 6 (-52354182665582) false = box12864_15_gram19_left := by decide +kernel

private def box12864_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram19_run0 0 0 4 6 (-52354182665582) true).map Grid.toRows)
private def box12864_15_gram19_right : Option (Grid 12) := box12864_15_gram19_rightRows.map Grid.ofRows
private theorem box12864_15_gram19_right_eq : splitChild? row12864Orientation.signs box12864_15_gram19_run0 0 0 4 6 (-52354182665582) true = box12864_15_gram19_right := by decide +kernel

private def box12864_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram19_left.bind (run row12864Orientation.signs 1 0x61b4))).map Grid.toRows)
private def box12864_15_gram20_run0 : Option (Grid 12) := box12864_15_gram20_run0Rows.map Grid.ofRows
private theorem box12864_15_gram20_run0_eq : (box12864_15_gram19_left.bind (run row12864Orientation.signs 1 0x61b4)) = box12864_15_gram20_run0 := by decide +kernel

private theorem box12864_15_gram20_run : box12864_15_gram19_left.bind (run row12864Orientation.signs 1 0x61b4) = box12864_15_gram20_run0 :=
  box12864_15_gram20_run0_eq

private def box12864_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram20_run0 0 0 5 6 (83830608159823) false).map Grid.toRows)
private def box12864_15_gram20_left : Option (Grid 12) := box12864_15_gram20_leftRows.map Grid.ofRows
private theorem box12864_15_gram20_left_eq : splitChild? row12864Orientation.signs box12864_15_gram20_run0 0 0 5 6 (83830608159823) false = box12864_15_gram20_left := by decide +kernel

private def box12864_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram20_run0 0 0 5 6 (83830608159823) true).map Grid.toRows)
private def box12864_15_gram20_right : Option (Grid 12) := box12864_15_gram20_rightRows.map Grid.ofRows
private theorem box12864_15_gram20_right_eq : splitChild? row12864Orientation.signs box12864_15_gram20_run0 0 0 5 6 (83830608159823) true = box12864_15_gram20_right := by decide +kernel

private def box12864_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram20_left.bind (run row12864Orientation.signs 32 0x6194403143203241403121304320ba7591a275a132414031213043205164514232414031213043206194a25491a23241403143204265403161a742b6b465b265a964a654))).map Grid.toRows)
private def box12864_15_gram21_run0 : Option (Grid 12) := box12864_15_gram21_run0Rows.map Grid.ofRows
private theorem box12864_15_gram21_run0_eq : (box12864_15_gram20_left.bind (run row12864Orientation.signs 32 0x6194403143203241403121304320ba7591a275a132414031213043205164514232414031213043206194a25491a23241403143204265403161a742b6b465b265a964a654)) = box12864_15_gram21_run0 := by decide +kernel

private def box12864_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram21_run0.bind (run row12864Orientation.signs 2 0x61944031))).map Grid.toRows)
private def box12864_15_gram21_run32 : Option (Grid 12) := box12864_15_gram21_run32Rows.map Grid.ofRows
private theorem box12864_15_gram21_run32_eq : (box12864_15_gram21_run0.bind (run row12864Orientation.signs 2 0x61944031)) = box12864_15_gram21_run32 := by decide +kernel

private theorem box12864_15_gram21_run : box12864_15_gram20_left.bind (run row12864Orientation.signs 34 0x6194403143203241403121304320ba7591a275a132414031213043205164514232414031213043206194a25491a23241403143204265403161a742b6b465b265a964a654) = box12864_15_gram21_run32 :=
  run_from_eq row12864Orientation.signs 32 2 0x6194403143203241403121304320ba7591a275a132414031213043205164514232414031213043206194a25491a23241403143204265403161a742b6b465b265a964a654 box12864_15_gram21_run0_eq (box12864_15_gram21_run32_eq)

private def box12864_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram21_run32 0 0 4 6 (-63593088021572) false).map Grid.toRows)
private def box12864_15_gram21_left : Option (Grid 12) := box12864_15_gram21_leftRows.map Grid.ofRows
private theorem box12864_15_gram21_left_eq : splitChild? row12864Orientation.signs box12864_15_gram21_run32 0 0 4 6 (-63593088021572) false = box12864_15_gram21_left := by decide +kernel

private def box12864_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram21_run32 0 0 4 6 (-63593088021572) true).map Grid.toRows)
private def box12864_15_gram21_right : Option (Grid 12) := box12864_15_gram21_rightRows.map Grid.ofRows
private theorem box12864_15_gram21_right_eq : splitChild? row12864Orientation.signs box12864_15_gram21_run32 0 0 4 6 (-63593088021572) true = box12864_15_gram21_right := by decide +kernel

private def box12864_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram21_left.bind (run row12864Orientation.signs 32 0x43b23210b39821b6b96595a4a964b18381a2a892b342a67193418231432121303210a8b761a782b681b621b6b164a1649164a6712130321086b961a72165a1946194b96491645164a25491a2214061a792b6b965b4654265b9a46194a9649564b364a164a65491a240314021214021304320))).map Grid.toRows)
private def box12864_15_gram22_run0 : Option (Grid 12) := box12864_15_gram22_run0Rows.map Grid.ofRows
private theorem box12864_15_gram22_run0_eq : (box12864_15_gram21_left.bind (run row12864Orientation.signs 32 0x43b23210b39821b6b96595a4a964b18381a2a892b342a67193418231432121303210a8b761a782b681b621b6b164a1649164a6712130321086b961a72165a1946194b96491645164a25491a2214061a792b6b965b4654265b9a46194a9649564b364a164a65491a240314021214021304320)) = box12864_15_gram22_run0 := by decide +kernel

private def box12864_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram22_run0.bind (run row12864Orientation.signs 25 0x43b23210b39821b6b96595a4a964b18381a2a892b342a67193418231432121303210a8b761a782b681b621b6b164a1649164))).map Grid.toRows)
private def box12864_15_gram22_run32 : Option (Grid 12) := box12864_15_gram22_run32Rows.map Grid.ofRows
private theorem box12864_15_gram22_run32_eq : (box12864_15_gram22_run0.bind (run row12864Orientation.signs 25 0x43b23210b39821b6b96595a4a964b18381a2a892b342a67193418231432121303210a8b761a782b681b621b6b164a1649164)) = box12864_15_gram22_run32 := by decide +kernel

private theorem box12864_15_gram22_run : box12864_15_gram21_left.bind (run row12864Orientation.signs 57 0x43b23210b39821b6b96595a4a964b18381a2a892b342a67193418231432121303210a8b761a782b681b621b6b164a1649164a6712130321086b961a72165a1946194b96491645164a25491a2214061a792b6b965b4654265b9a46194a9649564b364a164a65491a240314021214021304320) = box12864_15_gram22_run32 :=
  run_from_eq row12864Orientation.signs 32 25 0x43b23210b39821b6b96595a4a964b18381a2a892b342a67193418231432121303210a8b761a782b681b621b6b164a1649164a6712130321086b961a72165a1946194b96491645164a25491a2214061a792b6b965b4654265b9a46194a9649564b364a164a65491a240314021214021304320 box12864_15_gram22_run0_eq (box12864_15_gram22_run32_eq)

def box12864_15_gram22 : Tree 12 := .close 57 0x43b23210b39821b6b96595a4a964b18381a2a892b342a67193418231432121303210a8b761a782b681b621b6b164a1649164a6712130321086b961a72165a1946194b96491645164a25491a2214061a792b6b965b4654265b9a46194a9649564b364a164a65491a240314021214021304320
private theorem box12864_15_gram22_checked : box12864_15_gram22.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box12864_15_gram22_run (by decide +kernel)

private def box12864_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram21_right.bind (run row12864Orientation.signs 32 0x8573875375a187b085b071305310b09885b670959075b96570b495a4a194a964b764976451645092b06275a1a6717461905190b861a792b674a6916595a4a194b964a964516460436392b062a67190513241904140312130432061a792b6b9659165b9a4a1946194b96451649154604350423241403140212140432063a761a7b465426595a46194ba64a96453645164a65491a24031a321214021304320))).map Grid.toRows)
private def box12864_15_gram23_run0 : Option (Grid 12) := box12864_15_gram23_run0Rows.map Grid.ofRows
private theorem box12864_15_gram23_run0_eq : (box12864_15_gram21_right.bind (run row12864Orientation.signs 32 0x8573875375a187b085b071305310b09885b670959075b96570b495a4a194a964b764976451645092b06275a1a6717461905190b861a792b674a6916595a4a194b964a964516460436392b062a67190513241904140312130432061a792b6b9659165b9a4a1946194b96451649154604350423241403140212140432063a761a7b465426595a46194ba64a96453645164a65491a24031a321214021304320)) = box12864_15_gram23_run0 := by decide +kernel

private def box12864_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram23_run0.bind (run row12864Orientation.signs 32 0x8573875375a187b085b071305310b09885b670959075b96570b495a4a194a964b764976451645092b06275a1a6717461905190b861a792b674a6916595a4a194b964a964516460436392b062a67190513241904140312130432061a792b6))).map Grid.toRows)
private def box12864_15_gram23_run32 : Option (Grid 12) := box12864_15_gram23_run32Rows.map Grid.ofRows
private theorem box12864_15_gram23_run32_eq : (box12864_15_gram23_run0.bind (run row12864Orientation.signs 32 0x8573875375a187b085b071305310b09885b670959075b96570b495a4a194a964b764976451645092b06275a1a6717461905190b861a792b674a6916595a4a194b964a964516460436392b062a67190513241904140312130432061a792b6)) = box12864_15_gram23_run32 := by decide +kernel

private def box12864_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram23_run32.bind (run row12864Orientation.signs 15 0x8573875375a187b085b071305310b09885b670959075b96570b495a4a194))).map Grid.toRows)
private def box12864_15_gram23_run64 : Option (Grid 12) := box12864_15_gram23_run64Rows.map Grid.ofRows
private theorem box12864_15_gram23_run64_eq : (box12864_15_gram23_run32.bind (run row12864Orientation.signs 15 0x8573875375a187b085b071305310b09885b670959075b96570b495a4a194)) = box12864_15_gram23_run64 := by decide +kernel

private theorem box12864_15_gram23_run : box12864_15_gram21_right.bind (run row12864Orientation.signs 79 0x8573875375a187b085b071305310b09885b670959075b96570b495a4a194a964b764976451645092b06275a1a6717461905190b861a792b674a6916595a4a194b964a964516460436392b062a67190513241904140312130432061a792b6b9659165b9a4a1946194b96451649154604350423241403140212140432063a761a7b465426595a46194ba64a96453645164a65491a24031a321214021304320) = box12864_15_gram23_run64 :=
  run_from_eq row12864Orientation.signs 32 47 0x8573875375a187b085b071305310b09885b670959075b96570b495a4a194a964b764976451645092b06275a1a6717461905190b861a792b674a6916595a4a194b964a964516460436392b062a67190513241904140312130432061a792b6b9659165b9a4a1946194b96451649154604350423241403140212140432063a761a7b465426595a46194ba64a96453645164a65491a24031a321214021304320 box12864_15_gram23_run0_eq (run_from_eq row12864Orientation.signs 32 15 0x8573875375a187b085b071305310b09885b670959075b96570b495a4a194a964b764976451645092b06275a1a6717461905190b861a792b674a6916595a4a194b964a964516460436392b062a67190513241904140312130432061a792b6 box12864_15_gram23_run32_eq (box12864_15_gram23_run64_eq))

def box12864_15_gram23 : Tree 12 := .close 79 0x8573875375a187b085b071305310b09885b670959075b96570b495a4a194a964b764976451645092b06275a1a6717461905190b861a792b674a6916595a4a194b964a964516460436392b062a67190513241904140312130432061a792b6b9659165b9a4a1946194b96451649154604350423241403140212140432063a761a7b465426595a46194ba64a96453645164a65491a24031a321214021304320
private theorem box12864_15_gram23_checked : box12864_15_gram23.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box12864_15_gram23_run (by decide +kernel)

def box12864_15_gram21 : Tree 12 := .split 34 0x6194403143203241403121304320ba7591a275a132414031213043205164514232414031213043206194a25491a23241403143204265403161a742b6b465b265a964a654 4 6 (-63593088021572) box12864_15_gram22 box12864_15_gram23
private theorem box12864_15_gram21_checked : box12864_15_gram21.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box12864_15_gram21_run box12864_15_gram21_left_eq box12864_15_gram21_right_eq box12864_15_gram22_checked box12864_15_gram23_checked

private def box12864_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram20_right.bind (run row12864Orientation.signs 32 0x506221305164604332414031213043206395619491a2536232414031213043206395536232414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320426563b4403143b7b98742b69765b4657465b265a964a654))).map Grid.toRows)
private def box12864_15_gram24_run0 : Option (Grid 12) := box12864_15_gram24_run0Rows.map Grid.ofRows
private theorem box12864_15_gram24_run0_eq : (box12864_15_gram20_right.bind (run row12864Orientation.signs 32 0x506221305164604332414031213043206395619491a2536232414031213043206395536232414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320426563b4403143b7b98742b69765b4657465b265a964a654)) = box12864_15_gram24_run0 := by decide +kernel

private def box12864_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram24_run0.bind (run row12864Orientation.signs 21 0x506221305164604332414031213043206395619491a25362324140312130432063955362324140312130))).map Grid.toRows)
private def box12864_15_gram24_run32 : Option (Grid 12) := box12864_15_gram24_run32Rows.map Grid.ofRows
private theorem box12864_15_gram24_run32_eq : (box12864_15_gram24_run0.bind (run row12864Orientation.signs 21 0x506221305164604332414031213043206395619491a25362324140312130432063955362324140312130)) = box12864_15_gram24_run32 := by decide +kernel

private theorem box12864_15_gram24_run : box12864_15_gram20_right.bind (run row12864Orientation.signs 53 0x506221305164604332414031213043206395619491a2536232414031213043206395536232414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320426563b4403143b7b98742b69765b4657465b265a964a654) = box12864_15_gram24_run32 :=
  run_from_eq row12864Orientation.signs 32 21 0x506221305164604332414031213043206395619491a2536232414031213043206395536232414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320426563b4403143b7b98742b69765b4657465b265a964a654 box12864_15_gram24_run0_eq (box12864_15_gram24_run32_eq)

private def box12864_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram24_run32 0 0 4 6 (-63593088021572) false).map Grid.toRows)
private def box12864_15_gram24_left : Option (Grid 12) := box12864_15_gram24_leftRows.map Grid.ofRows
private theorem box12864_15_gram24_left_eq : splitChild? row12864Orientation.signs box12864_15_gram24_run32 0 0 4 6 (-63593088021572) false = box12864_15_gram24_left := by decide +kernel

private def box12864_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram24_run32 0 0 4 6 (-63593088021572) true).map Grid.toRows)
private def box12864_15_gram24_right : Option (Grid 12) := box12864_15_gram24_rightRows.map Grid.ofRows
private theorem box12864_15_gram24_right_eq : splitChild? row12864Orientation.signs box12864_15_gram24_run32 0 0 4 6 (-63593088021572) true = box12864_15_gram24_right := by decide +kernel

private def box12864_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram24_left.bind (run row12864Orientation.signs 32 0xb165b183817361735173756387536543b3625362635275a143212130321085b62165516461526194516491a26152514221a992b642656194b964a964b36453645164a654))).map Grid.toRows)
private def box12864_15_gram25_run0 : Option (Grid 12) := box12864_15_gram25_run0Rows.map Grid.ofRows
private theorem box12864_15_gram25_run0_eq : (box12864_15_gram24_left.bind (run row12864Orientation.signs 32 0xb165b183817361735173756387536543b3625362635275a143212130321085b62165516461526194516491a26152514221a992b642656194b964a964b36453645164a654)) = box12864_15_gram25_run0 := by decide +kernel

private def box12864_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram25_run0.bind (run row12864Orientation.signs 2 0xb165b183))).map Grid.toRows)
private def box12864_15_gram25_run32 : Option (Grid 12) := box12864_15_gram25_run32Rows.map Grid.ofRows
private theorem box12864_15_gram25_run32_eq : (box12864_15_gram25_run0.bind (run row12864Orientation.signs 2 0xb165b183)) = box12864_15_gram25_run32 := by decide +kernel

private theorem box12864_15_gram25_run : box12864_15_gram24_left.bind (run row12864Orientation.signs 34 0xb165b183817361735173756387536543b3625362635275a143212130321085b62165516461526194516491a26152514221a992b642656194b964a964b36453645164a654) = box12864_15_gram25_run32 :=
  run_from_eq row12864Orientation.signs 32 2 0xb165b183817361735173756387536543b3625362635275a143212130321085b62165516461526194516491a26152514221a992b642656194b964a964b36453645164a654 box12864_15_gram25_run0_eq (box12864_15_gram25_run32_eq)

def box12864_15_gram25 : Tree 12 := .close 34 0xb165b183817361735173756387536543b3625362635275a143212130321085b62165516461526194516491a26152514221a992b642656194b964a964b36453645164a654
private theorem box12864_15_gram25_checked : box12864_15_gram25.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box12864_15_gram25_run (by decide +kernel)

private def box12864_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram24_right.bind (run row12864Orientation.signs 32 0x605350925362635290526052321090b8216551645073706360435362b062506263526152605275a19031403121304320321063952165a1645164507360435362615275a1905132412130432092b6639570b46194b964a1645164b04391a25362b0626152324190414031402121402130432074a6b7966395b46542656194b964a9649564b36453645164a654604391a25362615232415120))).map Grid.toRows)
private def box12864_15_gram26_run0 : Option (Grid 12) := box12864_15_gram26_run0Rows.map Grid.ofRows
private theorem box12864_15_gram26_run0_eq : (box12864_15_gram24_right.bind (run row12864Orientation.signs 32 0x605350925362635290526052321090b8216551645073706360435362b062506263526152605275a19031403121304320321063952165a1645164507360435362615275a1905132412130432092b6639570b46194b964a1645164b04391a25362b0626152324190414031402121402130432074a6b7966395b46542656194b964a9649564b36453645164a654604391a25362615232415120)) = box12864_15_gram26_run0 := by decide +kernel

private def box12864_15_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram26_run0.bind (run row12864Orientation.signs 32 0x605350925362635290526052321090b8216551645073706360435362b062506263526152605275a19031403121304320321063952165a1645164507360435362615275a1905132412130432092b6639570b46194b964a164))).map Grid.toRows)
private def box12864_15_gram26_run32 : Option (Grid 12) := box12864_15_gram26_run32Rows.map Grid.ofRows
private theorem box12864_15_gram26_run32_eq : (box12864_15_gram26_run0.bind (run row12864Orientation.signs 32 0x605350925362635290526052321090b8216551645073706360435362b062506263526152605275a19031403121304320321063952165a1645164507360435362615275a1905132412130432092b6639570b46194b964a164)) = box12864_15_gram26_run32 := by decide +kernel

private def box12864_15_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram26_run32.bind (run row12864Orientation.signs 12 0x605350925362635290526052321090b82165516450737063))).map Grid.toRows)
private def box12864_15_gram26_run64 : Option (Grid 12) := box12864_15_gram26_run64Rows.map Grid.ofRows
private theorem box12864_15_gram26_run64_eq : (box12864_15_gram26_run32.bind (run row12864Orientation.signs 12 0x605350925362635290526052321090b82165516450737063)) = box12864_15_gram26_run64 := by decide +kernel

private theorem box12864_15_gram26_run : box12864_15_gram24_right.bind (run row12864Orientation.signs 76 0x605350925362635290526052321090b8216551645073706360435362b062506263526152605275a19031403121304320321063952165a1645164507360435362615275a1905132412130432092b6639570b46194b964a1645164b04391a25362b0626152324190414031402121402130432074a6b7966395b46542656194b964a9649564b36453645164a654604391a25362615232415120) = box12864_15_gram26_run64 :=
  run_from_eq row12864Orientation.signs 32 44 0x605350925362635290526052321090b8216551645073706360435362b062506263526152605275a19031403121304320321063952165a1645164507360435362615275a1905132412130432092b6639570b46194b964a1645164b04391a25362b0626152324190414031402121402130432074a6b7966395b46542656194b964a9649564b36453645164a654604391a25362615232415120 box12864_15_gram26_run0_eq (run_from_eq row12864Orientation.signs 32 12 0x605350925362635290526052321090b8216551645073706360435362b062506263526152605275a19031403121304320321063952165a1645164507360435362615275a1905132412130432092b6639570b46194b964a164 box12864_15_gram26_run32_eq (box12864_15_gram26_run64_eq))

def box12864_15_gram26 : Tree 12 := .close 76 0x605350925362635290526052321090b8216551645073706360435362b062506263526152605275a19031403121304320321063952165a1645164507360435362615275a1905132412130432092b6639570b46194b964a1645164b04391a25362b0626152324190414031402121402130432074a6b7966395b46542656194b964a9649564b36453645164a654604391a25362615232415120
private theorem box12864_15_gram26_checked : box12864_15_gram26.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box12864_15_gram26_run (by decide +kernel)

def box12864_15_gram24 : Tree 12 := .split 53 0x506221305164604332414031213043206395619491a2536232414031213043206395536232414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320426563b4403143b7b98742b69765b4657465b265a964a654 4 6 (-63593088021572) box12864_15_gram25 box12864_15_gram26
private theorem box12864_15_gram24_checked : box12864_15_gram24.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box12864_15_gram24_run box12864_15_gram24_left_eq box12864_15_gram24_right_eq box12864_15_gram25_checked box12864_15_gram26_checked

def box12864_15_gram20 : Tree 12 := .split 1 0x61b4 5 6 (83830608159823) box12864_15_gram21 box12864_15_gram24
private theorem box12864_15_gram20_checked : box12864_15_gram20.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box12864_15_gram20_run box12864_15_gram20_left_eq box12864_15_gram20_right_eq box12864_15_gram21_checked box12864_15_gram24_checked

private def box12864_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram19_right.bind (run row12864Orientation.signs 32 0x6395536232414031213043203241403121304320324140312130432063955362324140312130432032414031213043206395324140312130432032414031213043203241403121304320324140314320403143204265403142b6b364))).map Grid.toRows)
private def box12864_15_gram27_run0 : Option (Grid 12) := box12864_15_gram27_run0Rows.map Grid.ofRows
private theorem box12864_15_gram27_run0_eq : (box12864_15_gram19_right.bind (run row12864Orientation.signs 32 0x6395536232414031213043203241403121304320324140312130432063955362324140312130432032414031213043206395324140312130432032414031213043203241403121304320324140314320403143204265403142b6b364)) = box12864_15_gram27_run0 := by decide +kernel

private def box12864_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram27_run0.bind (run row12864Orientation.signs 14 0x63955362324140312130432032414031213043203241403121304320))).map Grid.toRows)
private def box12864_15_gram27_run32 : Option (Grid 12) := box12864_15_gram27_run32Rows.map Grid.ofRows
private theorem box12864_15_gram27_run32_eq : (box12864_15_gram27_run0.bind (run row12864Orientation.signs 14 0x63955362324140312130432032414031213043203241403121304320)) = box12864_15_gram27_run32 := by decide +kernel

private theorem box12864_15_gram27_run : box12864_15_gram19_right.bind (run row12864Orientation.signs 46 0x6395536232414031213043203241403121304320324140312130432063955362324140312130432032414031213043206395324140312130432032414031213043203241403121304320324140314320403143204265403142b6b364) = box12864_15_gram27_run32 :=
  run_from_eq row12864Orientation.signs 32 14 0x6395536232414031213043203241403121304320324140312130432063955362324140312130432032414031213043206395324140312130432032414031213043203241403121304320324140314320403143204265403142b6b364 box12864_15_gram27_run0_eq (box12864_15_gram27_run32_eq)

private def box12864_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram27_run32 0 0 5 6 (83830608159823) false).map Grid.toRows)
private def box12864_15_gram27_left : Option (Grid 12) := box12864_15_gram27_leftRows.map Grid.ofRows
private theorem box12864_15_gram27_left_eq : splitChild? row12864Orientation.signs box12864_15_gram27_run32 0 0 5 6 (83830608159823) false = box12864_15_gram27_left := by decide +kernel

private def box12864_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12864Orientation.signs box12864_15_gram27_run32 0 0 5 6 (83830608159823) true).map Grid.toRows)
private def box12864_15_gram27_right : Option (Grid 12) := box12864_15_gram27_rightRows.map Grid.ofRows
private theorem box12864_15_gram27_right_eq : splitChild? row12864Orientation.signs box12864_15_gram27_run32 0 0 5 6 (83830608159823) true = box12864_15_gram27_right := by decide +kernel

private def box12864_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram27_left.bind (run row12864Orientation.signs 32 0x54a775b6746575a4b783b342324187b07430213043204210b783b0437043b062b3423241403140212140743021304320421032414031402121402130432070b4324140314021213043206043b062324140312140213043206043324140312130432063a774a6b465b2654265a65432414031a32121304320))).map Grid.toRows)
private def box12864_15_gram28_run0 : Option (Grid 12) := box12864_15_gram28_run0Rows.map Grid.ofRows
private theorem box12864_15_gram28_run0_eq : (box12864_15_gram27_left.bind (run row12864Orientation.signs 32 0x54a775b6746575a4b783b342324187b07430213043204210b783b0437043b062b3423241403140212140743021304320421032414031402121402130432070b4324140314021213043206043b062324140312140213043206043324140312130432063a774a6b465b2654265a65432414031a32121304320)) = box12864_15_gram28_run0 := by decide +kernel

private def box12864_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram28_run0.bind (run row12864Orientation.signs 28 0x54a775b6746575a4b783b342324187b07430213043204210b783b0437043b062b34232414031402121407430213043204210324140314021))).map Grid.toRows)
private def box12864_15_gram28_run32 : Option (Grid 12) := box12864_15_gram28_run32Rows.map Grid.ofRows
private theorem box12864_15_gram28_run32_eq : (box12864_15_gram28_run0.bind (run row12864Orientation.signs 28 0x54a775b6746575a4b783b342324187b07430213043204210b783b0437043b062b34232414031402121407430213043204210324140314021)) = box12864_15_gram28_run32 := by decide +kernel

private theorem box12864_15_gram28_run : box12864_15_gram27_left.bind (run row12864Orientation.signs 60 0x54a775b6746575a4b783b342324187b07430213043204210b783b0437043b062b3423241403140212140743021304320421032414031402121402130432070b4324140314021213043206043b062324140312140213043206043324140312130432063a774a6b465b2654265a65432414031a32121304320) = box12864_15_gram28_run32 :=
  run_from_eq row12864Orientation.signs 32 28 0x54a775b6746575a4b783b342324187b07430213043204210b783b0437043b062b3423241403140212140743021304320421032414031402121402130432070b4324140314021213043206043b062324140312140213043206043324140312130432063a774a6b465b2654265a65432414031a32121304320 box12864_15_gram28_run0_eq (box12864_15_gram28_run32_eq)

def box12864_15_gram28 : Tree 12 := .close 60 0x54a775b6746575a4b783b342324187b07430213043204210b783b0437043b062b3423241403140212140743021304320421032414031402121402130432070b4324140314021213043206043b062324140312140213043206043324140312130432063a774a6b465b2654265a65432414031a32121304320
private theorem box12864_15_gram28_checked : box12864_15_gram28.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box12864_15_gram28_run (by decide +kernel)

private def box12864_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram27_right.bind (run row12864Orientation.signs 32 0x85735362635275a1324187b085b075802130432070b880b7b08751647083507387535362506263526152613275a13241403185b0758021304320708551648753b0436043536250626152613275a132414031402185b0b3402140213043205164b0436043b062506261525142613232414031402121402130432085b66395604353623241403140212130432086956395b465b265426553645362))).map Grid.toRows)
private def box12864_15_gram29_run0 : Option (Grid 12) := box12864_15_gram29_run0Rows.map Grid.ofRows
private theorem box12864_15_gram29_run0_eq : (box12864_15_gram27_right.bind (run row12864Orientation.signs 32 0x85735362635275a1324187b085b075802130432070b880b7b08751647083507387535362506263526152613275a13241403185b0758021304320708551648753b0436043536250626152613275a132414031402185b0b3402140213043205164b0436043b062506261525142613232414031402121402130432085b66395604353623241403140212130432086956395b465b265426553645362)) = box12864_15_gram29_run0 := by decide +kernel

private def box12864_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram29_run0.bind (run row12864Orientation.signs 32 0x85735362635275a1324187b085b075802130432070b880b7b08751647083507387535362506263526152613275a13241403185b0758021304320708551648753b0436043536250626152613275a132414031402185b0b3402140))).map Grid.toRows)
private def box12864_15_gram29_run32 : Option (Grid 12) := box12864_15_gram29_run32Rows.map Grid.ofRows
private theorem box12864_15_gram29_run32_eq : (box12864_15_gram29_run0.bind (run row12864Orientation.signs 32 0x85735362635275a1324187b085b075802130432070b880b7b08751647083507387535362506263526152613275a13241403185b0758021304320708551648753b0436043536250626152613275a132414031402185b0b3402140)) = box12864_15_gram29_run32 := by decide +kernel

private def box12864_15_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12864_15_gram29_run32.bind (run row12864Orientation.signs 13 0x85735362635275a1324187b085b075802130432070b880b7b087))).map Grid.toRows)
private def box12864_15_gram29_run64 : Option (Grid 12) := box12864_15_gram29_run64Rows.map Grid.ofRows
private theorem box12864_15_gram29_run64_eq : (box12864_15_gram29_run32.bind (run row12864Orientation.signs 13 0x85735362635275a1324187b085b075802130432070b880b7b087)) = box12864_15_gram29_run64 := by decide +kernel

private theorem box12864_15_gram29_run : box12864_15_gram27_right.bind (run row12864Orientation.signs 77 0x85735362635275a1324187b085b075802130432070b880b7b08751647083507387535362506263526152613275a13241403185b0758021304320708551648753b0436043536250626152613275a132414031402185b0b3402140213043205164b0436043b062506261525142613232414031402121402130432085b66395604353623241403140212130432086956395b465b265426553645362) = box12864_15_gram29_run64 :=
  run_from_eq row12864Orientation.signs 32 45 0x85735362635275a1324187b085b075802130432070b880b7b08751647083507387535362506263526152613275a13241403185b0758021304320708551648753b0436043536250626152613275a132414031402185b0b3402140213043205164b0436043b062506261525142613232414031402121402130432085b66395604353623241403140212130432086956395b465b265426553645362 box12864_15_gram29_run0_eq (run_from_eq row12864Orientation.signs 32 13 0x85735362635275a1324187b085b075802130432070b880b7b08751647083507387535362506263526152613275a13241403185b0758021304320708551648753b0436043536250626152613275a132414031402185b0b3402140 box12864_15_gram29_run32_eq (box12864_15_gram29_run64_eq))

def box12864_15_gram29 : Tree 12 := .close 77 0x85735362635275a1324187b085b075802130432070b880b7b08751647083507387535362506263526152613275a13241403185b0758021304320708551648753b0436043536250626152613275a132414031402185b0b3402140213043205164b0436043b062506261525142613232414031402121402130432085b66395604353623241403140212130432086956395b465b265426553645362
private theorem box12864_15_gram29_checked : box12864_15_gram29.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box12864_15_gram29_run (by decide +kernel)

def box12864_15_gram27 : Tree 12 := .split 46 0x6395536232414031213043203241403121304320324140312130432063955362324140312130432032414031213043206395324140312130432032414031213043203241403121304320324140314320403143204265403142b6b364 5 6 (83830608159823) box12864_15_gram28 box12864_15_gram29
private theorem box12864_15_gram27_checked : box12864_15_gram27.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box12864_15_gram27_run box12864_15_gram27_left_eq box12864_15_gram27_right_eq box12864_15_gram28_checked box12864_15_gram29_checked

def box12864_15_gram19 : Tree 12 := .split 3 0xb1a28695b265 4 6 (-52354182665582) box12864_15_gram20 box12864_15_gram27
private theorem box12864_15_gram19_checked : box12864_15_gram19.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box12864_15_gram19_run box12864_15_gram19_left_eq box12864_15_gram19_right_eq box12864_15_gram20_checked box12864_15_gram27_checked

def box12864_15_gram17 : Tree 12 := .split 0 0x0 5 6 (65845862757749) box12864_15_gram18 box12864_15_gram19
private theorem box12864_15_gram17_checked : box12864_15_gram17.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box12864_15_gram17_run box12864_15_gram17_left_eq box12864_15_gram17_right_eq box12864_15_gram18_checked box12864_15_gram19_checked

def box12864_15_gram5 : Tree 12 := .split 0 0x0 4 6 (-74831993377562) box12864_15_gram6 box12864_15_gram17
theorem box12864_15_gram5_checked : box12864_15_gram5.checkToFrom row12864Orientation.signs (fun _ => false) box12864_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box12864_15_gram5_run box12864_15_gram5_left_eq box12864_15_gram5_right_eq box12864_15_gram6_checked box12864_15_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
