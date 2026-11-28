module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram805_right.bind (run row17503Orientation.signs 4 0x903191a887a18431))).map Grid.toRows)
private def box17503_12_gram851_run0 : Option (Grid 11) := box17503_12_gram851_run0Rows.map Grid.ofRows
private theorem box17503_12_gram851_run0_eq : (box17503_12_gram805_right.bind (run row17503Orientation.signs 4 0x903191a887a18431)) = box17503_12_gram851_run0 := by decide +kernel

private theorem box17503_12_gram851_run : box17503_12_gram805_right.bind (run row17503Orientation.signs 4 0x903191a887a18431) = box17503_12_gram851_run0 :=
  box17503_12_gram851_run0_eq

private def box17503_12_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram851_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
private def box17503_12_gram851_left : Option (Grid 11) := box17503_12_gram851_leftRows.map Grid.ofRows
private theorem box17503_12_gram851_left_eq : splitChild? row17503Orientation.signs box17503_12_gram851_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram851_left := by decide +kernel

private def box17503_12_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram851_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
private def box17503_12_gram851_right : Option (Grid 11) := box17503_12_gram851_rightRows.map Grid.ofRows
private theorem box17503_12_gram851_right_eq : splitChild? row17503Orientation.signs box17503_12_gram851_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram851_right := by decide +kernel

private def box17503_12_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram851_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_12_gram852_run0 : Option (Grid 11) := box17503_12_gram852_run0Rows.map Grid.ofRows
private theorem box17503_12_gram852_run0_eq : (box17503_12_gram851_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_12_gram852_run0 := by decide +kernel

private theorem box17503_12_gram852_run : box17503_12_gram851_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_12_gram852_run0 :=
  box17503_12_gram852_run0_eq

def box17503_12_gram852 : Tree 11 := .close 1 0xa081
private theorem box17503_12_gram852_checked : box17503_12_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram851_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram852_run (by decide +kernel)

private theorem box17503_12_gram853_run : box17503_12_gram851_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram851_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram851_right

private def box17503_12_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram851_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
private def box17503_12_gram853_left : Option (Grid 11) := box17503_12_gram853_leftRows.map Grid.ofRows
private theorem box17503_12_gram853_left_eq : splitChild? row17503Orientation.signs box17503_12_gram851_right 0 0 1 8 (175674654394200) false = box17503_12_gram853_left := by decide +kernel

private def box17503_12_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram851_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
private def box17503_12_gram853_right : Option (Grid 11) := box17503_12_gram853_rightRows.map Grid.ofRows
private theorem box17503_12_gram853_right_eq : splitChild? row17503Orientation.signs box17503_12_gram851_right 0 0 1 8 (175674654394200) true = box17503_12_gram853_right := by decide +kernel

private def box17503_12_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram853_left.bind (run row17503Orientation.signs 6 0xa39871839381a08190818031))).map Grid.toRows)
private def box17503_12_gram854_run0 : Option (Grid 11) := box17503_12_gram854_run0Rows.map Grid.ofRows
private theorem box17503_12_gram854_run0_eq : (box17503_12_gram853_left.bind (run row17503Orientation.signs 6 0xa39871839381a08190818031)) = box17503_12_gram854_run0 := by decide +kernel

private theorem box17503_12_gram854_run : box17503_12_gram853_left.bind (run row17503Orientation.signs 6 0xa39871839381a08190818031) = box17503_12_gram854_run0 :=
  box17503_12_gram854_run0_eq

private def box17503_12_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram854_run0 0 0 1 10 (118948552948506) false).map Grid.toRows)
private def box17503_12_gram854_left : Option (Grid 11) := box17503_12_gram854_leftRows.map Grid.ofRows
private theorem box17503_12_gram854_left_eq : splitChild? row17503Orientation.signs box17503_12_gram854_run0 0 0 1 10 (118948552948506) false = box17503_12_gram854_left := by decide +kernel

private def box17503_12_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram854_run0 0 0 1 10 (118948552948506) true).map Grid.toRows)
private def box17503_12_gram854_right : Option (Grid 11) := box17503_12_gram854_rightRows.map Grid.ofRows
private theorem box17503_12_gram854_right_eq : splitChild? row17503Orientation.signs box17503_12_gram854_run0 0 0 1 10 (118948552948506) true = box17503_12_gram854_right := by decide +kernel

private def box17503_12_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram854_left.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a67161a953a8a67161a9a671a041403161944381a31064a961a9a69797a184a140a1a941))).map Grid.toRows)
private def box17503_12_gram855_run0 : Option (Grid 11) := box17503_12_gram855_run0Rows.map Grid.ofRows
private theorem box17503_12_gram855_run0_eq : (box17503_12_gram854_left.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a67161a953a8a67161a9a671a041403161944381a31064a961a9a69797a184a140a1a941)) = box17503_12_gram855_run0 := by decide +kernel

private def box17503_12_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram855_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a67161a953a8a67161a9a671a041403161944381))).map Grid.toRows)
private def box17503_12_gram855_run8 : Option (Grid 11) := box17503_12_gram855_run8Rows.map Grid.ofRows
private theorem box17503_12_gram855_run8_eq : (box17503_12_gram855_run0.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a67161a953a8a67161a9a671a041403161944381)) = box17503_12_gram855_run8 := by decide +kernel

private def box17503_12_gram855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram855_run8.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a67161a9))).map Grid.toRows)
private def box17503_12_gram855_run16 : Option (Grid 11) := box17503_12_gram855_run16Rows.map Grid.ofRows
private theorem box17503_12_gram855_run16_eq : (box17503_12_gram855_run8.bind (run row17503Orientation.signs 8 0x61a9a67161a9a67161a9a67161a9a67161a9)) = box17503_12_gram855_run16 := by decide +kernel

private def box17503_12_gram855_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram855_run16.bind (run row17503Orientation.signs 1 0x61a9))).map Grid.toRows)
private def box17503_12_gram855_run24 : Option (Grid 11) := box17503_12_gram855_run24Rows.map Grid.ofRows
private theorem box17503_12_gram855_run24_eq : (box17503_12_gram855_run16.bind (run row17503Orientation.signs 1 0x61a9)) = box17503_12_gram855_run24 := by decide +kernel

private theorem box17503_12_gram855_run : box17503_12_gram854_left.bind (run row17503Orientation.signs 25 0x61a9a67161a9a67161a9a67161a9a67161a953a8a67161a9a671a041403161944381a31064a961a9a69797a184a140a1a941) = box17503_12_gram855_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x61a9a67161a9a67161a9a67161a9a67161a953a8a67161a9a671a041403161944381a31064a961a9a69797a184a140a1a941 box17503_12_gram855_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x61a9a67161a9a67161a9a67161a9a67161a953a8a67161a9a671a041403161944381 box17503_12_gram855_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x61a9a67161a9a67161a9a67161a9a67161a9 box17503_12_gram855_run16_eq (box17503_12_gram855_run24_eq)))

private def box17503_12_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram855_run24 0 0 8 10 (-162524551325044) false).map Grid.toRows)
private def box17503_12_gram855_left : Option (Grid 11) := box17503_12_gram855_leftRows.map Grid.ofRows
private theorem box17503_12_gram855_left_eq : splitChild? row17503Orientation.signs box17503_12_gram855_run24 0 0 8 10 (-162524551325044) false = box17503_12_gram855_left := by decide +kernel

private def box17503_12_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram855_run24 0 0 8 10 (-162524551325044) true).map Grid.toRows)
private def box17503_12_gram855_right : Option (Grid 11) := box17503_12_gram855_rightRows.map Grid.ofRows
private theorem box17503_12_gram855_right_eq : splitChild? row17503Orientation.signs box17503_12_gram855_run24 0 0 8 10 (-162524551325044) true = box17503_12_gram855_right := by decide +kernel

private def box17503_12_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram855_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_12_gram856_run0 : Option (Grid 11) := box17503_12_gram856_run0Rows.map Grid.ofRows
private theorem box17503_12_gram856_run0_eq : (box17503_12_gram855_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_12_gram856_run0 := by decide +kernel

private theorem box17503_12_gram856_run : box17503_12_gram855_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_12_gram856_run0 :=
  box17503_12_gram856_run0_eq

def box17503_12_gram856 : Tree 11 := .close 1 0x91a8
private theorem box17503_12_gram856_checked : box17503_12_gram856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram855_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram856_run (by decide +kernel)

private def box17503_12_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram855_right.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a28561945043605254a16571648061a951985043605254a1a67186716571503161a995a875a853a851a8519895a3a381a671))).map Grid.toRows)
private def box17503_12_gram857_run0 : Option (Grid 11) := box17503_12_gram857_run0Rows.map Grid.ofRows
private theorem box17503_12_gram857_run0_eq : (box17503_12_gram855_right.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a28561945043605254a16571648061a951985043605254a1a67186716571503161a995a875a853a851a8519895a3a381a671)) = box17503_12_gram857_run0 := by decide +kernel

private def box17503_12_gram857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram857_run0.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a28561945043605254a16571648061a951985043605254a1a67186716571503161a9))).map Grid.toRows)
private def box17503_12_gram857_run8 : Option (Grid 11) := box17503_12_gram857_run8Rows.map Grid.ofRows
private theorem box17503_12_gram857_run8_eq : (box17503_12_gram857_run0.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a28561945043605254a16571648061a951985043605254a1a67186716571503161a9)) = box17503_12_gram857_run8 := by decide +kernel

private def box17503_12_gram857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram857_run8.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a28561945043605254a16571648061a95198))).map Grid.toRows)
private def box17503_12_gram857_run16 : Option (Grid 11) := box17503_12_gram857_run16Rows.map Grid.ofRows
private theorem box17503_12_gram857_run16_eq : (box17503_12_gram857_run8.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a28561945043605254a16571648061a95198)) = box17503_12_gram857_run16 := by decide +kernel

private def box17503_12_gram857_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram857_run16.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a285))).map Grid.toRows)
private def box17503_12_gram857_run24 : Option (Grid 11) := box17503_12_gram857_run24Rows.map Grid.ofRows
private theorem box17503_12_gram857_run24_eq : (box17503_12_gram857_run16.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a285)) = box17503_12_gram857_run24 := by decide +kernel

private def box17503_12_gram857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram857_run24.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a6718671))).map Grid.toRows)
private def box17503_12_gram857_run32 : Option (Grid 11) := box17503_12_gram857_run32Rows.map Grid.ofRows
private theorem box17503_12_gram857_run32_eq : (box17503_12_gram857_run24.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a6718671)) = box17503_12_gram857_run32 := by decide +kernel

private def box17503_12_gram857_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram857_run32.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a06186906480))).map Grid.toRows)
private def box17503_12_gram857_run40 : Option (Grid 11) := box17503_12_gram857_run40Rows.map Grid.ofRows
private theorem box17503_12_gram857_run40_eq : (box17503_12_gram857_run32.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a06186906480)) = box17503_12_gram857_run40 := by decide +kernel

private def box17503_12_gram857_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram857_run40.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a8))).map Grid.toRows)
private def box17503_12_gram857_run48 : Option (Grid 11) := box17503_12_gram857_run48Rows.map Grid.ofRows
private theorem box17503_12_gram857_run48_eq : (box17503_12_gram857_run40.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a8)) = box17503_12_gram857_run48 := by decide +kernel

private def box17503_12_gram857_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram857_run48.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a061))).map Grid.toRows)
private def box17503_12_gram857_run56 : Option (Grid 11) := box17503_12_gram857_run56Rows.map Grid.ofRows
private theorem box17503_12_gram857_run56_eq : (box17503_12_gram857_run48.bind (run row17503Orientation.signs 8 0xa210218682a5a08561945043506254a140a16571a2717261a061)) = box17503_12_gram857_run56 := by decide +kernel

private def box17503_12_gram857_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram857_run56.bind (run row17503Orientation.signs 5 0xa210218682a5a0856194))).map Grid.toRows)
private def box17503_12_gram857_run64 : Option (Grid 11) := box17503_12_gram857_run64Rows.map Grid.ofRows
private theorem box17503_12_gram857_run64_eq : (box17503_12_gram857_run56.bind (run row17503Orientation.signs 5 0xa210218682a5a0856194)) = box17503_12_gram857_run64 := by decide +kernel

private theorem box17503_12_gram857_run : box17503_12_gram855_right.bind (run row17503Orientation.signs 69 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a28561945043605254a16571648061a951985043605254a1a67186716571503161a995a875a853a851a8519895a3a381a671) = box17503_12_gram857_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a28561945043605254a16571648061a951985043605254a1a67186716571503161a995a875a853a851a8519895a3a381a671 box17503_12_gram857_run0_eq (run_from_eq row17503Orientation.signs 8 53 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a28561945043605254a16571648061a951985043605254a1a67186716571503161a9 box17503_12_gram857_run8_eq (run_from_eq row17503Orientation.signs 8 45 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a28561945043605254a16571648061a95198 box17503_12_gram857_run16_eq (run_from_eq row17503Orientation.signs 8 37 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a285 box17503_12_gram857_run24_eq (run_from_eq row17503Orientation.signs 8 29 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a6718671 box17503_12_gram857_run32_eq (run_from_eq row17503Orientation.signs 8 21 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a06186906480 box17503_12_gram857_run40_eq (run_from_eq row17503Orientation.signs 8 13 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a8 box17503_12_gram857_run48_eq (run_from_eq row17503Orientation.signs 8 5 0xa210218682a5a08561945043506254a140a16571a2717261a061 box17503_12_gram857_run56_eq (box17503_12_gram857_run64_eq))))))))

def box17503_12_gram857 : Tree 11 := .close 69 0xa210218682a5a08561945043506254a140a16571a2717261a06121a086906480618061306310a21053a890a851986194608495a3a061869064806380a31090a8a09661946052a67186716571648061946052867165716480a28561945043605254a16571648061a951985043605254a1a67186716571503161a995a875a853a851a8519895a3a381a671
private theorem box17503_12_gram857_checked : box17503_12_gram857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram855_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram857_run (by decide +kernel)

def box17503_12_gram855 : Tree 11 := .split 25 0x61a9a67161a9a67161a9a67161a9a67161a953a8a67161a9a671a041403161944381a31064a961a9a69797a184a140a1a941 8 10 (-162524551325044) box17503_12_gram856 box17503_12_gram857
private theorem box17503_12_gram855_checked : box17503_12_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram854_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram855_run box17503_12_gram855_left_eq box17503_12_gram855_right_eq box17503_12_gram856_checked box17503_12_gram857_checked

private def box17503_12_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram854_right.bind (run row17503Orientation.signs 1 0x41a8))).map Grid.toRows)
private def box17503_12_gram858_run0 : Option (Grid 11) := box17503_12_gram858_run0Rows.map Grid.ofRows
private theorem box17503_12_gram858_run0_eq : (box17503_12_gram854_right.bind (run row17503Orientation.signs 1 0x41a8)) = box17503_12_gram858_run0 := by decide +kernel

private theorem box17503_12_gram858_run : box17503_12_gram854_right.bind (run row17503Orientation.signs 1 0x41a8) = box17503_12_gram858_run0 :=
  box17503_12_gram858_run0_eq

def box17503_12_gram858 : Tree 11 := .close 1 0x41a8
private theorem box17503_12_gram858_checked : box17503_12_gram858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram854_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram858_run (by decide +kernel)

def box17503_12_gram854 : Tree 11 := .split 6 0xa39871839381a08190818031 1 10 (118948552948506) box17503_12_gram855 box17503_12_gram858
private theorem box17503_12_gram854_checked : box17503_12_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram853_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram854_run box17503_12_gram854_left_eq box17503_12_gram854_right_eq box17503_12_gram855_checked box17503_12_gram858_checked

private def box17503_12_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram853_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_12_gram859_run0 : Option (Grid 11) := box17503_12_gram859_run0Rows.map Grid.ofRows
private theorem box17503_12_gram859_run0_eq : (box17503_12_gram853_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_12_gram859_run0 := by decide +kernel

private theorem box17503_12_gram859_run : box17503_12_gram853_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_12_gram859_run0 :=
  box17503_12_gram859_run0_eq

def box17503_12_gram859 : Tree 11 := .close 1 0xa081
private theorem box17503_12_gram859_checked : box17503_12_gram859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram853_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram859_run (by decide +kernel)

def box17503_12_gram853 : Tree 11 := .split 0 0x0 1 8 (175674654394200) box17503_12_gram854 box17503_12_gram859
private theorem box17503_12_gram853_checked : box17503_12_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram851_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram853_run box17503_12_gram853_left_eq box17503_12_gram853_right_eq box17503_12_gram854_checked box17503_12_gram859_checked

def box17503_12_gram851 : Tree 11 := .split 4 0x903191a887a18431 8 10 (-174951694146126) box17503_12_gram852 box17503_12_gram853
theorem box17503_12_gram851_checked : box17503_12_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram805_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram851_run box17503_12_gram851_left_eq box17503_12_gram851_right_eq box17503_12_gram852_checked box17503_12_gram853_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
