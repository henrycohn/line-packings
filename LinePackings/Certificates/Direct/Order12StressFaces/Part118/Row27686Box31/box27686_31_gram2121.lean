module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram2121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2115_right.bind (run row27686Orientation.signs 2 0x75a17031))).map Grid.toRows)
private def box27686_31_gram2121_run0 : Option (Grid 12) := box27686_31_gram2121_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2121_run0_eq : (box27686_31_gram2115_right.bind (run row27686Orientation.signs 2 0x75a17031)) = box27686_31_gram2121_run0 := by decide +kernel

private theorem box27686_31_gram2121_run : box27686_31_gram2115_right.bind (run row27686Orientation.signs 2 0x75a17031) = box27686_31_gram2121_run0 :=
  box27686_31_gram2121_run0_eq

private def box27686_31_gram2121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2121_run0 0 0 3 7 (98393156724221) false).map Grid.toRows)
private def box27686_31_gram2121_left : Option (Grid 12) := box27686_31_gram2121_leftRows.map Grid.ofRows
private theorem box27686_31_gram2121_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2121_run0 0 0 3 7 (98393156724221) false = box27686_31_gram2121_left := by decide +kernel

private def box27686_31_gram2121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2121_run0 0 0 3 7 (98393156724221) true).map Grid.toRows)
private def box27686_31_gram2121_right : Option (Grid 12) := box27686_31_gram2121_rightRows.map Grid.ofRows
private theorem box27686_31_gram2121_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2121_run0 0 0 3 7 (98393156724221) true = box27686_31_gram2121_right := by decide +kernel

private def box27686_31_gram2122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2121_left.bind (run row27686Orientation.signs 12 0x983021738073637287a13270765363726072537170313270))).map Grid.toRows)
private def box27686_31_gram2122_run0 : Option (Grid 12) := box27686_31_gram2122_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2122_run0_eq : (box27686_31_gram2121_left.bind (run row27686Orientation.signs 12 0x983021738073637287a13270765363726072537170313270)) = box27686_31_gram2122_run0 := by decide +kernel

private theorem box27686_31_gram2122_run : box27686_31_gram2121_left.bind (run row27686Orientation.signs 12 0x983021738073637287a13270765363726072537170313270) = box27686_31_gram2122_run0 :=
  box27686_31_gram2122_run0_eq

private def box27686_31_gram2122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2122_run0 0 0 1 10 (80846566055897) false).map Grid.toRows)
private def box27686_31_gram2122_left : Option (Grid 12) := box27686_31_gram2122_leftRows.map Grid.ofRows
private theorem box27686_31_gram2122_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2122_run0 0 0 1 10 (80846566055897) false = box27686_31_gram2122_left := by decide +kernel

private def box27686_31_gram2122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2122_run0 0 0 1 10 (80846566055897) true).map Grid.toRows)
private def box27686_31_gram2122_right : Option (Grid 12) := box27686_31_gram2122_rightRows.map Grid.ofRows
private theorem box27686_31_gram2122_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2122_run0 0 0 1 10 (80846566055897) true = box27686_31_gram2122_right := by decide +kernel

private def box27686_31_gram2123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2122_left.bind (run row27686Orientation.signs 18 0x637081736073763287a16370817360736152763287a16371617552738173765387a175a1))).map Grid.toRows)
private def box27686_31_gram2123_run0 : Option (Grid 12) := box27686_31_gram2123_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2123_run0_eq : (box27686_31_gram2122_left.bind (run row27686Orientation.signs 18 0x637081736073763287a16370817360736152763287a16371617552738173765387a175a1)) = box27686_31_gram2123_run0 := by decide +kernel

private theorem box27686_31_gram2123_run : box27686_31_gram2122_left.bind (run row27686Orientation.signs 18 0x637081736073763287a16370817360736152763287a16371617552738173765387a175a1) = box27686_31_gram2123_run0 :=
  box27686_31_gram2123_run0_eq

private def box27686_31_gram2123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2123_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2123_left : Option (Grid 12) := box27686_31_gram2123_leftRows.map Grid.ofRows
private theorem box27686_31_gram2123_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2123_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram2123_left := by decide +kernel

private def box27686_31_gram2123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2123_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2123_right : Option (Grid 12) := box27686_31_gram2123_rightRows.map Grid.ofRows
private theorem box27686_31_gram2123_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2123_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram2123_right := by decide +kernel

private def box27686_31_gram2124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2123_left.bind (run row27686Orientation.signs 32 0x8462648086b996b864a5967560848493978386738273427380739753a6536453984387a184a1647154716371537143714271405195415031762121a0849063703270983043a7a67561758173a07380736073507391436072763287a175a154a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_31_gram2124_run0 : Option (Grid 12) := box27686_31_gram2124_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2124_run0_eq : (box27686_31_gram2123_left.bind (run row27686Orientation.signs 32 0x8462648086b996b864a5967560848493978386738273427380739753a6536453984387a184a1647154716371537143714271405195415031762121a0849063703270983043a7a67561758173a07380736073507391436072763287a175a154a1a4715471a371637153714371a2717031)) = box27686_31_gram2124_run0 := by decide +kernel

private def box27686_31_gram2124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2124_run0.bind (run row27686Orientation.signs 24 0x8462648086b996b864a5967560848493978386738273427380739753a6536453984387a184a164715471637153714371))).map Grid.toRows)
private def box27686_31_gram2124_run32 : Option (Grid 12) := box27686_31_gram2124_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2124_run32_eq : (box27686_31_gram2124_run0.bind (run row27686Orientation.signs 24 0x8462648086b996b864a5967560848493978386738273427380739753a6536453984387a184a164715471637153714371)) = box27686_31_gram2124_run32 := by decide +kernel

private theorem box27686_31_gram2124_run : box27686_31_gram2123_left.bind (run row27686Orientation.signs 56 0x8462648086b996b864a5967560848493978386738273427380739753a6536453984387a184a1647154716371537143714271405195415031762121a0849063703270983043a7a67561758173a07380736073507391436072763287a175a154a1a4715471a371637153714371a2717031) = box27686_31_gram2124_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x8462648086b996b864a5967560848493978386738273427380739753a6536453984387a184a1647154716371537143714271405195415031762121a0849063703270983043a7a67561758173a07380736073507391436072763287a175a154a1a4715471a371637153714371a2717031 box27686_31_gram2124_run0_eq (box27686_31_gram2124_run32_eq)

def box27686_31_gram2124 : Tree 12 := .close 56 0x8462648086b996b864a5967560848493978386738273427380739753a6536453984387a184a1647154716371537143714271405195415031762121a0849063703270983043a7a67561758173a07380736073507391436072763287a175a154a1a4715471a371637153714371a2717031
private theorem box27686_31_gram2124_checked : box27686_31_gram2124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2123_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2124_run (by decide +kernel)

private def box27686_31_gram2125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2123_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983096b86175978386738173217380739143763287a1637163703270983043a761758173807360736072763287a175a1a4717031))).map Grid.toRows)
private def box27686_31_gram2125_run0 : Option (Grid 12) := box27686_31_gram2125_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2125_run0_eq : (box27686_31_gram2123_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983096b86175978386738173217380739143763287a1637163703270983043a761758173807360736072763287a175a1a4717031)) = box27686_31_gram2125_run0 := by decide +kernel

private theorem box27686_31_gram2125_run : box27686_31_gram2123_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621983096b86175978386738173217380739143763287a1637163703270983043a761758173807360736072763287a175a1a4717031) = box27686_31_gram2125_run0 :=
  box27686_31_gram2125_run0_eq

def box27686_31_gram2125 : Tree 12 := .close 32 0x86b996b898b6967186717621983096b86175978386738173217380739143763287a1637163703270983043a761758173807360736072763287a175a1a4717031
private theorem box27686_31_gram2125_checked : box27686_31_gram2125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2123_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2125_run (by decide +kernel)

def box27686_31_gram2123 : Tree 12 := .split 18 0x637081736073763287a16370817360736152763287a16371617552738173765387a175a1 1 7 (-35863253350089) box27686_31_gram2124 box27686_31_gram2125
private theorem box27686_31_gram2123_checked : box27686_31_gram2123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2122_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2123_run box27686_31_gram2123_left_eq box27686_31_gram2123_right_eq box27686_31_gram2124_checked box27686_31_gram2125_checked

private def box27686_31_gram2126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2122_right.bind (run row27686Orientation.signs 32 0x61759783817387a1762161757621617576216175817387a176216175817376216175762161757621617576216175763287a161a58173a653635287a14051503152738173914350a154716371537143a76175a983a0735073765375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2126_run0 : Option (Grid 12) := box27686_31_gram2126_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2126_run0_eq : (box27686_31_gram2122_right.bind (run row27686Orientation.signs 32 0x61759783817387a1762161757621617576216175817387a176216175817376216175762161757621617576216175763287a161a58173a653635287a14051503152738173914350a154716371537143a76175a983a0735073765375a1a471a371)) = box27686_31_gram2126_run0 := by decide +kernel

private def box27686_31_gram2126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2126_run0.bind (run row27686Orientation.signs 16 0x61759783817387a1762161757621617576216175817387a17621617581737621))).map Grid.toRows)
private def box27686_31_gram2126_run32 : Option (Grid 12) := box27686_31_gram2126_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2126_run32_eq : (box27686_31_gram2126_run0.bind (run row27686Orientation.signs 16 0x61759783817387a1762161757621617576216175817387a17621617581737621)) = box27686_31_gram2126_run32 := by decide +kernel

private theorem box27686_31_gram2126_run : box27686_31_gram2122_right.bind (run row27686Orientation.signs 48 0x61759783817387a1762161757621617576216175817387a176216175817376216175762161757621617576216175763287a161a58173a653635287a14051503152738173914350a154716371537143a76175a983a0735073765375a1a471a371) = box27686_31_gram2126_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x61759783817387a1762161757621617576216175817387a176216175817376216175762161757621617576216175763287a161a58173a653635287a14051503152738173914350a154716371537143a76175a983a0735073765375a1a471a371 box27686_31_gram2126_run0_eq (box27686_31_gram2126_run32_eq)

private def box27686_31_gram2126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2126_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2126_left : Option (Grid 12) := box27686_31_gram2126_leftRows.map Grid.ofRows
private theorem box27686_31_gram2126_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2126_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram2126_left := by decide +kernel

private def box27686_31_gram2126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2126_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2126_right : Option (Grid 12) := box27686_31_gram2126_rightRows.map Grid.ofRows
private theorem box27686_31_gram2126_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2126_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram2126_right := by decide +kernel

private def box27686_31_gram2127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2126_left.bind (run row27686Orientation.signs 32 0x98b696759783975398438671537143719541762184a021a096b843a7617598a387a3a2738173a0738073914387a175a154a1a9718671a4715471a371437170317621))).map Grid.toRows)
private def box27686_31_gram2127_run0 : Option (Grid 12) := box27686_31_gram2127_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2127_run0_eq : (box27686_31_gram2126_left.bind (run row27686Orientation.signs 32 0x98b696759783975398438671537143719541762184a021a096b843a7617598a387a3a2738173a0738073914387a175a154a1a9718671a4715471a371437170317621)) = box27686_31_gram2127_run0 := by decide +kernel

private def box27686_31_gram2127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2127_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_31_gram2127_run32 : Option (Grid 12) := box27686_31_gram2127_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2127_run32_eq : (box27686_31_gram2127_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_31_gram2127_run32 := by decide +kernel

private theorem box27686_31_gram2127_run : box27686_31_gram2126_left.bind (run row27686Orientation.signs 33 0x98b696759783975398438671537143719541762184a021a096b843a7617598a387a3a2738173a0738073914387a175a154a1a9718671a4715471a371437170317621) = box27686_31_gram2127_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b696759783975398438671537143719541762184a021a096b843a7617598a387a3a2738173a0738073914387a175a154a1a9718671a4715471a371437170317621 box27686_31_gram2127_run0_eq (box27686_31_gram2127_run32_eq)

def box27686_31_gram2127 : Tree 12 := .close 33 0x98b696759783975398438671537143719541762184a021a096b843a7617598a387a3a2738173a0738073914387a175a154a1a9718671a4715471a371437170317621
private theorem box27686_31_gram2127_checked : box27686_31_gram2127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2126_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2127_run (by decide +kernel)

private def box27686_31_gram2128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2126_right.bind (run row27686Orientation.signs 19 0x86b996b898b696718671762121a0983096b8617587a38173a073807387a175a18671a371a271))).map Grid.toRows)
private def box27686_31_gram2128_run0 : Option (Grid 12) := box27686_31_gram2128_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2128_run0_eq : (box27686_31_gram2126_right.bind (run row27686Orientation.signs 19 0x86b996b898b696718671762121a0983096b8617587a38173a073807387a175a18671a371a271)) = box27686_31_gram2128_run0 := by decide +kernel

private theorem box27686_31_gram2128_run : box27686_31_gram2126_right.bind (run row27686Orientation.signs 19 0x86b996b898b696718671762121a0983096b8617587a38173a073807387a175a18671a371a271) = box27686_31_gram2128_run0 :=
  box27686_31_gram2128_run0_eq

def box27686_31_gram2128 : Tree 12 := .close 19 0x86b996b898b696718671762121a0983096b8617587a38173a073807387a175a18671a371a271
private theorem box27686_31_gram2128_checked : box27686_31_gram2128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2126_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2128_run (by decide +kernel)

def box27686_31_gram2126 : Tree 12 := .split 48 0x61759783817387a1762161757621617576216175817387a176216175817376216175762161757621617576216175763287a161a58173a653635287a14051503152738173914350a154716371537143a76175a983a0735073765375a1a471a371 1 7 (-35863253350089) box27686_31_gram2127 box27686_31_gram2128
private theorem box27686_31_gram2126_checked : box27686_31_gram2126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2122_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2126_run box27686_31_gram2126_left_eq box27686_31_gram2126_right_eq box27686_31_gram2127_checked box27686_31_gram2128_checked

def box27686_31_gram2122 : Tree 12 := .split 12 0x983021738073637287a13270765363726072537170313270 1 10 (80846566055897) box27686_31_gram2123 box27686_31_gram2126
private theorem box27686_31_gram2122_checked : box27686_31_gram2122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2121_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2122_run box27686_31_gram2122_left_eq box27686_31_gram2122_right_eq box27686_31_gram2123_checked box27686_31_gram2126_checked

private def box27686_31_gram2129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2121_right.bind (run row27686Orientation.signs 13 0x857321737653637287a132705073765363726072537170313270))).map Grid.toRows)
private def box27686_31_gram2129_run0 : Option (Grid 12) := box27686_31_gram2129_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2129_run0_eq : (box27686_31_gram2121_right.bind (run row27686Orientation.signs 13 0x857321737653637287a132705073765363726072537170313270)) = box27686_31_gram2129_run0 := by decide +kernel

private theorem box27686_31_gram2129_run : box27686_31_gram2121_right.bind (run row27686Orientation.signs 13 0x857321737653637287a132705073765363726072537170313270) = box27686_31_gram2129_run0 :=
  box27686_31_gram2129_run0_eq

private def box27686_31_gram2129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2129_run0 0 0 1 10 (80846566055897) false).map Grid.toRows)
private def box27686_31_gram2129_left : Option (Grid 12) := box27686_31_gram2129_leftRows.map Grid.ofRows
private theorem box27686_31_gram2129_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2129_run0 0 0 1 10 (80846566055897) false = box27686_31_gram2129_left := by decide +kernel

private def box27686_31_gram2129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2129_run0 0 0 1 10 (80846566055897) true).map Grid.toRows)
private def box27686_31_gram2129_right : Option (Grid 12) := box27686_31_gram2129_rightRows.map Grid.ofRows
private theorem box27686_31_gram2129_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2129_run0 0 0 1 10 (80846566055897) true = box27686_31_gram2129_right := by decide +kernel

private def box27686_31_gram2130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2129_left.bind (run row27686Orientation.signs 32 0x84904390637098308173617380736073763287a1405150316370817360736372763287a16371537184a021a08490637098306175a073807375a154a1a471a371a271))).map Grid.toRows)
private def box27686_31_gram2130_run0 : Option (Grid 12) := box27686_31_gram2130_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2130_run0_eq : (box27686_31_gram2129_left.bind (run row27686Orientation.signs 32 0x84904390637098308173617380736073763287a1405150316370817360736372763287a16371537184a021a08490637098306175a073807375a154a1a471a371a271)) = box27686_31_gram2130_run0 := by decide +kernel

private def box27686_31_gram2130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2130_run0.bind (run row27686Orientation.signs 1 0x8490))).map Grid.toRows)
private def box27686_31_gram2130_run32 : Option (Grid 12) := box27686_31_gram2130_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2130_run32_eq : (box27686_31_gram2130_run0.bind (run row27686Orientation.signs 1 0x8490)) = box27686_31_gram2130_run32 := by decide +kernel

private theorem box27686_31_gram2130_run : box27686_31_gram2129_left.bind (run row27686Orientation.signs 33 0x84904390637098308173617380736073763287a1405150316370817360736372763287a16371537184a021a08490637098306175a073807375a154a1a471a371a271) = box27686_31_gram2130_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x84904390637098308173617380736073763287a1405150316370817360736372763287a16371537184a021a08490637098306175a073807375a154a1a471a371a271 box27686_31_gram2130_run0_eq (box27686_31_gram2130_run32_eq)

private def box27686_31_gram2130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2130_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram2130_left : Option (Grid 12) := box27686_31_gram2130_leftRows.map Grid.ofRows
private theorem box27686_31_gram2130_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2130_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram2130_left := by decide +kernel

private def box27686_31_gram2130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2130_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram2130_right : Option (Grid 12) := box27686_31_gram2130_rightRows.map Grid.ofRows
private theorem box27686_31_gram2130_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2130_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram2130_right := by decide +kernel

private def box27686_31_gram2131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2130_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386739753984387a184a16371537143719541762121a0637096b843a76175608486738173a07380736453914364726072763287a175a184a154a142a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_31_gram2131_run0 : Option (Grid 12) := box27686_31_gram2131_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2131_run0_eq : (box27686_31_gram2130_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386739753984387a184a16371537143719541762121a0637096b843a76175608486738173a07380736453914364726072763287a175a184a154a142a1a4715471a371637153714371a2717031)) = box27686_31_gram2131_run0 := by decide +kernel

private def box27686_31_gram2131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2131_run0.bind (run row27686Orientation.signs 11 0x86b996b898b69675978386739753984387a184a16371))).map Grid.toRows)
private def box27686_31_gram2131_run32 : Option (Grid 12) := box27686_31_gram2131_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2131_run32_eq : (box27686_31_gram2131_run0.bind (run row27686Orientation.signs 11 0x86b996b898b69675978386739753984387a184a16371)) = box27686_31_gram2131_run32 := by decide +kernel

private theorem box27686_31_gram2131_run : box27686_31_gram2130_left.bind (run row27686Orientation.signs 43 0x86b996b898b69675978386739753984387a184a16371537143719541762121a0637096b843a76175608486738173a07380736453914364726072763287a175a184a154a142a1a4715471a371637153714371a2717031) = box27686_31_gram2131_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b69675978386739753984387a184a16371537143719541762121a0637096b843a76175608486738173a07380736453914364726072763287a175a184a154a142a1a4715471a371637153714371a2717031 box27686_31_gram2131_run0_eq (box27686_31_gram2131_run32_eq)

def box27686_31_gram2131 : Tree 12 := .close 43 0x86b996b898b69675978386739753984387a184a16371537143719541762121a0637096b843a76175608486738173a07380736453914364726072763287a175a184a154a142a1a4715471a371637153714371a2717031
private theorem box27686_31_gram2131_checked : box27686_31_gram2131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2130_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2131_run (by decide +kernel)

private def box27686_31_gram2132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2130_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867195717621983096b8617597838673217380739143904387a1762121a06370327061758173a0736072763287a175a1a371637153714371a2717031))).map Grid.toRows)
private def box27686_31_gram2132_run0 : Option (Grid 12) := box27686_31_gram2132_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2132_run0_eq : (box27686_31_gram2130_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696756375867195717621983096b8617597838673217380739143904387a1762121a06370327061758173a0736072763287a175a1a371637153714371a2717031)) = box27686_31_gram2132_run0 := by decide +kernel

private def box27686_31_gram2132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2132_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_31_gram2132_run32 : Option (Grid 12) := box27686_31_gram2132_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2132_run32_eq : (box27686_31_gram2132_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_31_gram2132_run32 := by decide +kernel

private theorem box27686_31_gram2132_run : box27686_31_gram2130_right.bind (run row27686Orientation.signs 36 0x63b996b8b39898b696756375867195717621983096b8617597838673217380739143904387a1762121a06370327061758173a0736072763287a175a1a371637153714371a2717031) = box27686_31_gram2132_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b696756375867195717621983096b8617597838673217380739143904387a1762121a06370327061758173a0736072763287a175a1a371637153714371a2717031 box27686_31_gram2132_run0_eq (box27686_31_gram2132_run32_eq)

def box27686_31_gram2132 : Tree 12 := .close 36 0x63b996b8b39898b696756375867195717621983096b8617597838673217380739143904387a1762121a06370327061758173a0736072763287a175a1a371637153714371a2717031
private theorem box27686_31_gram2132_checked : box27686_31_gram2132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2130_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2132_run (by decide +kernel)

def box27686_31_gram2130 : Tree 12 := .split 33 0x84904390637098308173617380736073763287a1405150316370817360736372763287a16371537184a021a08490637098306175a073807375a154a1a471a371a271 1 7 (-35863253350089) box27686_31_gram2131 box27686_31_gram2132
private theorem box27686_31_gram2130_checked : box27686_31_gram2130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2129_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2130_run box27686_31_gram2130_left_eq box27686_31_gram2130_right_eq box27686_31_gram2131_checked box27686_31_gram2132_checked

private def box27686_31_gram2133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2129_right.bind (run row27686Orientation.signs 32 0x85628671826186b996b898b6617596718671762186b996b861759671867176216175762121a06175a271762121a098306175a271762121a061759783827380739143763287a185a1a27121a04390637098308173617380736073763287a1a2714051503121a063705273817360736372763287a150a1547163715371637043a761758173a073765375a1a471a371a2716370))).map Grid.toRows)
private def box27686_31_gram2133_run0 : Option (Grid 12) := box27686_31_gram2133_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2133_run0_eq : (box27686_31_gram2129_right.bind (run row27686Orientation.signs 32 0x85628671826186b996b898b6617596718671762186b996b861759671867176216175762121a06175a271762121a098306175a271762121a061759783827380739143763287a185a1a27121a04390637098308173617380736073763287a1a2714051503121a063705273817360736372763287a150a1547163715371637043a761758173a073765375a1a471a371a2716370)) = box27686_31_gram2133_run0 := by decide +kernel

private def box27686_31_gram2133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2133_run0.bind (run row27686Orientation.signs 32 0x85628671826186b996b898b6617596718671762186b996b861759671867176216175762121a06175a271762121a098306175a271762121a061759783827380739143763287a185a1a27121a0439063709830))).map Grid.toRows)
private def box27686_31_gram2133_run32 : Option (Grid 12) := box27686_31_gram2133_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2133_run32_eq : (box27686_31_gram2133_run0.bind (run row27686Orientation.signs 32 0x85628671826186b996b898b6617596718671762186b996b861759671867176216175762121a06175a271762121a098306175a271762121a061759783827380739143763287a185a1a27121a0439063709830)) = box27686_31_gram2133_run32 := by decide +kernel

private def box27686_31_gram2133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2133_run32.bind (run row27686Orientation.signs 9 0x85628671826186b996b898b6617596718671))).map Grid.toRows)
private def box27686_31_gram2133_run64 : Option (Grid 12) := box27686_31_gram2133_run64Rows.map Grid.ofRows
private theorem box27686_31_gram2133_run64_eq : (box27686_31_gram2133_run32.bind (run row27686Orientation.signs 9 0x85628671826186b996b898b6617596718671)) = box27686_31_gram2133_run64 := by decide +kernel

private theorem box27686_31_gram2133_run : box27686_31_gram2129_right.bind (run row27686Orientation.signs 73 0x85628671826186b996b898b6617596718671762186b996b861759671867176216175762121a06175a271762121a098306175a271762121a061759783827380739143763287a185a1a27121a04390637098308173617380736073763287a1a2714051503121a063705273817360736372763287a150a1547163715371637043a761758173a073765375a1a471a371a2716370) = box27686_31_gram2133_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x85628671826186b996b898b6617596718671762186b996b861759671867176216175762121a06175a271762121a098306175a271762121a061759783827380739143763287a185a1a27121a04390637098308173617380736073763287a1a2714051503121a063705273817360736372763287a150a1547163715371637043a761758173a073765375a1a471a371a2716370 box27686_31_gram2133_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x85628671826186b996b898b6617596718671762186b996b861759671867176216175762121a06175a271762121a098306175a271762121a061759783827380739143763287a185a1a27121a0439063709830 box27686_31_gram2133_run32_eq (box27686_31_gram2133_run64_eq))

def box27686_31_gram2133 : Tree 12 := .close 73 0x85628671826186b996b898b6617596718671762186b996b861759671867176216175762121a06175a271762121a098306175a271762121a061759783827380739143763287a185a1a27121a04390637098308173617380736073763287a1a2714051503121a063705273817360736372763287a150a1547163715371637043a761758173a073765375a1a471a371a2716370
private theorem box27686_31_gram2133_checked : box27686_31_gram2133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2129_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2133_run (by decide +kernel)

def box27686_31_gram2129 : Tree 12 := .split 13 0x857321737653637287a132705073765363726072537170313270 1 10 (80846566055897) box27686_31_gram2130 box27686_31_gram2133
private theorem box27686_31_gram2129_checked : box27686_31_gram2129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2121_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2129_run box27686_31_gram2129_left_eq box27686_31_gram2129_right_eq box27686_31_gram2130_checked box27686_31_gram2133_checked

def box27686_31_gram2121 : Tree 12 := .split 2 0x75a17031 3 7 (98393156724221) box27686_31_gram2122 box27686_31_gram2129
theorem box27686_31_gram2121_checked : box27686_31_gram2121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2115_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2121_run box27686_31_gram2121_left_eq box27686_31_gram2121_right_eq box27686_31_gram2122_checked box27686_31_gram2129_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
