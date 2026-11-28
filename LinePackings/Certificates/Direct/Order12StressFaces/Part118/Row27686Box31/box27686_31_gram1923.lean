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
private def box27686_31_gram1923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1903_right.bind (run row27686Orientation.signs 1 0x6372))).map Grid.toRows)
private def box27686_31_gram1923_run0 : Option (Grid 12) := box27686_31_gram1923_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1923_run0_eq : (box27686_31_gram1903_right.bind (run row27686Orientation.signs 1 0x6372)) = box27686_31_gram1923_run0 := by decide +kernel

private theorem box27686_31_gram1923_run : box27686_31_gram1903_right.bind (run row27686Orientation.signs 1 0x6372) = box27686_31_gram1923_run0 :=
  box27686_31_gram1923_run0_eq

private def box27686_31_gram1923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1923_run0 0 0 1 7 (-41300402572187) false).map Grid.toRows)
private def box27686_31_gram1923_left : Option (Grid 12) := box27686_31_gram1923_leftRows.map Grid.ofRows
private theorem box27686_31_gram1923_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1923_run0 0 0 1 7 (-41300402572187) false = box27686_31_gram1923_left := by decide +kernel

private def box27686_31_gram1923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1923_run0 0 0 1 7 (-41300402572187) true).map Grid.toRows)
private def box27686_31_gram1923_right : Option (Grid 12) := box27686_31_gram1923_rightRows.map Grid.ofRows
private theorem box27686_31_gram1923_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1923_run0 0 0 1 7 (-41300402572187) true = box27686_31_gram1923_right := by decide +kernel

private def box27686_31_gram1924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1923_left.bind (run row27686Orientation.signs 16 0x7653637298407653403184903270983084a743a7807387a175a1a471a3717031))).map Grid.toRows)
private def box27686_31_gram1924_run0 : Option (Grid 12) := box27686_31_gram1924_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1924_run0_eq : (box27686_31_gram1923_left.bind (run row27686Orientation.signs 16 0x7653637298407653403184903270983084a743a7807387a175a1a471a3717031)) = box27686_31_gram1924_run0 := by decide +kernel

private theorem box27686_31_gram1924_run : box27686_31_gram1923_left.bind (run row27686Orientation.signs 16 0x7653637298407653403184903270983084a743a7807387a175a1a471a3717031) = box27686_31_gram1924_run0 :=
  box27686_31_gram1924_run0_eq

private def box27686_31_gram1924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1924_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram1924_left : Option (Grid 12) := box27686_31_gram1924_leftRows.map Grid.ofRows
private theorem box27686_31_gram1924_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1924_run0 0 0 3 7 (74960377582070) false = box27686_31_gram1924_left := by decide +kernel

private def box27686_31_gram1924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1924_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram1924_right : Option (Grid 12) := box27686_31_gram1924_rightRows.map Grid.ofRows
private theorem box27686_31_gram1924_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1924_run0 0 0 3 7 (74960377582070) true = box27686_31_gram1924_right := by decide +kernel

private def box27686_31_gram1925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1924_left.bind (run row27686Orientation.signs 32 0x81939174978387a1819391739174978387a1819391739174978387a1819391739174978321737653635287a184a14031327084938193527391435371437170313270))).map Grid.toRows)
private def box27686_31_gram1925_run0 : Option (Grid 12) := box27686_31_gram1925_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1925_run0_eq : (box27686_31_gram1924_left.bind (run row27686Orientation.signs 32 0x81939174978387a1819391739174978387a1819391739174978387a1819391739174978321737653635287a184a14031327084938193527391435371437170313270)) = box27686_31_gram1925_run0 := by decide +kernel

private def box27686_31_gram1925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1925_run0.bind (run row27686Orientation.signs 1 0x8193))).map Grid.toRows)
private def box27686_31_gram1925_run32 : Option (Grid 12) := box27686_31_gram1925_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1925_run32_eq : (box27686_31_gram1925_run0.bind (run row27686Orientation.signs 1 0x8193)) = box27686_31_gram1925_run32 := by decide +kernel

private theorem box27686_31_gram1925_run : box27686_31_gram1924_left.bind (run row27686Orientation.signs 33 0x81939174978387a1819391739174978387a1819391739174978387a1819391739174978321737653635287a184a14031327084938193527391435371437170313270) = box27686_31_gram1925_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x81939174978387a1819391739174978387a1819391739174978387a1819391739174978321737653635287a184a14031327084938193527391435371437170313270 box27686_31_gram1925_run0_eq (box27686_31_gram1925_run32_eq)

private def box27686_31_gram1925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1925_run32 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram1925_left : Option (Grid 12) := box27686_31_gram1925_leftRows.map Grid.ofRows
private theorem box27686_31_gram1925_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1925_run32 0 0 1 10 (92051113150987) false = box27686_31_gram1925_left := by decide +kernel

private def box27686_31_gram1925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1925_run32 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram1925_right : Option (Grid 12) := box27686_31_gram1925_rightRows.map Grid.ofRows
private theorem box27686_31_gram1925_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1925_run32 0 0 1 10 (92051113150987) true = box27686_31_gram1925_right := by decide +kernel

private def box27686_31_gram1926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1925_left.bind (run row27686Orientation.signs 32 0x8562865285a18261854186b996b896a561a5a974819386739573827352739173a653635263715371954197317621984061a5a6759174a98397835273917381738073a65387a175a184a154a1a471a3719031))).map Grid.toRows)
private def box27686_31_gram1926_run0 : Option (Grid 12) := box27686_31_gram1926_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1926_run0_eq : (box27686_31_gram1925_left.bind (run row27686Orientation.signs 32 0x8562865285a18261854186b996b896a561a5a974819386739573827352739173a653635263715371954197317621984061a5a6759174a98397835273917381738073a65387a175a184a154a1a471a3719031)) = box27686_31_gram1926_run0 := by decide +kernel

private def box27686_31_gram1926_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1926_run0.bind (run row27686Orientation.signs 9 0x8562865285a18261854186b996b896a561a5))).map Grid.toRows)
private def box27686_31_gram1926_run32 : Option (Grid 12) := box27686_31_gram1926_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1926_run32_eq : (box27686_31_gram1926_run0.bind (run row27686Orientation.signs 9 0x8562865285a18261854186b996b896a561a5)) = box27686_31_gram1926_run32 := by decide +kernel

private theorem box27686_31_gram1926_run : box27686_31_gram1925_left.bind (run row27686Orientation.signs 41 0x8562865285a18261854186b996b896a561a5a974819386739573827352739173a653635263715371954197317621984061a5a6759174a98397835273917381738073a65387a175a184a154a1a471a3719031) = box27686_31_gram1926_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x8562865285a18261854186b996b896a561a5a974819386739573827352739173a653635263715371954197317621984061a5a6759174a98397835273917381738073a65387a175a184a154a1a471a3719031 box27686_31_gram1926_run0_eq (box27686_31_gram1926_run32_eq)

def box27686_31_gram1926 : Tree 12 := .close 41 0x8562865285a18261854186b996b896a561a5a974819386739573827352739173a653635263715371954197317621984061a5a6759174a98397835273917381738073a65387a175a184a154a1a471a3719031
private theorem box27686_31_gram1926_checked : box27686_31_gram1926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1925_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1926_run (by decide +kernel)

private def box27686_31_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1925_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b861a5a6856175807387a185a1967186217621984086b996b896a561a581938673827391739753a653635284716371537195418541534190317621a940984061a5a6759174a983978352739173a0738073a65387a175a154a1a4718471a3719031))).map Grid.toRows)
private def box27686_31_gram1927_run0 : Option (Grid 12) := box27686_31_gram1927_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1927_run0_eq : (box27686_31_gram1925_right.bind (run row27686Orientation.signs 32 0x70627681608186b996b861a5a6856175807387a185a1967186217621984086b996b896a561a581938673827391739753a653635284716371537195418541534190317621a940984061a5a6759174a983978352739173a0738073a65387a175a154a1a4718471a3719031)) = box27686_31_gram1927_run0 := by decide +kernel

private def box27686_31_gram1927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1927_run0.bind (run row27686Orientation.signs 21 0x70627681608186b996b861a5a6856175807387a185a1967186217621984086b996b896a561a581938673))).map Grid.toRows)
private def box27686_31_gram1927_run32 : Option (Grid 12) := box27686_31_gram1927_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1927_run32_eq : (box27686_31_gram1927_run0.bind (run row27686Orientation.signs 21 0x70627681608186b996b861a5a6856175807387a185a1967186217621984086b996b896a561a581938673)) = box27686_31_gram1927_run32 := by decide +kernel

private theorem box27686_31_gram1927_run : box27686_31_gram1925_right.bind (run row27686Orientation.signs 53 0x70627681608186b996b861a5a6856175807387a185a1967186217621984086b996b896a561a581938673827391739753a653635284716371537195418541534190317621a940984061a5a6759174a983978352739173a0738073a65387a175a154a1a4718471a3719031) = box27686_31_gram1927_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x70627681608186b996b861a5a6856175807387a185a1967186217621984086b996b896a561a581938673827391739753a653635284716371537195418541534190317621a940984061a5a6759174a983978352739173a0738073a65387a175a154a1a4718471a3719031 box27686_31_gram1927_run0_eq (box27686_31_gram1927_run32_eq)

def box27686_31_gram1927 : Tree 12 := .close 53 0x70627681608186b996b861a5a6856175807387a185a1967186217621984086b996b896a561a581938673827391739753a653635284716371537195418541534190317621a940984061a5a6759174a983978352739173a0738073a65387a175a154a1a4718471a3719031
private theorem box27686_31_gram1927_checked : box27686_31_gram1927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1925_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1927_run (by decide +kernel)

def box27686_31_gram1925 : Tree 12 := .split 33 0x81939174978387a1819391739174978387a1819391739174978387a1819391739174978321737653635287a184a14031327084938193527391435371437170313270 1 10 (92051113150987) box27686_31_gram1926 box27686_31_gram1927
private theorem box27686_31_gram1925_checked : box27686_31_gram1925.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1924_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1925_run box27686_31_gram1925_left_eq box27686_31_gram1925_right_eq box27686_31_gram1926_checked box27686_31_gram1927_checked

private def box27686_31_gram1928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1924_right.bind (run row27686Orientation.signs 32 0x9174978387a181939174978387a181939174978387a181939174978387a181939174978387a181939174978321737653635287a184a140313270849381935273914363725371437170313270))).map Grid.toRows)
private def box27686_31_gram1928_run0 : Option (Grid 12) := box27686_31_gram1928_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1928_run0_eq : (box27686_31_gram1924_right.bind (run row27686Orientation.signs 32 0x9174978387a181939174978387a181939174978387a181939174978387a181939174978387a181939174978321737653635287a184a140313270849381935273914363725371437170313270)) = box27686_31_gram1928_run0 := by decide +kernel

private def box27686_31_gram1928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1928_run0.bind (run row27686Orientation.signs 6 0x9174978387a1819391749783))).map Grid.toRows)
private def box27686_31_gram1928_run32 : Option (Grid 12) := box27686_31_gram1928_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1928_run32_eq : (box27686_31_gram1928_run0.bind (run row27686Orientation.signs 6 0x9174978387a1819391749783)) = box27686_31_gram1928_run32 := by decide +kernel

private theorem box27686_31_gram1928_run : box27686_31_gram1924_right.bind (run row27686Orientation.signs 38 0x9174978387a181939174978387a181939174978387a181939174978387a181939174978387a181939174978321737653635287a184a140313270849381935273914363725371437170313270) = box27686_31_gram1928_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x9174978387a181939174978387a181939174978387a181939174978387a181939174978387a181939174978321737653635287a184a140313270849381935273914363725371437170313270 box27686_31_gram1928_run0_eq (box27686_31_gram1928_run32_eq)

private def box27686_31_gram1928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1928_run32 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram1928_left : Option (Grid 12) := box27686_31_gram1928_leftRows.map Grid.ofRows
private theorem box27686_31_gram1928_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1928_run32 0 0 1 10 (92051113150987) false = box27686_31_gram1928_left := by decide +kernel

private def box27686_31_gram1928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1928_run32 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram1928_right : Option (Grid 12) := box27686_31_gram1928_rightRows.map Grid.ofRows
private theorem box27686_31_gram1928_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1928_run32 0 0 1 10 (92051113150987) true = box27686_31_gram1928_right := by decide +kernel

private def box27686_31_gram1929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1928_left.bind (run row27686Orientation.signs 32 0x8562865286b996b85286826586738273763287a185a196718541973176218490984086b963b996b8b39896a561a5917481939783867381738073a653635287a18471954190317621984061a5a974917481939783527391738073a653635287a184716371537153419731903161a5a67591748193a983978352739173817387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram1929_run0 : Option (Grid 12) := box27686_31_gram1929_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1929_run0_eq : (box27686_31_gram1928_left.bind (run row27686Orientation.signs 32 0x8562865286b996b85286826586738273763287a185a196718541973176218490984086b963b996b8b39896a561a5917481939783867381738073a653635287a18471954190317621984061a5a974917481939783527391738073a653635287a184716371537153419731903161a5a67591748193a983978352739173817387a175a154a1a471a371)) = box27686_31_gram1929_run0 := by decide +kernel

private def box27686_31_gram1929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1929_run0.bind (run row27686Orientation.signs 32 0x8562865286b996b85286826586738273763287a185a196718541973176218490984086b963b996b8b39896a561a5917481939783867381738073a653635287a18471954190317621))).map Grid.toRows)
private def box27686_31_gram1929_run32 : Option (Grid 12) := box27686_31_gram1929_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1929_run32_eq : (box27686_31_gram1929_run0.bind (run row27686Orientation.signs 32 0x8562865286b996b85286826586738273763287a185a196718541973176218490984086b963b996b8b39896a561a5917481939783867381738073a653635287a18471954190317621)) = box27686_31_gram1929_run32 := by decide +kernel

private def box27686_31_gram1929_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1929_run32.bind (run row27686Orientation.signs 4 0x8562865286b996b8))).map Grid.toRows)
private def box27686_31_gram1929_run64 : Option (Grid 12) := box27686_31_gram1929_run64Rows.map Grid.ofRows
private theorem box27686_31_gram1929_run64_eq : (box27686_31_gram1929_run32.bind (run row27686Orientation.signs 4 0x8562865286b996b8)) = box27686_31_gram1929_run64 := by decide +kernel

private theorem box27686_31_gram1929_run : box27686_31_gram1928_left.bind (run row27686Orientation.signs 68 0x8562865286b996b85286826586738273763287a185a196718541973176218490984086b963b996b8b39896a561a5917481939783867381738073a653635287a18471954190317621984061a5a974917481939783527391738073a653635287a184716371537153419731903161a5a67591748193a983978352739173817387a175a154a1a471a371) = box27686_31_gram1929_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x8562865286b996b85286826586738273763287a185a196718541973176218490984086b963b996b8b39896a561a5917481939783867381738073a653635287a18471954190317621984061a5a974917481939783527391738073a653635287a184716371537153419731903161a5a67591748193a983978352739173817387a175a154a1a471a371 box27686_31_gram1929_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x8562865286b996b85286826586738273763287a185a196718541973176218490984086b963b996b8b39896a561a5917481939783867381738073a653635287a18471954190317621 box27686_31_gram1929_run32_eq (box27686_31_gram1929_run64_eq))

def box27686_31_gram1929 : Tree 12 := .close 68 0x8562865286b996b85286826586738273763287a185a196718541973176218490984086b963b996b8b39896a561a5917481939783867381738073a653635287a18471954190317621984061a5a974917481939783527391738073a653635287a184716371537153419731903161a5a67591748193a983978352739173817387a175a154a1a471a371
private theorem box27686_31_gram1929_checked : box27686_31_gram1929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1928_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1929_run (by decide +kernel)

private def box27686_31_gram1930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1928_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b861759174978387a19671862176219840617581938273917380739753762161a591749783a65363528471537195415341527387a175a154a1a471a371))).map Grid.toRows)
private def box27686_31_gram1930_run0 : Option (Grid 12) := box27686_31_gram1930_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1930_run0_eq : (box27686_31_gram1928_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b861759174978387a19671862176219840617581938273917380739753762161a591749783a65363528471537195415341527387a175a154a1a471a371)) = box27686_31_gram1930_run0 := by decide +kernel

private def box27686_31_gram1930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1930_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967186717621))).map Grid.toRows)
private def box27686_31_gram1930_run32 : Option (Grid 12) := box27686_31_gram1930_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1930_run32_eq : (box27686_31_gram1930_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967186717621)) = box27686_31_gram1930_run32 := by decide +kernel

private theorem box27686_31_gram1930_run : box27686_31_gram1928_right.bind (run row27686Orientation.signs 38 0x86b996b898b696718671762186b996b861759174978387a19671862176219840617581938273917380739753762161a591749783a65363528471537195415341527387a175a154a1a471a371) = box27686_31_gram1930_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b696718671762186b996b861759174978387a19671862176219840617581938273917380739753762161a591749783a65363528471537195415341527387a175a154a1a471a371 box27686_31_gram1930_run0_eq (box27686_31_gram1930_run32_eq)

def box27686_31_gram1930 : Tree 12 := .close 38 0x86b996b898b696718671762186b996b861759174978387a19671862176219840617581938273917380739753762161a591749783a65363528471537195415341527387a175a154a1a471a371
private theorem box27686_31_gram1930_checked : box27686_31_gram1930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1928_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1930_run (by decide +kernel)

def box27686_31_gram1928 : Tree 12 := .split 38 0x9174978387a181939174978387a181939174978387a181939174978387a181939174978387a181939174978321737653635287a184a140313270849381935273914363725371437170313270 1 10 (92051113150987) box27686_31_gram1929 box27686_31_gram1930
private theorem box27686_31_gram1928_checked : box27686_31_gram1928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1924_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1928_run box27686_31_gram1928_left_eq box27686_31_gram1928_right_eq box27686_31_gram1929_checked box27686_31_gram1930_checked

def box27686_31_gram1924 : Tree 12 := .split 16 0x7653637298407653403184903270983084a743a7807387a175a1a471a3717031 3 7 (74960377582070) box27686_31_gram1925 box27686_31_gram1928
private theorem box27686_31_gram1924_checked : box27686_31_gram1924.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1923_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1924_run box27686_31_gram1924_left_eq box27686_31_gram1924_right_eq box27686_31_gram1925_checked box27686_31_gram1928_checked

private def box27686_31_gram1931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1923_right.bind (run row27686Orientation.signs 5 0x63723270765375a17031))).map Grid.toRows)
private def box27686_31_gram1931_run0 : Option (Grid 12) := box27686_31_gram1931_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1931_run0_eq : (box27686_31_gram1923_right.bind (run row27686Orientation.signs 5 0x63723270765375a17031)) = box27686_31_gram1931_run0 := by decide +kernel

private theorem box27686_31_gram1931_run : box27686_31_gram1923_right.bind (run row27686Orientation.signs 5 0x63723270765375a17031) = box27686_31_gram1931_run0 :=
  box27686_31_gram1931_run0_eq

private def box27686_31_gram1931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1931_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram1931_left : Option (Grid 12) := box27686_31_gram1931_leftRows.map Grid.ofRows
private theorem box27686_31_gram1931_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1931_run0 0 0 3 7 (74960377582070) false = box27686_31_gram1931_left := by decide +kernel

private def box27686_31_gram1931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1931_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram1931_right : Option (Grid 12) := box27686_31_gram1931_rightRows.map Grid.ofRows
private theorem box27686_31_gram1931_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1931_run0 0 0 3 7 (74960377582070) true = box27686_31_gram1931_right := by decide +kernel

private def box27686_31_gram1932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1931_left.bind (run row27686Orientation.signs 11 0x817321737653635287a132705273817387a153717031))).map Grid.toRows)
private def box27686_31_gram1932_run0 : Option (Grid 12) := box27686_31_gram1932_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1932_run0_eq : (box27686_31_gram1931_left.bind (run row27686Orientation.signs 11 0x817321737653635287a132705273817387a153717031)) = box27686_31_gram1932_run0 := by decide +kernel

private theorem box27686_31_gram1932_run : box27686_31_gram1931_left.bind (run row27686Orientation.signs 11 0x817321737653635287a132705273817387a153717031) = box27686_31_gram1932_run0 :=
  box27686_31_gram1932_run0_eq

private def box27686_31_gram1932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1932_run0 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram1932_left : Option (Grid 12) := box27686_31_gram1932_leftRows.map Grid.ofRows
private theorem box27686_31_gram1932_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1932_run0 0 0 1 10 (92051113150987) false = box27686_31_gram1932_left := by decide +kernel

private def box27686_31_gram1932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1932_run0 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram1932_right : Option (Grid 12) := box27686_31_gram1932_rightRows.map Grid.ofRows
private theorem box27686_31_gram1932_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1932_run0 0 0 1 10 (92051113150987) true = box27686_31_gram1932_right := by decide +kernel

private def box27686_31_gram1933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1932_left.bind (run row27686Orientation.signs 32 0x61a5a6856175817387a185a1762161a5a68561758573817387a185a1762161a5a68585738173a653635287a185a1983043a7857352738173807387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram1933_run0 : Option (Grid 12) := box27686_31_gram1933_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1933_run0_eq : (box27686_31_gram1932_left.bind (run row27686Orientation.signs 32 0x61a5a6856175817387a185a1762161a5a68561758573817387a185a1762161a5a68585738173a653635287a185a1983043a7857352738173807387a175a1a471a371)) = box27686_31_gram1933_run0 := by decide +kernel

private def box27686_31_gram1933_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1933_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_31_gram1933_run32 : Option (Grid 12) := box27686_31_gram1933_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1933_run32_eq : (box27686_31_gram1933_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_31_gram1933_run32 := by decide +kernel

private theorem box27686_31_gram1933_run : box27686_31_gram1932_left.bind (run row27686Orientation.signs 33 0x61a5a6856175817387a185a1762161a5a68561758573817387a185a1762161a5a68585738173a653635287a185a1983043a7857352738173807387a175a1a471a371) = box27686_31_gram1933_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5a6856175817387a185a1762161a5a68561758573817387a185a1762161a5a68585738173a653635287a185a1983043a7857352738173807387a175a1a471a371 box27686_31_gram1933_run0_eq (box27686_31_gram1933_run32_eq)

private def box27686_31_gram1933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1933_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1933_left : Option (Grid 12) := box27686_31_gram1933_leftRows.map Grid.ofRows
private theorem box27686_31_gram1933_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1933_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram1933_left := by decide +kernel

private def box27686_31_gram1933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1933_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1933_right : Option (Grid 12) := box27686_31_gram1933_rightRows.map Grid.ofRows
private theorem box27686_31_gram1933_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1933_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram1933_right := by decide +kernel

private def box27686_31_gram1934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1933_left.bind (run row27686Orientation.signs 24 0x98b696759783984396718671847143719541762196b843a76175917497832173914387a175a184a154a18671a4718471))).map Grid.toRows)
private def box27686_31_gram1934_run0 : Option (Grid 12) := box27686_31_gram1934_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1934_run0_eq : (box27686_31_gram1933_left.bind (run row27686Orientation.signs 24 0x98b696759783984396718671847143719541762196b843a76175917497832173914387a175a184a154a18671a4718471)) = box27686_31_gram1934_run0 := by decide +kernel

private theorem box27686_31_gram1934_run : box27686_31_gram1933_left.bind (run row27686Orientation.signs 24 0x98b696759783984396718671847143719541762196b843a76175917497832173914387a175a184a154a18671a4718471) = box27686_31_gram1934_run0 :=
  box27686_31_gram1934_run0_eq

def box27686_31_gram1934 : Tree 12 := .close 24 0x98b696759783984396718671847143719541762196b843a76175917497832173914387a175a184a154a18671a4718471
private theorem box27686_31_gram1934_checked : box27686_31_gram1934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1933_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1934_run (by decide +kernel)

private def box27686_31_gram1935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1933_right.bind (run row27686Orientation.signs 32 0x6490648086b996b860a898b664a5a6859675978385738073605287a184a18671847154715371405195415031a6217621984096b861a5a68561758573a273527381732173a07380735073914387a175a184a18671a47184715471a37153714371407170317621))).map Grid.toRows)
private def box27686_31_gram1935_run0 : Option (Grid 12) := box27686_31_gram1935_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1935_run0_eq : (box27686_31_gram1933_right.bind (run row27686Orientation.signs 32 0x6490648086b996b860a898b664a5a6859675978385738073605287a184a18671847154715371405195415031a6217621984096b861a5a68561758573a273527381732173a07380735073914387a175a184a18671a47184715471a37153714371407170317621)) = box27686_31_gram1935_run0 := by decide +kernel

private def box27686_31_gram1935_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1935_run0.bind (run row27686Orientation.signs 19 0x6490648086b996b860a898b664a5a6859675978385738073605287a184a18671847154715371))).map Grid.toRows)
private def box27686_31_gram1935_run32 : Option (Grid 12) := box27686_31_gram1935_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1935_run32_eq : (box27686_31_gram1935_run0.bind (run row27686Orientation.signs 19 0x6490648086b996b860a898b664a5a6859675978385738073605287a184a18671847154715371)) = box27686_31_gram1935_run32 := by decide +kernel

private theorem box27686_31_gram1935_run : box27686_31_gram1933_right.bind (run row27686Orientation.signs 51 0x6490648086b996b860a898b664a5a6859675978385738073605287a184a18671847154715371405195415031a6217621984096b861a5a68561758573a273527381732173a07380735073914387a175a184a18671a47184715471a37153714371407170317621) = box27686_31_gram1935_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x6490648086b996b860a898b664a5a6859675978385738073605287a184a18671847154715371405195415031a6217621984096b861a5a68561758573a273527381732173a07380735073914387a175a184a18671a47184715471a37153714371407170317621 box27686_31_gram1935_run0_eq (box27686_31_gram1935_run32_eq)

def box27686_31_gram1935 : Tree 12 := .close 51 0x6490648086b996b860a898b664a5a6859675978385738073605287a184a18671847154715371405195415031a6217621984096b861a5a68561758573a273527381732173a07380735073914387a175a184a18671a47184715471a37153714371407170317621
private theorem box27686_31_gram1935_checked : box27686_31_gram1935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1933_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1935_run (by decide +kernel)

def box27686_31_gram1933 : Tree 12 := .split 33 0x61a5a6856175817387a185a1762161a5a68561758573817387a185a1762161a5a68585738173a653635287a185a1983043a7857352738173807387a175a1a471a371 1 7 (-35863253350089) box27686_31_gram1934 box27686_31_gram1935
private theorem box27686_31_gram1933_checked : box27686_31_gram1933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1932_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1933_run box27686_31_gram1933_left_eq box27686_31_gram1933_right_eq box27686_31_gram1934_checked box27686_31_gram1935_checked

private def box27686_31_gram1936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1932_right.bind (run row27686Orientation.signs 21 0x6175762161757621617585a176216175817387a1762161a5983043a781738073a65387a175a1a471a371))).map Grid.toRows)
private def box27686_31_gram1936_run0 : Option (Grid 12) := box27686_31_gram1936_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1936_run0_eq : (box27686_31_gram1932_right.bind (run row27686Orientation.signs 21 0x6175762161757621617585a176216175817387a1762161a5983043a781738073a65387a175a1a471a371)) = box27686_31_gram1936_run0 := by decide +kernel

private theorem box27686_31_gram1936_run : box27686_31_gram1932_right.bind (run row27686Orientation.signs 21 0x6175762161757621617585a176216175817387a1762161a5983043a781738073a65387a175a1a471a371) = box27686_31_gram1936_run0 :=
  box27686_31_gram1936_run0_eq

private def box27686_31_gram1936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1936_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1936_left : Option (Grid 12) := box27686_31_gram1936_leftRows.map Grid.ofRows
private theorem box27686_31_gram1936_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1936_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram1936_left := by decide +kernel

private def box27686_31_gram1936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1936_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1936_right : Option (Grid 12) := box27686_31_gram1936_rightRows.map Grid.ofRows
private theorem box27686_31_gram1936_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1936_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram1936_right := by decide +kernel

private def box27686_31_gram1937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1936_left.bind (run row27686Orientation.signs 21 0x98b6967597839753984395438671537143719541762196b843a76175217375a184a154a18671a4718471))).map Grid.toRows)
private def box27686_31_gram1937_run0 : Option (Grid 12) := box27686_31_gram1937_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1937_run0_eq : (box27686_31_gram1936_left.bind (run row27686Orientation.signs 21 0x98b6967597839753984395438671537143719541762196b843a76175217375a184a154a18671a4718471)) = box27686_31_gram1937_run0 := by decide +kernel

private theorem box27686_31_gram1937_run : box27686_31_gram1936_left.bind (run row27686Orientation.signs 21 0x98b6967597839753984395438671537143719541762196b843a76175217375a184a154a18671a4718471) = box27686_31_gram1937_run0 :=
  box27686_31_gram1937_run0_eq

def box27686_31_gram1937 : Tree 12 := .close 21 0x98b6967597839753984395438671537143719541762196b843a76175217375a184a154a18671a4718471
private theorem box27686_31_gram1937_checked : box27686_31_gram1937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1936_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1937_run (by decide +kernel)

private def box27686_31_gram1938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1936_right.bind (run row27686Orientation.signs 31 0x86b996b898b69675978387a1867195417621984096b861a5a68561758573817321738073914387a175a184a18671a4718471547153714371407170317621))).map Grid.toRows)
private def box27686_31_gram1938_run0 : Option (Grid 12) := box27686_31_gram1938_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1938_run0_eq : (box27686_31_gram1936_right.bind (run row27686Orientation.signs 31 0x86b996b898b69675978387a1867195417621984096b861a5a68561758573817321738073914387a175a184a18671a4718471547153714371407170317621)) = box27686_31_gram1938_run0 := by decide +kernel

private theorem box27686_31_gram1938_run : box27686_31_gram1936_right.bind (run row27686Orientation.signs 31 0x86b996b898b69675978387a1867195417621984096b861a5a68561758573817321738073914387a175a184a18671a4718471547153714371407170317621) = box27686_31_gram1938_run0 :=
  box27686_31_gram1938_run0_eq

def box27686_31_gram1938 : Tree 12 := .close 31 0x86b996b898b69675978387a1867195417621984096b861a5a68561758573817321738073914387a175a184a18671a4718471547153714371407170317621
private theorem box27686_31_gram1938_checked : box27686_31_gram1938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1936_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1938_run (by decide +kernel)

def box27686_31_gram1936 : Tree 12 := .split 21 0x6175762161757621617585a176216175817387a1762161a5983043a781738073a65387a175a1a471a371 1 7 (-35863253350089) box27686_31_gram1937 box27686_31_gram1938
private theorem box27686_31_gram1936_checked : box27686_31_gram1936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1932_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1936_run box27686_31_gram1936_left_eq box27686_31_gram1936_right_eq box27686_31_gram1937_checked box27686_31_gram1938_checked

def box27686_31_gram1932 : Tree 12 := .split 11 0x817321737653635287a132705273817387a153717031 1 10 (92051113150987) box27686_31_gram1933 box27686_31_gram1936
private theorem box27686_31_gram1932_checked : box27686_31_gram1932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1931_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1932_run box27686_31_gram1932_left_eq box27686_31_gram1932_right_eq box27686_31_gram1933_checked box27686_31_gram1936_checked

private def box27686_31_gram1939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1931_right.bind (run row27686Orientation.signs 12 0x61a581732173a6537653635287a132705273a37153717031))).map Grid.toRows)
private def box27686_31_gram1939_run0 : Option (Grid 12) := box27686_31_gram1939_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1939_run0_eq : (box27686_31_gram1931_right.bind (run row27686Orientation.signs 12 0x61a581732173a6537653635287a132705273a37153717031)) = box27686_31_gram1939_run0 := by decide +kernel

private theorem box27686_31_gram1939_run : box27686_31_gram1931_right.bind (run row27686Orientation.signs 12 0x61a581732173a6537653635287a132705273a37153717031) = box27686_31_gram1939_run0 :=
  box27686_31_gram1939_run0_eq

private def box27686_31_gram1939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1939_run0 0 0 1 10 (92051113150987) false).map Grid.toRows)
private def box27686_31_gram1939_left : Option (Grid 12) := box27686_31_gram1939_leftRows.map Grid.ofRows
private theorem box27686_31_gram1939_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1939_run0 0 0 1 10 (92051113150987) false = box27686_31_gram1939_left := by decide +kernel

private def box27686_31_gram1939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1939_run0 0 0 1 10 (92051113150987) true).map Grid.toRows)
private def box27686_31_gram1939_right : Option (Grid 12) := box27686_31_gram1939_rightRows.map Grid.ofRows
private theorem box27686_31_gram1939_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1939_run0 0 0 1 10 (92051113150987) true = box27686_31_gram1939_right := by decide +kernel

private def box27686_31_gram1940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1939_left.bind (run row27686Orientation.signs 30 0x61757621617576216175762198406175762161758173807387a184a176216175817387a14051762184a743a761758173507387a175a154a1a4717621))).map Grid.toRows)
private def box27686_31_gram1940_run0 : Option (Grid 12) := box27686_31_gram1940_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1940_run0_eq : (box27686_31_gram1939_left.bind (run row27686Orientation.signs 30 0x61757621617576216175762198406175762161758173807387a184a176216175817387a14051762184a743a761758173507387a175a154a1a4717621)) = box27686_31_gram1940_run0 := by decide +kernel

private theorem box27686_31_gram1940_run : box27686_31_gram1939_left.bind (run row27686Orientation.signs 30 0x61757621617576216175762198406175762161758173807387a184a176216175817387a14051762184a743a761758173507387a175a154a1a4717621) = box27686_31_gram1940_run0 :=
  box27686_31_gram1940_run0_eq

private def box27686_31_gram1940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1940_run0 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1940_left : Option (Grid 12) := box27686_31_gram1940_leftRows.map Grid.ofRows
private theorem box27686_31_gram1940_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1940_run0 0 0 1 7 (-35863253350089) false = box27686_31_gram1940_left := by decide +kernel

private def box27686_31_gram1940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1940_run0 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1940_right : Option (Grid 12) := box27686_31_gram1940_rightRows.map Grid.ofRows
private theorem box27686_31_gram1940_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1940_run0 0 0 1 7 (-35863253350089) true = box27686_31_gram1940_right := by decide +kernel

private def box27686_31_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1940_left.bind (run row27686Orientation.signs 21 0x98b69675978398439543867184715471537143719541762196b843a78173217387a175a184a18671a471))).map Grid.toRows)
private def box27686_31_gram1941_run0 : Option (Grid 12) := box27686_31_gram1941_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1941_run0_eq : (box27686_31_gram1940_left.bind (run row27686Orientation.signs 21 0x98b69675978398439543867184715471537143719541762196b843a78173217387a175a184a18671a471)) = box27686_31_gram1941_run0 := by decide +kernel

private theorem box27686_31_gram1941_run : box27686_31_gram1940_left.bind (run row27686Orientation.signs 21 0x98b69675978398439543867184715471537143719541762196b843a78173217387a175a184a18671a471) = box27686_31_gram1941_run0 :=
  box27686_31_gram1941_run0_eq

def box27686_31_gram1941 : Tree 12 := .close 21 0x98b69675978398439543867184715471537143719541762196b843a78173217387a175a184a18671a471
private theorem box27686_31_gram1941_checked : box27686_31_gram1941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1940_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1941_run (by decide +kernel)

private def box27686_31_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1940_right.bind (run row27686Orientation.signs 25 0x86b996b898b69675978387a1867195417621984096b86175817321738073914387a175a184a154a18671a471437170317621))).map Grid.toRows)
private def box27686_31_gram1942_run0 : Option (Grid 12) := box27686_31_gram1942_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1942_run0_eq : (box27686_31_gram1940_right.bind (run row27686Orientation.signs 25 0x86b996b898b69675978387a1867195417621984096b86175817321738073914387a175a184a154a18671a471437170317621)) = box27686_31_gram1942_run0 := by decide +kernel

private theorem box27686_31_gram1942_run : box27686_31_gram1940_right.bind (run row27686Orientation.signs 25 0x86b996b898b69675978387a1867195417621984096b86175817321738073914387a175a184a154a18671a471437170317621) = box27686_31_gram1942_run0 :=
  box27686_31_gram1942_run0_eq

def box27686_31_gram1942 : Tree 12 := .close 25 0x86b996b898b69675978387a1867195417621984096b86175817321738073914387a175a184a154a18671a471437170317621
private theorem box27686_31_gram1942_checked : box27686_31_gram1942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1940_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1942_run (by decide +kernel)

def box27686_31_gram1940 : Tree 12 := .split 30 0x61757621617576216175762198406175762161758173807387a184a176216175817387a14051762184a743a761758173507387a175a154a1a4717621 1 7 (-35863253350089) box27686_31_gram1941 box27686_31_gram1942
private theorem box27686_31_gram1940_checked : box27686_31_gram1940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1939_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1940_run box27686_31_gram1940_left_eq box27686_31_gram1940_right_eq box27686_31_gram1941_checked box27686_31_gram1942_checked

private def box27686_31_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1939_right.bind (run row27686Orientation.signs 32 0x96b86175867176216175762198406175807387a184a176216175817387a1762161758173975387a14051954150317621617581735073914387a154715371762184a743a76175817387a175a154a1a471a3717621))).map Grid.toRows)
private def box27686_31_gram1943_run0 : Option (Grid 12) := box27686_31_gram1943_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1943_run0_eq : (box27686_31_gram1939_right.bind (run row27686Orientation.signs 32 0x96b86175867176216175762198406175807387a184a176216175817387a1762161758173975387a14051954150317621617581735073914387a154715371762184a743a76175817387a175a154a1a471a3717621)) = box27686_31_gram1943_run0 := by decide +kernel

private def box27686_31_gram1943_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1943_run0.bind (run row27686Orientation.signs 10 0x96b86175867176216175762198406175807387a1))).map Grid.toRows)
private def box27686_31_gram1943_run32 : Option (Grid 12) := box27686_31_gram1943_run32Rows.map Grid.ofRows
private theorem box27686_31_gram1943_run32_eq : (box27686_31_gram1943_run0.bind (run row27686Orientation.signs 10 0x96b86175867176216175762198406175807387a1)) = box27686_31_gram1943_run32 := by decide +kernel

private theorem box27686_31_gram1943_run : box27686_31_gram1939_right.bind (run row27686Orientation.signs 42 0x96b86175867176216175762198406175807387a184a176216175817387a1762161758173975387a14051954150317621617581735073914387a154715371762184a743a76175817387a175a154a1a471a3717621) = box27686_31_gram1943_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b86175867176216175762198406175807387a184a176216175817387a1762161758173975387a14051954150317621617581735073914387a154715371762184a743a76175817387a175a154a1a471a3717621 box27686_31_gram1943_run0_eq (box27686_31_gram1943_run32_eq)

private def box27686_31_gram1943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1943_run32 0 0 1 7 (-35863253350089) false).map Grid.toRows)
private def box27686_31_gram1943_left : Option (Grid 12) := box27686_31_gram1943_leftRows.map Grid.ofRows
private theorem box27686_31_gram1943_left_eq : splitChild? row27686Orientation.signs box27686_31_gram1943_run32 0 0 1 7 (-35863253350089) false = box27686_31_gram1943_left := by decide +kernel

private def box27686_31_gram1943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram1943_run32 0 0 1 7 (-35863253350089) true).map Grid.toRows)
private def box27686_31_gram1943_right : Option (Grid 12) := box27686_31_gram1943_rightRows.map Grid.ofRows
private theorem box27686_31_gram1943_right_eq : splitChild? row27686Orientation.signs box27686_31_gram1943_run32 0 0 1 7 (-35863253350089) true = box27686_31_gram1943_right := by decide +kernel

private def box27686_31_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1943_left.bind (run row27686Orientation.signs 27 0x875385628671826185417621849086b996b898b69675617595749783827352738173217387a175a184a196718671a471547153717621))).map Grid.toRows)
private def box27686_31_gram1944_run0 : Option (Grid 12) := box27686_31_gram1944_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1944_run0_eq : (box27686_31_gram1943_left.bind (run row27686Orientation.signs 27 0x875385628671826185417621849086b996b898b69675617595749783827352738173217387a175a184a196718671a471547153717621)) = box27686_31_gram1944_run0 := by decide +kernel

private theorem box27686_31_gram1944_run : box27686_31_gram1943_left.bind (run row27686Orientation.signs 27 0x875385628671826185417621849086b996b898b69675617595749783827352738173217387a175a184a196718671a471547153717621) = box27686_31_gram1944_run0 :=
  box27686_31_gram1944_run0_eq

def box27686_31_gram1944 : Tree 12 := .close 27 0x875385628671826185417621849086b996b898b69675617595749783827352738173217387a175a184a196718671a471547153717621
private theorem box27686_31_gram1944_checked : box27686_31_gram1944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1943_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1944_run (by decide +kernel)

private def box27686_31_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram1943_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b69675978387a1867163719541762196b898b6967561759574978381732173914387a175a18671547143717621))).map Grid.toRows)
private def box27686_31_gram1945_run0 : Option (Grid 12) := box27686_31_gram1945_run0Rows.map Grid.ofRows
private theorem box27686_31_gram1945_run0_eq : (box27686_31_gram1943_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b69675978387a1867163719541762196b898b6967561759574978381732173914387a175a18671547143717621)) = box27686_31_gram1945_run0 := by decide +kernel

private theorem box27686_31_gram1945_run : box27686_31_gram1943_right.bind (run row27686Orientation.signs 26 0x63b996b8b39898b69675978387a1867163719541762196b898b6967561759574978381732173914387a175a18671547143717621) = box27686_31_gram1945_run0 :=
  box27686_31_gram1945_run0_eq

def box27686_31_gram1945 : Tree 12 := .close 26 0x63b996b8b39898b69675978387a1867163719541762196b898b6967561759574978381732173914387a175a18671547143717621
private theorem box27686_31_gram1945_checked : box27686_31_gram1945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1943_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram1945_run (by decide +kernel)

def box27686_31_gram1943 : Tree 12 := .split 42 0x96b86175867176216175762198406175807387a184a176216175817387a1762161758173975387a14051954150317621617581735073914387a154715371762184a743a76175817387a175a154a1a471a3717621 1 7 (-35863253350089) box27686_31_gram1944 box27686_31_gram1945
private theorem box27686_31_gram1943_checked : box27686_31_gram1943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1939_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1943_run box27686_31_gram1943_left_eq box27686_31_gram1943_right_eq box27686_31_gram1944_checked box27686_31_gram1945_checked

def box27686_31_gram1939 : Tree 12 := .split 12 0x61a581732173a6537653635287a132705273a37153717031 1 10 (92051113150987) box27686_31_gram1940 box27686_31_gram1943
private theorem box27686_31_gram1939_checked : box27686_31_gram1939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1931_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1939_run box27686_31_gram1939_left_eq box27686_31_gram1939_right_eq box27686_31_gram1940_checked box27686_31_gram1943_checked

def box27686_31_gram1931 : Tree 12 := .split 5 0x63723270765375a17031 3 7 (74960377582070) box27686_31_gram1932 box27686_31_gram1939
private theorem box27686_31_gram1931_checked : box27686_31_gram1931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1923_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1931_run box27686_31_gram1931_left_eq box27686_31_gram1931_right_eq box27686_31_gram1932_checked box27686_31_gram1939_checked

def box27686_31_gram1923 : Tree 12 := .split 1 0x6372 1 7 (-41300402572187) box27686_31_gram1924 box27686_31_gram1931
theorem box27686_31_gram1923_checked : box27686_31_gram1923.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram1903_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram1923_run box27686_31_gram1923_left_eq box27686_31_gram1923_right_eq box27686_31_gram1924_checked box27686_31_gram1931_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
