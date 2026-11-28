module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1912_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_23_gram1926_run0 : Option (Grid 12) := box27686_23_gram1926_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1926_run0_eq : (box27686_23_gram1912_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_23_gram1926_run0 := by decide +kernel

private theorem box27686_23_gram1926_run : box27686_23_gram1912_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_23_gram1926_run0 :=
  box27686_23_gram1926_run0_eq

private def box27686_23_gram1926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1926_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram1926_left : Option (Grid 12) := box27686_23_gram1926_leftRows.map Grid.ofRows
private theorem box27686_23_gram1926_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1926_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram1926_left := by decide +kernel

private def box27686_23_gram1926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1926_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram1926_right : Option (Grid 12) := box27686_23_gram1926_rightRows.map Grid.ofRows
private theorem box27686_23_gram1926_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1926_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram1926_right := by decide +kernel

private def box27686_23_gram1927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1926_left.bind (run row27686Orientation.signs 10 0x50315371327032a7507375a1a371437197317031))).map Grid.toRows)
private def box27686_23_gram1927_run0 : Option (Grid 12) := box27686_23_gram1927_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1927_run0_eq : (box27686_23_gram1926_left.bind (run row27686Orientation.signs 10 0x50315371327032a7507375a1a371437197317031)) = box27686_23_gram1927_run0 := by decide +kernel

private theorem box27686_23_gram1927_run : box27686_23_gram1926_left.bind (run row27686Orientation.signs 10 0x50315371327032a7507375a1a371437197317031) = box27686_23_gram1927_run0 :=
  box27686_23_gram1927_run0_eq

private def box27686_23_gram1927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1927_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1927_left : Option (Grid 12) := box27686_23_gram1927_leftRows.map Grid.ofRows
private theorem box27686_23_gram1927_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1927_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1927_left := by decide +kernel

private def box27686_23_gram1927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1927_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1927_right : Option (Grid 12) := box27686_23_gram1927_rightRows.map Grid.ofRows
private theorem box27686_23_gram1927_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1927_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1927_right := by decide +kernel

private def box27686_23_gram1928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1927_left.bind (run row27686Orientation.signs 7 0x7653637254717051403175a1a471))).map Grid.toRows)
private def box27686_23_gram1928_run0 : Option (Grid 12) := box27686_23_gram1928_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1928_run0_eq : (box27686_23_gram1927_left.bind (run row27686Orientation.signs 7 0x7653637254717051403175a1a471)) = box27686_23_gram1928_run0 := by decide +kernel

private theorem box27686_23_gram1928_run : box27686_23_gram1927_left.bind (run row27686Orientation.signs 7 0x7653637254717051403175a1a471) = box27686_23_gram1928_run0 :=
  box27686_23_gram1928_run0_eq

private def box27686_23_gram1928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1928_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1928_left : Option (Grid 12) := box27686_23_gram1928_leftRows.map Grid.ofRows
private theorem box27686_23_gram1928_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1928_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1928_left := by decide +kernel

private def box27686_23_gram1928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1928_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1928_right : Option (Grid 12) := box27686_23_gram1928_rightRows.map Grid.ofRows
private theorem box27686_23_gram1928_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1928_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1928_right := by decide +kernel

private def box27686_23_gram1929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1928_left.bind (run row27686Orientation.signs 32 0x819798b697a387a38193a983a3828732967182618621984086b996b884a798b661a58732a671967182618621762186b998b661a5a671967182618621762186b996756175819395717621a94098409740213061a5a27382738073a6537653914390436352a0514031327084a743a732a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_23_gram1929_run0 : Option (Grid 12) := box27686_23_gram1929_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1929_run0_eq : (box27686_23_gram1928_left.bind (run row27686Orientation.signs 32 0x819798b697a387a38193a983a3828732967182618621984086b996b884a798b661a58732a671967182618621762186b998b661a5a671967182618621762186b996756175819395717621a94098409740213061a5a27382738073a6537653914390436352a0514031327084a743a732a787a352736372a371537170313270)) = box27686_23_gram1929_run0 := by decide +kernel

private def box27686_23_gram1929_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1929_run0.bind (run row27686Orientation.signs 31 0x819798b697a387a38193a983a3828732967182618621984086b996b884a798b661a58732a671967182618621762186b998b661a5a6719671826186217621))).map Grid.toRows)
private def box27686_23_gram1929_run32 : Option (Grid 12) := box27686_23_gram1929_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1929_run32_eq : (box27686_23_gram1929_run0.bind (run row27686Orientation.signs 31 0x819798b697a387a38193a983a3828732967182618621984086b996b884a798b661a58732a671967182618621762186b998b661a5a6719671826186217621)) = box27686_23_gram1929_run32 := by decide +kernel

private theorem box27686_23_gram1929_run : box27686_23_gram1928_left.bind (run row27686Orientation.signs 63 0x819798b697a387a38193a983a3828732967182618621984086b996b884a798b661a58732a671967182618621762186b998b661a5a671967182618621762186b996756175819395717621a94098409740213061a5a27382738073a6537653914390436352a0514031327084a743a732a787a352736372a371537170313270) = box27686_23_gram1929_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x819798b697a387a38193a983a3828732967182618621984086b996b884a798b661a58732a671967182618621762186b998b661a5a671967182618621762186b996756175819395717621a94098409740213061a5a27382738073a6537653914390436352a0514031327084a743a732a787a352736372a371537170313270 box27686_23_gram1929_run0_eq (box27686_23_gram1929_run32_eq)

def box27686_23_gram1929 : Tree 12 := .close 63 0x819798b697a387a38193a983a3828732967182618621984086b996b884a798b661a58732a671967182618621762186b998b661a5a671967182618621762186b996756175819395717621a94098409740213061a5a27382738073a6537653914390436352a0514031327084a743a732a787a352736372a371537170313270
private theorem box27686_23_gram1929_checked : box27686_23_gram1929.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1928_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1929_run (by decide +kernel)

private def box27686_23_gram1930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1928_right.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b661a56375a67196718621762186b998b661a58193a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a653765395439143904363529571a051503140313270974084a743a732a787a3a273527391436372a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1930_run0 : Option (Grid 12) := box27686_23_gram1930_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1930_run0_eq : (box27686_23_gram1928_right.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b661a56375a67196718621762186b998b661a58193a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a653765395439143904363529571a051503140313270974084a743a732a787a3a273527391436372a3715371437170313270)) = box27686_23_gram1930_run0 := by decide +kernel

private def box27686_23_gram1930_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1930_run0.bind (run row27686Orientation.signs 27 0x963163b996b8b39898b661a56375a67196718621762186b998b661a58193a671967186217621984086b99675617581939571762198a0))).map Grid.toRows)
private def box27686_23_gram1930_run32 : Option (Grid 12) := box27686_23_gram1930_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1930_run32_eq : (box27686_23_gram1930_run0.bind (run row27686Orientation.signs 27 0x963163b996b8b39898b661a56375a67196718621762186b998b661a58193a671967186217621984086b99675617581939571762198a0)) = box27686_23_gram1930_run32 := by decide +kernel

private theorem box27686_23_gram1930_run : box27686_23_gram1928_right.bind (run row27686Orientation.signs 59 0x963163b996b8b39898b661a56375a67196718621762186b998b661a58193a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a653765395439143904363529571a051503140313270974084a743a732a787a3a273527391436372a3715371437170313270) = box27686_23_gram1930_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x963163b996b8b39898b661a56375a67196718621762186b998b661a58193a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a653765395439143904363529571a051503140313270974084a743a732a787a3a273527391436372a3715371437170313270 box27686_23_gram1930_run0_eq (box27686_23_gram1930_run32_eq)

def box27686_23_gram1930 : Tree 12 := .close 59 0x963163b996b8b39898b661a56375a67196718621762186b998b661a58193a671967186217621984086b99675617581939571762198a084a0a9409740213061a582738073a653765395439143904363529571a051503140313270974084a743a732a787a3a273527391436372a3715371437170313270
private theorem box27686_23_gram1930_checked : box27686_23_gram1930.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1928_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1930_run (by decide +kernel)

def box27686_23_gram1928 : Tree 12 := .split 7 0x7653637254717051403175a1a471 3 7 (83941262431810) box27686_23_gram1929 box27686_23_gram1930
private theorem box27686_23_gram1928_checked : box27686_23_gram1928.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1927_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1928_run box27686_23_gram1928_left_eq box27686_23_gram1928_right_eq box27686_23_gram1929_checked box27686_23_gram1930_checked

private def box27686_23_gram1931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1927_right.bind (run row27686Orientation.signs 32 0x86b984a798b661a563758073a67196718761984086b984a798b661a58073a67196718761862176219840213086b984a798b661a582738073a67196718761862176213270974086b998b661a586b998b670a2a671967186217621213086b998b661a5a2738273a67196718621762132709740213086b961a570a2a6719671a621762132709740213061a5a273827370a2a671762132709840213032a761a580a3a273807370a2a351a0515031a621327061a5a27391436372537170514031a621213084a743a732a761a5a675a27387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1931_run0 : Option (Grid 12) := box27686_23_gram1931_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1931_run0_eq : (box27686_23_gram1927_right.bind (run row27686Orientation.signs 32 0x86b984a798b661a563758073a67196718761984086b984a798b661a58073a67196718761862176219840213086b984a798b661a582738073a67196718761862176213270974086b998b661a586b998b670a2a671967186217621213086b998b661a5a2738273a67196718621762132709740213086b961a570a2a6719671a621762132709740213061a5a273827370a2a671762132709840213032a761a580a3a273807370a2a351a0515031a621327061a5a27391436372537170514031a621213084a743a732a761a5a675a27387a175a1a471a371)) = box27686_23_gram1931_run0 := by decide +kernel

private def box27686_23_gram1931_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1931_run0.bind (run row27686Orientation.signs 32 0x86b984a798b661a563758073a67196718761984086b984a798b661a58073a67196718761862176219840213086b984a798b661a582738073a67196718761862176213270974086b998b661a586b998b670a2a671967186217621213086b998b661a5a2738273a67196718621762132709740213086b961a570a2a6719671a621762132709740213061a5a273827370a2a67176213270))).map Grid.toRows)
private def box27686_23_gram1931_run32 : Option (Grid 12) := box27686_23_gram1931_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1931_run32_eq : (box27686_23_gram1931_run0.bind (run row27686Orientation.signs 32 0x86b984a798b661a563758073a67196718761984086b984a798b661a58073a67196718761862176219840213086b984a798b661a582738073a67196718761862176213270974086b998b661a586b998b670a2a671967186217621213086b998b661a5a2738273a67196718621762132709740213086b961a570a2a6719671a621762132709740213061a5a273827370a2a67176213270)) = box27686_23_gram1931_run32 := by decide +kernel

private def box27686_23_gram1931_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1931_run32.bind (run row27686Orientation.signs 32 0x86b984a798b661a563758073a67196718761984086b984a798b661a58073a67196718761862176219840213086b984a798b661a582738073a67196718761862176213270974086b998b661a586b998b670a2a6719671))).map Grid.toRows)
private def box27686_23_gram1931_run64 : Option (Grid 12) := box27686_23_gram1931_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1931_run64_eq : (box27686_23_gram1931_run32.bind (run row27686Orientation.signs 32 0x86b984a798b661a563758073a67196718761984086b984a798b661a58073a67196718761862176219840213086b984a798b661a582738073a67196718761862176213270974086b998b661a586b998b670a2a6719671)) = box27686_23_gram1931_run64 := by decide +kernel

private def box27686_23_gram1931_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1931_run64.bind (run row27686Orientation.signs 11 0x86b984a798b661a563758073a67196718761984086b9))).map Grid.toRows)
private def box27686_23_gram1931_run96 : Option (Grid 12) := box27686_23_gram1931_run96Rows.map Grid.ofRows
private theorem box27686_23_gram1931_run96_eq : (box27686_23_gram1931_run64.bind (run row27686Orientation.signs 11 0x86b984a798b661a563758073a67196718761984086b9)) = box27686_23_gram1931_run96 := by decide +kernel

private theorem box27686_23_gram1931_run : box27686_23_gram1927_right.bind (run row27686Orientation.signs 107 0x86b984a798b661a563758073a67196718761984086b984a798b661a58073a67196718761862176219840213086b984a798b661a582738073a67196718761862176213270974086b998b661a586b998b670a2a671967186217621213086b998b661a5a2738273a67196718621762132709740213086b961a570a2a6719671a621762132709740213061a5a273827370a2a671762132709840213032a761a580a3a273807370a2a351a0515031a621327061a5a27391436372537170514031a621213084a743a732a761a5a675a27387a175a1a471a371) = box27686_23_gram1931_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x86b984a798b661a563758073a67196718761984086b984a798b661a58073a67196718761862176219840213086b984a798b661a582738073a67196718761862176213270974086b998b661a586b998b670a2a671967186217621213086b998b661a5a2738273a67196718621762132709740213086b961a570a2a6719671a621762132709740213061a5a273827370a2a671762132709840213032a761a580a3a273807370a2a351a0515031a621327061a5a27391436372537170514031a621213084a743a732a761a5a675a27387a175a1a471a371 box27686_23_gram1931_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x86b984a798b661a563758073a67196718761984086b984a798b661a58073a67196718761862176219840213086b984a798b661a582738073a67196718761862176213270974086b998b661a586b998b670a2a671967186217621213086b998b661a5a2738273a67196718621762132709740213086b961a570a2a6719671a621762132709740213061a5a273827370a2a67176213270 box27686_23_gram1931_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x86b984a798b661a563758073a67196718761984086b984a798b661a58073a67196718761862176219840213086b984a798b661a582738073a67196718761862176213270974086b998b661a586b998b670a2a6719671 box27686_23_gram1931_run64_eq (box27686_23_gram1931_run96_eq)))

private def box27686_23_gram1931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1931_run96 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1931_left : Option (Grid 12) := box27686_23_gram1931_leftRows.map Grid.ofRows
private theorem box27686_23_gram1931_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1931_run96 0 0 3 7 (83941262431810) false = box27686_23_gram1931_left := by decide +kernel

private def box27686_23_gram1931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1931_run96 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1931_right : Option (Grid 12) := box27686_23_gram1931_rightRows.map Grid.ofRows
private theorem box27686_23_gram1931_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1931_run96 0 0 3 7 (83941262431810) true = box27686_23_gram1931_right := by decide +kernel

private def box27686_23_gram1932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1931_left.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b661a5637586739143a671967163717621632198409740213086b984a743a732a721a798b687a3a273807391439671a371437187617031862132709840))).map Grid.toRows)
private def box27686_23_gram1932_run0 : Option (Grid 12) := box27686_23_gram1932_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1932_run0_eq : (box27686_23_gram1931_left.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b661a5637586739143a671967163717621632198409740213086b984a743a732a721a798b687a3a273807391439671a371437187617031862132709840)) = box27686_23_gram1932_run0 := by decide +kernel

private def box27686_23_gram1932_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1932_run0.bind (run row27686Orientation.signs 3 0x963163b996b8))).map Grid.toRows)
private def box27686_23_gram1932_run32 : Option (Grid 12) := box27686_23_gram1932_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1932_run32_eq : (box27686_23_gram1932_run0.bind (run row27686Orientation.signs 3 0x963163b996b8)) = box27686_23_gram1932_run32 := by decide +kernel

private theorem box27686_23_gram1932_run : box27686_23_gram1931_left.bind (run row27686Orientation.signs 35 0x963163b996b8b39898b661a5637586739143a671967163717621632198409740213086b984a743a732a721a798b687a3a273807391439671a371437187617031862132709840) = box27686_23_gram1932_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x963163b996b8b39898b661a5637586739143a671967163717621632198409740213086b984a743a732a721a798b687a3a273807391439671a371437187617031862132709840 box27686_23_gram1932_run0_eq (box27686_23_gram1932_run32_eq)

def box27686_23_gram1932 : Tree 12 := .close 35 0x963163b996b8b39898b661a5637586739143a671967163717621632198409740213086b984a743a732a721a798b687a3a273807391439671a371437187617031862132709840
private theorem box27686_23_gram1932_checked : box27686_23_gram1932.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1931_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1932_run (by decide +kernel)

private def box27686_23_gram1933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1931_right.bind (run row27686Orientation.signs 30 0x63b996b898b6b3a663758673a671967163717621632198409740213086b984a732a798b687a3867380739143a372a3716371437187617031a6213270))).map Grid.toRows)
private def box27686_23_gram1933_run0 : Option (Grid 12) := box27686_23_gram1933_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1933_run0_eq : (box27686_23_gram1931_right.bind (run row27686Orientation.signs 30 0x63b996b898b6b3a663758673a671967163717621632198409740213086b984a732a798b687a3867380739143a372a3716371437187617031a6213270)) = box27686_23_gram1933_run0 := by decide +kernel

private theorem box27686_23_gram1933_run : box27686_23_gram1931_right.bind (run row27686Orientation.signs 30 0x63b996b898b6b3a663758673a671967163717621632198409740213086b984a732a798b687a3867380739143a372a3716371437187617031a6213270) = box27686_23_gram1933_run0 :=
  box27686_23_gram1933_run0_eq

def box27686_23_gram1933 : Tree 12 := .close 30 0x63b996b898b6b3a663758673a671967163717621632198409740213086b984a732a798b687a3867380739143a372a3716371437187617031a6213270
private theorem box27686_23_gram1933_checked : box27686_23_gram1933.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1931_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1933_run (by decide +kernel)

def box27686_23_gram1931 : Tree 12 := .split 107 0x86b984a798b661a563758073a67196718761984086b984a798b661a58073a67196718761862176219840213086b984a798b661a582738073a67196718761862176213270974086b998b661a586b998b670a2a671967186217621213086b998b661a5a2738273a67196718621762132709740213086b961a570a2a6719671a621762132709740213061a5a273827370a2a671762132709840213032a761a580a3a273807370a2a351a0515031a621327061a5a27391436372537170514031a621213084a743a732a761a5a675a27387a175a1a471a371 3 7 (83941262431810) box27686_23_gram1932 box27686_23_gram1933
private theorem box27686_23_gram1931_checked : box27686_23_gram1931.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1927_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1931_run box27686_23_gram1931_left_eq box27686_23_gram1931_right_eq box27686_23_gram1932_checked box27686_23_gram1933_checked

def box27686_23_gram1927 : Tree 12 := .split 10 0x50315371327032a7507375a1a371437197317031 1 10 (151290085734442) box27686_23_gram1928 box27686_23_gram1931
private theorem box27686_23_gram1927_checked : box27686_23_gram1927.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1926_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1927_run box27686_23_gram1927_left_eq box27686_23_gram1927_right_eq box27686_23_gram1928_checked box27686_23_gram1931_checked

private def box27686_23_gram1934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1926_right.bind (run row27686Orientation.signs 7 0x2130327032a7507375a1a3717031))).map Grid.toRows)
private def box27686_23_gram1934_run0 : Option (Grid 12) := box27686_23_gram1934_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1934_run0_eq : (box27686_23_gram1926_right.bind (run row27686Orientation.signs 7 0x2130327032a7507375a1a3717031)) = box27686_23_gram1934_run0 := by decide +kernel

private theorem box27686_23_gram1934_run : box27686_23_gram1926_right.bind (run row27686Orientation.signs 7 0x2130327032a7507375a1a3717031) = box27686_23_gram1934_run0 :=
  box27686_23_gram1934_run0_eq

private def box27686_23_gram1934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1934_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1934_left : Option (Grid 12) := box27686_23_gram1934_leftRows.map Grid.ofRows
private theorem box27686_23_gram1934_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1934_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1934_left := by decide +kernel

private def box27686_23_gram1934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1934_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1934_right : Option (Grid 12) := box27686_23_gram1934_rightRows.map Grid.ofRows
private theorem box27686_23_gram1934_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1934_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1934_right := by decide +kernel

private def box27686_23_gram1935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1934_left.bind (run row27686Orientation.signs 11 0x5273327070a26372a051503176a25371a27375a1a471))).map Grid.toRows)
private def box27686_23_gram1935_run0 : Option (Grid 12) := box27686_23_gram1935_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1935_run0_eq : (box27686_23_gram1934_left.bind (run row27686Orientation.signs 11 0x5273327070a26372a051503176a25371a27375a1a471)) = box27686_23_gram1935_run0 := by decide +kernel

private theorem box27686_23_gram1935_run : box27686_23_gram1934_left.bind (run row27686Orientation.signs 11 0x5273327070a26372a051503176a25371a27375a1a471) = box27686_23_gram1935_run0 :=
  box27686_23_gram1935_run0_eq

private def box27686_23_gram1935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1935_run0 0 0 3 7 (83941262431810) false).map Grid.toRows)
private def box27686_23_gram1935_left : Option (Grid 12) := box27686_23_gram1935_leftRows.map Grid.ofRows
private theorem box27686_23_gram1935_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1935_run0 0 0 3 7 (83941262431810) false = box27686_23_gram1935_left := by decide +kernel

private def box27686_23_gram1935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1935_run0 0 0 3 7 (83941262431810) true).map Grid.toRows)
private def box27686_23_gram1935_right : Option (Grid 12) := box27686_23_gram1935_rightRows.map Grid.ofRows
private theorem box27686_23_gram1935_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1935_run0 0 0 3 7 (83941262431810) true = box27686_23_gram1935_right := by decide +kernel

private def box27686_23_gram1936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1935_left.bind (run row27686Orientation.signs 32 0x86b996b898b686739671637197317621632198a0a94097402130617587a380a380739143a3724031762132a0213043a721a761a587a3a273a372a62132a0213032a721a761a5a273a072a371437170313270))).map Grid.toRows)
private def box27686_23_gram1936_run0 : Option (Grid 12) := box27686_23_gram1936_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1936_run0_eq : (box27686_23_gram1935_left.bind (run row27686Orientation.signs 32 0x86b996b898b686739671637197317621632198a0a94097402130617587a380a380739143a3724031762132a0213043a721a761a587a3a273a372a62132a0213032a721a761a5a273a072a371437170313270)) = box27686_23_gram1936_run0 := by decide +kernel

private def box27686_23_gram1936_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1936_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6867396716371973176216321))).map Grid.toRows)
private def box27686_23_gram1936_run32 : Option (Grid 12) := box27686_23_gram1936_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1936_run32_eq : (box27686_23_gram1936_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6867396716371973176216321)) = box27686_23_gram1936_run32 := by decide +kernel

private theorem box27686_23_gram1936_run : box27686_23_gram1935_left.bind (run row27686Orientation.signs 41 0x86b996b898b686739671637197317621632198a0a94097402130617587a380a380739143a3724031762132a0213043a721a761a587a3a273a372a62132a0213032a721a761a5a273a072a371437170313270) = box27686_23_gram1936_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b686739671637197317621632198a0a94097402130617587a380a380739143a3724031762132a0213043a721a761a587a3a273a372a62132a0213032a721a761a5a273a072a371437170313270 box27686_23_gram1936_run0_eq (box27686_23_gram1936_run32_eq)

def box27686_23_gram1936 : Tree 12 := .close 41 0x86b996b898b686739671637197317621632198a0a94097402130617587a380a380739143a3724031762132a0213043a721a761a587a3a273a372a62132a0213032a721a761a5a273a072a371437170313270
private theorem box27686_23_gram1936_checked : box27686_23_gram1936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1935_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1936_run (by decide +kernel)

private def box27686_23_gram1937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1935_right.bind (run row27686Orientation.signs 32 0x826186b996b821a798b661a582a38673a273a372a671967163717621632198a082a0a9402130321021a7617587a380a3a273a372a051973150314031762132a0213032a721a761a5a273a65376539143a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1937_run0 : Option (Grid 12) := box27686_23_gram1937_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1937_run0_eq : (box27686_23_gram1935_right.bind (run row27686Orientation.signs 32 0x826186b996b821a798b661a582a38673a273a372a671967163717621632198a082a0a9402130321021a7617587a380a3a273a372a051973150314031762132a0213032a721a761a5a273a65376539143a0726352a3715371437170313270)) = box27686_23_gram1937_run0 := by decide +kernel

private def box27686_23_gram1937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1937_run0.bind (run row27686Orientation.signs 15 0x826186b996b821a798b661a582a38673a273a372a6719671637176216321))).map Grid.toRows)
private def box27686_23_gram1937_run32 : Option (Grid 12) := box27686_23_gram1937_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1937_run32_eq : (box27686_23_gram1937_run0.bind (run row27686Orientation.signs 15 0x826186b996b821a798b661a582a38673a273a372a6719671637176216321)) = box27686_23_gram1937_run32 := by decide +kernel

private theorem box27686_23_gram1937_run : box27686_23_gram1935_right.bind (run row27686Orientation.signs 47 0x826186b996b821a798b661a582a38673a273a372a671967163717621632198a082a0a9402130321021a7617587a380a3a273a372a051973150314031762132a0213032a721a761a5a273a65376539143a0726352a3715371437170313270) = box27686_23_gram1937_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x826186b996b821a798b661a582a38673a273a372a671967163717621632198a082a0a9402130321021a7617587a380a3a273a372a051973150314031762132a0213032a721a761a5a273a65376539143a0726352a3715371437170313270 box27686_23_gram1937_run0_eq (box27686_23_gram1937_run32_eq)

def box27686_23_gram1937 : Tree 12 := .close 47 0x826186b996b821a798b661a582a38673a273a372a671967163717621632198a082a0a9402130321021a7617587a380a3a273a372a051973150314031762132a0213032a721a761a5a273a65376539143a0726352a3715371437170313270
private theorem box27686_23_gram1937_checked : box27686_23_gram1937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1935_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1937_run (by decide +kernel)

def box27686_23_gram1935 : Tree 12 := .split 11 0x5273327070a26372a051503176a25371a27375a1a471 3 7 (83941262431810) box27686_23_gram1936 box27686_23_gram1937
private theorem box27686_23_gram1935_checked : box27686_23_gram1935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1934_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1935_run box27686_23_gram1935_left_eq box27686_23_gram1935_right_eq box27686_23_gram1936_checked box27686_23_gram1937_checked

private def box27686_23_gram1938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1934_right.bind (run row27686Orientation.signs 10 0x321021a7a273a3722130321032a721a7a273a371))).map Grid.toRows)
private def box27686_23_gram1938_run0 : Option (Grid 12) := box27686_23_gram1938_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1938_run0_eq : (box27686_23_gram1934_right.bind (run row27686Orientation.signs 10 0x321021a7a273a3722130321032a721a7a273a371)) = box27686_23_gram1938_run0 := by decide +kernel

private theorem box27686_23_gram1938_run : box27686_23_gram1934_right.bind (run row27686Orientation.signs 10 0x321021a7a273a3722130321032a721a7a273a371) = box27686_23_gram1938_run0 :=
  box27686_23_gram1938_run0_eq

def box27686_23_gram1938 : Tree 12 := .close 10 0x321021a7a273a3722130321032a721a7a273a371
private theorem box27686_23_gram1938_checked : box27686_23_gram1938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1934_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1938_run (by decide +kernel)

def box27686_23_gram1934 : Tree 12 := .split 7 0x2130327032a7507375a1a3717031 1 10 (151290085734442) box27686_23_gram1935 box27686_23_gram1938
private theorem box27686_23_gram1934_checked : box27686_23_gram1934.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1926_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1934_run box27686_23_gram1934_left_eq box27686_23_gram1934_right_eq box27686_23_gram1935_checked box27686_23_gram1938_checked

def box27686_23_gram1926 : Tree 12 := .split 2 0x43a7a371 1 7 (-60200440474821) box27686_23_gram1927 box27686_23_gram1934
theorem box27686_23_gram1926_checked : box27686_23_gram1926.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1912_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1926_run box27686_23_gram1926_left_eq box27686_23_gram1926_right_eq box27686_23_gram1927_checked box27686_23_gram1934_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
