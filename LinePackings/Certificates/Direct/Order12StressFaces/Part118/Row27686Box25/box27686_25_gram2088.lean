module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram2088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2046_right.bind (run row27686Orientation.signs 2 0x75a1a351))).map Grid.toRows)
private def box27686_25_gram2088_run0 : Option (Grid 12) := box27686_25_gram2088_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2088_run0_eq : (box27686_25_gram2046_right.bind (run row27686Orientation.signs 2 0x75a1a351)) = box27686_25_gram2088_run0 := by decide +kernel

private theorem box27686_25_gram2088_run : box27686_25_gram2046_right.bind (run row27686Orientation.signs 2 0x75a1a351) = box27686_25_gram2088_run0 :=
  box27686_25_gram2088_run0_eq

private def box27686_25_gram2088_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2088_run0 0 0 3 7 (90524212283026) false).map Grid.toRows)
private def box27686_25_gram2088_left : Option (Grid 12) := box27686_25_gram2088_leftRows.map Grid.ofRows
private theorem box27686_25_gram2088_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2088_run0 0 0 3 7 (90524212283026) false = box27686_25_gram2088_left := by decide +kernel

private def box27686_25_gram2088_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2088_run0 0 0 3 7 (90524212283026) true).map Grid.toRows)
private def box27686_25_gram2088_right : Option (Grid 12) := box27686_25_gram2088_rightRows.map Grid.ofRows
private theorem box27686_25_gram2088_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2088_run0 0 0 3 7 (90524212283026) true = box27686_25_gram2088_right := by decide +kernel

private def box27686_25_gram2089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2088_left.bind (run row27686Orientation.signs 4 0x507375a391737031))).map Grid.toRows)
private def box27686_25_gram2089_run0 : Option (Grid 12) := box27686_25_gram2089_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2089_run0_eq : (box27686_25_gram2088_left.bind (run row27686Orientation.signs 4 0x507375a391737031)) = box27686_25_gram2089_run0 := by decide +kernel

private theorem box27686_25_gram2089_run : box27686_25_gram2088_left.bind (run row27686Orientation.signs 4 0x507375a391737031) = box27686_25_gram2089_run0 :=
  box27686_25_gram2089_run0_eq

private def box27686_25_gram2089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2089_run0 0 0 1 10 (185908604231444) false).map Grid.toRows)
private def box27686_25_gram2089_left : Option (Grid 12) := box27686_25_gram2089_leftRows.map Grid.ofRows
private theorem box27686_25_gram2089_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2089_run0 0 0 1 10 (185908604231444) false = box27686_25_gram2089_left := by decide +kernel

private def box27686_25_gram2089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2089_run0 0 0 1 10 (185908604231444) true).map Grid.toRows)
private def box27686_25_gram2089_right : Option (Grid 12) := box27686_25_gram2089_rightRows.map Grid.ofRows
private theorem box27686_25_gram2089_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2089_run0 0 0 1 10 (185908604231444) true = box27686_25_gram2089_right := by decide +kernel

private def box27686_25_gram2090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2089_left.bind (run row27686Orientation.signs 3 0x80a1a0513210))).map Grid.toRows)
private def box27686_25_gram2090_run0 : Option (Grid 12) := box27686_25_gram2090_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2090_run0_eq : (box27686_25_gram2089_left.bind (run row27686Orientation.signs 3 0x80a1a0513210)) = box27686_25_gram2090_run0 := by decide +kernel

private theorem box27686_25_gram2090_run : box27686_25_gram2089_left.bind (run row27686Orientation.signs 3 0x80a1a0513210) = box27686_25_gram2090_run0 :=
  box27686_25_gram2090_run0_eq

private def box27686_25_gram2090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2090_run0 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram2090_left : Option (Grid 12) := box27686_25_gram2090_leftRows.map Grid.ofRows
private theorem box27686_25_gram2090_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2090_run0 0 0 1 7 (-95180821442664) false = box27686_25_gram2090_left := by decide +kernel

private def box27686_25_gram2090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2090_run0 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram2090_right : Option (Grid 12) := box27686_25_gram2090_rightRows.map Grid.ofRows
private theorem box27686_25_gram2090_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2090_run0 0 0 1 7 (-95180821442664) true = box27686_25_gram2090_right := by decide +kernel

private def box27686_25_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2090_left.bind (run row27686Orientation.signs 4 0xa573537173517531))).map Grid.toRows)
private def box27686_25_gram2091_run0 : Option (Grid 12) := box27686_25_gram2091_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2091_run0_eq : (box27686_25_gram2090_left.bind (run row27686Orientation.signs 4 0xa573537173517531)) = box27686_25_gram2091_run0 := by decide +kernel

private theorem box27686_25_gram2091_run : box27686_25_gram2090_left.bind (run row27686Orientation.signs 4 0xa573537173517531) = box27686_25_gram2091_run0 :=
  box27686_25_gram2091_run0_eq

def box27686_25_gram2091 : Tree 12 := .close 4 0xa573537173517531
private theorem box27686_25_gram2091_checked : box27686_25_gram2091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2090_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2091_run (by decide +kernel)

private def box27686_25_gram2092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2090_right.bind (run row27686Orientation.signs 29 0x75a3a2735371a35132a032a775a3a2735371a35132a032a775a3a2735371a35175a35371a35132a075a3a2735371a35175a3a471637153719741))).map Grid.toRows)
private def box27686_25_gram2092_run0 : Option (Grid 12) := box27686_25_gram2092_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2092_run0_eq : (box27686_25_gram2090_right.bind (run row27686Orientation.signs 29 0x75a3a2735371a35132a032a775a3a2735371a35132a032a775a3a2735371a35175a35371a35132a075a3a2735371a35175a3a471637153719741)) = box27686_25_gram2092_run0 := by decide +kernel

private theorem box27686_25_gram2092_run : box27686_25_gram2090_right.bind (run row27686Orientation.signs 29 0x75a3a2735371a35132a032a775a3a2735371a35132a032a775a3a2735371a35175a35371a35132a075a3a2735371a35175a3a471637153719741) = box27686_25_gram2092_run0 :=
  box27686_25_gram2092_run0_eq

private def box27686_25_gram2092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2092_run0 0 0 3 7 (78717578518465) false).map Grid.toRows)
private def box27686_25_gram2092_left : Option (Grid 12) := box27686_25_gram2092_leftRows.map Grid.ofRows
private theorem box27686_25_gram2092_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2092_run0 0 0 3 7 (78717578518465) false = box27686_25_gram2092_left := by decide +kernel

private def box27686_25_gram2092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2092_run0 0 0 3 7 (78717578518465) true).map Grid.toRows)
private def box27686_25_gram2092_right : Option (Grid 12) := box27686_25_gram2092_rightRows.map Grid.ofRows
private theorem box27686_25_gram2092_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2092_run0 0 0 3 7 (78717578518465) true = box27686_25_gram2092_right := by decide +kernel

private def box27686_25_gram2093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2092_left.bind (run row27686Orientation.signs 32 0x84a743a732a7617587a375a381a3a2735371a451a3517621213032a775a3a2735371a35132a032a775a3a2735371a351a05132a032a775a3a2735371a3515431503132a775a35371a35175a35371a35132a061a575a3a273a65376a25371a351a0515031a621632132a0213032a761a575a3a273a65363525371a35132a043a732a775a3a27352735371a351a051503132a032a7a67575a3a27363725371a351a051503132a032a775a3a27376a25371a351a051503132a032a775a3a2735371a35132a0))).map Grid.toRows)
private def box27686_25_gram2093_run0 : Option (Grid 12) := box27686_25_gram2093_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2093_run0_eq : (box27686_25_gram2092_left.bind (run row27686Orientation.signs 32 0x84a743a732a7617587a375a381a3a2735371a451a3517621213032a775a3a2735371a35132a032a775a3a2735371a351a05132a032a775a3a2735371a3515431503132a775a35371a35175a35371a35132a061a575a3a273a65376a25371a351a0515031a621632132a0213032a761a575a3a273a65363525371a35132a043a732a775a3a27352735371a351a051503132a032a7a67575a3a27363725371a351a051503132a032a775a3a27376a25371a351a051503132a032a775a3a2735371a35132a0)) = box27686_25_gram2093_run0 := by decide +kernel

private def box27686_25_gram2093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2093_run0.bind (run row27686Orientation.signs 32 0x84a743a732a7617587a375a381a3a2735371a451a3517621213032a775a3a2735371a35132a032a775a3a2735371a351a05132a032a775a3a2735371a3515431503132a775a35371a35175a35371a35132a061a575a3a273a65376a25371a351a0515031a621632132a0213032a761a575a3a273a65363525371a35132a043a732a775a3))).map Grid.toRows)
private def box27686_25_gram2093_run32 : Option (Grid 12) := box27686_25_gram2093_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2093_run32_eq : (box27686_25_gram2093_run0.bind (run row27686Orientation.signs 32 0x84a743a732a7617587a375a381a3a2735371a451a3517621213032a775a3a2735371a35132a032a775a3a2735371a351a05132a032a775a3a2735371a3515431503132a775a35371a35175a35371a35132a061a575a3a273a65376a25371a351a0515031a621632132a0213032a761a575a3a273a65363525371a35132a043a732a775a3)) = box27686_25_gram2093_run32 := by decide +kernel

private def box27686_25_gram2093_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2093_run32.bind (run row27686Orientation.signs 32 0x84a743a732a7617587a375a381a3a2735371a451a3517621213032a775a3a2735371a35132a032a775a3a2735371a351a05132a032a775a3a2735371a3515431503132a7))).map Grid.toRows)
private def box27686_25_gram2093_run64 : Option (Grid 12) := box27686_25_gram2093_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2093_run64_eq : (box27686_25_gram2093_run32.bind (run row27686Orientation.signs 32 0x84a743a732a7617587a375a381a3a2735371a451a3517621213032a775a3a2735371a35132a032a775a3a2735371a351a05132a032a775a3a2735371a3515431503132a7)) = box27686_25_gram2093_run64 := by decide +kernel

private def box27686_25_gram2093_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2093_run64.bind (run row27686Orientation.signs 2 0x84a743a7))).map Grid.toRows)
private def box27686_25_gram2093_run96 : Option (Grid 12) := box27686_25_gram2093_run96Rows.map Grid.ofRows
private theorem box27686_25_gram2093_run96_eq : (box27686_25_gram2093_run64.bind (run row27686Orientation.signs 2 0x84a743a7)) = box27686_25_gram2093_run96 := by decide +kernel

private theorem box27686_25_gram2093_run : box27686_25_gram2092_left.bind (run row27686Orientation.signs 98 0x84a743a732a7617587a375a381a3a2735371a451a3517621213032a775a3a2735371a35132a032a775a3a2735371a351a05132a032a775a3a2735371a3515431503132a775a35371a35175a35371a35132a061a575a3a273a65376a25371a351a0515031a621632132a0213032a761a575a3a273a65363525371a35132a043a732a775a3a27352735371a351a051503132a032a7a67575a3a27363725371a351a051503132a032a775a3a27376a25371a351a051503132a032a775a3a2735371a35132a0) = box27686_25_gram2093_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x84a743a732a7617587a375a381a3a2735371a451a3517621213032a775a3a2735371a35132a032a775a3a2735371a351a05132a032a775a3a2735371a3515431503132a775a35371a35175a35371a35132a061a575a3a273a65376a25371a351a0515031a621632132a0213032a761a575a3a273a65363525371a35132a043a732a775a3a27352735371a351a051503132a032a7a67575a3a27363725371a351a051503132a032a775a3a27376a25371a351a051503132a032a775a3a2735371a35132a0 box27686_25_gram2093_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x84a743a732a7617587a375a381a3a2735371a451a3517621213032a775a3a2735371a35132a032a775a3a2735371a351a05132a032a775a3a2735371a3515431503132a775a35371a35175a35371a35132a061a575a3a273a65376a25371a351a0515031a621632132a0213032a761a575a3a273a65363525371a35132a043a732a775a3 box27686_25_gram2093_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x84a743a732a7617587a375a381a3a2735371a451a3517621213032a775a3a2735371a35132a032a775a3a2735371a351a05132a032a775a3a2735371a3515431503132a7 box27686_25_gram2093_run64_eq (box27686_25_gram2093_run96_eq)))

private def box27686_25_gram2093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2093_run96 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram2093_left : Option (Grid 12) := box27686_25_gram2093_leftRows.map Grid.ofRows
private theorem box27686_25_gram2093_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2093_run96 0 0 1 7 (-83839848594067) false = box27686_25_gram2093_left := by decide +kernel

private def box27686_25_gram2093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2093_run96 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram2093_right : Option (Grid 12) := box27686_25_gram2093_rightRows.map Grid.ofRows
private theorem box27686_25_gram2093_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2093_run96 0 0 1 7 (-83839848594067) true = box27686_25_gram2093_right := by decide +kernel

private def box27686_25_gram2094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2093_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_25_gram2094_run0 : Option (Grid 12) := box27686_25_gram2094_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2094_run0_eq : (box27686_25_gram2093_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_25_gram2094_run0 := by decide +kernel

private theorem box27686_25_gram2094_run : box27686_25_gram2093_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_25_gram2094_run0 :=
  box27686_25_gram2094_run0_eq

def box27686_25_gram2094 : Tree 12 := .close 2 0xa1757531
private theorem box27686_25_gram2094_checked : box27686_25_gram2094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2093_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2094_run (by decide +kernel)

private def box27686_25_gram2095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2093_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a396835371a351862176219840213086b996b832a798b696756375617575a381a380a3a2738273954380a1847154715371a351a051543150314031862176216321327098409740213086b943a732a79576617587a375a381a380a3a27382739543a07280a1967184715371a351a0517051503140317621327098409740213043a732a7617587a375a381a380a3a0739143a072a471847153714371a3517051703150314031762132a02130))).map Grid.toRows)
private def box27686_25_gram2095_run0 : Option (Grid 12) := box27686_25_gram2095_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2095_run0_eq : (box27686_25_gram2093_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a396835371a351862176219840213086b996b832a798b696756375617575a381a380a3a2738273954380a1847154715371a351a051543150314031862176216321327098409740213086b943a732a79576617587a375a381a380a3a27382739543a07280a1967184715371a351a0517051503140317621327098409740213043a732a7617587a375a381a380a3a0739143a072a471847153714371a3517051703150314031762132a02130)) = box27686_25_gram2095_run0 := by decide +kernel

private def box27686_25_gram2095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2095_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a396835371a351862176219840213086b996b832a798b696756375617575a381a380a3a2738273954380a1847154715371a351a051543150314031862176216321327098409740213086b943a732a79576617587a375a381a380a3a27382739543a07280a1967184715371))).map Grid.toRows)
private def box27686_25_gram2095_run32 : Option (Grid 12) := box27686_25_gram2095_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2095_run32_eq : (box27686_25_gram2095_run0.bind (run row27686Orientation.signs 32 0x63b8b39898b6637575a396835371a351862176219840213086b996b832a798b696756375617575a381a380a3a2738273954380a1847154715371a351a051543150314031862176216321327098409740213086b943a732a79576617587a375a381a380a3a27382739543a07280a1967184715371)) = box27686_25_gram2095_run32 := by decide +kernel

private def box27686_25_gram2095_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2095_run32.bind (run row27686Orientation.signs 26 0x63b8b39898b6637575a396835371a351862176219840213086b996b832a798b696756375617575a381a380a3a2738273954380a1))).map Grid.toRows)
private def box27686_25_gram2095_run64 : Option (Grid 12) := box27686_25_gram2095_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2095_run64_eq : (box27686_25_gram2095_run32.bind (run row27686Orientation.signs 26 0x63b8b39898b6637575a396835371a351862176219840213086b996b832a798b696756375617575a381a380a3a2738273954380a1)) = box27686_25_gram2095_run64 := by decide +kernel

private theorem box27686_25_gram2095_run : box27686_25_gram2093_right.bind (run row27686Orientation.signs 90 0x63b8b39898b6637575a396835371a351862176219840213086b996b832a798b696756375617575a381a380a3a2738273954380a1847154715371a351a051543150314031862176216321327098409740213086b943a732a79576617587a375a381a380a3a27382739543a07280a1967184715371a351a0517051503140317621327098409740213043a732a7617587a375a381a380a3a0739143a072a471847153714371a3517051703150314031762132a02130) = box27686_25_gram2095_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x63b8b39898b6637575a396835371a351862176219840213086b996b832a798b696756375617575a381a380a3a2738273954380a1847154715371a351a051543150314031862176216321327098409740213086b943a732a79576617587a375a381a380a3a27382739543a07280a1967184715371a351a0517051503140317621327098409740213043a732a7617587a375a381a380a3a0739143a072a471847153714371a3517051703150314031762132a02130 box27686_25_gram2095_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x63b8b39898b6637575a396835371a351862176219840213086b996b832a798b696756375617575a381a380a3a2738273954380a1847154715371a351a051543150314031862176216321327098409740213086b943a732a79576617587a375a381a380a3a27382739543a07280a1967184715371 box27686_25_gram2095_run32_eq (box27686_25_gram2095_run64_eq))

def box27686_25_gram2095 : Tree 12 := .close 90 0x63b8b39898b6637575a396835371a351862176219840213086b996b832a798b696756375617575a381a380a3a2738273954380a1847154715371a351a051543150314031862176216321327098409740213086b943a732a79576617587a375a381a380a3a27382739543a07280a1967184715371a351a0517051503140317621327098409740213043a732a7617587a375a381a380a3a0739143a072a471847153714371a3517051703150314031762132a02130
private theorem box27686_25_gram2095_checked : box27686_25_gram2095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2093_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2095_run (by decide +kernel)

def box27686_25_gram2093 : Tree 12 := .split 98 0x84a743a732a7617587a375a381a3a2735371a451a3517621213032a775a3a2735371a35132a032a775a3a2735371a351a05132a032a775a3a2735371a3515431503132a775a35371a35175a35371a35132a061a575a3a273a65376a25371a351a0515031a621632132a0213032a761a575a3a273a65363525371a35132a043a732a775a3a27352735371a351a051503132a032a7a67575a3a27363725371a351a051503132a032a775a3a27376a25371a351a051503132a032a775a3a2735371a35132a0 1 7 (-83839848594067) box27686_25_gram2094 box27686_25_gram2095
private theorem box27686_25_gram2093_checked : box27686_25_gram2093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2092_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2093_run box27686_25_gram2093_left_eq box27686_25_gram2093_right_eq box27686_25_gram2094_checked box27686_25_gram2095_checked

private def box27686_25_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2092_right.bind (run row27686Orientation.signs 3 0x71a5a1757531))).map Grid.toRows)
private def box27686_25_gram2096_run0 : Option (Grid 12) := box27686_25_gram2096_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2096_run0_eq : (box27686_25_gram2092_right.bind (run row27686Orientation.signs 3 0x71a5a1757531)) = box27686_25_gram2096_run0 := by decide +kernel

private theorem box27686_25_gram2096_run : box27686_25_gram2092_right.bind (run row27686Orientation.signs 3 0x71a5a1757531) = box27686_25_gram2096_run0 :=
  box27686_25_gram2096_run0_eq

def box27686_25_gram2096 : Tree 12 := .close 3 0x71a5a1757531
private theorem box27686_25_gram2096_checked : box27686_25_gram2096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2092_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2096_run (by decide +kernel)

def box27686_25_gram2092 : Tree 12 := .split 29 0x75a3a2735371a35132a032a775a3a2735371a35132a032a775a3a2735371a35175a35371a35132a075a3a2735371a35175a3a471637153719741 3 7 (78717578518465) box27686_25_gram2093 box27686_25_gram2096
private theorem box27686_25_gram2092_checked : box27686_25_gram2092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2090_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2092_run box27686_25_gram2092_left_eq box27686_25_gram2092_right_eq box27686_25_gram2093_checked box27686_25_gram2096_checked

def box27686_25_gram2090 : Tree 12 := .split 3 0x80a1a0513210 1 7 (-95180821442664) box27686_25_gram2091 box27686_25_gram2092
private theorem box27686_25_gram2090_checked : box27686_25_gram2090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2089_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2090_run box27686_25_gram2090_left_eq box27686_25_gram2090_right_eq box27686_25_gram2091_checked box27686_25_gram2092_checked

private def box27686_25_gram2097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2089_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_25_gram2097_run0 : Option (Grid 12) := box27686_25_gram2097_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2097_run0_eq : (box27686_25_gram2089_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_25_gram2097_run0 := by decide +kernel

private theorem box27686_25_gram2097_run : box27686_25_gram2089_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_25_gram2097_run0 :=
  box27686_25_gram2097_run0_eq

def box27686_25_gram2097 : Tree 12 := .close 1 0xa031
private theorem box27686_25_gram2097_checked : box27686_25_gram2097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2089_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2097_run (by decide +kernel)

def box27686_25_gram2089 : Tree 12 := .split 4 0x507375a391737031 1 10 (185908604231444) box27686_25_gram2090 box27686_25_gram2097
private theorem box27686_25_gram2089_checked : box27686_25_gram2089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2088_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2089_run box27686_25_gram2089_left_eq box27686_25_gram2089_right_eq box27686_25_gram2090_checked box27686_25_gram2097_checked

private def box27686_25_gram2098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2088_right.bind (run row27686Orientation.signs 3 0xa17575a37531))).map Grid.toRows)
private def box27686_25_gram2098_run0 : Option (Grid 12) := box27686_25_gram2098_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2098_run0_eq : (box27686_25_gram2088_right.bind (run row27686Orientation.signs 3 0xa17575a37531)) = box27686_25_gram2098_run0 := by decide +kernel

private theorem box27686_25_gram2098_run : box27686_25_gram2088_right.bind (run row27686Orientation.signs 3 0xa17575a37531) = box27686_25_gram2098_run0 :=
  box27686_25_gram2098_run0_eq

def box27686_25_gram2098 : Tree 12 := .close 3 0xa17575a37531
private theorem box27686_25_gram2098_checked : box27686_25_gram2098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2088_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2098_run (by decide +kernel)

def box27686_25_gram2088 : Tree 12 := .split 2 0x75a1a351 3 7 (90524212283026) box27686_25_gram2089 box27686_25_gram2098
theorem box27686_25_gram2088_checked : box27686_25_gram2088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2046_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2088_run box27686_25_gram2088_left_eq box27686_25_gram2088_right_eq box27686_25_gram2089_checked box27686_25_gram2098_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
