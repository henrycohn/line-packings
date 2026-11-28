module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

/-! # Gram checks for row 27689 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram4_right.bind (run row27689Orientation.signs 8 0x321052a3213032102130a38732717531))).map Grid.toRows)
private def box27689_11_gram32_run0 : Option (Grid 12) := box27689_11_gram32_run0Rows.map Grid.ofRows
private theorem box27689_11_gram32_run0_eq : (box27689_11_gram4_right.bind (run row27689Orientation.signs 8 0x321052a3213032102130a38732717531)) = box27689_11_gram32_run0 := by decide +kernel

private theorem box27689_11_gram32_run : box27689_11_gram4_right.bind (run row27689Orientation.signs 8 0x321052a3213032102130a38732717531) = box27689_11_gram32_run0 :=
  box27689_11_gram32_run0_eq

private def box27689_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram32_run0 0 0 1 7 (-92663385251509) false).map Grid.toRows)
private def box27689_11_gram32_left : Option (Grid 12) := box27689_11_gram32_leftRows.map Grid.ofRows
private theorem box27689_11_gram32_left_eq : splitChild? row27689Orientation.signs box27689_11_gram32_run0 0 0 1 7 (-92663385251509) false = box27689_11_gram32_left := by decide +kernel

private def box27689_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram32_run0 0 0 1 7 (-92663385251509) true).map Grid.toRows)
private def box27689_11_gram32_right : Option (Grid 12) := box27689_11_gram32_rightRows.map Grid.ofRows
private theorem box27689_11_gram32_right_eq : splitChild? row27689Orientation.signs box27689_11_gram32_run0 0 0 1 7 (-92663385251509) true = box27689_11_gram32_right := by decide +kernel

private def box27689_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram32_left.bind (run row27689Orientation.signs 10 0x75a375327531321073a552a32173753232717531))).map Grid.toRows)
private def box27689_11_gram33_run0 : Option (Grid 12) := box27689_11_gram33_run0Rows.map Grid.ofRows
private theorem box27689_11_gram33_run0_eq : (box27689_11_gram32_left.bind (run row27689Orientation.signs 10 0x75a375327531321073a552a32173753232717531)) = box27689_11_gram33_run0 := by decide +kernel

private theorem box27689_11_gram33_run : box27689_11_gram32_left.bind (run row27689Orientation.signs 10 0x75a375327531321073a552a32173753232717531) = box27689_11_gram33_run0 :=
  box27689_11_gram33_run0_eq

def box27689_11_gram33 : Tree 12 := .close 10 0x75a375327531321073a552a32173753232717531
private theorem box27689_11_gram33_checked : box27689_11_gram33.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram33_run (by decide +kernel)

private def box27689_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram32_right.bind (run row27689Orientation.signs 1 0x8671))).map Grid.toRows)
private def box27689_11_gram34_run0 : Option (Grid 12) := box27689_11_gram34_run0Rows.map Grid.ofRows
private theorem box27689_11_gram34_run0_eq : (box27689_11_gram32_right.bind (run row27689Orientation.signs 1 0x8671)) = box27689_11_gram34_run0 := by decide +kernel

private theorem box27689_11_gram34_run : box27689_11_gram32_right.bind (run row27689Orientation.signs 1 0x8671) = box27689_11_gram34_run0 :=
  box27689_11_gram34_run0_eq

private def box27689_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram34_run0 0 0 3 7 (96597973334866) false).map Grid.toRows)
private def box27689_11_gram34_left : Option (Grid 12) := box27689_11_gram34_leftRows.map Grid.ofRows
private theorem box27689_11_gram34_left_eq : splitChild? row27689Orientation.signs box27689_11_gram34_run0 0 0 3 7 (96597973334866) false = box27689_11_gram34_left := by decide +kernel

private def box27689_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram34_run0 0 0 3 7 (96597973334866) true).map Grid.toRows)
private def box27689_11_gram34_right : Option (Grid 12) := box27689_11_gram34_rightRows.map Grid.ofRows
private theorem box27689_11_gram34_right_eq : splitChild? row27689Orientation.signs box27689_11_gram34_run0 0 0 3 7 (96597973334866) true = box27689_11_gram34_right := by decide +kernel

private def box27689_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram34_left.bind (run row27689Orientation.signs 32 0xa387b375617575a38273a07380737153a053805385715471537173517031762132a02180a387617575a37153a053805353717351a38775a3a27382738073715353717351a3876185618475a3857353717351327085a7a387648575a3b57385738173a07353717351705154317031503143a7a38775a354715371735185a7a38775a353717351a38775a353717351a051a38775a35371735175a35073a153537175a3b387a387a187))).map Grid.toRows)
private def box27689_11_gram35_run0 : Option (Grid 12) := box27689_11_gram35_run0Rows.map Grid.ofRows
private theorem box27689_11_gram35_run0_eq : (box27689_11_gram34_left.bind (run row27689Orientation.signs 32 0xa387b375617575a38273a07380737153a053805385715471537173517031762132a02180a387617575a37153a053805353717351a38775a3a27382738073715353717351a3876185618475a3857353717351327085a7a387648575a3b57385738173a07353717351705154317031503143a7a38775a354715371735185a7a38775a353717351a38775a353717351a051a38775a35371735175a35073a153537175a3b387a387a187)) = box27689_11_gram35_run0 := by decide +kernel

private def box27689_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram35_run0.bind (run row27689Orientation.signs 32 0xa387b375617575a38273a07380737153a053805385715471537173517031762132a02180a387617575a37153a053805353717351a38775a3a27382738073715353717351a3876185618475a3857353717351327085a7a387648575a3b57385738173a07353717351))).map Grid.toRows)
private def box27689_11_gram35_run32 : Option (Grid 12) := box27689_11_gram35_run32Rows.map Grid.ofRows
private theorem box27689_11_gram35_run32_eq : (box27689_11_gram35_run0.bind (run row27689Orientation.signs 32 0xa387b375617575a38273a07380737153a053805385715471537173517031762132a02180a387617575a37153a053805353717351a38775a3a27382738073715353717351a3876185618475a3857353717351327085a7a387648575a3b57385738173a07353717351)) = box27689_11_gram35_run32 := by decide +kernel

private def box27689_11_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram35_run32.bind (run row27689Orientation.signs 20 0xa387b375617575a38273a07380737153a053805385715471537173517031762132a02180a3876175))).map Grid.toRows)
private def box27689_11_gram35_run64 : Option (Grid 12) := box27689_11_gram35_run64Rows.map Grid.ofRows
private theorem box27689_11_gram35_run64_eq : (box27689_11_gram35_run32.bind (run row27689Orientation.signs 20 0xa387b375617575a38273a07380737153a053805385715471537173517031762132a02180a3876175)) = box27689_11_gram35_run64 := by decide +kernel

private theorem box27689_11_gram35_run : box27689_11_gram34_left.bind (run row27689Orientation.signs 84 0xa387b375617575a38273a07380737153a053805385715471537173517031762132a02180a387617575a37153a053805353717351a38775a3a27382738073715353717351a3876185618475a3857353717351327085a7a387648575a3b57385738173a07353717351705154317031503143a7a38775a354715371735185a7a38775a353717351a38775a353717351a051a38775a35371735175a35073a153537175a3b387a387a187) = box27689_11_gram35_run64 :=
  run_from_eq row27689Orientation.signs 32 52 0xa387b375617575a38273a07380737153a053805385715471537173517031762132a02180a387617575a37153a053805353717351a38775a3a27382738073715353717351a3876185618475a3857353717351327085a7a387648575a3b57385738173a07353717351705154317031503143a7a38775a354715371735185a7a38775a353717351a38775a353717351a051a38775a35371735175a35073a153537175a3b387a387a187 box27689_11_gram35_run0_eq (run_from_eq row27689Orientation.signs 32 20 0xa387b375617575a38273a07380737153a053805385715471537173517031762132a02180a387617575a37153a053805353717351a38775a3a27382738073715353717351a3876185618475a3857353717351327085a7a387648575a3b57385738173a07353717351 box27689_11_gram35_run32_eq (box27689_11_gram35_run64_eq))

private def box27689_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram35_run64 0 0 1 7 (-80492652731175) false).map Grid.toRows)
private def box27689_11_gram35_left : Option (Grid 12) := box27689_11_gram35_leftRows.map Grid.ofRows
private theorem box27689_11_gram35_left_eq : splitChild? row27689Orientation.signs box27689_11_gram35_run64 0 0 1 7 (-80492652731175) false = box27689_11_gram35_left := by decide +kernel

private def box27689_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram35_run64 0 0 1 7 (-80492652731175) true).map Grid.toRows)
private def box27689_11_gram35_right : Option (Grid 12) := box27689_11_gram35_rightRows.map Grid.ofRows
private theorem box27689_11_gram35_right_eq : splitChild? row27689Orientation.signs box27689_11_gram35_run64 0 0 1 7 (-80492652731175) true = box27689_11_gram35_right := by decide +kernel

private def box27689_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram35_left.bind (run row27689Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27689_11_gram36_run0 : Option (Grid 12) := box27689_11_gram36_run0Rows.map Grid.ofRows
private theorem box27689_11_gram36_run0_eq : (box27689_11_gram35_left.bind (run row27689Orientation.signs 1 0x7531)) = box27689_11_gram36_run0 := by decide +kernel

private theorem box27689_11_gram36_run : box27689_11_gram35_left.bind (run row27689Orientation.signs 1 0x7531) = box27689_11_gram36_run0 :=
  box27689_11_gram36_run0_eq

def box27689_11_gram36 : Tree 12 := .close 1 0x7531
private theorem box27689_11_gram36_checked : box27689_11_gram36.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram36_run (by decide +kernel)

private def box27689_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram35_right.bind (run row27689Orientation.signs 32 0xb084b0548073b562b481b2815471b2618261735170314031b490218084a7b1767685617575a3b193b08385738273527381738073805391439043b07286b18571a4715371b2617351435170515431703150314031762121803270a387a187b176b375617575a3b193b573827381738073a15380539143857154715371437173514351705170315031762132a02180))).map Grid.toRows)
private def box27689_11_gram37_run0 : Option (Grid 12) := box27689_11_gram37_run0Rows.map Grid.ofRows
private theorem box27689_11_gram37_run0_eq : (box27689_11_gram35_right.bind (run row27689Orientation.signs 32 0xb084b0548073b562b481b2815471b2618261735170314031b490218084a7b1767685617575a3b193b08385738273527381738073805391439043b07286b18571a4715371b2617351435170515431703150314031762121803270a387a187b176b375617575a3b193b573827381738073a15380539143857154715371437173514351705170315031762132a02180)) = box27689_11_gram37_run0 := by decide +kernel

private def box27689_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram37_run0.bind (run row27689Orientation.signs 32 0xb084b0548073b562b481b2815471b2618261735170314031b490218084a7b1767685617575a3b193b08385738273527381738073805391439043b07286b18571a4715371b2617351435170515431))).map Grid.toRows)
private def box27689_11_gram37_run32 : Option (Grid 12) := box27689_11_gram37_run32Rows.map Grid.ofRows
private theorem box27689_11_gram37_run32_eq : (box27689_11_gram37_run0.bind (run row27689Orientation.signs 32 0xb084b0548073b562b481b2815471b2618261735170314031b490218084a7b1767685617575a3b193b08385738273527381738073805391439043b07286b18571a4715371b2617351435170515431)) = box27689_11_gram37_run32 := by decide +kernel

private def box27689_11_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram37_run32.bind (run row27689Orientation.signs 7 0xb084b0548073b562b481b2815471))).map Grid.toRows)
private def box27689_11_gram37_run64 : Option (Grid 12) := box27689_11_gram37_run64Rows.map Grid.ofRows
private theorem box27689_11_gram37_run64_eq : (box27689_11_gram37_run32.bind (run row27689Orientation.signs 7 0xb084b0548073b562b481b2815471)) = box27689_11_gram37_run64 := by decide +kernel

private theorem box27689_11_gram37_run : box27689_11_gram35_right.bind (run row27689Orientation.signs 71 0xb084b0548073b562b481b2815471b2618261735170314031b490218084a7b1767685617575a3b193b08385738273527381738073805391439043b07286b18571a4715371b2617351435170515431703150314031762121803270a387a187b176b375617575a3b193b573827381738073a15380539143857154715371437173514351705170315031762132a02180) = box27689_11_gram37_run64 :=
  run_from_eq row27689Orientation.signs 32 39 0xb084b0548073b562b481b2815471b2618261735170314031b490218084a7b1767685617575a3b193b08385738273527381738073805391439043b07286b18571a4715371b2617351435170515431703150314031762121803270a387a187b176b375617575a3b193b573827381738073a15380539143857154715371437173514351705170315031762132a02180 box27689_11_gram37_run0_eq (run_from_eq row27689Orientation.signs 32 7 0xb084b0548073b562b481b2815471b2618261735170314031b490218084a7b1767685617575a3b193b08385738273527381738073805391439043b07286b18571a4715371b2617351435170515431 box27689_11_gram37_run32_eq (box27689_11_gram37_run64_eq))

def box27689_11_gram37 : Tree 12 := .close 71 0xb084b0548073b562b481b2815471b2618261735170314031b490218084a7b1767685617575a3b193b08385738273527381738073805391439043b07286b18571a4715371b2617351435170515431703150314031762121803270a387a187b176b375617575a3b193b573827381738073a15380539143857154715371437173514351705170315031762132a02180
private theorem box27689_11_gram37_checked : box27689_11_gram37.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram37_run (by decide +kernel)

def box27689_11_gram35 : Tree 12 := .split 84 0xa387b375617575a38273a07380737153a053805385715471537173517031762132a02180a387617575a37153a053805353717351a38775a3a27382738073715353717351a3876185618475a3857353717351327085a7a387648575a3b57385738173a07353717351705154317031503143a7a38775a354715371735185a7a38775a353717351a38775a353717351a051a38775a35371735175a35073a153537175a3b387a387a187 1 7 (-80492652731175) box27689_11_gram36 box27689_11_gram37
private theorem box27689_11_gram35_checked : box27689_11_gram35.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram35_run box27689_11_gram35_left_eq box27689_11_gram35_right_eq box27689_11_gram36_checked box27689_11_gram37_checked

private def box27689_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram34_right.bind (run row27689Orientation.signs 7 0x75a37521213053a7a38732717531))).map Grid.toRows)
private def box27689_11_gram38_run0 : Option (Grid 12) := box27689_11_gram38_run0Rows.map Grid.ofRows
private theorem box27689_11_gram38_run0_eq : (box27689_11_gram34_right.bind (run row27689Orientation.signs 7 0x75a37521213053a7a38732717531)) = box27689_11_gram38_run0 := by decide +kernel

private theorem box27689_11_gram38_run : box27689_11_gram34_right.bind (run row27689Orientation.signs 7 0x75a37521213053a7a38732717531) = box27689_11_gram38_run0 :=
  box27689_11_gram38_run0_eq

def box27689_11_gram38 : Tree 12 := .close 7 0x75a37521213053a7a38732717531
private theorem box27689_11_gram38_checked : box27689_11_gram38.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram38_run (by decide +kernel)

def box27689_11_gram34 : Tree 12 := .split 1 0x8671 3 7 (96597973334866) box27689_11_gram35 box27689_11_gram38
private theorem box27689_11_gram34_checked : box27689_11_gram34.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram34_run box27689_11_gram34_left_eq box27689_11_gram34_right_eq box27689_11_gram35_checked box27689_11_gram38_checked

def box27689_11_gram32 : Tree 12 := .split 8 0x321052a3213032102130a38732717531 1 7 (-92663385251509) box27689_11_gram33 box27689_11_gram34
theorem box27689_11_gram32_checked : box27689_11_gram32.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram32_run box27689_11_gram32_left_eq box27689_11_gram32_right_eq box27689_11_gram33_checked box27689_11_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
