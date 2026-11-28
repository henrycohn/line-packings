module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box10.Bounds

/-! # Gram checks for row 27689 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram4_right.bind (run row27689Orientation.signs 9 0x321052a32130321021303210a38732717531))).map Grid.toRows)
private def box27689_10_gram24_run0 : Option (Grid 12) := box27689_10_gram24_run0Rows.map Grid.ofRows
private theorem box27689_10_gram24_run0_eq : (box27689_10_gram4_right.bind (run row27689Orientation.signs 9 0x321052a32130321021303210a38732717531)) = box27689_10_gram24_run0 := by decide +kernel

private theorem box27689_10_gram24_run : box27689_10_gram4_right.bind (run row27689Orientation.signs 9 0x321052a32130321021303210a38732717531) = box27689_10_gram24_run0 :=
  box27689_10_gram24_run0_eq

private def box27689_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram24_run0 0 0 1 7 (-92325316922573) false).map Grid.toRows)
private def box27689_10_gram24_left : Option (Grid 12) := box27689_10_gram24_leftRows.map Grid.ofRows
private theorem box27689_10_gram24_left_eq : splitChild? row27689Orientation.signs box27689_10_gram24_run0 0 0 1 7 (-92325316922573) false = box27689_10_gram24_left := by decide +kernel

private def box27689_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram24_run0 0 0 1 7 (-92325316922573) true).map Grid.toRows)
private def box27689_10_gram24_right : Option (Grid 12) := box27689_10_gram24_rightRows.map Grid.ofRows
private theorem box27689_10_gram24_right_eq : splitChild? row27689Orientation.signs box27689_10_gram24_run0 0 0 1 7 (-92325316922573) true = box27689_10_gram24_right := by decide +kernel

private def box27689_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram24_left.bind (run row27689Orientation.signs 10 0x75a375317521213053a7a38773a5753232717531))).map Grid.toRows)
private def box27689_10_gram25_run0 : Option (Grid 12) := box27689_10_gram25_run0Rows.map Grid.ofRows
private theorem box27689_10_gram25_run0_eq : (box27689_10_gram24_left.bind (run row27689Orientation.signs 10 0x75a375317521213053a7a38773a5753232717531)) = box27689_10_gram25_run0 := by decide +kernel

private theorem box27689_10_gram25_run : box27689_10_gram24_left.bind (run row27689Orientation.signs 10 0x75a375317521213053a7a38773a5753232717531) = box27689_10_gram25_run0 :=
  box27689_10_gram25_run0_eq

def box27689_10_gram25 : Tree 12 := .close 10 0x75a375317521213053a7a38773a5753232717531
private theorem box27689_10_gram25_checked : box27689_10_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram25_run (by decide +kernel)

private def box27689_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram24_right.bind (run row27689Orientation.signs 1 0x8671))).map Grid.toRows)
private def box27689_10_gram26_run0 : Option (Grid 12) := box27689_10_gram26_run0Rows.map Grid.ofRows
private theorem box27689_10_gram26_run0_eq : (box27689_10_gram24_right.bind (run row27689Orientation.signs 1 0x8671)) = box27689_10_gram26_run0 := by decide +kernel

private theorem box27689_10_gram26_run : box27689_10_gram24_right.bind (run row27689Orientation.signs 1 0x8671) = box27689_10_gram26_run0 :=
  box27689_10_gram26_run0_eq

private def box27689_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram26_run0 0 0 3 7 (95818242043254) false).map Grid.toRows)
private def box27689_10_gram26_left : Option (Grid 12) := box27689_10_gram26_leftRows.map Grid.ofRows
private theorem box27689_10_gram26_left_eq : splitChild? row27689Orientation.signs box27689_10_gram26_run0 0 0 3 7 (95818242043254) false = box27689_10_gram26_left := by decide +kernel

private def box27689_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram26_run0 0 0 3 7 (95818242043254) true).map Grid.toRows)
private def box27689_10_gram26_right : Option (Grid 12) := box27689_10_gram26_rightRows.map Grid.ofRows
private theorem box27689_10_gram26_right_eq : splitChild? row27689Orientation.signs box27689_10_gram26_run0 0 0 3 7 (95818242043254) true = box27689_10_gram26_right := by decide +kernel

private def box27689_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram26_left.bind (run row27689Orientation.signs 32 0xa387618575a3a273827381738073a0538053857153717351703132a0a38761a575a38573a273a0738073a653a153a053537173513270a387637575a3537173517031a38775a353717351a38775a353717351a38775a37351a38775a353717351a38775a36372537173513270a38775a353717351a0517051503175a35073537175a3a387a187))).map Grid.toRows)
private def box27689_10_gram27_run0 : Option (Grid 12) := box27689_10_gram27_run0Rows.map Grid.ofRows
private theorem box27689_10_gram27_run0_eq : (box27689_10_gram26_left.bind (run row27689Orientation.signs 32 0xa387618575a3a273827381738073a0538053857153717351703132a0a38761a575a38573a273a0738073a653a153a053537173513270a387637575a3537173517031a38775a353717351a38775a353717351a38775a37351a38775a353717351a38775a36372537173513270a38775a353717351a0517051503175a35073537175a3a387a187)) = box27689_10_gram27_run0 := by decide +kernel

private def box27689_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram27_run0.bind (run row27689Orientation.signs 32 0xa387618575a3a273827381738073a0538053857153717351703132a0a38761a575a38573a273a0738073a653a153a053537173513270a387637575a3537173517031a38775a3))).map Grid.toRows)
private def box27689_10_gram27_run32 : Option (Grid 12) := box27689_10_gram27_run32Rows.map Grid.ofRows
private theorem box27689_10_gram27_run32_eq : (box27689_10_gram27_run0.bind (run row27689Orientation.signs 32 0xa387618575a3a273827381738073a0538053857153717351703132a0a38761a575a38573a273a0738073a653a153a053537173513270a387637575a3537173517031a38775a3)) = box27689_10_gram27_run32 := by decide +kernel

private def box27689_10_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram27_run32.bind (run row27689Orientation.signs 3 0xa387618575a3))).map Grid.toRows)
private def box27689_10_gram27_run64 : Option (Grid 12) := box27689_10_gram27_run64Rows.map Grid.ofRows
private theorem box27689_10_gram27_run64_eq : (box27689_10_gram27_run32.bind (run row27689Orientation.signs 3 0xa387618575a3)) = box27689_10_gram27_run64 := by decide +kernel

private theorem box27689_10_gram27_run : box27689_10_gram26_left.bind (run row27689Orientation.signs 67 0xa387618575a3a273827381738073a0538053857153717351703132a0a38761a575a38573a273a0738073a653a153a053537173513270a387637575a3537173517031a38775a353717351a38775a353717351a38775a37351a38775a353717351a38775a36372537173513270a38775a353717351a0517051503175a35073537175a3a387a187) = box27689_10_gram27_run64 :=
  run_from_eq row27689Orientation.signs 32 35 0xa387618575a3a273827381738073a0538053857153717351703132a0a38761a575a38573a273a0738073a653a153a053537173513270a387637575a3537173517031a38775a353717351a38775a353717351a38775a37351a38775a353717351a38775a36372537173513270a38775a353717351a0517051503175a35073537175a3a387a187 box27689_10_gram27_run0_eq (run_from_eq row27689Orientation.signs 32 3 0xa387618575a3a273827381738073a0538053857153717351703132a0a38761a575a38573a273a0738073a653a153a053537173513270a387637575a3537173517031a38775a3 box27689_10_gram27_run32_eq (box27689_10_gram27_run64_eq))

private def box27689_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram27_run64 0 0 1 7 (-81005383912853) false).map Grid.toRows)
private def box27689_10_gram27_left : Option (Grid 12) := box27689_10_gram27_leftRows.map Grid.ofRows
private theorem box27689_10_gram27_left_eq : splitChild? row27689Orientation.signs box27689_10_gram27_run64 0 0 1 7 (-81005383912853) false = box27689_10_gram27_left := by decide +kernel

private def box27689_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_10_gram27_run64 0 0 1 7 (-81005383912853) true).map Grid.toRows)
private def box27689_10_gram27_right : Option (Grid 12) := box27689_10_gram27_rightRows.map Grid.ofRows
private theorem box27689_10_gram27_right_eq : splitChild? row27689Orientation.signs box27689_10_gram27_run64 0 0 1 7 (-81005383912853) true = box27689_10_gram27_right := by decide +kernel

private def box27689_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram27_left.bind (run row27689Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27689_10_gram28_run0 : Option (Grid 12) := box27689_10_gram28_run0Rows.map Grid.ofRows
private theorem box27689_10_gram28_run0_eq : (box27689_10_gram27_left.bind (run row27689Orientation.signs 1 0x7531)) = box27689_10_gram28_run0 := by decide +kernel

private theorem box27689_10_gram28_run : box27689_10_gram27_left.bind (run row27689Orientation.signs 1 0x7531) = box27689_10_gram28_run0 :=
  box27689_10_gram28_run0_eq

def box27689_10_gram28 : Tree 12 := .close 1 0x7531
private theorem box27689_10_gram28_checked : box27689_10_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box27689_10_gram28_run (by decide +kernel)

private def box27689_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram27_right.bind (run row27689Orientation.signs 32 0xb054b083807370b28072b56282b1b781b481b2815471b261826173517051b490215084a752b6b586b186b176617575a3b193b083b573827352738173807380539143b372b07286b1b2818571a4715371b2617351435170517031503140318621762121803270a387b176617575a3b193827381738073a15380539143857154715371735143517051543170315031762121803270a387a187b375617575a3b57382738073805385715471537143717351705170315031762132a02180))).map Grid.toRows)
private def box27689_10_gram29_run0 : Option (Grid 12) := box27689_10_gram29_run0Rows.map Grid.ofRows
private theorem box27689_10_gram29_run0_eq : (box27689_10_gram27_right.bind (run row27689Orientation.signs 32 0xb054b083807370b28072b56282b1b781b481b2815471b261826173517051b490215084a752b6b586b186b176617575a3b193b083b573827352738173807380539143b372b07286b1b2818571a4715371b2617351435170517031503140318621762121803270a387b176617575a3b193827381738073a15380539143857154715371735143517051543170315031762121803270a387a187b375617575a3b57382738073805385715471537143717351705170315031762132a02180)) = box27689_10_gram29_run0 := by decide +kernel

private def box27689_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram29_run0.bind (run row27689Orientation.signs 32 0xb054b083807370b28072b56282b1b781b481b2815471b261826173517051b490215084a752b6b586b186b176617575a3b193b083b573827352738173807380539143b372b07286b1b2818571a4715371b2617351435170517031503140318621762121803270a387b176617575a3b193827381738073a15380539143))).map Grid.toRows)
private def box27689_10_gram29_run32 : Option (Grid 12) := box27689_10_gram29_run32Rows.map Grid.ofRows
private theorem box27689_10_gram29_run32_eq : (box27689_10_gram29_run0.bind (run row27689Orientation.signs 32 0xb054b083807370b28072b56282b1b781b481b2815471b261826173517051b490215084a752b6b586b186b176617575a3b193b083b573827352738173807380539143b372b07286b1b2818571a4715371b2617351435170517031503140318621762121803270a387b176617575a3b193827381738073a15380539143)) = box27689_10_gram29_run32 := by decide +kernel

private def box27689_10_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram29_run32.bind (run row27689Orientation.signs 30 0xb054b083807370b28072b56282b1b781b481b2815471b261826173517051b490215084a752b6b586b186b176617575a3b193b083b573827352738173))).map Grid.toRows)
private def box27689_10_gram29_run64 : Option (Grid 12) := box27689_10_gram29_run64Rows.map Grid.ofRows
private theorem box27689_10_gram29_run64_eq : (box27689_10_gram29_run32.bind (run row27689Orientation.signs 30 0xb054b083807370b28072b56282b1b781b481b2815471b261826173517051b490215084a752b6b586b186b176617575a3b193b083b573827352738173)) = box27689_10_gram29_run64 := by decide +kernel

private theorem box27689_10_gram29_run : box27689_10_gram27_right.bind (run row27689Orientation.signs 94 0xb054b083807370b28072b56282b1b781b481b2815471b261826173517051b490215084a752b6b586b186b176617575a3b193b083b573827352738173807380539143b372b07286b1b2818571a4715371b2617351435170517031503140318621762121803270a387b176617575a3b193827381738073a15380539143857154715371735143517051543170315031762121803270a387a187b375617575a3b57382738073805385715471537143717351705170315031762132a02180) = box27689_10_gram29_run64 :=
  run_from_eq row27689Orientation.signs 32 62 0xb054b083807370b28072b56282b1b781b481b2815471b261826173517051b490215084a752b6b586b186b176617575a3b193b083b573827352738173807380539143b372b07286b1b2818571a4715371b2617351435170517031503140318621762121803270a387b176617575a3b193827381738073a15380539143857154715371735143517051543170315031762121803270a387a187b375617575a3b57382738073805385715471537143717351705170315031762132a02180 box27689_10_gram29_run0_eq (run_from_eq row27689Orientation.signs 32 30 0xb054b083807370b28072b56282b1b781b481b2815471b261826173517051b490215084a752b6b586b186b176617575a3b193b083b573827352738173807380539143b372b07286b1b2818571a4715371b2617351435170517031503140318621762121803270a387b176617575a3b193827381738073a15380539143 box27689_10_gram29_run32_eq (box27689_10_gram29_run64_eq))

def box27689_10_gram29 : Tree 12 := .close 94 0xb054b083807370b28072b56282b1b781b481b2815471b261826173517051b490215084a752b6b586b186b176617575a3b193b083b573827352738173807380539143b372b07286b1b2818571a4715371b2617351435170517031503140318621762121803270a387b176617575a3b193827381738073a15380539143857154715371735143517051543170315031762121803270a387a187b375617575a3b57382738073805385715471537143717351705170315031762132a02180
private theorem box27689_10_gram29_checked : box27689_10_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram29_run (by decide +kernel)

def box27689_10_gram27 : Tree 12 := .split 67 0xa387618575a3a273827381738073a0538053857153717351703132a0a38761a575a38573a273a0738073a653a153a053537173513270a387637575a3537173517031a38775a353717351a38775a353717351a38775a37351a38775a353717351a38775a36372537173513270a38775a353717351a0517051503175a35073537175a3a387a187 1 7 (-81005383912853) box27689_10_gram28 box27689_10_gram29
private theorem box27689_10_gram27_checked : box27689_10_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box27689_10_gram27_run box27689_10_gram27_left_eq box27689_10_gram27_right_eq box27689_10_gram28_checked box27689_10_gram29_checked

private def box27689_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_10_gram26_right.bind (run row27689Orientation.signs 6 0x75a375a885a753a7a3877531))).map Grid.toRows)
private def box27689_10_gram30_run0 : Option (Grid 12) := box27689_10_gram30_run0Rows.map Grid.ofRows
private theorem box27689_10_gram30_run0_eq : (box27689_10_gram26_right.bind (run row27689Orientation.signs 6 0x75a375a885a753a7a3877531)) = box27689_10_gram30_run0 := by decide +kernel

private theorem box27689_10_gram30_run : box27689_10_gram26_right.bind (run row27689Orientation.signs 6 0x75a375a885a753a7a3877531) = box27689_10_gram30_run0 :=
  box27689_10_gram30_run0_eq

def box27689_10_gram30 : Tree 12 := .close 6 0x75a375a885a753a7a3877531
private theorem box27689_10_gram30_checked : box27689_10_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box27689_10_gram30_run (by decide +kernel)

def box27689_10_gram26 : Tree 12 := .split 1 0x8671 3 7 (95818242043254) box27689_10_gram27 box27689_10_gram30
private theorem box27689_10_gram26_checked : box27689_10_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram26_run box27689_10_gram26_left_eq box27689_10_gram26_right_eq box27689_10_gram27_checked box27689_10_gram30_checked

def box27689_10_gram24 : Tree 12 := .split 9 0x321052a32130321021303210a38732717531 1 7 (-92325316922573) box27689_10_gram25 box27689_10_gram26
theorem box27689_10_gram24_checked : box27689_10_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27689_10_gram24_run box27689_10_gram24_left_eq box27689_10_gram24_right_eq box27689_10_gram25_checked box27689_10_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
