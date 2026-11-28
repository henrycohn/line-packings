module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram917_run : box36647_15_gram847_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram847_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram847_right

private def box36647_15_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram847_right 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram917_left : Option (Grid 11) := box36647_15_gram917_leftRows.map Grid.ofRows
private theorem box36647_15_gram917_left_eq : splitChild? row36647Orientation.signs box36647_15_gram847_right 0 0 5 6 (127423732327198) false = box36647_15_gram917_left := by decide +kernel

private def box36647_15_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram847_right 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram917_right : Option (Grid 11) := box36647_15_gram917_rightRows.map Grid.ofRows
private theorem box36647_15_gram917_right_eq : splitChild? row36647Orientation.signs box36647_15_gram847_right 0 0 5 6 (127423732327198) true = box36647_15_gram917_right := by decide +kernel

private def box36647_15_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram917_left.bind (run row36647Orientation.signs 3 0x42a6a2659564))).map Grid.toRows)
private def box36647_15_gram918_run0 : Option (Grid 11) := box36647_15_gram918_run0Rows.map Grid.ofRows
private theorem box36647_15_gram918_run0_eq : (box36647_15_gram917_left.bind (run row36647Orientation.signs 3 0x42a6a2659564)) = box36647_15_gram918_run0 := by decide +kernel

private theorem box36647_15_gram918_run : box36647_15_gram917_left.bind (run row36647Orientation.signs 3 0x42a6a2659564) = box36647_15_gram918_run0 :=
  box36647_15_gram918_run0_eq

private def box36647_15_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram918_run0 0 0 4 5 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram918_left : Option (Grid 11) := box36647_15_gram918_leftRows.map Grid.ofRows
private theorem box36647_15_gram918_left_eq : splitChild? row36647Orientation.signs box36647_15_gram918_run0 0 0 4 5 (66030530111298) false = box36647_15_gram918_left := by decide +kernel

private def box36647_15_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram918_run0 0 0 4 5 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram918_right : Option (Grid 11) := box36647_15_gram918_rightRows.map Grid.ofRows
private theorem box36647_15_gram918_right_eq : splitChild? row36647Orientation.signs box36647_15_gram918_run0 0 0 4 5 (66030530111298) true = box36647_15_gram918_right := by decide +kernel

private def box36647_15_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram918_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154))).map Grid.toRows)
private def box36647_15_gram919_run0 : Option (Grid 11) := box36647_15_gram919_run0Rows.map Grid.ofRows
private theorem box36647_15_gram919_run0_eq : (box36647_15_gram918_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154)) = box36647_15_gram919_run0 := by decide +kernel

private theorem box36647_15_gram919_run : box36647_15_gram918_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154) = box36647_15_gram919_run0 :=
  box36647_15_gram919_run0_eq

def box36647_15_gram919 : Tree 11 := .close 6 0x6542425121a6426561949154
private theorem box36647_15_gram919_checked : box36647_15_gram919.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram918_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram919_run (by decide +kernel)

private def box36647_15_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram918_right.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a6426561949154))).map Grid.toRows)
private def box36647_15_gram920_run0 : Option (Grid 11) := box36647_15_gram920_run0Rows.map Grid.ofRows
private theorem box36647_15_gram920_run0_eq : (box36647_15_gram918_right.bind (run row36647Orientation.signs 8 0x61545462645261526542425121a6426561949154)) = box36647_15_gram920_run0 := by decide +kernel

private def box36647_15_gram920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram920_run0.bind (run row36647Orientation.signs 2 0x61545462))).map Grid.toRows)
private def box36647_15_gram920_run8 : Option (Grid 11) := box36647_15_gram920_run8Rows.map Grid.ofRows
private theorem box36647_15_gram920_run8_eq : (box36647_15_gram920_run0.bind (run row36647Orientation.signs 2 0x61545462)) = box36647_15_gram920_run8 := by decide +kernel

private theorem box36647_15_gram920_run : box36647_15_gram918_right.bind (run row36647Orientation.signs 10 0x61545462645261526542425121a6426561949154) = box36647_15_gram920_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x61545462645261526542425121a6426561949154 box36647_15_gram920_run0_eq (box36647_15_gram920_run8_eq)

def box36647_15_gram920 : Tree 11 := .close 10 0x61545462645261526542425121a6426561949154
private theorem box36647_15_gram920_checked : box36647_15_gram920.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram918_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram920_run (by decide +kernel)

def box36647_15_gram918 : Tree 11 := .split 3 0x42a6a2659564 4 5 (66030530111298) box36647_15_gram919 box36647_15_gram920
private theorem box36647_15_gram918_checked : box36647_15_gram918.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram917_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram918_run box36647_15_gram918_left_eq box36647_15_gram918_right_eq box36647_15_gram919_checked box36647_15_gram920_checked

private def box36647_15_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram917_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram921_run0 : Option (Grid 11) := box36647_15_gram921_run0Rows.map Grid.ofRows
private theorem box36647_15_gram921_run0_eq : (box36647_15_gram917_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram921_run0 := by decide +kernel

private theorem box36647_15_gram921_run : box36647_15_gram917_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram921_run0 :=
  box36647_15_gram921_run0_eq

private def box36647_15_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram921_run0 0 0 4 5 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram921_left : Option (Grid 11) := box36647_15_gram921_leftRows.map Grid.ofRows
private theorem box36647_15_gram921_left_eq : splitChild? row36647Orientation.signs box36647_15_gram921_run0 0 0 4 5 (66030530111298) false = box36647_15_gram921_left := by decide +kernel

private def box36647_15_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram921_run0 0 0 4 5 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram921_right : Option (Grid 11) := box36647_15_gram921_rightRows.map Grid.ofRows
private theorem box36647_15_gram921_right_eq : splitChild? row36647Orientation.signs box36647_15_gram921_run0 0 0 4 5 (66030530111298) true = box36647_15_gram921_right := by decide +kernel

private def box36647_15_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram921_left.bind (run row36647Orientation.signs 5 0x615221a6619491549564))).map Grid.toRows)
private def box36647_15_gram922_run0 : Option (Grid 11) := box36647_15_gram922_run0Rows.map Grid.ofRows
private theorem box36647_15_gram922_run0_eq : (box36647_15_gram921_left.bind (run row36647Orientation.signs 5 0x615221a6619491549564)) = box36647_15_gram922_run0 := by decide +kernel

private theorem box36647_15_gram922_run : box36647_15_gram921_left.bind (run row36647Orientation.signs 5 0x615221a6619491549564) = box36647_15_gram922_run0 :=
  box36647_15_gram922_run0_eq

private def box36647_15_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram922_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram922_left : Option (Grid 11) := box36647_15_gram922_leftRows.map Grid.ofRows
private theorem box36647_15_gram922_left_eq : splitChild? row36647Orientation.signs box36647_15_gram922_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram922_left := by decide +kernel

private def box36647_15_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram922_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram922_right : Option (Grid 11) := box36647_15_gram922_rightRows.map Grid.ofRows
private theorem box36647_15_gram922_right_eq : splitChild? row36647Orientation.signs box36647_15_gram922_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram922_right := by decide +kernel

private def box36647_15_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram922_left.bind (run row36647Orientation.signs 8 0xa9612154a062615260528542425121a6426561949864915482a642a6a496a96495648654))).map Grid.toRows)
private def box36647_15_gram923_run0 : Option (Grid 11) := box36647_15_gram923_run0Rows.map Grid.ofRows
private theorem box36647_15_gram923_run0_eq : (box36647_15_gram922_left.bind (run row36647Orientation.signs 8 0xa9612154a062615260528542425121a6426561949864915482a642a6a496a96495648654)) = box36647_15_gram923_run0 := by decide +kernel

private def box36647_15_gram923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram923_run0.bind (run row36647Orientation.signs 8 0xa9612154a062615260528542425121a642656194))).map Grid.toRows)
private def box36647_15_gram923_run8 : Option (Grid 11) := box36647_15_gram923_run8Rows.map Grid.ofRows
private theorem box36647_15_gram923_run8_eq : (box36647_15_gram923_run0.bind (run row36647Orientation.signs 8 0xa9612154a062615260528542425121a642656194)) = box36647_15_gram923_run8 := by decide +kernel

private def box36647_15_gram923_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram923_run8.bind (run row36647Orientation.signs 2 0xa9612154))).map Grid.toRows)
private def box36647_15_gram923_run16 : Option (Grid 11) := box36647_15_gram923_run16Rows.map Grid.ofRows
private theorem box36647_15_gram923_run16_eq : (box36647_15_gram923_run8.bind (run row36647Orientation.signs 2 0xa9612154)) = box36647_15_gram923_run16 := by decide +kernel

private theorem box36647_15_gram923_run : box36647_15_gram922_left.bind (run row36647Orientation.signs 18 0xa9612154a062615260528542425121a6426561949864915482a642a6a496a96495648654) = box36647_15_gram923_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0xa9612154a062615260528542425121a6426561949864915482a642a6a496a96495648654 box36647_15_gram923_run0_eq (run_from_eq row36647Orientation.signs 8 2 0xa9612154a062615260528542425121a642656194 box36647_15_gram923_run8_eq (box36647_15_gram923_run16_eq))

private def box36647_15_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram923_run16 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram923_left : Option (Grid 11) := box36647_15_gram923_leftRows.map Grid.ofRows
private theorem box36647_15_gram923_left_eq : splitChild? row36647Orientation.signs box36647_15_gram923_run16 0 0 5 6 (139702372770378) false = box36647_15_gram923_left := by decide +kernel

private def box36647_15_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram923_run16 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram923_right : Option (Grid 11) := box36647_15_gram923_rightRows.map Grid.ofRows
private theorem box36647_15_gram923_right_eq : splitChild? row36647Orientation.signs box36647_15_gram923_run16 0 0 5 6 (139702372770378) true = box36647_15_gram923_right := by decide +kernel

private def box36647_15_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram923_left.bind (run row36647Orientation.signs 3 0x546161546152))).map Grid.toRows)
private def box36647_15_gram924_run0 : Option (Grid 11) := box36647_15_gram924_run0Rows.map Grid.ofRows
private theorem box36647_15_gram924_run0_eq : (box36647_15_gram923_left.bind (run row36647Orientation.signs 3 0x546161546152)) = box36647_15_gram924_run0 := by decide +kernel

private theorem box36647_15_gram924_run : box36647_15_gram923_left.bind (run row36647Orientation.signs 3 0x546161546152) = box36647_15_gram924_run0 :=
  box36647_15_gram924_run0_eq

def box36647_15_gram924 : Tree 11 := .close 3 0x546161546152
private theorem box36647_15_gram924_checked : box36647_15_gram924.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram923_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram924_run (by decide +kernel)

private def box36647_15_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram923_right.bind (run row36647Orientation.signs 8 0x5042504140a88054a083a342a06150614051804185a981a943a89854a4626052a961a361506140515021312085a9a465a2654265a16521659564635461546152))).map Grid.toRows)
private def box36647_15_gram925_run0 : Option (Grid 11) := box36647_15_gram925_run0Rows.map Grid.ofRows
private theorem box36647_15_gram925_run0_eq : (box36647_15_gram923_right.bind (run row36647Orientation.signs 8 0x5042504140a88054a083a342a06150614051804185a981a943a89854a4626052a961a361506140515021312085a9a465a2654265a16521659564635461546152)) = box36647_15_gram925_run0 := by decide +kernel

private def box36647_15_gram925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram925_run0.bind (run row36647Orientation.signs 8 0x5042504140a88054a083a342a06150614051804185a981a943a89854a4626052a961a361506140515021312085a9a465))).map Grid.toRows)
private def box36647_15_gram925_run8 : Option (Grid 11) := box36647_15_gram925_run8Rows.map Grid.ofRows
private theorem box36647_15_gram925_run8_eq : (box36647_15_gram925_run0.bind (run row36647Orientation.signs 8 0x5042504140a88054a083a342a06150614051804185a981a943a89854a4626052a961a361506140515021312085a9a465)) = box36647_15_gram925_run8 := by decide +kernel

private def box36647_15_gram925_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram925_run8.bind (run row36647Orientation.signs 8 0x5042504140a88054a083a342a06150614051804185a981a943a89854a4626052))).map Grid.toRows)
private def box36647_15_gram925_run16 : Option (Grid 11) := box36647_15_gram925_run16Rows.map Grid.ofRows
private theorem box36647_15_gram925_run16_eq : (box36647_15_gram925_run8.bind (run row36647Orientation.signs 8 0x5042504140a88054a083a342a06150614051804185a981a943a89854a4626052)) = box36647_15_gram925_run16 := by decide +kernel

private def box36647_15_gram925_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram925_run16.bind (run row36647Orientation.signs 8 0x5042504140a88054a083a342a0615061))).map Grid.toRows)
private def box36647_15_gram925_run24 : Option (Grid 11) := box36647_15_gram925_run24Rows.map Grid.ofRows
private theorem box36647_15_gram925_run24_eq : (box36647_15_gram925_run16.bind (run row36647Orientation.signs 8 0x5042504140a88054a083a342a0615061)) = box36647_15_gram925_run24 := by decide +kernel

private theorem box36647_15_gram925_run : box36647_15_gram923_right.bind (run row36647Orientation.signs 32 0x5042504140a88054a083a342a06150614051804185a981a943a89854a4626052a961a361506140515021312085a9a465a2654265a16521659564635461546152) = box36647_15_gram925_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x5042504140a88054a083a342a06150614051804185a981a943a89854a4626052a961a361506140515021312085a9a465a2654265a16521659564635461546152 box36647_15_gram925_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x5042504140a88054a083a342a06150614051804185a981a943a89854a4626052a961a361506140515021312085a9a465 box36647_15_gram925_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x5042504140a88054a083a342a06150614051804185a981a943a89854a4626052 box36647_15_gram925_run16_eq (box36647_15_gram925_run24_eq)))

def box36647_15_gram925 : Tree 11 := .close 32 0x5042504140a88054a083a342a06150614051804185a981a943a89854a4626052a961a361506140515021312085a9a465a2654265a16521659564635461546152
private theorem box36647_15_gram925_checked : box36647_15_gram925.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram923_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram925_run (by decide +kernel)

def box36647_15_gram923 : Tree 11 := .split 18 0xa9612154a062615260528542425121a6426561949864915482a642a6a496a96495648654 5 6 (139702372770378) box36647_15_gram924 box36647_15_gram925
private theorem box36647_15_gram923_checked : box36647_15_gram923.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram922_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram923_run box36647_15_gram923_left_eq box36647_15_gram923_right_eq box36647_15_gram924_checked box36647_15_gram925_checked

private def box36647_15_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram922_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a6a4656194))).map Grid.toRows)
private def box36647_15_gram926_run0 : Option (Grid 11) := box36647_15_gram926_run0Rows.map Grid.ofRows
private theorem box36647_15_gram926_run0_eq : (box36647_15_gram922_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a6a4656194)) = box36647_15_gram926_run0 := by decide +kernel

private def box36647_15_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram926_run0.bind (run row36647Orientation.signs 1 0x6154))).map Grid.toRows)
private def box36647_15_gram926_run8 : Option (Grid 11) := box36647_15_gram926_run8Rows.map Grid.ofRows
private theorem box36647_15_gram926_run8_eq : (box36647_15_gram926_run0.bind (run row36647Orientation.signs 1 0x6154)) = box36647_15_gram926_run8 := by decide +kernel

private theorem box36647_15_gram926_run : box36647_15_gram922_right.bind (run row36647Orientation.signs 9 0x6154546261526542425142a621a6a4656194) = box36647_15_gram926_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6154546261526542425142a621a6a4656194 box36647_15_gram926_run0_eq (box36647_15_gram926_run8_eq)

def box36647_15_gram926 : Tree 11 := .close 9 0x6154546261526542425142a621a6a4656194
private theorem box36647_15_gram926_checked : box36647_15_gram926.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram922_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram926_run (by decide +kernel)

def box36647_15_gram922 : Tree 11 := .split 5 0x615221a6619491549564 4 6 (-164259653656738) box36647_15_gram923 box36647_15_gram926
private theorem box36647_15_gram922_checked : box36647_15_gram922.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram921_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram922_run box36647_15_gram922_left_eq box36647_15_gram922_right_eq box36647_15_gram923_checked box36647_15_gram926_checked

private def box36647_15_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram921_right.bind (run row36647Orientation.signs 5 0x615221a6619491549564))).map Grid.toRows)
private def box36647_15_gram927_run0 : Option (Grid 11) := box36647_15_gram927_run0Rows.map Grid.ofRows
private theorem box36647_15_gram927_run0_eq : (box36647_15_gram921_right.bind (run row36647Orientation.signs 5 0x615221a6619491549564)) = box36647_15_gram927_run0 := by decide +kernel

private theorem box36647_15_gram927_run : box36647_15_gram921_right.bind (run row36647Orientation.signs 5 0x615221a6619491549564) = box36647_15_gram927_run0 :=
  box36647_15_gram927_run0_eq

private def box36647_15_gram927_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram927_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram927_left : Option (Grid 11) := box36647_15_gram927_leftRows.map Grid.ofRows
private theorem box36647_15_gram927_left_eq : splitChild? row36647Orientation.signs box36647_15_gram927_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram927_left := by decide +kernel

private def box36647_15_gram927_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram927_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram927_right : Option (Grid 11) := box36647_15_gram927_rightRows.map Grid.ofRows
private theorem box36647_15_gram927_right_eq : splitChild? row36647Orientation.signs box36647_15_gram927_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram927_right := by decide +kernel

private def box36647_15_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram927_left.bind (run row36647Orientation.signs 8 0x615242969254215442969254a062605242658254425121a94296915492a1a96185a682a6a964986495648654))).map Grid.toRows)
private def box36647_15_gram928_run0 : Option (Grid 11) := box36647_15_gram928_run0Rows.map Grid.ofRows
private theorem box36647_15_gram928_run0_eq : (box36647_15_gram927_left.bind (run row36647Orientation.signs 8 0x615242969254215442969254a062605242658254425121a94296915492a1a96185a682a6a964986495648654)) = box36647_15_gram928_run0 := by decide +kernel

private def box36647_15_gram928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram928_run0.bind (run row36647Orientation.signs 8 0x615242969254215442969254a062605242658254425121a942969154))).map Grid.toRows)
private def box36647_15_gram928_run8 : Option (Grid 11) := box36647_15_gram928_run8Rows.map Grid.ofRows
private theorem box36647_15_gram928_run8_eq : (box36647_15_gram928_run0.bind (run row36647Orientation.signs 8 0x615242969254215442969254a062605242658254425121a942969154)) = box36647_15_gram928_run8 := by decide +kernel

private def box36647_15_gram928_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram928_run8.bind (run row36647Orientation.signs 6 0x615242969254215442969254))).map Grid.toRows)
private def box36647_15_gram928_run16 : Option (Grid 11) := box36647_15_gram928_run16Rows.map Grid.ofRows
private theorem box36647_15_gram928_run16_eq : (box36647_15_gram928_run8.bind (run row36647Orientation.signs 6 0x615242969254215442969254)) = box36647_15_gram928_run16 := by decide +kernel

private theorem box36647_15_gram928_run : box36647_15_gram927_left.bind (run row36647Orientation.signs 22 0x615242969254215442969254a062605242658254425121a94296915492a1a96185a682a6a964986495648654) = box36647_15_gram928_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x615242969254215442969254a062605242658254425121a94296915492a1a96185a682a6a964986495648654 box36647_15_gram928_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x615242969254215442969254a062605242658254425121a942969154 box36647_15_gram928_run8_eq (box36647_15_gram928_run16_eq))

private def box36647_15_gram928_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram928_run16 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram928_left : Option (Grid 11) := box36647_15_gram928_leftRows.map Grid.ofRows
private theorem box36647_15_gram928_left_eq : splitChild? row36647Orientation.signs box36647_15_gram928_run16 0 0 5 6 (139702372770378) false = box36647_15_gram928_left := by decide +kernel

private def box36647_15_gram928_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram928_run16 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram928_right : Option (Grid 11) := box36647_15_gram928_rightRows.map Grid.ofRows
private theorem box36647_15_gram928_right_eq : splitChild? row36647Orientation.signs box36647_15_gram928_run16 0 0 5 6 (139702372770378) true = box36647_15_gram928_right := by decide +kernel

private def box36647_15_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram928_left.bind (run row36647Orientation.signs 7 0x5164615464525461426561546152))).map Grid.toRows)
private def box36647_15_gram929_run0 : Option (Grid 11) := box36647_15_gram929_run0Rows.map Grid.ofRows
private theorem box36647_15_gram929_run0_eq : (box36647_15_gram928_left.bind (run row36647Orientation.signs 7 0x5164615464525461426561546152)) = box36647_15_gram929_run0 := by decide +kernel

private theorem box36647_15_gram929_run : box36647_15_gram928_left.bind (run row36647Orientation.signs 7 0x5164615464525461426561546152) = box36647_15_gram929_run0 :=
  box36647_15_gram929_run0_eq

def box36647_15_gram929 : Tree 11 := .close 7 0x5164615464525461426561546152
private theorem box36647_15_gram929_checked : box36647_15_gram929.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram928_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram929_run (by decide +kernel)

private def box36647_15_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram928_right.bind (run row36647Orientation.signs 8 0xa120a210a16561542154a083a3428041324042969276769492649254815443824372a452615274514051a021502185a982a981a9a265716595642154a9615061))).map Grid.toRows)
private def box36647_15_gram930_run0 : Option (Grid 11) := box36647_15_gram930_run0Rows.map Grid.ofRows
private theorem box36647_15_gram930_run0_eq : (box36647_15_gram928_right.bind (run row36647Orientation.signs 8 0xa120a210a16561542154a083a3428041324042969276769492649254815443824372a452615274514051a021502185a982a981a9a265716595642154a9615061)) = box36647_15_gram930_run0 := by decide +kernel

private def box36647_15_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram930_run0.bind (run row36647Orientation.signs 8 0xa120a210a16561542154a083a3428041324042969276769492649254815443824372a452615274514051a021502185a9))).map Grid.toRows)
private def box36647_15_gram930_run8 : Option (Grid 11) := box36647_15_gram930_run8Rows.map Grid.ofRows
private theorem box36647_15_gram930_run8_eq : (box36647_15_gram930_run0.bind (run row36647Orientation.signs 8 0xa120a210a16561542154a083a3428041324042969276769492649254815443824372a452615274514051a021502185a9)) = box36647_15_gram930_run8 := by decide +kernel

private def box36647_15_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram930_run8.bind (run row36647Orientation.signs 8 0xa120a210a16561542154a083a342804132404296927676949264925481544382))).map Grid.toRows)
private def box36647_15_gram930_run16 : Option (Grid 11) := box36647_15_gram930_run16Rows.map Grid.ofRows
private theorem box36647_15_gram930_run16_eq : (box36647_15_gram930_run8.bind (run row36647Orientation.signs 8 0xa120a210a16561542154a083a342804132404296927676949264925481544382)) = box36647_15_gram930_run16 := by decide +kernel

private def box36647_15_gram930_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram930_run16.bind (run row36647Orientation.signs 8 0xa120a210a16561542154a083a3428041))).map Grid.toRows)
private def box36647_15_gram930_run24 : Option (Grid 11) := box36647_15_gram930_run24Rows.map Grid.ofRows
private theorem box36647_15_gram930_run24_eq : (box36647_15_gram930_run16.bind (run row36647Orientation.signs 8 0xa120a210a16561542154a083a3428041)) = box36647_15_gram930_run24 := by decide +kernel

private theorem box36647_15_gram930_run : box36647_15_gram928_right.bind (run row36647Orientation.signs 32 0xa120a210a16561542154a083a3428041324042969276769492649254815443824372a452615274514051a021502185a982a981a9a265716595642154a9615061) = box36647_15_gram930_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa120a210a16561542154a083a3428041324042969276769492649254815443824372a452615274514051a021502185a982a981a9a265716595642154a9615061 box36647_15_gram930_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa120a210a16561542154a083a3428041324042969276769492649254815443824372a452615274514051a021502185a9 box36647_15_gram930_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa120a210a16561542154a083a342804132404296927676949264925481544382 box36647_15_gram930_run16_eq (box36647_15_gram930_run24_eq)))

def box36647_15_gram930 : Tree 11 := .close 32 0xa120a210a16561542154a083a3428041324042969276769492649254815443824372a452615274514051a021502185a982a981a9a265716595642154a9615061
private theorem box36647_15_gram930_checked : box36647_15_gram930.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram928_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram930_run (by decide +kernel)

def box36647_15_gram928 : Tree 11 := .split 22 0x615242969254215442969254a062605242658254425121a94296915492a1a96185a682a6a964986495648654 5 6 (139702372770378) box36647_15_gram929 box36647_15_gram930
private theorem box36647_15_gram928_checked : box36647_15_gram928.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram927_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram928_run box36647_15_gram928_left_eq box36647_15_gram928_right_eq box36647_15_gram929_checked box36647_15_gram930_checked

private def box36647_15_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram927_right.bind (run row36647Orientation.signs 8 0x65424251426521546542425142a621a6a4656194))).map Grid.toRows)
private def box36647_15_gram931_run0 : Option (Grid 11) := box36647_15_gram931_run0Rows.map Grid.ofRows
private theorem box36647_15_gram931_run0_eq : (box36647_15_gram927_right.bind (run row36647Orientation.signs 8 0x65424251426521546542425142a621a6a4656194)) = box36647_15_gram931_run0 := by decide +kernel

private def box36647_15_gram931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram931_run0.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_15_gram931_run8 : Option (Grid 11) := box36647_15_gram931_run8Rows.map Grid.ofRows
private theorem box36647_15_gram931_run8_eq : (box36647_15_gram931_run0.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_15_gram931_run8 := by decide +kernel

private theorem box36647_15_gram931_run : box36647_15_gram927_right.bind (run row36647Orientation.signs 10 0x65424251426521546542425142a621a6a4656194) = box36647_15_gram931_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x65424251426521546542425142a621a6a4656194 box36647_15_gram931_run0_eq (box36647_15_gram931_run8_eq)

def box36647_15_gram931 : Tree 11 := .close 10 0x65424251426521546542425142a621a6a4656194
private theorem box36647_15_gram931_checked : box36647_15_gram931.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram927_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram931_run (by decide +kernel)

def box36647_15_gram927 : Tree 11 := .split 5 0x615221a6619491549564 4 6 (-164259653656738) box36647_15_gram928 box36647_15_gram931
private theorem box36647_15_gram927_checked : box36647_15_gram927.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram921_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram927_run box36647_15_gram927_left_eq box36647_15_gram927_right_eq box36647_15_gram928_checked box36647_15_gram931_checked

def box36647_15_gram921 : Tree 11 := .split 1 0xa265 4 5 (66030530111298) box36647_15_gram922 box36647_15_gram927
private theorem box36647_15_gram921_checked : box36647_15_gram921.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram917_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram921_run box36647_15_gram921_left_eq box36647_15_gram921_right_eq box36647_15_gram922_checked box36647_15_gram927_checked

def box36647_15_gram917 : Tree 11 := .split 0 0x0 5 6 (127423732327198) box36647_15_gram918 box36647_15_gram921
theorem box36647_15_gram917_checked : box36647_15_gram917.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram847_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram917_run box36647_15_gram917_left_eq box36647_15_gram917_right_eq box36647_15_gram918_checked box36647_15_gram921_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
