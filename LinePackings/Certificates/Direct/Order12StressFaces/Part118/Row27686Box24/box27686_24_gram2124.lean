module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram2124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2084_right.bind (run row27686Orientation.signs 3 0x327043717031))).map Grid.toRows)
private def box27686_24_gram2124_run0 : Option (Grid 12) := box27686_24_gram2124_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2124_run0_eq : (box27686_24_gram2084_right.bind (run row27686Orientation.signs 3 0x327043717031)) = box27686_24_gram2124_run0 := by decide +kernel

private theorem box27686_24_gram2124_run : box27686_24_gram2084_right.bind (run row27686Orientation.signs 3 0x327043717031) = box27686_24_gram2124_run0 :=
  box27686_24_gram2124_run0_eq

private def box27686_24_gram2124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2124_run0 0 0 1 10 (140224205541154) false).map Grid.toRows)
private def box27686_24_gram2124_left : Option (Grid 12) := box27686_24_gram2124_leftRows.map Grid.ofRows
private theorem box27686_24_gram2124_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2124_run0 0 0 1 10 (140224205541154) false = box27686_24_gram2124_left := by decide +kernel

private def box27686_24_gram2124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2124_run0 0 0 1 10 (140224205541154) true).map Grid.toRows)
private def box27686_24_gram2124_right : Option (Grid 12) := box27686_24_gram2124_rightRows.map Grid.ofRows
private theorem box27686_24_gram2124_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2124_run0 0 0 1 10 (140224205541154) true = box27686_24_gram2124_right := by decide +kernel

private def box27686_24_gram2125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2124_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_24_gram2125_run0 : Option (Grid 12) := box27686_24_gram2125_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2125_run0_eq : (box27686_24_gram2124_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_24_gram2125_run0 := by decide +kernel

private theorem box27686_24_gram2125_run : box27686_24_gram2124_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_24_gram2125_run0 :=
  box27686_24_gram2125_run0_eq

private def box27686_24_gram2125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2125_run0 0 0 3 7 (102012884035909) false).map Grid.toRows)
private def box27686_24_gram2125_left : Option (Grid 12) := box27686_24_gram2125_leftRows.map Grid.ofRows
private theorem box27686_24_gram2125_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2125_run0 0 0 3 7 (102012884035909) false = box27686_24_gram2125_left := by decide +kernel

private def box27686_24_gram2125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2125_run0 0 0 3 7 (102012884035909) true).map Grid.toRows)
private def box27686_24_gram2125_right : Option (Grid 12) := box27686_24_gram2125_rightRows.map Grid.ofRows
private theorem box27686_24_gram2125_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2125_run0 0 0 3 7 (102012884035909) true = box27686_24_gram2125_right := by decide +kernel

private def box27686_24_gram2126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2125_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_24_gram2126_run0 : Option (Grid 12) := box27686_24_gram2126_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2126_run0_eq : (box27686_24_gram2125_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_24_gram2126_run0 := by decide +kernel

private theorem box27686_24_gram2126_run : box27686_24_gram2125_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_24_gram2126_run0 :=
  box27686_24_gram2126_run0_eq

private def box27686_24_gram2126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2126_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram2126_left : Option (Grid 12) := box27686_24_gram2126_leftRows.map Grid.ofRows
private theorem box27686_24_gram2126_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2126_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram2126_left := by decide +kernel

private def box27686_24_gram2126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2126_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram2126_right : Option (Grid 12) := box27686_24_gram2126_rightRows.map Grid.ofRows
private theorem box27686_24_gram2126_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2126_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram2126_right := by decide +kernel

private def box27686_24_gram2127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2126_left.bind (run row27686Orientation.signs 9 0x4031327032a79143a0726072a37143717031))).map Grid.toRows)
private def box27686_24_gram2127_run0 : Option (Grid 12) := box27686_24_gram2127_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2127_run0_eq : (box27686_24_gram2126_left.bind (run row27686Orientation.signs 9 0x4031327032a79143a0726072a37143717031)) = box27686_24_gram2127_run0 := by decide +kernel

private theorem box27686_24_gram2127_run : box27686_24_gram2126_left.bind (run row27686Orientation.signs 9 0x4031327032a79143a0726072a37143717031) = box27686_24_gram2127_run0 :=
  box27686_24_gram2127_run0_eq

private def box27686_24_gram2127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2127_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram2127_left : Option (Grid 12) := box27686_24_gram2127_leftRows.map Grid.ofRows
private theorem box27686_24_gram2127_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2127_run0 0 0 1 10 (128860601135484) false = box27686_24_gram2127_left := by decide +kernel

private def box27686_24_gram2127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2127_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram2127_right : Option (Grid 12) := box27686_24_gram2127_rightRows.map Grid.ofRows
private theorem box27686_24_gram2127_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2127_run0 0 0 1 10 (128860601135484) true = box27686_24_gram2127_right := by decide +kernel

private def box27686_24_gram2128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2127_left.bind (run row27686Orientation.signs 6 0x765363725471537175a1a471))).map Grid.toRows)
private def box27686_24_gram2128_run0 : Option (Grid 12) := box27686_24_gram2128_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2128_run0_eq : (box27686_24_gram2127_left.bind (run row27686Orientation.signs 6 0x765363725471537175a1a471)) = box27686_24_gram2128_run0 := by decide +kernel

private theorem box27686_24_gram2128_run : box27686_24_gram2127_left.bind (run row27686Orientation.signs 6 0x765363725471537175a1a471) = box27686_24_gram2128_run0 :=
  box27686_24_gram2128_run0_eq

private def box27686_24_gram2128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2128_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram2128_left : Option (Grid 12) := box27686_24_gram2128_leftRows.map Grid.ofRows
private theorem box27686_24_gram2128_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2128_run0 0 0 3 7 (96102164705950) false = box27686_24_gram2128_left := by decide +kernel

private def box27686_24_gram2128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2128_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram2128_right : Option (Grid 12) := box27686_24_gram2128_rightRows.map Grid.ofRows
private theorem box27686_24_gram2128_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2128_run0 0 0 3 7 (96102164705950) true = box27686_24_gram2128_right := by decide +kernel

private def box27686_24_gram2129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2128_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b8967561758621762161a5a62161a5a621984061a5a653635297536372954184a09740213021a78493a2738273527380737653914363724031327043a732a787a3a07376536372a072a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram2129_run0 : Option (Grid 12) := box27686_24_gram2129_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2129_run0_eq : (box27686_24_gram2128_left.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b8967561758621762161a5a62161a5a621984061a5a653635297536372954184a09740213021a78493a2738273527380737653914363724031327043a732a787a3a07376536372a072a3715371437170313270)) = box27686_24_gram2129_run0 := by decide +kernel

private def box27686_24_gram2129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2129_run0.bind (run row27686Orientation.signs 16 0x96b898b696718671762186b996b8967561758621762161a5a62161a5a6219840))).map Grid.toRows)
private def box27686_24_gram2129_run32 : Option (Grid 12) := box27686_24_gram2129_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2129_run32_eq : (box27686_24_gram2129_run0.bind (run row27686Orientation.signs 16 0x96b898b696718671762186b996b8967561758621762161a5a62161a5a6219840)) = box27686_24_gram2129_run32 := by decide +kernel

private theorem box27686_24_gram2129_run : box27686_24_gram2128_left.bind (run row27686Orientation.signs 48 0x96b898b696718671762186b996b8967561758621762161a5a62161a5a621984061a5a653635297536372954184a09740213021a78493a2738273527380737653914363724031327043a732a787a3a07376536372a072a3715371437170313270) = box27686_24_gram2129_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x96b898b696718671762186b996b8967561758621762161a5a62161a5a621984061a5a653635297536372954184a09740213021a78493a2738273527380737653914363724031327043a732a787a3a07376536372a072a3715371437170313270 box27686_24_gram2129_run0_eq (box27686_24_gram2129_run32_eq)

def box27686_24_gram2129 : Tree 12 := .close 48 0x96b898b696718671762186b996b8967561758621762161a5a62161a5a621984061a5a653635297536372954184a09740213021a78493a2738273527380737653914363724031327043a732a787a3a07376536372a072a3715371437170313270
private theorem box27686_24_gram2129_checked : box27686_24_gram2129.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2128_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2129_run (by decide +kernel)

private def box27686_24_gram2130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2128_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762161757621984061a5a6537653635252a1957184a0213084935273807391436372954198a03270a94032a787a3a07380737653a3715371437197317031))).map Grid.toRows)
private def box27686_24_gram2130_run0 : Option (Grid 12) := box27686_24_gram2130_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2130_run0_eq : (box27686_24_gram2128_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762161757621984061a5a6537653635252a1957184a0213084935273807391436372954198a03270a94032a787a3a07380737653a3715371437197317031)) = box27686_24_gram2130_run0 := by decide +kernel

private def box27686_24_gram2130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2130_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_24_gram2130_run32 : Option (Grid 12) := box27686_24_gram2130_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2130_run32_eq : (box27686_24_gram2130_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_24_gram2130_run32 := by decide +kernel

private theorem box27686_24_gram2130_run : box27686_24_gram2128_right.bind (run row27686Orientation.signs 36 0x86b996b898b696758671762161757621984061a5a6537653635252a1957184a0213084935273807391436372954198a03270a94032a787a3a07380737653a3715371437197317031) = box27686_24_gram2130_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696758671762161757621984061a5a6537653635252a1957184a0213084935273807391436372954198a03270a94032a787a3a07380737653a3715371437197317031 box27686_24_gram2130_run0_eq (box27686_24_gram2130_run32_eq)

def box27686_24_gram2130 : Tree 12 := .close 36 0x86b996b898b696758671762161757621984061a5a6537653635252a1957184a0213084935273807391436372954198a03270a94032a787a3a07380737653a3715371437197317031
private theorem box27686_24_gram2130_checked : box27686_24_gram2130.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2128_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2130_run (by decide +kernel)

def box27686_24_gram2128 : Tree 12 := .split 6 0x765363725471537175a1a471 3 7 (96102164705950) box27686_24_gram2129 box27686_24_gram2130
private theorem box27686_24_gram2128_checked : box27686_24_gram2128.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2127_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2128_run box27686_24_gram2128_left_eq box27686_24_gram2128_right_eq box27686_24_gram2129_checked box27686_24_gram2130_checked

private def box27686_24_gram2131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2127_right.bind (run row27686Orientation.signs 32 0x218661a582a3a273a382a3728132a671a27182612130321086b996b821a798b661a5967582a3a273a372a671a2718621762198a097402130321021a7617582a380a3827370a2a3729571a2717621a9402130321021a79753765363526152a2715271a0519541503121306320321021a75273507354715371a2716021213082a732a721a787a3a27387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram2131_run0 : Option (Grid 12) := box27686_24_gram2131_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2131_run0_eq : (box27686_24_gram2127_right.bind (run row27686Orientation.signs 32 0x218661a582a3a273a382a3728132a671a27182612130321086b996b821a798b661a5967582a3a273a372a671a2718621762198a097402130321021a7617582a380a3827370a2a3729571a2717621a9402130321021a79753765363526152a2715271a0519541503121306320321021a75273507354715371a2716021213082a732a721a787a3a27387a175a1a471a371)) = box27686_24_gram2131_run0 := by decide +kernel

private def box27686_24_gram2131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2131_run0.bind (run row27686Orientation.signs 32 0x218661a582a3a273a382a3728132a671a27182612130321086b996b821a798b661a5967582a3a273a372a671a2718621762198a097402130321021a7617582a380a3827370a2a3729571a2717621a940))).map Grid.toRows)
private def box27686_24_gram2131_run32 : Option (Grid 12) := box27686_24_gram2131_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2131_run32_eq : (box27686_24_gram2131_run0.bind (run row27686Orientation.signs 32 0x218661a582a3a273a382a3728132a671a27182612130321086b996b821a798b661a5967582a3a273a372a671a2718621762198a097402130321021a7617582a380a3827370a2a3729571a2717621a940)) = box27686_24_gram2131_run32 := by decide +kernel

private def box27686_24_gram2131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2131_run32.bind (run row27686Orientation.signs 8 0x218661a582a3a273a382a3728132a671))).map Grid.toRows)
private def box27686_24_gram2131_run64 : Option (Grid 12) := box27686_24_gram2131_run64Rows.map Grid.ofRows
private theorem box27686_24_gram2131_run64_eq : (box27686_24_gram2131_run32.bind (run row27686Orientation.signs 8 0x218661a582a3a273a382a3728132a671)) = box27686_24_gram2131_run64 := by decide +kernel

private theorem box27686_24_gram2131_run : box27686_24_gram2127_right.bind (run row27686Orientation.signs 72 0x218661a582a3a273a382a3728132a671a27182612130321086b996b821a798b661a5967582a3a273a372a671a2718621762198a097402130321021a7617582a380a3827370a2a3729571a2717621a9402130321021a79753765363526152a2715271a0519541503121306320321021a75273507354715371a2716021213082a732a721a787a3a27387a175a1a471a371) = box27686_24_gram2131_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x218661a582a3a273a382a3728132a671a27182612130321086b996b821a798b661a5967582a3a273a372a671a2718621762198a097402130321021a7617582a380a3827370a2a3729571a2717621a9402130321021a79753765363526152a2715271a0519541503121306320321021a75273507354715371a2716021213082a732a721a787a3a27387a175a1a471a371 box27686_24_gram2131_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x218661a582a3a273a382a3728132a671a27182612130321086b996b821a798b661a5967582a3a273a372a671a2718621762198a097402130321021a7617582a380a3827370a2a3729571a2717621a940 box27686_24_gram2131_run32_eq (box27686_24_gram2131_run64_eq))

def box27686_24_gram2131 : Tree 12 := .close 72 0x218661a582a3a273a382a3728132a671a27182612130321086b996b821a798b661a5967582a3a273a372a671a2718621762198a097402130321021a7617582a380a3827370a2a3729571a2717621a9402130321021a79753765363526152a2715271a0519541503121306320321021a75273507354715371a2716021213082a732a721a787a3a27387a175a1a471a371
private theorem box27686_24_gram2131_checked : box27686_24_gram2131.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2127_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2131_run (by decide +kernel)

def box27686_24_gram2127 : Tree 12 := .split 9 0x4031327032a79143a0726072a37143717031 1 10 (128860601135484) box27686_24_gram2128 box27686_24_gram2131
private theorem box27686_24_gram2127_checked : box27686_24_gram2127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2126_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2127_run box27686_24_gram2127_left_eq box27686_24_gram2127_right_eq box27686_24_gram2128_checked box27686_24_gram2131_checked

private def box27686_24_gram2132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2126_right.bind (run row27686Orientation.signs 32 0x21a7a27132a0213021a7a27132a0213021a7a073a372a27132a0213021a7a27132a021a7a073a372a271213021a7a27132a02130a27132a0213021a7a273327032a7a073a07260725471a37143717031))).map Grid.toRows)
private def box27686_24_gram2132_run0 : Option (Grid 12) := box27686_24_gram2132_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2132_run0_eq : (box27686_24_gram2126_right.bind (run row27686Orientation.signs 32 0x21a7a27132a0213021a7a27132a0213021a7a073a372a27132a0213021a7a27132a021a7a073a372a271213021a7a27132a02130a27132a0213021a7a273327032a7a073a07260725471a37143717031)) = box27686_24_gram2132_run0 := by decide +kernel

private def box27686_24_gram2132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2132_run0.bind (run row27686Orientation.signs 8 0x21a7a27132a0213021a7a27132a02130))).map Grid.toRows)
private def box27686_24_gram2132_run32 : Option (Grid 12) := box27686_24_gram2132_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2132_run32_eq : (box27686_24_gram2132_run0.bind (run row27686Orientation.signs 8 0x21a7a27132a0213021a7a27132a02130)) = box27686_24_gram2132_run32 := by decide +kernel

private theorem box27686_24_gram2132_run : box27686_24_gram2126_right.bind (run row27686Orientation.signs 40 0x21a7a27132a0213021a7a27132a0213021a7a073a372a27132a0213021a7a27132a021a7a073a372a271213021a7a27132a02130a27132a0213021a7a273327032a7a073a07260725471a37143717031) = box27686_24_gram2132_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x21a7a27132a0213021a7a27132a0213021a7a073a372a27132a0213021a7a27132a021a7a073a372a271213021a7a27132a02130a27132a0213021a7a273327032a7a073a07260725471a37143717031 box27686_24_gram2132_run0_eq (box27686_24_gram2132_run32_eq)

private def box27686_24_gram2132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2132_run32 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram2132_left : Option (Grid 12) := box27686_24_gram2132_leftRows.map Grid.ofRows
private theorem box27686_24_gram2132_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2132_run32 0 0 1 10 (128860601135484) false = box27686_24_gram2132_left := by decide +kernel

private def box27686_24_gram2132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2132_run32 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram2132_right : Option (Grid 12) := box27686_24_gram2132_rightRows.map Grid.ofRows
private theorem box27686_24_gram2132_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2132_run32 0 0 1 10 (128860601135484) true = box27686_24_gram2132_right := by decide +kernel

private def box27686_24_gram2133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2132_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a3a372a67196718671762198a02130321086b996b821a798b69675617587a38073a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a580739753a65376536352a2715271a051705140519541503121306320321021a782735273507391435371a2712130321043a721a787a387a175a154a150a1a471a371a2712130))).map Grid.toRows)
private def box27686_24_gram2133_run0 : Option (Grid 12) := box27686_24_gram2133_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2133_run0_eq : (box27686_24_gram2132_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a3a372a67196718671762198a02130321086b996b821a798b69675617587a38073a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a580739753a65376536352a2715271a051705140519541503121306320321021a782735273507391435371a2712130321043a721a787a387a175a154a150a1a471a371a2712130)) = box27686_24_gram2133_run0 := by decide +kernel

private def box27686_24_gram2133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2133_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a3a372a67196718671762198a02130321086b996b821a798b69675617587a38073a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a580739753a653))).map Grid.toRows)
private def box27686_24_gram2133_run32 : Option (Grid 12) := box27686_24_gram2133_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2133_run32_eq : (box27686_24_gram2133_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a3a372a67196718671762198a02130321086b996b821a798b69675617587a38073a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a580739753a653)) = box27686_24_gram2133_run32 := by decide +kernel

private def box27686_24_gram2133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2133_run32.bind (run row27686Orientation.signs 12 0x826186b996b898b661a582a3a372a67196718671762198a0))).map Grid.toRows)
private def box27686_24_gram2133_run64 : Option (Grid 12) := box27686_24_gram2133_run64Rows.map Grid.ofRows
private theorem box27686_24_gram2133_run64_eq : (box27686_24_gram2133_run32.bind (run row27686Orientation.signs 12 0x826186b996b898b661a582a3a372a67196718671762198a0)) = box27686_24_gram2133_run64 := by decide +kernel

private theorem box27686_24_gram2133_run : box27686_24_gram2132_left.bind (run row27686Orientation.signs 76 0x826186b996b898b661a582a3a372a67196718671762198a02130321086b996b821a798b69675617587a38073a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a580739753a65376536352a2715271a051705140519541503121306320321021a782735273507391435371a2712130321043a721a787a387a175a154a150a1a471a371a2712130) = box27686_24_gram2133_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x826186b996b898b661a582a3a372a67196718671762198a02130321086b996b821a798b69675617587a38073a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a580739753a65376536352a2715271a051705140519541503121306320321021a782735273507391435371a2712130321043a721a787a387a175a154a150a1a471a371a2712130 box27686_24_gram2133_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x826186b996b898b661a582a3a372a67196718671762198a02130321086b996b821a798b69675617587a38073a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a580739753a653 box27686_24_gram2133_run32_eq (box27686_24_gram2133_run64_eq))

def box27686_24_gram2133 : Tree 12 := .close 76 0x826186b996b898b661a582a3a372a67196718671762198a02130321086b996b821a798b69675617587a38073a3728671a27176212130321021a7617587a3a372a271762198a0a94097402130321021a761a580739753a65376536352a2715271a051705140519541503121306320321021a782735273507391435371a2712130321043a721a787a387a175a154a150a1a471a371a2712130
private theorem box27686_24_gram2133_checked : box27686_24_gram2133.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2132_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2133_run (by decide +kernel)

private def box27686_24_gram2134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2132_right.bind (run row27686Orientation.signs 8 0x21a7a2732130321032a721a7a273a371))).map Grid.toRows)
private def box27686_24_gram2134_run0 : Option (Grid 12) := box27686_24_gram2134_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2134_run0_eq : (box27686_24_gram2132_right.bind (run row27686Orientation.signs 8 0x21a7a2732130321032a721a7a273a371)) = box27686_24_gram2134_run0 := by decide +kernel

private theorem box27686_24_gram2134_run : box27686_24_gram2132_right.bind (run row27686Orientation.signs 8 0x21a7a2732130321032a721a7a273a371) = box27686_24_gram2134_run0 :=
  box27686_24_gram2134_run0_eq

def box27686_24_gram2134 : Tree 12 := .close 8 0x21a7a2732130321032a721a7a273a371
private theorem box27686_24_gram2134_checked : box27686_24_gram2134.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2132_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2134_run (by decide +kernel)

def box27686_24_gram2132 : Tree 12 := .split 40 0x21a7a27132a0213021a7a27132a0213021a7a073a372a27132a0213021a7a27132a021a7a073a372a271213021a7a27132a02130a27132a0213021a7a273327032a7a073a07260725471a37143717031 1 10 (128860601135484) box27686_24_gram2133 box27686_24_gram2134
private theorem box27686_24_gram2132_checked : box27686_24_gram2132.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2126_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2132_run box27686_24_gram2132_left_eq box27686_24_gram2132_right_eq box27686_24_gram2133_checked box27686_24_gram2134_checked

def box27686_24_gram2126 : Tree 12 := .split 2 0x43a7a371 1 7 (-37951765890128) box27686_24_gram2127 box27686_24_gram2132
private theorem box27686_24_gram2126_checked : box27686_24_gram2126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2125_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2126_run box27686_24_gram2126_left_eq box27686_24_gram2126_right_eq box27686_24_gram2127_checked box27686_24_gram2132_checked

private def box27686_24_gram2135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2125_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_24_gram2135_run0 : Option (Grid 12) := box27686_24_gram2135_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2135_run0_eq : (box27686_24_gram2125_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_24_gram2135_run0 := by decide +kernel

private theorem box27686_24_gram2135_run : box27686_24_gram2125_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_24_gram2135_run0 :=
  box27686_24_gram2135_run0_eq

private def box27686_24_gram2135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2135_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram2135_left : Option (Grid 12) := box27686_24_gram2135_leftRows.map Grid.ofRows
private theorem box27686_24_gram2135_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2135_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram2135_left := by decide +kernel

private def box27686_24_gram2135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2135_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram2135_right : Option (Grid 12) := box27686_24_gram2135_rightRows.map Grid.ofRows
private theorem box27686_24_gram2135_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2135_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram2135_right := by decide +kernel

private def box27686_24_gram2136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2135_left.bind (run row27686Orientation.signs 8 0x21304031327043a732a79143a3717031))).map Grid.toRows)
private def box27686_24_gram2136_run0 : Option (Grid 12) := box27686_24_gram2136_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2136_run0_eq : (box27686_24_gram2135_left.bind (run row27686Orientation.signs 8 0x21304031327043a732a79143a3717031)) = box27686_24_gram2136_run0 := by decide +kernel

private theorem box27686_24_gram2136_run : box27686_24_gram2135_left.bind (run row27686Orientation.signs 8 0x21304031327043a732a79143a3717031) = box27686_24_gram2136_run0 :=
  box27686_24_gram2136_run0_eq

private def box27686_24_gram2136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2136_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram2136_left : Option (Grid 12) := box27686_24_gram2136_leftRows.map Grid.ofRows
private theorem box27686_24_gram2136_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2136_run0 0 0 1 10 (128860601135484) false = box27686_24_gram2136_left := by decide +kernel

private def box27686_24_gram2136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2136_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram2136_right : Option (Grid 12) := box27686_24_gram2136_rightRows.map Grid.ofRows
private theorem box27686_24_gram2136_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2136_run0 0 0 1 10 (128860601135484) true = box27686_24_gram2136_right := by decide +kernel

private def box27686_24_gram2137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2136_left.bind (run row27686Orientation.signs 9 0x9541602198308073547187a375a1a471a371))).map Grid.toRows)
private def box27686_24_gram2137_run0 : Option (Grid 12) := box27686_24_gram2137_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2137_run0_eq : (box27686_24_gram2136_left.bind (run row27686Orientation.signs 9 0x9541602198308073547187a375a1a471a371)) = box27686_24_gram2137_run0 := by decide +kernel

private theorem box27686_24_gram2137_run : box27686_24_gram2136_left.bind (run row27686Orientation.signs 9 0x9541602198308073547187a375a1a471a371) = box27686_24_gram2137_run0 :=
  box27686_24_gram2137_run0_eq

private def box27686_24_gram2137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2137_run0 0 0 3 7 (107923603365868) false).map Grid.toRows)
private def box27686_24_gram2137_left : Option (Grid 12) := box27686_24_gram2137_leftRows.map Grid.ofRows
private theorem box27686_24_gram2137_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2137_run0 0 0 3 7 (107923603365868) false = box27686_24_gram2137_left := by decide +kernel

private def box27686_24_gram2137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2137_run0 0 0 3 7 (107923603365868) true).map Grid.toRows)
private def box27686_24_gram2137_right : Option (Grid 12) := box27686_24_gram2137_rightRows.map Grid.ofRows
private theorem box27686_24_gram2137_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2137_run0 0 0 3 7 (107923603365868) true = box27686_24_gram2137_right := by decide +kernel

private def box27686_24_gram2138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2137_left.bind (run row27686Orientation.signs 32 0x96b898b6967586717621984086b9967561759571762198a084a0a9409740213061a584938073a65376539143635252a1403132702130632043a732a787a35273a0739753a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_24_gram2138_run0 : Option (Grid 12) := box27686_24_gram2138_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2138_run0_eq : (box27686_24_gram2137_left.bind (run row27686Orientation.signs 32 0x96b898b6967586717621984086b9967561759571762198a084a0a9409740213061a584938073a65376539143635252a1403132702130632043a732a787a35273a0739753a0726072a3715371437170313270)) = box27686_24_gram2138_run0 := by decide +kernel

private def box27686_24_gram2138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2138_run0.bind (run row27686Orientation.signs 9 0x96b898b6967586717621984086b996756175))).map Grid.toRows)
private def box27686_24_gram2138_run32 : Option (Grid 12) := box27686_24_gram2138_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2138_run32_eq : (box27686_24_gram2138_run0.bind (run row27686Orientation.signs 9 0x96b898b6967586717621984086b996756175)) = box27686_24_gram2138_run32 := by decide +kernel

private theorem box27686_24_gram2138_run : box27686_24_gram2137_left.bind (run row27686Orientation.signs 41 0x96b898b6967586717621984086b9967561759571762198a084a0a9409740213061a584938073a65376539143635252a1403132702130632043a732a787a35273a0739753a0726072a3715371437170313270) = box27686_24_gram2138_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b6967586717621984086b9967561759571762198a084a0a9409740213061a584938073a65376539143635252a1403132702130632043a732a787a35273a0739753a0726072a3715371437170313270 box27686_24_gram2138_run0_eq (box27686_24_gram2138_run32_eq)

def box27686_24_gram2138 : Tree 12 := .close 41 0x96b898b6967586717621984086b9967561759571762198a084a0a9409740213061a584938073a65376539143635252a1403132702130632043a732a787a35273a0739753a0726072a3715371437170313270
private theorem box27686_24_gram2138_checked : box27686_24_gram2138.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2137_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2138_run (by decide +kernel)

private def box27686_24_gram2139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2137_right.bind (run row27686Orientation.signs 32 0x876587a385a375a3a382a37286718571a271826176212130321086b996b821a79675617587a386739843a372635252a19571a2717621632184a082a0984097402130321021a784935273807376539143615252a1a2715271403198a084a0a9402130632043a732a787a38493a07380739753a072a371537143717031))).map Grid.toRows)
private def box27686_24_gram2139_run0 : Option (Grid 12) := box27686_24_gram2139_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2139_run0_eq : (box27686_24_gram2137_right.bind (run row27686Orientation.signs 32 0x876587a385a375a3a382a37286718571a271826176212130321086b996b821a79675617587a386739843a372635252a19571a2717621632184a082a0984097402130321021a784935273807376539143615252a1a2715271403198a084a0a9402130632043a732a787a38493a07380739753a072a371537143717031)) = box27686_24_gram2139_run0 := by decide +kernel

private def box27686_24_gram2139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2139_run0.bind (run row27686Orientation.signs 30 0x876587a385a375a3a382a37286718571a271826176212130321086b996b821a79675617587a386739843a372635252a19571a2717621632184a082a0))).map Grid.toRows)
private def box27686_24_gram2139_run32 : Option (Grid 12) := box27686_24_gram2139_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2139_run32_eq : (box27686_24_gram2139_run0.bind (run row27686Orientation.signs 30 0x876587a385a375a3a382a37286718571a271826176212130321086b996b821a79675617587a386739843a372635252a19571a2717621632184a082a0)) = box27686_24_gram2139_run32 := by decide +kernel

private theorem box27686_24_gram2139_run : box27686_24_gram2137_right.bind (run row27686Orientation.signs 62 0x876587a385a375a3a382a37286718571a271826176212130321086b996b821a79675617587a386739843a372635252a19571a2717621632184a082a0984097402130321021a784935273807376539143615252a1a2715271403198a084a0a9402130632043a732a787a38493a07380739753a072a371537143717031) = box27686_24_gram2139_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x876587a385a375a3a382a37286718571a271826176212130321086b996b821a79675617587a386739843a372635252a19571a2717621632184a082a0984097402130321021a784935273807376539143615252a1a2715271403198a084a0a9402130632043a732a787a38493a07380739753a072a371537143717031 box27686_24_gram2139_run0_eq (box27686_24_gram2139_run32_eq)

def box27686_24_gram2139 : Tree 12 := .close 62 0x876587a385a375a3a382a37286718571a271826176212130321086b996b821a79675617587a386739843a372635252a19571a2717621632184a082a0984097402130321021a784935273807376539143615252a1a2715271403198a084a0a9402130632043a732a787a38493a07380739753a072a371537143717031
private theorem box27686_24_gram2139_checked : box27686_24_gram2139.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2137_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2139_run (by decide +kernel)

def box27686_24_gram2137 : Tree 12 := .split 9 0x9541602198308073547187a375a1a471a371 3 7 (107923603365868) box27686_24_gram2138 box27686_24_gram2139
private theorem box27686_24_gram2137_checked : box27686_24_gram2137.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2136_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2137_run box27686_24_gram2137_left_eq box27686_24_gram2137_right_eq box27686_24_gram2138_checked box27686_24_gram2139_checked

private def box27686_24_gram2140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2136_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_24_gram2140_run0 : Option (Grid 12) := box27686_24_gram2140_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2140_run0_eq : (box27686_24_gram2136_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_24_gram2140_run0 := by decide +kernel

private theorem box27686_24_gram2140_run : box27686_24_gram2136_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_24_gram2140_run0 :=
  box27686_24_gram2140_run0_eq

def box27686_24_gram2140 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_24_gram2140_checked : box27686_24_gram2140.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2136_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2140_run (by decide +kernel)

def box27686_24_gram2136 : Tree 12 := .split 8 0x21304031327043a732a79143a3717031 1 10 (128860601135484) box27686_24_gram2137 box27686_24_gram2140
private theorem box27686_24_gram2136_checked : box27686_24_gram2136.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2135_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2136_run box27686_24_gram2136_left_eq box27686_24_gram2136_right_eq box27686_24_gram2137_checked box27686_24_gram2140_checked

private def box27686_24_gram2141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2135_right.bind (run row27686Orientation.signs 13 0x312021a7a273a372321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_24_gram2141_run0 : Option (Grid 12) := box27686_24_gram2141_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2141_run0_eq : (box27686_24_gram2135_right.bind (run row27686Orientation.signs 13 0x312021a7a273a372321021a7a2712130321032a721a7a371a271)) = box27686_24_gram2141_run0 := by decide +kernel

private theorem box27686_24_gram2141_run : box27686_24_gram2135_right.bind (run row27686Orientation.signs 13 0x312021a7a273a372321021a7a2712130321032a721a7a371a271) = box27686_24_gram2141_run0 :=
  box27686_24_gram2141_run0_eq

def box27686_24_gram2141 : Tree 12 := .close 13 0x312021a7a273a372321021a7a2712130321032a721a7a371a271
private theorem box27686_24_gram2141_checked : box27686_24_gram2141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2135_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2141_run (by decide +kernel)

def box27686_24_gram2135 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 7 (-37951765890128) box27686_24_gram2136 box27686_24_gram2141
private theorem box27686_24_gram2135_checked : box27686_24_gram2135.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2125_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2135_run box27686_24_gram2135_left_eq box27686_24_gram2135_right_eq box27686_24_gram2136_checked box27686_24_gram2141_checked

def box27686_24_gram2125 : Tree 12 := .split 1 0xa471 3 7 (102012884035909) box27686_24_gram2126 box27686_24_gram2135
private theorem box27686_24_gram2125_checked : box27686_24_gram2125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2124_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2125_run box27686_24_gram2125_left_eq box27686_24_gram2125_right_eq box27686_24_gram2126_checked box27686_24_gram2135_checked

private def box27686_24_gram2142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2124_right.bind (run row27686Orientation.signs 11 0x2130327070a2a05150315043534132a7a27354a1a371))).map Grid.toRows)
private def box27686_24_gram2142_run0 : Option (Grid 12) := box27686_24_gram2142_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2142_run0_eq : (box27686_24_gram2124_right.bind (run row27686Orientation.signs 11 0x2130327070a2a05150315043534132a7a27354a1a371)) = box27686_24_gram2142_run0 := by decide +kernel

private theorem box27686_24_gram2142_run : box27686_24_gram2124_right.bind (run row27686Orientation.signs 11 0x2130327070a2a05150315043534132a7a27354a1a371) = box27686_24_gram2142_run0 :=
  box27686_24_gram2142_run0_eq

private def box27686_24_gram2142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2142_run0 0 0 3 7 (102012884035909) false).map Grid.toRows)
private def box27686_24_gram2142_left : Option (Grid 12) := box27686_24_gram2142_leftRows.map Grid.ofRows
private theorem box27686_24_gram2142_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2142_run0 0 0 3 7 (102012884035909) false = box27686_24_gram2142_left := by decide +kernel

private def box27686_24_gram2142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2142_run0 0 0 3 7 (102012884035909) true).map Grid.toRows)
private def box27686_24_gram2142_right : Option (Grid 12) := box27686_24_gram2142_rightRows.map Grid.ofRows
private theorem box27686_24_gram2142_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2142_run0 0 0 3 7 (102012884035909) true = box27686_24_gram2142_right := by decide +kernel

private def box27686_24_gram2143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2142_left.bind (run row27686Orientation.signs 14 0x312021a7a273a37232712130321021a7a2733271213032a7a3713271))).map Grid.toRows)
private def box27686_24_gram2143_run0 : Option (Grid 12) := box27686_24_gram2143_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2143_run0_eq : (box27686_24_gram2142_left.bind (run row27686Orientation.signs 14 0x312021a7a273a37232712130321021a7a2733271213032a7a3713271)) = box27686_24_gram2143_run0 := by decide +kernel

private theorem box27686_24_gram2143_run : box27686_24_gram2142_left.bind (run row27686Orientation.signs 14 0x312021a7a273a37232712130321021a7a2733271213032a7a3713271) = box27686_24_gram2143_run0 :=
  box27686_24_gram2143_run0_eq

def box27686_24_gram2143 : Tree 12 := .close 14 0x312021a7a273a37232712130321021a7a2733271213032a7a3713271
private theorem box27686_24_gram2143_checked : box27686_24_gram2143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2142_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2143_run (by decide +kernel)

private def box27686_24_gram2144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2142_right.bind (run row27686Orientation.signs 9 0x312021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_24_gram2144_run0 : Option (Grid 12) := box27686_24_gram2144_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2144_run0_eq : (box27686_24_gram2142_right.bind (run row27686Orientation.signs 9 0x312021a7a273a372a2713271213032a7a371)) = box27686_24_gram2144_run0 := by decide +kernel

private theorem box27686_24_gram2144_run : box27686_24_gram2142_right.bind (run row27686Orientation.signs 9 0x312021a7a273a372a2713271213032a7a371) = box27686_24_gram2144_run0 :=
  box27686_24_gram2144_run0_eq

def box27686_24_gram2144 : Tree 12 := .close 9 0x312021a7a273a372a2713271213032a7a371
private theorem box27686_24_gram2144_checked : box27686_24_gram2144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2142_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2144_run (by decide +kernel)

def box27686_24_gram2142 : Tree 12 := .split 11 0x2130327070a2a05150315043534132a7a27354a1a371 3 7 (102012884035909) box27686_24_gram2143 box27686_24_gram2144
private theorem box27686_24_gram2142_checked : box27686_24_gram2142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2124_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2142_run box27686_24_gram2142_left_eq box27686_24_gram2142_right_eq box27686_24_gram2143_checked box27686_24_gram2144_checked

def box27686_24_gram2124 : Tree 12 := .split 3 0x327043717031 1 10 (140224205541154) box27686_24_gram2125 box27686_24_gram2142
theorem box27686_24_gram2124_checked : box27686_24_gram2124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2084_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2124_run box27686_24_gram2124_left_eq box27686_24_gram2124_right_eq box27686_24_gram2125_checked box27686_24_gram2142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
