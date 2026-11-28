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
private def box27686_24_gram2106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2086_right.bind (run row27686Orientation.signs 11 0x321021303210213032102130a2735073a37153713271))).map Grid.toRows)
private def box27686_24_gram2106_run0 : Option (Grid 12) := box27686_24_gram2106_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2106_run0_eq : (box27686_24_gram2086_right.bind (run row27686Orientation.signs 11 0x321021303210213032102130a2735073a37153713271)) = box27686_24_gram2106_run0 := by decide +kernel

private theorem box27686_24_gram2106_run : box27686_24_gram2086_right.bind (run row27686Orientation.signs 11 0x321021303210213032102130a2735073a37153713271) = box27686_24_gram2106_run0 :=
  box27686_24_gram2106_run0_eq

private def box27686_24_gram2106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2106_run0 0 0 1 7 (-60678974701468) false).map Grid.toRows)
private def box27686_24_gram2106_left : Option (Grid 12) := box27686_24_gram2106_leftRows.map Grid.ofRows
private theorem box27686_24_gram2106_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2106_run0 0 0 1 7 (-60678974701468) false = box27686_24_gram2106_left := by decide +kernel

private def box27686_24_gram2106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2106_run0 0 0 1 7 (-60678974701468) true).map Grid.toRows)
private def box27686_24_gram2106_right : Option (Grid 12) := box27686_24_gram2106_rightRows.map Grid.ofRows
private theorem box27686_24_gram2106_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2106_run0 0 0 1 7 (-60678974701468) true = box27686_24_gram2106_right := by decide +kernel

private def box27686_24_gram2107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2106_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a675a98398439543854375a143519541a621762184a0a9402130321043a761a5a3758493a07380737653a47154715371a271a4514351a051543150314031a621984021306320321084a743a7a17587a38073615275a1a4715471a27152712130a375a17575a1a3715371327175317031))).map Grid.toRows)
private def box27686_24_gram2107_run0 : Option (Grid 12) := box27686_24_gram2107_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2107_run0_eq : (box27686_24_gram2106_left.bind (run row27686Orientation.signs 32 0x98b696a586a5a675a98398439543854375a143519541a621762184a0a9402130321043a761a5a3758493a07380737653a47154715371a271a4514351a051543150314031a621984021306320321084a743a7a17587a38073615275a1a4715471a27152712130a375a17575a1a3715371327175317031)) = box27686_24_gram2107_run0 := by decide +kernel

private def box27686_24_gram2107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2107_run0.bind (run row27686Orientation.signs 27 0x98b696a586a5a675a98398439543854375a143519541a621762184a0a9402130321043a761a5a3758493a07380737653a47154715371))).map Grid.toRows)
private def box27686_24_gram2107_run32 : Option (Grid 12) := box27686_24_gram2107_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2107_run32_eq : (box27686_24_gram2107_run0.bind (run row27686Orientation.signs 27 0x98b696a586a5a675a98398439543854375a143519541a621762184a0a9402130321043a761a5a3758493a07380737653a47154715371)) = box27686_24_gram2107_run32 := by decide +kernel

private theorem box27686_24_gram2107_run : box27686_24_gram2106_left.bind (run row27686Orientation.signs 59 0x98b696a586a5a675a98398439543854375a143519541a621762184a0a9402130321043a761a5a3758493a07380737653a47154715371a271a4514351a051543150314031a621984021306320321084a743a7a17587a38073615275a1a4715471a27152712130a375a17575a1a3715371327175317031) = box27686_24_gram2107_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98b696a586a5a675a98398439543854375a143519541a621762184a0a9402130321043a761a5a3758493a07380737653a47154715371a271a4514351a051543150314031a621984021306320321084a743a7a17587a38073615275a1a4715471a27152712130a375a17575a1a3715371327175317031 box27686_24_gram2107_run0_eq (box27686_24_gram2107_run32_eq)

def box27686_24_gram2107 : Tree 12 := .close 59 0x98b696a586a5a675a98398439543854375a143519541a621762184a0a9402130321043a761a5a3758493a07380737653a47154715371a271a4514351a051543150314031a621984021306320321084a743a7a17587a38073615275a1a4715471a27152712130a375a17575a1a3715371327175317031
private theorem box27686_24_gram2107_checked : box27686_24_gram2107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2106_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2107_run (by decide +kernel)

private def box27686_24_gram2108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2106_right.bind (run row27686Orientation.signs 9 0x3270705195415031807375a1547153717031))).map Grid.toRows)
private def box27686_24_gram2108_run0 : Option (Grid 12) := box27686_24_gram2108_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2108_run0_eq : (box27686_24_gram2106_right.bind (run row27686Orientation.signs 9 0x3270705195415031807375a1547153717031)) = box27686_24_gram2108_run0 := by decide +kernel

private theorem box27686_24_gram2108_run : box27686_24_gram2106_right.bind (run row27686Orientation.signs 9 0x3270705195415031807375a1547153717031) = box27686_24_gram2108_run0 :=
  box27686_24_gram2108_run0_eq

private def box27686_24_gram2108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2108_run0 0 0 1 10 (128860601135484) false).map Grid.toRows)
private def box27686_24_gram2108_left : Option (Grid 12) := box27686_24_gram2108_leftRows.map Grid.ofRows
private theorem box27686_24_gram2108_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2108_run0 0 0 1 10 (128860601135484) false = box27686_24_gram2108_left := by decide +kernel

private def box27686_24_gram2108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2108_run0 0 0 1 10 (128860601135484) true).map Grid.toRows)
private def box27686_24_gram2108_right : Option (Grid 12) := box27686_24_gram2108_rightRows.map Grid.ofRows
private theorem box27686_24_gram2108_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2108_run0 0 0 1 10 (128860601135484) true = box27686_24_gram2108_right := by decide +kernel

private def box27686_24_gram2109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2108_left.bind (run row27686Orientation.signs 14 0x84a03270807354717051403184a743a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_24_gram2109_run0 : Option (Grid 12) := box27686_24_gram2109_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2109_run0_eq : (box27686_24_gram2108_left.bind (run row27686Orientation.signs 14 0x84a03270807354717051403184a743a787a3a07375a1a471a371a051)) = box27686_24_gram2109_run0 := by decide +kernel

private theorem box27686_24_gram2109_run : box27686_24_gram2108_left.bind (run row27686Orientation.signs 14 0x84a03270807354717051403184a743a787a3a07375a1a471a371a051) = box27686_24_gram2109_run0 :=
  box27686_24_gram2109_run0_eq

private def box27686_24_gram2109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2109_run0 0 0 3 7 (107923603365868) false).map Grid.toRows)
private def box27686_24_gram2109_left : Option (Grid 12) := box27686_24_gram2109_leftRows.map Grid.ofRows
private theorem box27686_24_gram2109_left_eq : splitChild? row27686Orientation.signs box27686_24_gram2109_run0 0 0 3 7 (107923603365868) false = box27686_24_gram2109_left := by decide +kernel

private def box27686_24_gram2109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram2109_run0 0 0 3 7 (107923603365868) true).map Grid.toRows)
private def box27686_24_gram2109_right : Option (Grid 12) := box27686_24_gram2109_rightRows.map Grid.ofRows
private theorem box27686_24_gram2109_right_eq : splitChild? row27686Orientation.signs box27686_24_gram2109_run0 0 0 3 7 (107923603365868) true = box27686_24_gram2109_right := by decide +kernel

private def box27686_24_gram2110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2109_left.bind (run row27686Orientation.signs 32 0x826182a086b996b896756175984380438621762184a082a061a5804376a29571a27197419541a62184a02130819391438043615252a1a2715431403184a03270213043a732a75273a0738043a3715371703132709840))).map Grid.toRows)
private def box27686_24_gram2110_run0 : Option (Grid 12) := box27686_24_gram2110_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2110_run0_eq : (box27686_24_gram2109_left.bind (run row27686Orientation.signs 32 0x826182a086b996b896756175984380438621762184a082a061a5804376a29571a27197419541a62184a02130819391438043615252a1a2715431403184a03270213043a732a75273a0738043a3715371703132709840)) = box27686_24_gram2110_run0 := by decide +kernel

private def box27686_24_gram2110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2110_run0.bind (run row27686Orientation.signs 11 0x826182a086b996b896756175984380438621762184a0))).map Grid.toRows)
private def box27686_24_gram2110_run32 : Option (Grid 12) := box27686_24_gram2110_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2110_run32_eq : (box27686_24_gram2110_run0.bind (run row27686Orientation.signs 11 0x826182a086b996b896756175984380438621762184a0)) = box27686_24_gram2110_run32 := by decide +kernel

private theorem box27686_24_gram2110_run : box27686_24_gram2109_left.bind (run row27686Orientation.signs 43 0x826182a086b996b896756175984380438621762184a082a061a5804376a29571a27197419541a62184a02130819391438043615252a1a2715431403184a03270213043a732a75273a0738043a3715371703132709840) = box27686_24_gram2110_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x826182a086b996b896756175984380438621762184a082a061a5804376a29571a27197419541a62184a02130819391438043615252a1a2715431403184a03270213043a732a75273a0738043a3715371703132709840 box27686_24_gram2110_run0_eq (box27686_24_gram2110_run32_eq)

def box27686_24_gram2110 : Tree 12 := .close 43 0x826182a086b996b896756175984380438621762184a082a061a5804376a29571a27197419541a62184a02130819391438043615252a1a2715431403184a03270213043a732a75273a0738043a3715371703132709840
private theorem box27686_24_gram2110_checked : box27686_24_gram2110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2109_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2110_run (by decide +kernel)

private def box27686_24_gram2111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2109_right.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617597539843954380439571a2718621762184a082a0213043a791438043615252a1a271a4515431403184a032709840213043a732a75273a0739753765380436372a3715371327175317031))).map Grid.toRows)
private def box27686_24_gram2111_run0 : Option (Grid 12) := box27686_24_gram2111_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2111_run0_eq : (box27686_24_gram2109_right.bind (run row27686Orientation.signs 32 0x862182a086b996b89675617597539843954380439571a2718621762184a082a0213043a791438043615252a1a271a4515431403184a032709840213043a732a75273a0739753765380436372a3715371327175317031)) = box27686_24_gram2111_run0 := by decide +kernel

private def box27686_24_gram2111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2111_run0.bind (run row27686Orientation.signs 11 0x862182a086b996b89675617597539843954380439571))).map Grid.toRows)
private def box27686_24_gram2111_run32 : Option (Grid 12) := box27686_24_gram2111_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2111_run32_eq : (box27686_24_gram2111_run0.bind (run row27686Orientation.signs 11 0x862182a086b996b89675617597539843954380439571)) = box27686_24_gram2111_run32 := by decide +kernel

private theorem box27686_24_gram2111_run : box27686_24_gram2109_right.bind (run row27686Orientation.signs 43 0x862182a086b996b89675617597539843954380439571a2718621762184a082a0213043a791438043615252a1a271a4515431403184a032709840213043a732a75273a0739753765380436372a3715371327175317031) = box27686_24_gram2111_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x862182a086b996b89675617597539843954380439571a2718621762184a082a0213043a791438043615252a1a271a4515431403184a032709840213043a732a75273a0739753765380436372a3715371327175317031 box27686_24_gram2111_run0_eq (box27686_24_gram2111_run32_eq)

def box27686_24_gram2111 : Tree 12 := .close 43 0x862182a086b996b89675617597539843954380439571a2718621762184a082a0213043a791438043615252a1a271a4515431403184a032709840213043a732a75273a0739753765380436372a3715371327175317031
private theorem box27686_24_gram2111_checked : box27686_24_gram2111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2109_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2111_run (by decide +kernel)

def box27686_24_gram2109 : Tree 12 := .split 14 0x84a03270807354717051403184a743a787a3a07375a1a471a371a051 3 7 (107923603365868) box27686_24_gram2110 box27686_24_gram2111
private theorem box27686_24_gram2109_checked : box27686_24_gram2109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2108_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2109_run box27686_24_gram2109_left_eq box27686_24_gram2109_right_eq box27686_24_gram2110_checked box27686_24_gram2111_checked

private def box27686_24_gram2112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2108_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a58193a67196718621762186b996b898b661a59675a671957182618621762198a082a0a940954086b99675617597539571a2714031762198a0a9409540213032a761a59753914376a2a3514351a0515031a62132709540615252a154715371a271527170514031213043a732a775a1a471a371))).map Grid.toRows)
private def box27686_24_gram2112_run0 : Option (Grid 12) := box27686_24_gram2112_run0Rows.map Grid.ofRows
private theorem box27686_24_gram2112_run0_eq : (box27686_24_gram2108_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a58193a67196718621762186b996b898b661a59675a671957182618621762198a082a0a940954086b99675617597539571a2714031762198a0a9409540213032a761a59753914376a2a3514351a0515031a62132709540615252a154715371a271527170514031213043a732a775a1a471a371)) = box27686_24_gram2112_run0 := by decide +kernel

private def box27686_24_gram2112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram2112_run0.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a58193a67196718621762186b996b898b661a59675a671957182618621762198a082a0a940954086b99675617597539571a271))).map Grid.toRows)
private def box27686_24_gram2112_run32 : Option (Grid 12) := box27686_24_gram2112_run32Rows.map Grid.ofRows
private theorem box27686_24_gram2112_run32_eq : (box27686_24_gram2112_run0.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661a58193a67196718621762186b996b898b661a59675a671957182618621762198a082a0a940954086b99675617597539571a271)) = box27686_24_gram2112_run32 := by decide +kernel

private theorem box27686_24_gram2112_run : box27686_24_gram2108_right.bind (run row27686Orientation.signs 64 0x81628132826186b996b898b661a58193a67196718621762186b996b898b661a59675a671957182618621762198a082a0a940954086b99675617597539571a2714031762198a0a9409540213032a761a59753914376a2a3514351a0515031a62132709540615252a154715371a271527170514031213043a732a775a1a471a371) = box27686_24_gram2112_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x81628132826186b996b898b661a58193a67196718621762186b996b898b661a59675a671957182618621762198a082a0a940954086b99675617597539571a2714031762198a0a9409540213032a761a59753914376a2a3514351a0515031a62132709540615252a154715371a271527170514031213043a732a775a1a471a371 box27686_24_gram2112_run0_eq (box27686_24_gram2112_run32_eq)

def box27686_24_gram2112 : Tree 12 := .close 64 0x81628132826186b996b898b661a58193a67196718621762186b996b898b661a59675a671957182618621762198a082a0a940954086b99675617597539571a2714031762198a0a9409540213032a761a59753914376a2a3514351a0515031a62132709540615252a154715371a271527170514031213043a732a775a1a471a371
private theorem box27686_24_gram2112_checked : box27686_24_gram2112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2108_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram2112_run (by decide +kernel)

def box27686_24_gram2108 : Tree 12 := .split 9 0x3270705195415031807375a1547153717031 1 10 (128860601135484) box27686_24_gram2109 box27686_24_gram2112
private theorem box27686_24_gram2108_checked : box27686_24_gram2108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2106_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2108_run box27686_24_gram2108_left_eq box27686_24_gram2108_right_eq box27686_24_gram2109_checked box27686_24_gram2112_checked

def box27686_24_gram2106 : Tree 12 := .split 11 0x321021303210213032102130a2735073a37153713271 1 7 (-60678974701468) box27686_24_gram2107 box27686_24_gram2108
theorem box27686_24_gram2106_checked : box27686_24_gram2106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram2086_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram2106_run box27686_24_gram2106_left_eq box27686_24_gram2106_right_eq box27686_24_gram2107_checked box27686_24_gram2108_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
