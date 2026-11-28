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
private def box27686_25_gram2260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2220_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_25_gram2260_run0 : Option (Grid 12) := box27686_25_gram2260_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2260_run0_eq : (box27686_25_gram2220_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_25_gram2260_run0 := by decide +kernel

private theorem box27686_25_gram2260_run : box27686_25_gram2220_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_25_gram2260_run0 :=
  box27686_25_gram2260_run0_eq

private def box27686_25_gram2260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2260_run0 0 0 1 10 (140544712837054) false).map Grid.toRows)
private def box27686_25_gram2260_left : Option (Grid 12) := box27686_25_gram2260_leftRows.map Grid.ofRows
private theorem box27686_25_gram2260_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2260_run0 0 0 1 10 (140544712837054) false = box27686_25_gram2260_left := by decide +kernel

private def box27686_25_gram2260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2260_run0 0 0 1 10 (140544712837054) true).map Grid.toRows)
private def box27686_25_gram2260_right : Option (Grid 12) := box27686_25_gram2260_rightRows.map Grid.ofRows
private theorem box27686_25_gram2260_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2260_run0 0 0 1 10 (140544712837054) true = box27686_25_gram2260_right := by decide +kernel

private def box27686_25_gram2261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2260_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_25_gram2261_run0 : Option (Grid 12) := box27686_25_gram2261_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2261_run0_eq : (box27686_25_gram2260_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_25_gram2261_run0 := by decide +kernel

private theorem box27686_25_gram2261_run : box27686_25_gram2260_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_25_gram2261_run0 :=
  box27686_25_gram2261_run0_eq

private def box27686_25_gram2261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2261_run0 0 0 3 7 (102330846047587) false).map Grid.toRows)
private def box27686_25_gram2261_left : Option (Grid 12) := box27686_25_gram2261_leftRows.map Grid.ofRows
private theorem box27686_25_gram2261_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2261_run0 0 0 3 7 (102330846047587) false = box27686_25_gram2261_left := by decide +kernel

private def box27686_25_gram2261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2261_run0 0 0 3 7 (102330846047587) true).map Grid.toRows)
private def box27686_25_gram2261_right : Option (Grid 12) := box27686_25_gram2261_rightRows.map Grid.ofRows
private theorem box27686_25_gram2261_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2261_run0 0 0 3 7 (102330846047587) true = box27686_25_gram2261_right := by decide +kernel

private def box27686_25_gram2262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2261_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_25_gram2262_run0 : Option (Grid 12) := box27686_25_gram2262_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2262_run0_eq : (box27686_25_gram2261_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_25_gram2262_run0 := by decide +kernel

private theorem box27686_25_gram2262_run : box27686_25_gram2261_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_25_gram2262_run0 :=
  box27686_25_gram2262_run0_eq

private def box27686_25_gram2262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2262_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram2262_left : Option (Grid 12) := box27686_25_gram2262_leftRows.map Grid.ofRows
private theorem box27686_25_gram2262_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2262_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram2262_left := by decide +kernel

private def box27686_25_gram2262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2262_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram2262_right : Option (Grid 12) := box27686_25_gram2262_rightRows.map Grid.ofRows
private theorem box27686_25_gram2262_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2262_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram2262_right := by decide +kernel

private def box27686_25_gram2263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2262_left.bind (run row27686Orientation.signs 7 0x403132709143a072607243717031))).map Grid.toRows)
private def box27686_25_gram2263_run0 : Option (Grid 12) := box27686_25_gram2263_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2263_run0_eq : (box27686_25_gram2262_left.bind (run row27686Orientation.signs 7 0x403132709143a072607243717031)) = box27686_25_gram2263_run0 := by decide +kernel

private theorem box27686_25_gram2263_run : box27686_25_gram2262_left.bind (run row27686Orientation.signs 7 0x403132709143a072607243717031) = box27686_25_gram2263_run0 :=
  box27686_25_gram2263_run0_eq

private def box27686_25_gram2263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2263_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2263_left : Option (Grid 12) := box27686_25_gram2263_leftRows.map Grid.ofRows
private theorem box27686_25_gram2263_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2263_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2263_left := by decide +kernel

private def box27686_25_gram2263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2263_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2263_right : Option (Grid 12) := box27686_25_gram2263_rightRows.map Grid.ofRows
private theorem box27686_25_gram2263_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2263_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2263_right := by decide +kernel

private def box27686_25_gram2264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2263_left.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_25_gram2264_run0 : Option (Grid 12) := box27686_25_gram2264_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2264_run0_eq : (box27686_25_gram2263_left.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_25_gram2264_run0 := by decide +kernel

private theorem box27686_25_gram2264_run : box27686_25_gram2263_left.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_25_gram2264_run0 :=
  box27686_25_gram2264_run0_eq

private def box27686_25_gram2264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2264_run0 0 0 3 7 (96427529165306) false).map Grid.toRows)
private def box27686_25_gram2264_left : Option (Grid 12) := box27686_25_gram2264_leftRows.map Grid.ofRows
private theorem box27686_25_gram2264_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2264_run0 0 0 3 7 (96427529165306) false = box27686_25_gram2264_left := by decide +kernel

private def box27686_25_gram2264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2264_run0 0 0 3 7 (96427529165306) true).map Grid.toRows)
private def box27686_25_gram2264_right : Option (Grid 12) := box27686_25_gram2264_rightRows.map Grid.ofRows
private theorem box27686_25_gram2264_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2264_run0 0 0 3 7 (96427529165306) true = box27686_25_gram2264_right := by decide +kernel

private def box27686_25_gram2265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2264_left.bind (run row27686Orientation.signs 19 0x6372765363727653637298a05273807340313270a94043a732a787a3a073a371537143717031))).map Grid.toRows)
private def box27686_25_gram2265_run0 : Option (Grid 12) := box27686_25_gram2265_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2265_run0_eq : (box27686_25_gram2264_left.bind (run row27686Orientation.signs 19 0x6372765363727653637298a05273807340313270a94043a732a787a3a073a371537143717031)) = box27686_25_gram2265_run0 := by decide +kernel

private theorem box27686_25_gram2265_run : box27686_25_gram2264_left.bind (run row27686Orientation.signs 19 0x6372765363727653637298a05273807340313270a94043a732a787a3a073a371537143717031) = box27686_25_gram2265_run0 :=
  box27686_25_gram2265_run0_eq

private def box27686_25_gram2265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2265_run0 0 0 1 7 (-44146443623975) false).map Grid.toRows)
private def box27686_25_gram2265_left : Option (Grid 12) := box27686_25_gram2265_leftRows.map Grid.ofRows
private theorem box27686_25_gram2265_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2265_run0 0 0 1 7 (-44146443623975) false = box27686_25_gram2265_left := by decide +kernel

private def box27686_25_gram2265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2265_run0 0 0 1 7 (-44146443623975) true).map Grid.toRows)
private def box27686_25_gram2265_right : Option (Grid 12) := box27686_25_gram2265_rightRows.map Grid.ofRows
private theorem box27686_25_gram2265_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2265_run0 0 0 1 7 (-44146443623975) true = box27686_25_gram2265_right := by decide +kernel

private def box27686_25_gram2266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2265_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675984395718571954197318621762184a082a0213043a732a721a761a587a38193a273a0738073a65376539143a072635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_25_gram2266_run0 : Option (Grid 12) := box27686_25_gram2266_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2266_run0_eq : (box27686_25_gram2265_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758675984395718571954197318621762184a082a0213043a732a721a761a587a38193a273a0738073a65376539143a072635275a1a4715471a371537143717031)) = box27686_25_gram2266_run0 := by decide +kernel

private def box27686_25_gram2266_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2266_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675))).map Grid.toRows)
private def box27686_25_gram2266_run32 : Option (Grid 12) := box27686_25_gram2266_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2266_run32_eq : (box27686_25_gram2266_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69675)) = box27686_25_gram2266_run32 := by decide +kernel

private theorem box27686_25_gram2266_run : box27686_25_gram2265_left.bind (run row27686Orientation.signs 36 0x86b996b898b696758675984395718571954197318621762184a082a0213043a732a721a761a587a38193a273a0738073a65376539143a072635275a1a4715471a371537143717031) = box27686_25_gram2266_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b696758675984395718571954197318621762184a082a0213043a732a721a761a587a38193a273a0738073a65376539143a072635275a1a4715471a371537143717031 box27686_25_gram2266_run0_eq (box27686_25_gram2266_run32_eq)

def box27686_25_gram2266 : Tree 12 := .close 36 0x86b996b898b696758675984395718571954197318621762184a082a0213043a732a721a761a587a38193a273a0738073a65376539143a072635275a1a4715471a371537143717031
private theorem box27686_25_gram2266_checked : box27686_25_gram2266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2265_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2266_run (by decide +kernel)

private def box27686_25_gram2267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2265_right.bind (run row27686Orientation.signs 30 0x86b996b898b69675867598a38673857395419731762198a0a940213032a721a761a587a3a273a6539143a072635275a1a4715471a371637153714371))).map Grid.toRows)
private def box27686_25_gram2267_run0 : Option (Grid 12) := box27686_25_gram2267_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2267_run0_eq : (box27686_25_gram2265_right.bind (run row27686Orientation.signs 30 0x86b996b898b69675867598a38673857395419731762198a0a940213032a721a761a587a3a273a6539143a072635275a1a4715471a371637153714371)) = box27686_25_gram2267_run0 := by decide +kernel

private theorem box27686_25_gram2267_run : box27686_25_gram2265_right.bind (run row27686Orientation.signs 30 0x86b996b898b69675867598a38673857395419731762198a0a940213032a721a761a587a3a273a6539143a072635275a1a4715471a371637153714371) = box27686_25_gram2267_run0 :=
  box27686_25_gram2267_run0_eq

def box27686_25_gram2267 : Tree 12 := .close 30 0x86b996b898b69675867598a38673857395419731762198a0a940213032a721a761a587a3a273a6539143a072635275a1a4715471a371637153714371
private theorem box27686_25_gram2267_checked : box27686_25_gram2267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2265_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2267_run (by decide +kernel)

def box27686_25_gram2265 : Tree 12 := .split 19 0x6372765363727653637298a05273807340313270a94043a732a787a3a073a371537143717031 1 7 (-44146443623975) box27686_25_gram2266 box27686_25_gram2267
private theorem box27686_25_gram2265_checked : box27686_25_gram2265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2264_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2265_run box27686_25_gram2265_left_eq box27686_25_gram2265_right_eq box27686_25_gram2266_checked box27686_25_gram2267_checked

private def box27686_25_gram2268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2264_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758671762161757621984061a5a6537653635252a1957184a0974021306320849382735273807395414031602198a03270a940213043a732a787a3a07380739143a072a3715371437197317031))).map Grid.toRows)
private def box27686_25_gram2268_run0 : Option (Grid 12) := box27686_25_gram2268_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2268_run0_eq : (box27686_25_gram2264_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758671762161757621984061a5a6537653635252a1957184a0974021306320849382735273807395414031602198a03270a940213043a732a787a3a07380739143a072a3715371437197317031)) = box27686_25_gram2268_run0 := by decide +kernel

private def box27686_25_gram2268_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2268_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b6967561758671762161757621984061a5))).map Grid.toRows)
private def box27686_25_gram2268_run32 : Option (Grid 12) := box27686_25_gram2268_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2268_run32_eq : (box27686_25_gram2268_run0.bind (run row27686Orientation.signs 12 0x826186b996b898b6967561758671762161757621984061a5)) = box27686_25_gram2268_run32 := by decide +kernel

private theorem box27686_25_gram2268_run : box27686_25_gram2264_right.bind (run row27686Orientation.signs 44 0x826186b996b898b6967561758671762161757621984061a5a6537653635252a1957184a0974021306320849382735273807395414031602198a03270a940213043a732a787a3a07380739143a072a3715371437197317031) = box27686_25_gram2268_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x826186b996b898b6967561758671762161757621984061a5a6537653635252a1957184a0974021306320849382735273807395414031602198a03270a940213043a732a787a3a07380739143a072a3715371437197317031 box27686_25_gram2268_run0_eq (box27686_25_gram2268_run32_eq)

def box27686_25_gram2268 : Tree 12 := .close 44 0x826186b996b898b6967561758671762161757621984061a5a6537653635252a1957184a0974021306320849382735273807395414031602198a03270a940213043a732a787a3a07380739143a072a3715371437197317031
private theorem box27686_25_gram2268_checked : box27686_25_gram2268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2264_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2268_run (by decide +kernel)

def box27686_25_gram2264 : Tree 12 := .split 3 0x75a154a1a471 3 7 (96427529165306) box27686_25_gram2265 box27686_25_gram2268
private theorem box27686_25_gram2264_checked : box27686_25_gram2264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2263_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2264_run box27686_25_gram2264_left_eq box27686_25_gram2264_right_eq box27686_25_gram2265_checked box27686_25_gram2268_checked

private def box27686_25_gram2269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2263_right.bind (run row27686Orientation.signs 32 0x816281328261321086b996b821a798b661a582a3a372a67196718671a27198a097402130321021a761a587a380a38273a372a671a27176212130321021a7617587a3a2717621a9402130321021a79753765363526152a2715271a0519541503121306320321021a75273507354715371a2716021213032a7a27375a1a471a371))).map Grid.toRows)
private def box27686_25_gram2269_run0 : Option (Grid 12) := box27686_25_gram2269_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2269_run0_eq : (box27686_25_gram2263_right.bind (run row27686Orientation.signs 32 0x816281328261321086b996b821a798b661a582a3a372a67196718671a27198a097402130321021a761a587a380a38273a372a671a27176212130321021a7617587a3a2717621a9402130321021a79753765363526152a2715271a0519541503121306320321021a75273507354715371a2716021213032a7a27375a1a471a371)) = box27686_25_gram2269_run0 := by decide +kernel

private def box27686_25_gram2269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2269_run0.bind (run row27686Orientation.signs 32 0x816281328261321086b996b821a798b661a582a3a372a67196718671a27198a097402130321021a761a587a380a38273a372a671a27176212130321021a76175))).map Grid.toRows)
private def box27686_25_gram2269_run32 : Option (Grid 12) := box27686_25_gram2269_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2269_run32_eq : (box27686_25_gram2269_run0.bind (run row27686Orientation.signs 32 0x816281328261321086b996b821a798b661a582a3a372a67196718671a27198a097402130321021a761a587a380a38273a372a671a27176212130321021a76175)) = box27686_25_gram2269_run32 := by decide +kernel

private theorem box27686_25_gram2269_run : box27686_25_gram2263_right.bind (run row27686Orientation.signs 64 0x816281328261321086b996b821a798b661a582a3a372a67196718671a27198a097402130321021a761a587a380a38273a372a671a27176212130321021a7617587a3a2717621a9402130321021a79753765363526152a2715271a0519541503121306320321021a75273507354715371a2716021213032a7a27375a1a471a371) = box27686_25_gram2269_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x816281328261321086b996b821a798b661a582a3a372a67196718671a27198a097402130321021a761a587a380a38273a372a671a27176212130321021a7617587a3a2717621a9402130321021a79753765363526152a2715271a0519541503121306320321021a75273507354715371a2716021213032a7a27375a1a471a371 box27686_25_gram2269_run0_eq (box27686_25_gram2269_run32_eq)

def box27686_25_gram2269 : Tree 12 := .close 64 0x816281328261321086b996b821a798b661a582a3a372a67196718671a27198a097402130321021a761a587a380a38273a372a671a27176212130321021a7617587a3a2717621a9402130321021a79753765363526152a2715271a0519541503121306320321021a75273507354715371a2716021213032a7a27375a1a471a371
private theorem box27686_25_gram2269_checked : box27686_25_gram2269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2263_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2269_run (by decide +kernel)

def box27686_25_gram2263 : Tree 12 := .split 7 0x403132709143a072607243717031 1 10 (129203739988456) box27686_25_gram2264 box27686_25_gram2269
private theorem box27686_25_gram2263_checked : box27686_25_gram2263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2262_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2263_run box27686_25_gram2263_left_eq box27686_25_gram2263_right_eq box27686_25_gram2264_checked box27686_25_gram2269_checked

private def box27686_25_gram2270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2262_right.bind (run row27686Orientation.signs 17 0x32a021a7a271213021a7a2735371327032a7a073a072607275a15471a37143717031))).map Grid.toRows)
private def box27686_25_gram2270_run0 : Option (Grid 12) := box27686_25_gram2270_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2270_run0_eq : (box27686_25_gram2262_right.bind (run row27686Orientation.signs 17 0x32a021a7a271213021a7a2735371327032a7a073a072607275a15471a37143717031)) = box27686_25_gram2270_run0 := by decide +kernel

private theorem box27686_25_gram2270_run : box27686_25_gram2262_right.bind (run row27686Orientation.signs 17 0x32a021a7a271213021a7a2735371327032a7a073a072607275a15471a37143717031) = box27686_25_gram2270_run0 :=
  box27686_25_gram2270_run0_eq

private def box27686_25_gram2270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2270_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2270_left : Option (Grid 12) := box27686_25_gram2270_leftRows.map Grid.ofRows
private theorem box27686_25_gram2270_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2270_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2270_left := by decide +kernel

private def box27686_25_gram2270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2270_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2270_right : Option (Grid 12) := box27686_25_gram2270_rightRows.map Grid.ofRows
private theorem box27686_25_gram2270_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2270_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2270_right := by decide +kernel

private def box27686_25_gram2271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2270_left.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385a380a38573a073a382a372a6719671a27187618261321086b996b898b661a5a67196718671762198a02130321096b821a798b69675617587a382a38073a3728671a27176212130321021a7617587a3a372a27176212130321021a761a576536352a2715271a62198a0a940974021306320321021a78273807397536152a2715271a051705140519541503160212130321021a752735073914361525371a27152712130321021a787a3527375a154a150a1a471a371a2712130))).map Grid.toRows)
private def box27686_25_gram2271_run0 : Option (Grid 12) := box27686_25_gram2271_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2271_run0_eq : (box27686_25_gram2270_left.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385a380a38573a073a382a372a6719671a27187618261321086b996b898b661a5a67196718671762198a02130321096b821a798b69675617587a382a38073a3728671a27176212130321021a7617587a3a372a27176212130321021a761a576536352a2715271a62198a0a940974021306320321021a78273807397536152a2715271a051705140519541503160212130321021a752735073914361525371a27152712130321021a787a3527375a154a150a1a471a371a2712130)) = box27686_25_gram2271_run0 := by decide +kernel

private def box27686_25_gram2271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2271_run0.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385a380a38573a073a382a372a6719671a27187618261321086b996b898b661a5a67196718671762198a02130321096b821a798b69675617587a382a38073a3728671a27176212130321021a7617587a3a372a27176212130321021a761a576536352a2715271a62198a0a940974021306320321021a782738073))).map Grid.toRows)
private def box27686_25_gram2271_run32 : Option (Grid 12) := box27686_25_gram2271_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2271_run32_eq : (box27686_25_gram2271_run0.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385a380a38573a073a382a372a6719671a27187618261321086b996b898b661a5a67196718671762198a02130321096b821a798b69675617587a382a38073a3728671a27176212130321021a7617587a3a372a27176212130321021a761a576536352a2715271a62198a0a940974021306320321021a782738073)) = box27686_25_gram2271_run32 := by decide +kernel

private def box27686_25_gram2271_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2271_run32.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385a380a38573a073a382a372a6719671a27187618261321086b996b898b661a5a67196718671762198a02130321096b821a798b69675617587a3))).map Grid.toRows)
private def box27686_25_gram2271_run64 : Option (Grid 12) := box27686_25_gram2271_run64Rows.map Grid.ofRows
private theorem box27686_25_gram2271_run64_eq : (box27686_25_gram2271_run32.bind (run row27686Orientation.signs 32 0x409884a798b686a587a385a380a38573a073a382a372a6719671a27187618261321086b996b898b661a5a67196718671762198a02130321096b821a798b69675617587a3)) = box27686_25_gram2271_run64 := by decide +kernel

private def box27686_25_gram2271_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2271_run64.bind (run row27686Orientation.signs 2 0x409884a7))).map Grid.toRows)
private def box27686_25_gram2271_run96 : Option (Grid 12) := box27686_25_gram2271_run96Rows.map Grid.ofRows
private theorem box27686_25_gram2271_run96_eq : (box27686_25_gram2271_run64.bind (run row27686Orientation.signs 2 0x409884a7)) = box27686_25_gram2271_run96 := by decide +kernel

private theorem box27686_25_gram2271_run : box27686_25_gram2270_left.bind (run row27686Orientation.signs 98 0x409884a798b686a587a385a380a38573a073a382a372a6719671a27187618261321086b996b898b661a5a67196718671762198a02130321096b821a798b69675617587a382a38073a3728671a27176212130321021a7617587a3a372a27176212130321021a761a576536352a2715271a62198a0a940974021306320321021a78273807397536152a2715271a051705140519541503160212130321021a752735073914361525371a27152712130321021a787a3527375a154a150a1a471a371a2712130) = box27686_25_gram2271_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x409884a798b686a587a385a380a38573a073a382a372a6719671a27187618261321086b996b898b661a5a67196718671762198a02130321096b821a798b69675617587a382a38073a3728671a27176212130321021a7617587a3a372a27176212130321021a761a576536352a2715271a62198a0a940974021306320321021a78273807397536152a2715271a051705140519541503160212130321021a752735073914361525371a27152712130321021a787a3527375a154a150a1a471a371a2712130 box27686_25_gram2271_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x409884a798b686a587a385a380a38573a073a382a372a6719671a27187618261321086b996b898b661a5a67196718671762198a02130321096b821a798b69675617587a382a38073a3728671a27176212130321021a7617587a3a372a27176212130321021a761a576536352a2715271a62198a0a940974021306320321021a782738073 box27686_25_gram2271_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x409884a798b686a587a385a380a38573a073a382a372a6719671a27187618261321086b996b898b661a5a67196718671762198a02130321096b821a798b69675617587a3 box27686_25_gram2271_run64_eq (box27686_25_gram2271_run96_eq)))

def box27686_25_gram2271 : Tree 12 := .close 98 0x409884a798b686a587a385a380a38573a073a382a372a6719671a27187618261321086b996b898b661a5a67196718671762198a02130321096b821a798b69675617587a382a38073a3728671a27176212130321021a7617587a3a372a27176212130321021a761a576536352a2715271a62198a0a940974021306320321021a78273807397536152a2715271a051705140519541503160212130321021a752735073914361525371a27152712130321021a787a3527375a154a150a1a471a371a2712130
private theorem box27686_25_gram2271_checked : box27686_25_gram2271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2270_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2271_run (by decide +kernel)

private def box27686_25_gram2272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2270_right.bind (run row27686Orientation.signs 9 0x21a7a273a3722130321032a721a7a273a371))).map Grid.toRows)
private def box27686_25_gram2272_run0 : Option (Grid 12) := box27686_25_gram2272_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2272_run0_eq : (box27686_25_gram2270_right.bind (run row27686Orientation.signs 9 0x21a7a273a3722130321032a721a7a273a371)) = box27686_25_gram2272_run0 := by decide +kernel

private theorem box27686_25_gram2272_run : box27686_25_gram2270_right.bind (run row27686Orientation.signs 9 0x21a7a273a3722130321032a721a7a273a371) = box27686_25_gram2272_run0 :=
  box27686_25_gram2272_run0_eq

def box27686_25_gram2272 : Tree 12 := .close 9 0x21a7a273a3722130321032a721a7a273a371
private theorem box27686_25_gram2272_checked : box27686_25_gram2272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2270_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2272_run (by decide +kernel)

def box27686_25_gram2270 : Tree 12 := .split 17 0x32a021a7a271213021a7a2735371327032a7a073a072607275a15471a37143717031 1 10 (129203739988456) box27686_25_gram2271 box27686_25_gram2272
private theorem box27686_25_gram2270_checked : box27686_25_gram2270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2262_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2270_run box27686_25_gram2270_left_eq box27686_25_gram2270_right_eq box27686_25_gram2271_checked box27686_25_gram2272_checked

def box27686_25_gram2262 : Tree 12 := .split 2 0x43a7a371 1 7 (-38475957199676) box27686_25_gram2263 box27686_25_gram2270
private theorem box27686_25_gram2262_checked : box27686_25_gram2262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2261_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2262_run box27686_25_gram2262_left_eq box27686_25_gram2262_right_eq box27686_25_gram2263_checked box27686_25_gram2270_checked

private def box27686_25_gram2273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2261_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_25_gram2273_run0 : Option (Grid 12) := box27686_25_gram2273_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2273_run0_eq : (box27686_25_gram2261_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_25_gram2273_run0 := by decide +kernel

private theorem box27686_25_gram2273_run : box27686_25_gram2261_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_25_gram2273_run0 :=
  box27686_25_gram2273_run0_eq

private def box27686_25_gram2273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2273_run0 0 0 1 7 (-38475957199676) false).map Grid.toRows)
private def box27686_25_gram2273_left : Option (Grid 12) := box27686_25_gram2273_leftRows.map Grid.ofRows
private theorem box27686_25_gram2273_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2273_run0 0 0 1 7 (-38475957199676) false = box27686_25_gram2273_left := by decide +kernel

private def box27686_25_gram2273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2273_run0 0 0 1 7 (-38475957199676) true).map Grid.toRows)
private def box27686_25_gram2273_right : Option (Grid 12) := box27686_25_gram2273_rightRows.map Grid.ofRows
private theorem box27686_25_gram2273_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2273_run0 0 0 1 7 (-38475957199676) true = box27686_25_gram2273_right := by decide +kernel

private def box27686_25_gram2274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2273_left.bind (run row27686Orientation.signs 6 0x2130327043a732a7a3717031))).map Grid.toRows)
private def box27686_25_gram2274_run0 : Option (Grid 12) := box27686_25_gram2274_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2274_run0_eq : (box27686_25_gram2273_left.bind (run row27686Orientation.signs 6 0x2130327043a732a7a3717031)) = box27686_25_gram2274_run0 := by decide +kernel

private theorem box27686_25_gram2274_run : box27686_25_gram2273_left.bind (run row27686Orientation.signs 6 0x2130327043a732a7a3717031) = box27686_25_gram2274_run0 :=
  box27686_25_gram2274_run0_eq

private def box27686_25_gram2274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2274_run0 0 0 1 10 (129203739988456) false).map Grid.toRows)
private def box27686_25_gram2274_left : Option (Grid 12) := box27686_25_gram2274_leftRows.map Grid.ofRows
private theorem box27686_25_gram2274_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2274_run0 0 0 1 10 (129203739988456) false = box27686_25_gram2274_left := by decide +kernel

private def box27686_25_gram2274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2274_run0 0 0 1 10 (129203739988456) true).map Grid.toRows)
private def box27686_25_gram2274_right : Option (Grid 12) := box27686_25_gram2274_rightRows.map Grid.ofRows
private theorem box27686_25_gram2274_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2274_run0 0 0 1 10 (129203739988456) true = box27686_25_gram2274_right := by decide +kernel

private def box27686_25_gram2275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2274_left.bind (run row27686Orientation.signs 11 0x9571602197535471954184a787a375a154a1a471a371))).map Grid.toRows)
private def box27686_25_gram2275_run0 : Option (Grid 12) := box27686_25_gram2275_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2275_run0_eq : (box27686_25_gram2274_left.bind (run row27686Orientation.signs 11 0x9571602197535471954184a787a375a154a1a471a371)) = box27686_25_gram2275_run0 := by decide +kernel

private theorem box27686_25_gram2275_run : box27686_25_gram2274_left.bind (run row27686Orientation.signs 11 0x9571602197535471954184a787a375a154a1a471a371) = box27686_25_gram2275_run0 :=
  box27686_25_gram2275_run0_eq

private def box27686_25_gram2275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2275_run0 0 0 3 7 (108234162929868) false).map Grid.toRows)
private def box27686_25_gram2275_left : Option (Grid 12) := box27686_25_gram2275_leftRows.map Grid.ofRows
private theorem box27686_25_gram2275_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2275_run0 0 0 3 7 (108234162929868) false = box27686_25_gram2275_left := by decide +kernel

private def box27686_25_gram2275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2275_run0 0 0 3 7 (108234162929868) true).map Grid.toRows)
private def box27686_25_gram2275_right : Option (Grid 12) := box27686_25_gram2275_rightRows.map Grid.ofRows
private theorem box27686_25_gram2275_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2275_run0 0 0 3 7 (108234162929868) true = box27686_25_gram2275_right := by decide +kernel

private def box27686_25_gram2276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2275_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762198406175762184a0974021308073765391436352615252a1403132702130632032a787a35273a0739753a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_25_gram2276_run0 : Option (Grid 12) := box27686_25_gram2276_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2276_run0_eq : (box27686_25_gram2275_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762198406175762184a0974021308073765391436352615252a1403132702130632032a787a35273a0739753a0726072a3715371437170313270)) = box27686_25_gram2276_run0 := by decide +kernel

private def box27686_25_gram2276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2276_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_25_gram2276_run32 : Option (Grid 12) := box27686_25_gram2276_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2276_run32_eq : (box27686_25_gram2276_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_25_gram2276_run32 := by decide +kernel

private theorem box27686_25_gram2276_run : box27686_25_gram2275_left.bind (run row27686Orientation.signs 34 0x86b996b898b696718671762198406175762184a0974021308073765391436352615252a1403132702130632032a787a35273a0739753a0726072a3715371437170313270) = box27686_25_gram2276_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b898b696718671762198406175762184a0974021308073765391436352615252a1403132702130632032a787a35273a0739753a0726072a3715371437170313270 box27686_25_gram2276_run0_eq (box27686_25_gram2276_run32_eq)

def box27686_25_gram2276 : Tree 12 := .close 34 0x86b996b898b696718671762198406175762184a0974021308073765391436352615252a1403132702130632032a787a35273a0739753a0726072a3715371437170313270
private theorem box27686_25_gram2276_checked : box27686_25_gram2276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2275_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2276_run (by decide +kernel)

private def box27686_25_gram2277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2275_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637598a3a37296718671a2717621a94098402130321086b921a79675617587a3a073a3729571a2713271762184a0984097402130321021a78073975376539143615252a1a27152719541403184a02130632043a732a787a3a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_25_gram2277_run0 : Option (Grid 12) := box27686_25_gram2277_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2277_run0_eq : (box27686_25_gram2275_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6637598a3a37296718671a2717621a94098402130321086b921a79675617587a3a073a3729571a2713271762184a0984097402130321021a78073975376539143615252a1a27152719541403184a02130632043a732a787a3a07380739143a072a371537143717031)) = box27686_25_gram2277_run0 := by decide +kernel

private def box27686_25_gram2277_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2277_run0.bind (run row27686Orientation.signs 23 0x63b8b39898b6637598a3a37296718671a2717621a94098402130321086b921a79675617587a3a073a3729571a271))).map Grid.toRows)
private def box27686_25_gram2277_run32 : Option (Grid 12) := box27686_25_gram2277_run32Rows.map Grid.ofRows
private theorem box27686_25_gram2277_run32_eq : (box27686_25_gram2277_run0.bind (run row27686Orientation.signs 23 0x63b8b39898b6637598a3a37296718671a2717621a94098402130321086b921a79675617587a3a073a3729571a271)) = box27686_25_gram2277_run32 := by decide +kernel

private theorem box27686_25_gram2277_run : box27686_25_gram2275_right.bind (run row27686Orientation.signs 55 0x63b8b39898b6637598a3a37296718671a2717621a94098402130321086b921a79675617587a3a073a3729571a2713271762184a0984097402130321021a78073975376539143615252a1a27152719541403184a02130632043a732a787a3a07380739143a072a371537143717031) = box27686_25_gram2277_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x63b8b39898b6637598a3a37296718671a2717621a94098402130321086b921a79675617587a3a073a3729571a2713271762184a0984097402130321021a78073975376539143615252a1a27152719541403184a02130632043a732a787a3a07380739143a072a371537143717031 box27686_25_gram2277_run0_eq (box27686_25_gram2277_run32_eq)

def box27686_25_gram2277 : Tree 12 := .close 55 0x63b8b39898b6637598a3a37296718671a2717621a94098402130321086b921a79675617587a3a073a3729571a2713271762184a0984097402130321021a78073975376539143615252a1a27152719541403184a02130632043a732a787a3a07380739143a072a371537143717031
private theorem box27686_25_gram2277_checked : box27686_25_gram2277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2275_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2277_run (by decide +kernel)

def box27686_25_gram2275 : Tree 12 := .split 11 0x9571602197535471954184a787a375a154a1a471a371 3 7 (108234162929868) box27686_25_gram2276 box27686_25_gram2277
private theorem box27686_25_gram2275_checked : box27686_25_gram2275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2274_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2275_run box27686_25_gram2275_left_eq box27686_25_gram2275_right_eq box27686_25_gram2276_checked box27686_25_gram2277_checked

private def box27686_25_gram2278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2274_right.bind (run row27686Orientation.signs 8 0x312021a7a271213032a721a7a371a271))).map Grid.toRows)
private def box27686_25_gram2278_run0 : Option (Grid 12) := box27686_25_gram2278_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2278_run0_eq : (box27686_25_gram2274_right.bind (run row27686Orientation.signs 8 0x312021a7a271213032a721a7a371a271)) = box27686_25_gram2278_run0 := by decide +kernel

private theorem box27686_25_gram2278_run : box27686_25_gram2274_right.bind (run row27686Orientation.signs 8 0x312021a7a271213032a721a7a371a271) = box27686_25_gram2278_run0 :=
  box27686_25_gram2278_run0_eq

def box27686_25_gram2278 : Tree 12 := .close 8 0x312021a7a271213032a721a7a371a271
private theorem box27686_25_gram2278_checked : box27686_25_gram2278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2274_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2278_run (by decide +kernel)

def box27686_25_gram2274 : Tree 12 := .split 6 0x2130327043a732a7a3717031 1 10 (129203739988456) box27686_25_gram2275 box27686_25_gram2278
private theorem box27686_25_gram2274_checked : box27686_25_gram2274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2273_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2274_run box27686_25_gram2274_left_eq box27686_25_gram2274_right_eq box27686_25_gram2275_checked box27686_25_gram2278_checked

private def box27686_25_gram2279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2273_right.bind (run row27686Orientation.signs 15 0x10a3a372321021a7a2712130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_25_gram2279_run0 : Option (Grid 12) := box27686_25_gram2279_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2279_run0_eq : (box27686_25_gram2273_right.bind (run row27686Orientation.signs 15 0x10a3a372321021a7a2712130321021a7a2712130321032a721a7a371a271)) = box27686_25_gram2279_run0 := by decide +kernel

private theorem box27686_25_gram2279_run : box27686_25_gram2273_right.bind (run row27686Orientation.signs 15 0x10a3a372321021a7a2712130321021a7a2712130321032a721a7a371a271) = box27686_25_gram2279_run0 :=
  box27686_25_gram2279_run0_eq

def box27686_25_gram2279 : Tree 12 := .close 15 0x10a3a372321021a7a2712130321021a7a2712130321032a721a7a371a271
private theorem box27686_25_gram2279_checked : box27686_25_gram2279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2273_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2279_run (by decide +kernel)

def box27686_25_gram2273 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 7 (-38475957199676) box27686_25_gram2274 box27686_25_gram2279
private theorem box27686_25_gram2273_checked : box27686_25_gram2273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2261_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2273_run box27686_25_gram2273_left_eq box27686_25_gram2273_right_eq box27686_25_gram2274_checked box27686_25_gram2279_checked

def box27686_25_gram2261 : Tree 12 := .split 1 0xa471 3 7 (102330846047587) box27686_25_gram2262 box27686_25_gram2273
private theorem box27686_25_gram2261_checked : box27686_25_gram2261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2260_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2261_run box27686_25_gram2261_left_eq box27686_25_gram2261_right_eq box27686_25_gram2262_checked box27686_25_gram2273_checked

private def box27686_25_gram2280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2260_right.bind (run row27686Orientation.signs 5 0x3210213032a7a273a371))).map Grid.toRows)
private def box27686_25_gram2280_run0 : Option (Grid 12) := box27686_25_gram2280_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2280_run0_eq : (box27686_25_gram2260_right.bind (run row27686Orientation.signs 5 0x3210213032a7a273a371)) = box27686_25_gram2280_run0 := by decide +kernel

private theorem box27686_25_gram2280_run : box27686_25_gram2260_right.bind (run row27686Orientation.signs 5 0x3210213032a7a273a371) = box27686_25_gram2280_run0 :=
  box27686_25_gram2280_run0_eq

private def box27686_25_gram2280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2280_run0 0 0 3 7 (102330846047587) false).map Grid.toRows)
private def box27686_25_gram2280_left : Option (Grid 12) := box27686_25_gram2280_leftRows.map Grid.ofRows
private theorem box27686_25_gram2280_left_eq : splitChild? row27686Orientation.signs box27686_25_gram2280_run0 0 0 3 7 (102330846047587) false = box27686_25_gram2280_left := by decide +kernel

private def box27686_25_gram2280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram2280_run0 0 0 3 7 (102330846047587) true).map Grid.toRows)
private def box27686_25_gram2280_right : Option (Grid 12) := box27686_25_gram2280_rightRows.map Grid.ofRows
private theorem box27686_25_gram2280_right_eq : splitChild? row27686Orientation.signs box27686_25_gram2280_run0 0 0 3 7 (102330846047587) true = box27686_25_gram2280_right := by decide +kernel

private def box27686_25_gram2281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2280_left.bind (run row27686Orientation.signs 16 0x10a3a372321021a7a273a37232712130321021a7a2733271213032a7a3713271))).map Grid.toRows)
private def box27686_25_gram2281_run0 : Option (Grid 12) := box27686_25_gram2281_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2281_run0_eq : (box27686_25_gram2280_left.bind (run row27686Orientation.signs 16 0x10a3a372321021a7a273a37232712130321021a7a2733271213032a7a3713271)) = box27686_25_gram2281_run0 := by decide +kernel

private theorem box27686_25_gram2281_run : box27686_25_gram2280_left.bind (run row27686Orientation.signs 16 0x10a3a372321021a7a273a37232712130321021a7a2733271213032a7a3713271) = box27686_25_gram2281_run0 :=
  box27686_25_gram2281_run0_eq

def box27686_25_gram2281 : Tree 12 := .close 16 0x10a3a372321021a7a273a37232712130321021a7a2733271213032a7a3713271
private theorem box27686_25_gram2281_checked : box27686_25_gram2281.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2280_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2281_run (by decide +kernel)

private def box27686_25_gram2282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram2280_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a273a372a2713271213032a7a371))).map Grid.toRows)
private def box27686_25_gram2282_run0 : Option (Grid 12) := box27686_25_gram2282_run0Rows.map Grid.ofRows
private theorem box27686_25_gram2282_run0_eq : (box27686_25_gram2280_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a273a372a2713271213032a7a371)) = box27686_25_gram2282_run0 := by decide +kernel

private theorem box27686_25_gram2282_run : box27686_25_gram2280_right.bind (run row27686Orientation.signs 11 0x10a3a372321021a7a273a372a2713271213032a7a371) = box27686_25_gram2282_run0 :=
  box27686_25_gram2282_run0_eq

def box27686_25_gram2282 : Tree 12 := .close 11 0x10a3a372321021a7a273a372a2713271213032a7a371
private theorem box27686_25_gram2282_checked : box27686_25_gram2282.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2280_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram2282_run (by decide +kernel)

def box27686_25_gram2280 : Tree 12 := .split 5 0x3210213032a7a273a371 3 7 (102330846047587) box27686_25_gram2281 box27686_25_gram2282
private theorem box27686_25_gram2280_checked : box27686_25_gram2280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2260_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2280_run box27686_25_gram2280_left_eq box27686_25_gram2280_right_eq box27686_25_gram2281_checked box27686_25_gram2282_checked

def box27686_25_gram2260 : Tree 12 := .split 2 0x32707031 1 10 (140544712837054) box27686_25_gram2261 box27686_25_gram2280
theorem box27686_25_gram2260_checked : box27686_25_gram2260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram2220_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram2260_run box27686_25_gram2260_left_eq box27686_25_gram2260_right_eq box27686_25_gram2261_checked box27686_25_gram2280_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
