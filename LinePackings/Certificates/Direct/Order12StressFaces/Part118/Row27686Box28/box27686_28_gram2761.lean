module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram2761_run : box27686_28_gram2733_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2733_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2733_right

private def box27686_28_gram2761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2733_right 0 0 3 7 (103288366973610) false).map Grid.toRows)
private def box27686_28_gram2761_left : Option (Grid 12) := box27686_28_gram2761_leftRows.map Grid.ofRows
private theorem box27686_28_gram2761_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2733_right 0 0 3 7 (103288366973610) false = box27686_28_gram2761_left := by decide +kernel

private def box27686_28_gram2761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2733_right 0 0 3 7 (103288366973610) true).map Grid.toRows)
private def box27686_28_gram2761_right : Option (Grid 12) := box27686_28_gram2761_rightRows.map Grid.ofRows
private theorem box27686_28_gram2761_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2733_right 0 0 3 7 (103288366973610) true = box27686_28_gram2761_right := by decide +kernel

private def box27686_28_gram2762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2761_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_28_gram2762_run0 : Option (Grid 12) := box27686_28_gram2762_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2762_run0_eq : (box27686_28_gram2761_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_28_gram2762_run0 := by decide +kernel

private theorem box27686_28_gram2762_run : box27686_28_gram2761_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_28_gram2762_run0 :=
  box27686_28_gram2762_run0_eq

private def box27686_28_gram2762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2762_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2762_left : Option (Grid 12) := box27686_28_gram2762_leftRows.map Grid.ofRows
private theorem box27686_28_gram2762_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2762_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2762_left := by decide +kernel

private def box27686_28_gram2762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2762_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2762_right : Option (Grid 12) := box27686_28_gram2762_rightRows.map Grid.ofRows
private theorem box27686_28_gram2762_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2762_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2762_right := by decide +kernel

private def box27686_28_gram2763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2762_left.bind (run row27686Orientation.signs 4 0x43a754a1a471a371))).map Grid.toRows)
private def box27686_28_gram2763_run0 : Option (Grid 12) := box27686_28_gram2763_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2763_run0_eq : (box27686_28_gram2762_left.bind (run row27686Orientation.signs 4 0x43a754a1a471a371)) = box27686_28_gram2763_run0 := by decide +kernel

private theorem box27686_28_gram2763_run : box27686_28_gram2762_left.bind (run row27686Orientation.signs 4 0x43a754a1a471a371) = box27686_28_gram2763_run0 :=
  box27686_28_gram2763_run0_eq

private def box27686_28_gram2763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2763_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2763_left : Option (Grid 12) := box27686_28_gram2763_leftRows.map Grid.ofRows
private theorem box27686_28_gram2763_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2763_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2763_left := by decide +kernel

private def box27686_28_gram2763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2763_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2763_right : Option (Grid 12) := box27686_28_gram2763_rightRows.map Grid.ofRows
private theorem box27686_28_gram2763_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2763_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2763_right := by decide +kernel

private def box27686_28_gram2764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2763_left.bind (run row27686Orientation.signs 5 0x5471403175a1a4717031))).map Grid.toRows)
private def box27686_28_gram2764_run0 : Option (Grid 12) := box27686_28_gram2764_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2764_run0_eq : (box27686_28_gram2763_left.bind (run row27686Orientation.signs 5 0x5471403175a1a4717031)) = box27686_28_gram2764_run0 := by decide +kernel

private theorem box27686_28_gram2764_run : box27686_28_gram2763_left.bind (run row27686Orientation.signs 5 0x5471403175a1a4717031) = box27686_28_gram2764_run0 :=
  box27686_28_gram2764_run0_eq

private def box27686_28_gram2764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2764_run0 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram2764_left : Option (Grid 12) := box27686_28_gram2764_leftRows.map Grid.ofRows
private theorem box27686_28_gram2764_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2764_run0 0 0 3 7 (97407459372753) false = box27686_28_gram2764_left := by decide +kernel

private def box27686_28_gram2764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2764_run0 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram2764_right : Option (Grid 12) := box27686_28_gram2764_rightRows.map Grid.ofRows
private theorem box27686_28_gram2764_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2764_run0 0 0 3 7 (97407459372753) true = box27686_28_gram2764_right := by decide +kernel

private def box27686_28_gram2765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2764_left.bind (run row27686Orientation.signs 19 0x6372213084935273765363724031327043a732a787a376536372a072a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2765_run0 : Option (Grid 12) := box27686_28_gram2765_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2765_run0_eq : (box27686_28_gram2764_left.bind (run row27686Orientation.signs 19 0x6372213084935273765363724031327043a732a787a376536372a072a3715371437170313270)) = box27686_28_gram2765_run0 := by decide +kernel

private theorem box27686_28_gram2765_run : box27686_28_gram2764_left.bind (run row27686Orientation.signs 19 0x6372213084935273765363724031327043a732a787a376536372a072a3715371437170313270) = box27686_28_gram2765_run0 :=
  box27686_28_gram2765_run0_eq

private def box27686_28_gram2765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2765_run0 0 0 1 10 (124597981196696) false).map Grid.toRows)
private def box27686_28_gram2765_left : Option (Grid 12) := box27686_28_gram2765_leftRows.map Grid.ofRows
private theorem box27686_28_gram2765_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2765_run0 0 0 1 10 (124597981196696) false = box27686_28_gram2765_left := by decide +kernel

private def box27686_28_gram2765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2765_run0 0 0 1 10 (124597981196696) true).map Grid.toRows)
private def box27686_28_gram2765_right : Option (Grid 12) := box27686_28_gram2765_rightRows.map Grid.ofRows
private theorem box27686_28_gram2765_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2765_run0 0 0 1 10 (124597981196696) true = box27686_28_gram2765_right := by decide +kernel

private def box27686_28_gram2766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2765_left.bind (run row27686Orientation.signs 32 0x96b898b6967586719571762186b996b896758675617598a39753954186217621a9409840974061a58573827381738073914385715371a62184a043a761a587a3a273a0738073a6537653635275a154a152a1a471a371))).map Grid.toRows)
private def box27686_28_gram2766_run0 : Option (Grid 12) := box27686_28_gram2766_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2766_run0_eq : (box27686_28_gram2765_left.bind (run row27686Orientation.signs 32 0x96b898b6967586719571762186b996b896758675617598a39753954186217621a9409840974061a58573827381738073914385715371a62184a043a761a587a3a273a0738073a6537653635275a154a152a1a471a371)) = box27686_28_gram2766_run0 := by decide +kernel

private def box27686_28_gram2766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2766_run0.bind (run row27686Orientation.signs 11 0x96b898b6967586719571762186b996b8967586756175))).map Grid.toRows)
private def box27686_28_gram2766_run32 : Option (Grid 12) := box27686_28_gram2766_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2766_run32_eq : (box27686_28_gram2766_run0.bind (run row27686Orientation.signs 11 0x96b898b6967586719571762186b996b8967586756175)) = box27686_28_gram2766_run32 := by decide +kernel

private theorem box27686_28_gram2766_run : box27686_28_gram2765_left.bind (run row27686Orientation.signs 43 0x96b898b6967586719571762186b996b896758675617598a39753954186217621a9409840974061a58573827381738073914385715371a62184a043a761a587a3a273a0738073a6537653635275a154a152a1a471a371) = box27686_28_gram2766_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b6967586719571762186b996b896758675617598a39753954186217621a9409840974061a58573827381738073914385715371a62184a043a761a587a3a273a0738073a6537653635275a154a152a1a471a371 box27686_28_gram2766_run0_eq (box27686_28_gram2766_run32_eq)

def box27686_28_gram2766 : Tree 12 := .close 43 0x96b898b6967586719571762186b996b896758675617598a39753954186217621a9409840974061a58573827381738073914385715371a62184a043a761a587a3a273a0738073a6537653635275a154a152a1a471a371
private theorem box27686_28_gram2766_checked : box27686_28_gram2766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2765_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2766_run (by decide +kernel)

private def box27686_28_gram2767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2765_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69671867163717621984086b996b8967586756175857397539571857195418621762184a09840974021a761a5a2738273817380739753a6539143635252a153719541403184a0213043a732a721a787a3a2735273a073807387a175a154a1a471a371))).map Grid.toRows)
private def box27686_28_gram2767_run0 : Option (Grid 12) := box27686_28_gram2767_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2767_run0_eq : (box27686_28_gram2765_right.bind (run row27686Orientation.signs 32 0x63b8b39898b69671867163717621984086b996b8967586756175857397539571857195418621762184a09840974021a761a5a2738273817380739753a6539143635252a153719541403184a0213043a732a721a787a3a2735273a073807387a175a154a1a471a371)) = box27686_28_gram2767_run0 := by decide +kernel

private def box27686_28_gram2767_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2767_run0.bind (run row27686Orientation.signs 20 0x63b8b39898b69671867163717621984086b996b89675867561758573975395718571954186217621))).map Grid.toRows)
private def box27686_28_gram2767_run32 : Option (Grid 12) := box27686_28_gram2767_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2767_run32_eq : (box27686_28_gram2767_run0.bind (run row27686Orientation.signs 20 0x63b8b39898b69671867163717621984086b996b89675867561758573975395718571954186217621)) = box27686_28_gram2767_run32 := by decide +kernel

private theorem box27686_28_gram2767_run : box27686_28_gram2765_right.bind (run row27686Orientation.signs 52 0x63b8b39898b69671867163717621984086b996b8967586756175857397539571857195418621762184a09840974021a761a5a2738273817380739753a6539143635252a153719541403184a0213043a732a721a787a3a2735273a073807387a175a154a1a471a371) = box27686_28_gram2767_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x63b8b39898b69671867163717621984086b996b8967586756175857397539571857195418621762184a09840974021a761a5a2738273817380739753a6539143635252a153719541403184a0213043a732a721a787a3a2735273a073807387a175a154a1a471a371 box27686_28_gram2767_run0_eq (box27686_28_gram2767_run32_eq)

def box27686_28_gram2767 : Tree 12 := .close 52 0x63b8b39898b69671867163717621984086b996b8967586756175857397539571857195418621762184a09840974021a761a5a2738273817380739753a6539143635252a153719541403184a0213043a732a721a787a3a2735273a073807387a175a154a1a471a371
private theorem box27686_28_gram2767_checked : box27686_28_gram2767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2765_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2767_run (by decide +kernel)

def box27686_28_gram2765 : Tree 12 := .split 19 0x6372213084935273765363724031327043a732a787a376536372a072a3715371437170313270 1 10 (124597981196696) box27686_28_gram2766 box27686_28_gram2767
private theorem box27686_28_gram2765_checked : box27686_28_gram2765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2764_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2765_run box27686_28_gram2765_left_eq box27686_28_gram2765_right_eq box27686_28_gram2766_checked box27686_28_gram2767_checked

private def box27686_28_gram2768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2764_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b8967561758671762161757621984076536352615252a184a097402130632084935273807395414031602198a03270a940213032a787a3a07380739143a0726072a37153714371973170313270))).map Grid.toRows)
private def box27686_28_gram2768_run0 : Option (Grid 12) := box27686_28_gram2768_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2768_run0_eq : (box27686_28_gram2764_right.bind (run row27686Orientation.signs 32 0x96b898b696718671762186b996b8967561758671762161757621984076536352615252a184a097402130632084935273807395414031602198a03270a940213032a787a3a07380739143a0726072a37153714371973170313270)) = box27686_28_gram2768_run0 := by decide +kernel

private def box27686_28_gram2768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2768_run0.bind (run row27686Orientation.signs 13 0x96b898b696718671762186b996b8967561758671762161757621))).map Grid.toRows)
private def box27686_28_gram2768_run32 : Option (Grid 12) := box27686_28_gram2768_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2768_run32_eq : (box27686_28_gram2768_run0.bind (run row27686Orientation.signs 13 0x96b898b696718671762186b996b8967561758671762161757621)) = box27686_28_gram2768_run32 := by decide +kernel

private theorem box27686_28_gram2768_run : box27686_28_gram2764_right.bind (run row27686Orientation.signs 45 0x96b898b696718671762186b996b8967561758671762161757621984076536352615252a184a097402130632084935273807395414031602198a03270a940213032a787a3a07380739143a0726072a37153714371973170313270) = box27686_28_gram2768_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x96b898b696718671762186b996b8967561758671762161757621984076536352615252a184a097402130632084935273807395414031602198a03270a940213032a787a3a07380739143a0726072a37153714371973170313270 box27686_28_gram2768_run0_eq (box27686_28_gram2768_run32_eq)

def box27686_28_gram2768 : Tree 12 := .close 45 0x96b898b696718671762186b996b8967561758671762161757621984076536352615252a184a097402130632084935273807395414031602198a03270a940213032a787a3a07380739143a0726072a37153714371973170313270
private theorem box27686_28_gram2768_checked : box27686_28_gram2768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2764_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2768_run (by decide +kernel)

def box27686_28_gram2764 : Tree 12 := .split 5 0x5471403175a1a4717031 3 7 (97407459372753) box27686_28_gram2765 box27686_28_gram2768
private theorem box27686_28_gram2764_checked : box27686_28_gram2764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2763_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2764_run box27686_28_gram2764_left_eq box27686_28_gram2764_right_eq box27686_28_gram2765_checked box27686_28_gram2768_checked

private def box27686_28_gram2769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2763_right.bind (run row27686Orientation.signs 32 0x21a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a76152a271527121306320321021a7a2712130321021a776a2a2712130321021a7a2712130321021a7a2712130321021a7a271405195415031213021a7a2735273507391435371327043a732a7a97487a387a175a15471a3717031))).map Grid.toRows)
private def box27686_28_gram2769_run0 : Option (Grid 12) := box27686_28_gram2769_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2769_run0_eq : (box27686_28_gram2763_right.bind (run row27686Orientation.signs 32 0x21a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a76152a271527121306320321021a7a2712130321021a776a2a2712130321021a7a2712130321021a7a2712130321021a7a271405195415031213021a7a2735273507391435371327043a732a7a97487a387a175a15471a3717031)) = box27686_28_gram2769_run0 := by decide +kernel

private def box27686_28_gram2769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2769_run0.bind (run row27686Orientation.signs 32 0x21a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a76152a271527121306320321021a7a2712130321021a776a2a271))).map Grid.toRows)
private def box27686_28_gram2769_run32 : Option (Grid 12) := box27686_28_gram2769_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2769_run32_eq : (box27686_28_gram2769_run0.bind (run row27686Orientation.signs 32 0x21a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a76152a271527121306320321021a7a2712130321021a776a2a271)) = box27686_28_gram2769_run32 := by decide +kernel

private def box27686_28_gram2769_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2769_run32.bind (run row27686Orientation.signs 6 0x21a76175a271762121303210))).map Grid.toRows)
private def box27686_28_gram2769_run64 : Option (Grid 12) := box27686_28_gram2769_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2769_run64_eq : (box27686_28_gram2769_run32.bind (run row27686Orientation.signs 6 0x21a76175a271762121303210)) = box27686_28_gram2769_run64 := by decide +kernel

private theorem box27686_28_gram2769_run : box27686_28_gram2763_right.bind (run row27686Orientation.signs 70 0x21a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a76152a271527121306320321021a7a2712130321021a776a2a2712130321021a7a2712130321021a7a2712130321021a7a271405195415031213021a7a2735273507391435371327043a732a7a97487a387a175a15471a3717031) = box27686_28_gram2769_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x21a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a76152a271527121306320321021a7a2712130321021a776a2a2712130321021a7a2712130321021a7a2712130321021a7a271405195415031213021a7a2735273507391435371327043a732a7a97487a387a175a15471a3717031 box27686_28_gram2769_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x21a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a76152a271527121306320321021a7a2712130321021a776a2a271 box27686_28_gram2769_run32_eq (box27686_28_gram2769_run64_eq))

private def box27686_28_gram2769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2769_run64 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram2769_left : Option (Grid 12) := box27686_28_gram2769_leftRows.map Grid.ofRows
private theorem box27686_28_gram2769_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2769_run64 0 0 3 7 (97407459372753) false = box27686_28_gram2769_left := by decide +kernel

private def box27686_28_gram2769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2769_run64 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram2769_right : Option (Grid 12) := box27686_28_gram2769_rightRows.map Grid.ofRows
private theorem box27686_28_gram2769_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2769_run64 0 0 3 7 (97407459372753) true = box27686_28_gram2769_right := by decide +kernel

private def box27686_28_gram2770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2769_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b6617582a3a27382738173a37296718671762198a032a0a94097402130321032a721a787a3a273a07380739753a072a37153717031))).map Grid.toRows)
private def box27686_28_gram2770_run0 : Option (Grid 12) := box27686_28_gram2770_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2770_run0_eq : (box27686_28_gram2769_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b821a798b6617582a3a27382738173a37296718671762198a032a0a94097402130321032a721a787a3a273a07380739753a072a37153717031)) = box27686_28_gram2770_run0 := by decide +kernel

private def box27686_28_gram2770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2770_run0.bind (run row27686Orientation.signs 1 0x8162))).map Grid.toRows)
private def box27686_28_gram2770_run32 : Option (Grid 12) := box27686_28_gram2770_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2770_run32_eq : (box27686_28_gram2770_run0.bind (run row27686Orientation.signs 1 0x8162)) = box27686_28_gram2770_run32 := by decide +kernel

private theorem box27686_28_gram2770_run : box27686_28_gram2769_left.bind (run row27686Orientation.signs 33 0x81628132826186b996b821a798b6617582a3a27382738173a37296718671762198a032a0a94097402130321032a721a787a3a273a07380739753a072a37153717031) = box27686_28_gram2770_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x81628132826186b996b821a798b6617582a3a27382738173a37296718671762198a032a0a94097402130321032a721a787a3a273a07380739753a072a37153717031 box27686_28_gram2770_run0_eq (box27686_28_gram2770_run32_eq)

def box27686_28_gram2770 : Tree 12 := .close 33 0x81628132826186b996b821a798b6617582a3a27382738173a37296718671762198a032a0a94097402130321032a721a787a3a273a07380739753a072a37153717031
private theorem box27686_28_gram2770_checked : box27686_28_gram2770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2769_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2770_run (by decide +kernel)

private def box27686_28_gram2771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2769_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86967586739753a67163719541a6217621632198a0a94097402130321032a721a761a587a3a273a07380739143a372a072a671a371537143717031762121303210))).map Grid.toRows)
private def box27686_28_gram2771_run0 : Option (Grid 12) := box27686_28_gram2771_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2771_run0_eq : (box27686_28_gram2769_right.bind (run row27686Orientation.signs 32 0x63b996b898b6b3a6ba86967586739753a67163719541a6217621632198a0a94097402130321032a721a761a587a3a273a07380739143a372a072a671a371537143717031762121303210)) = box27686_28_gram2771_run0 := by decide +kernel

private def box27686_28_gram2771_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2771_run0.bind (run row27686Orientation.signs 5 0x63b996b898b6b3a6ba86))).map Grid.toRows)
private def box27686_28_gram2771_run32 : Option (Grid 12) := box27686_28_gram2771_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2771_run32_eq : (box27686_28_gram2771_run0.bind (run row27686Orientation.signs 5 0x63b996b898b6b3a6ba86)) = box27686_28_gram2771_run32 := by decide +kernel

private theorem box27686_28_gram2771_run : box27686_28_gram2769_right.bind (run row27686Orientation.signs 37 0x63b996b898b6b3a6ba86967586739753a67163719541a6217621632198a0a94097402130321032a721a761a587a3a273a07380739143a372a072a671a371537143717031762121303210) = box27686_28_gram2771_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x63b996b898b6b3a6ba86967586739753a67163719541a6217621632198a0a94097402130321032a721a761a587a3a273a07380739143a372a072a671a371537143717031762121303210 box27686_28_gram2771_run0_eq (box27686_28_gram2771_run32_eq)

def box27686_28_gram2771 : Tree 12 := .close 37 0x63b996b898b6b3a6ba86967586739753a67163719541a6217621632198a0a94097402130321032a721a761a587a3a273a07380739143a372a072a671a371537143717031762121303210
private theorem box27686_28_gram2771_checked : box27686_28_gram2771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2769_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2771_run (by decide +kernel)

def box27686_28_gram2769 : Tree 12 := .split 70 0x21a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a761a5a271a6212130321021a76152a271527121306320321021a7a2712130321021a776a2a2712130321021a7a2712130321021a7a2712130321021a7a271405195415031213021a7a2735273507391435371327043a732a7a97487a387a175a15471a3717031 3 7 (97407459372753) box27686_28_gram2770 box27686_28_gram2771
private theorem box27686_28_gram2769_checked : box27686_28_gram2769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2763_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2769_run box27686_28_gram2769_left_eq box27686_28_gram2769_right_eq box27686_28_gram2770_checked box27686_28_gram2771_checked

def box27686_28_gram2763 : Tree 12 := .split 4 0x43a754a1a471a371 1 7 (-39887057426491) box27686_28_gram2764 box27686_28_gram2769
private theorem box27686_28_gram2763_checked : box27686_28_gram2763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2762_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2763_run box27686_28_gram2763_left_eq box27686_28_gram2763_right_eq box27686_28_gram2764_checked box27686_28_gram2769_checked

private def box27686_28_gram2772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2762_right.bind (run row27686Orientation.signs 6 0x2130327043a732a7a471a371))).map Grid.toRows)
private def box27686_28_gram2772_run0 : Option (Grid 12) := box27686_28_gram2772_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2772_run0_eq : (box27686_28_gram2762_right.bind (run row27686Orientation.signs 6 0x2130327043a732a7a471a371)) = box27686_28_gram2772_run0 := by decide +kernel

private theorem box27686_28_gram2772_run : box27686_28_gram2762_right.bind (run row27686Orientation.signs 6 0x2130327043a732a7a471a371) = box27686_28_gram2772_run0 :=
  box27686_28_gram2772_run0_eq

private def box27686_28_gram2772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2772_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2772_left : Option (Grid 12) := box27686_28_gram2772_leftRows.map Grid.ofRows
private theorem box27686_28_gram2772_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2772_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2772_left := by decide +kernel

private def box27686_28_gram2772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2772_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2772_right : Option (Grid 12) := box27686_28_gram2772_rightRows.map Grid.ofRows
private theorem box27686_28_gram2772_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2772_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2772_right := by decide +kernel

private def box27686_28_gram2773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2772_left.bind (run row27686Orientation.signs 32 0x86b996b898b682a398a0321086b996b821a798b68073a3729671a2718621762198a097402130321021a761a587a382a38273807370a2a372a671a271826176212130321021a761a587a38273a372a671a27176212130321021a761a587a3a671a2712130321021a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a76152a2715271a94021a7975376a2a271a05195415031213021a7a2735273547153714031327032a791435043a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_28_gram2773_run0 : Option (Grid 12) := box27686_28_gram2773_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2773_run0_eq : (box27686_28_gram2772_left.bind (run row27686Orientation.signs 32 0x86b996b898b682a398a0321086b996b821a798b68073a3729671a2718621762198a097402130321021a761a587a382a38273807370a2a372a671a271826176212130321021a761a587a38273a372a671a27176212130321021a761a587a3a671a2712130321021a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a76152a2715271a94021a7975376a2a271a05195415031213021a7a2735273547153714031327032a791435043a07275a1a471a37143717031)) = box27686_28_gram2773_run0 := by decide +kernel

private def box27686_28_gram2773_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2773_run0.bind (run row27686Orientation.signs 32 0x86b996b898b682a398a0321086b996b821a798b68073a3729671a2718621762198a097402130321021a761a587a382a38273807370a2a372a671a271826176212130321021a761a587a38273a372a671a27176212130321021a761a587a3a671a2712130321021a76175a27176212130321021a76175a27176212130321021a761a5a271))).map Grid.toRows)
private def box27686_28_gram2773_run32 : Option (Grid 12) := box27686_28_gram2773_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2773_run32_eq : (box27686_28_gram2773_run0.bind (run row27686Orientation.signs 32 0x86b996b898b682a398a0321086b996b821a798b68073a3729671a2718621762198a097402130321021a761a587a382a38273807370a2a372a671a271826176212130321021a761a587a38273a372a671a27176212130321021a761a587a3a671a2712130321021a76175a27176212130321021a76175a27176212130321021a761a5a271)) = box27686_28_gram2773_run32 := by decide +kernel

private def box27686_28_gram2773_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2773_run32.bind (run row27686Orientation.signs 32 0x86b996b898b682a398a0321086b996b821a798b68073a3729671a2718621762198a097402130321021a761a587a382a38273807370a2a372a671a2718261762121303210))).map Grid.toRows)
private def box27686_28_gram2773_run64 : Option (Grid 12) := box27686_28_gram2773_run64Rows.map Grid.ofRows
private theorem box27686_28_gram2773_run64_eq : (box27686_28_gram2773_run32.bind (run row27686Orientation.signs 32 0x86b996b898b682a398a0321086b996b821a798b68073a3729671a2718621762198a097402130321021a761a587a382a38273807370a2a372a671a2718261762121303210)) = box27686_28_gram2773_run64 := by decide +kernel

private def box27686_28_gram2773_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2773_run64.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_28_gram2773_run96 : Option (Grid 12) := box27686_28_gram2773_run96Rows.map Grid.ofRows
private theorem box27686_28_gram2773_run96_eq : (box27686_28_gram2773_run64.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_28_gram2773_run96 := by decide +kernel

private theorem box27686_28_gram2773_run : box27686_28_gram2772_left.bind (run row27686Orientation.signs 98 0x86b996b898b682a398a0321086b996b821a798b68073a3729671a2718621762198a097402130321021a761a587a382a38273807370a2a372a671a271826176212130321021a761a587a38273a372a671a27176212130321021a761a587a3a671a2712130321021a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a76152a2715271a94021a7975376a2a271a05195415031213021a7a2735273547153714031327032a791435043a07275a1a471a37143717031) = box27686_28_gram2773_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0x86b996b898b682a398a0321086b996b821a798b68073a3729671a2718621762198a097402130321021a761a587a382a38273807370a2a372a671a271826176212130321021a761a587a38273a372a671a27176212130321021a761a587a3a671a2712130321021a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a76152a2715271a94021a7975376a2a271a05195415031213021a7a2735273547153714031327032a791435043a07275a1a471a37143717031 box27686_28_gram2773_run0_eq (run_from_eq row27686Orientation.signs 32 34 0x86b996b898b682a398a0321086b996b821a798b68073a3729671a2718621762198a097402130321021a761a587a382a38273807370a2a372a671a271826176212130321021a761a587a38273a372a671a27176212130321021a761a587a3a671a2712130321021a76175a27176212130321021a76175a27176212130321021a761a5a271 box27686_28_gram2773_run32_eq (run_from_eq row27686Orientation.signs 32 2 0x86b996b898b682a398a0321086b996b821a798b68073a3729671a2718621762198a097402130321021a761a587a382a38273807370a2a372a671a2718261762121303210 box27686_28_gram2773_run64_eq (box27686_28_gram2773_run96_eq)))

private def box27686_28_gram2773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2773_run96 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram2773_left : Option (Grid 12) := box27686_28_gram2773_leftRows.map Grid.ofRows
private theorem box27686_28_gram2773_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2773_run96 0 0 3 7 (97407459372753) false = box27686_28_gram2773_left := by decide +kernel

private def box27686_28_gram2773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2773_run96 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram2773_right : Option (Grid 12) := box27686_28_gram2773_rightRows.map Grid.ofRows
private theorem box27686_28_gram2773_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2773_run96 0 0 3 7 (97407459372753) true = box27686_28_gram2773_right := by decide +kernel

private def box27686_28_gram2774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2773_left.bind (run row27686Orientation.signs 3 0x816281328261))).map Grid.toRows)
private def box27686_28_gram2774_run0 : Option (Grid 12) := box27686_28_gram2774_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2774_run0_eq : (box27686_28_gram2773_left.bind (run row27686Orientation.signs 3 0x816281328261)) = box27686_28_gram2774_run0 := by decide +kernel

private theorem box27686_28_gram2774_run : box27686_28_gram2773_left.bind (run row27686Orientation.signs 3 0x816281328261) = box27686_28_gram2774_run0 :=
  box27686_28_gram2774_run0_eq

def box27686_28_gram2774 : Tree 12 := .close 3 0x816281328261
private theorem box27686_28_gram2774_checked : box27686_28_gram2774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2773_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2774_run (by decide +kernel)

private def box27686_28_gram2775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2773_right.bind (run row27686Orientation.signs 3 0x816281328261))).map Grid.toRows)
private def box27686_28_gram2775_run0 : Option (Grid 12) := box27686_28_gram2775_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2775_run0_eq : (box27686_28_gram2773_right.bind (run row27686Orientation.signs 3 0x816281328261)) = box27686_28_gram2775_run0 := by decide +kernel

private theorem box27686_28_gram2775_run : box27686_28_gram2773_right.bind (run row27686Orientation.signs 3 0x816281328261) = box27686_28_gram2775_run0 :=
  box27686_28_gram2775_run0_eq

def box27686_28_gram2775 : Tree 12 := .close 3 0x816281328261
private theorem box27686_28_gram2775_checked : box27686_28_gram2775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2773_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2775_run (by decide +kernel)

def box27686_28_gram2773 : Tree 12 := .split 98 0x86b996b898b682a398a0321086b996b821a798b68073a3729671a2718621762198a097402130321021a761a587a382a38273807370a2a372a671a271826176212130321021a761a587a38273a372a671a27176212130321021a761a587a3a671a2712130321021a76175a27176212130321021a76175a27176212130321021a761a5a271a6212130321021a76152a2715271a94021a7975376a2a271a05195415031213021a7a2735273547153714031327032a791435043a07275a1a471a37143717031 3 7 (97407459372753) box27686_28_gram2774 box27686_28_gram2775
private theorem box27686_28_gram2773_checked : box27686_28_gram2773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2772_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2773_run box27686_28_gram2773_left_eq box27686_28_gram2773_right_eq box27686_28_gram2774_checked box27686_28_gram2775_checked

private def box27686_28_gram2776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2772_right.bind (run row27686Orientation.signs 11 0x321021a7a273a37232712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_28_gram2776_run0 : Option (Grid 12) := box27686_28_gram2776_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2776_run0_eq : (box27686_28_gram2772_right.bind (run row27686Orientation.signs 11 0x321021a7a273a37232712130321032a721a7a273a371)) = box27686_28_gram2776_run0 := by decide +kernel

private theorem box27686_28_gram2776_run : box27686_28_gram2772_right.bind (run row27686Orientation.signs 11 0x321021a7a273a37232712130321032a721a7a273a371) = box27686_28_gram2776_run0 :=
  box27686_28_gram2776_run0_eq

def box27686_28_gram2776 : Tree 12 := .close 11 0x321021a7a273a37232712130321032a721a7a273a371
private theorem box27686_28_gram2776_checked : box27686_28_gram2776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2772_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2776_run (by decide +kernel)

def box27686_28_gram2772 : Tree 12 := .split 6 0x2130327043a732a7a471a371 1 7 (-39887057426491) box27686_28_gram2773 box27686_28_gram2776
private theorem box27686_28_gram2772_checked : box27686_28_gram2772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2762_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2772_run box27686_28_gram2772_left_eq box27686_28_gram2772_right_eq box27686_28_gram2773_checked box27686_28_gram2776_checked

def box27686_28_gram2762 : Tree 12 := .split 1 0x7031 1 10 (130234429369519) box27686_28_gram2763 box27686_28_gram2772
private theorem box27686_28_gram2762_checked : box27686_28_gram2762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2761_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2762_run box27686_28_gram2762_left_eq box27686_28_gram2762_right_eq box27686_28_gram2763_checked box27686_28_gram2772_checked

private def box27686_28_gram2777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2761_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_28_gram2777_run0 : Option (Grid 12) := box27686_28_gram2777_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2777_run0_eq : (box27686_28_gram2761_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_28_gram2777_run0 := by decide +kernel

private theorem box27686_28_gram2777_run : box27686_28_gram2761_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_28_gram2777_run0 :=
  box27686_28_gram2777_run0_eq

private def box27686_28_gram2777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2777_run0 0 0 1 10 (130234429369519) false).map Grid.toRows)
private def box27686_28_gram2777_left : Option (Grid 12) := box27686_28_gram2777_leftRows.map Grid.ofRows
private theorem box27686_28_gram2777_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2777_run0 0 0 1 10 (130234429369519) false = box27686_28_gram2777_left := by decide +kernel

private def box27686_28_gram2777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2777_run0 0 0 1 10 (130234429369519) true).map Grid.toRows)
private def box27686_28_gram2777_right : Option (Grid 12) := box27686_28_gram2777_rightRows.map Grid.ofRows
private theorem box27686_28_gram2777_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2777_run0 0 0 1 10 (130234429369519) true = box27686_28_gram2777_right := by decide +kernel

private theorem box27686_28_gram2778_run : box27686_28_gram2777_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2777_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2777_left

private def box27686_28_gram2778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2777_left 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2778_left : Option (Grid 12) := box27686_28_gram2778_leftRows.map Grid.ofRows
private theorem box27686_28_gram2778_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2777_left 0 0 1 7 (-39887057426491) false = box27686_28_gram2778_left := by decide +kernel

private def box27686_28_gram2778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2777_left 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2778_right : Option (Grid 12) := box27686_28_gram2778_rightRows.map Grid.ofRows
private theorem box27686_28_gram2778_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2777_left 0 0 1 7 (-39887057426491) true = box27686_28_gram2778_right := by decide +kernel

private def box27686_28_gram2779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2778_left.bind (run row27686Orientation.signs 12 0x60219541213091435471327043a732a775a1a471a3717031))).map Grid.toRows)
private def box27686_28_gram2779_run0 : Option (Grid 12) := box27686_28_gram2779_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2779_run0_eq : (box27686_28_gram2778_left.bind (run row27686Orientation.signs 12 0x60219541213091435471327043a732a775a1a471a3717031)) = box27686_28_gram2779_run0 := by decide +kernel

private theorem box27686_28_gram2779_run : box27686_28_gram2778_left.bind (run row27686Orientation.signs 12 0x60219541213091435471327043a732a775a1a471a3717031) = box27686_28_gram2779_run0 :=
  box27686_28_gram2779_run0_eq

private def box27686_28_gram2779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2779_run0 0 0 3 7 (109169274574467) false).map Grid.toRows)
private def box27686_28_gram2779_left : Option (Grid 12) := box27686_28_gram2779_leftRows.map Grid.ofRows
private theorem box27686_28_gram2779_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2779_run0 0 0 3 7 (109169274574467) false = box27686_28_gram2779_left := by decide +kernel

private def box27686_28_gram2779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2779_run0 0 0 3 7 (109169274574467) true).map Grid.toRows)
private def box27686_28_gram2779_right : Option (Grid 12) := box27686_28_gram2779_rightRows.map Grid.ofRows
private theorem box27686_28_gram2779_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2779_run0 0 0 3 7 (109169274574467) true = box27686_28_gram2779_right := by decide +kernel

private def box27686_28_gram2780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2779_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6967561758621762182a0984061759571a271762184a09740213082738073765391436352615252a1403132702130632084a732a787a35273a0739753a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2780_run0 : Option (Grid 12) := box27686_28_gram2780_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2780_run0_eq : (box27686_28_gram2779_left.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6967561758621762182a0984061759571a271762184a09740213082738073765391436352615252a1403132702130632084a732a787a35273a0739753a0726072a3715371437170313270)) = box27686_28_gram2780_run0 := by decide +kernel

private def box27686_28_gram2780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2780_run0.bind (run row27686Orientation.signs 11 0x81628132826186b996b898b6967561758621762182a0))).map Grid.toRows)
private def box27686_28_gram2780_run32 : Option (Grid 12) := box27686_28_gram2780_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2780_run32_eq : (box27686_28_gram2780_run0.bind (run row27686Orientation.signs 11 0x81628132826186b996b898b6967561758621762182a0)) = box27686_28_gram2780_run32 := by decide +kernel

private theorem box27686_28_gram2780_run : box27686_28_gram2779_left.bind (run row27686Orientation.signs 43 0x81628132826186b996b898b6967561758621762182a0984061759571a271762184a09740213082738073765391436352615252a1403132702130632084a732a787a35273a0739753a0726072a3715371437170313270) = box27686_28_gram2780_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x81628132826186b996b898b6967561758621762182a0984061759571a271762184a09740213082738073765391436352615252a1403132702130632084a732a787a35273a0739753a0726072a3715371437170313270 box27686_28_gram2780_run0_eq (box27686_28_gram2780_run32_eq)

def box27686_28_gram2780 : Tree 12 := .close 43 0x81628132826186b996b898b6967561758621762182a0984061759571a271762184a09740213082738073765391436352615252a1403132702130632084a732a787a35273a0739753a0726072a3715371437170313270
private theorem box27686_28_gram2780_checked : box27686_28_gram2780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2779_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2780_run (by decide +kernel)

private def box27686_28_gram2781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2779_right.bind (run row27686Orientation.signs 32 0x826182a086b996b898b661a5a6719671a2718621762182a0984021306175a2713271762184a021308273807397537653615252a1403132702130632084a732a787a35273a0739043a072a371537143717031))).map Grid.toRows)
private def box27686_28_gram2781_run0 : Option (Grid 12) := box27686_28_gram2781_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2781_run0_eq : (box27686_28_gram2779_right.bind (run row27686Orientation.signs 32 0x826182a086b996b898b661a5a6719671a2718621762182a0984021306175a2713271762184a021308273807397537653615252a1403132702130632084a732a787a35273a0739043a072a371537143717031)) = box27686_28_gram2781_run0 := by decide +kernel

private def box27686_28_gram2781_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2781_run0.bind (run row27686Orientation.signs 9 0x826182a086b996b898b661a5a6719671a271))).map Grid.toRows)
private def box27686_28_gram2781_run32 : Option (Grid 12) := box27686_28_gram2781_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2781_run32_eq : (box27686_28_gram2781_run0.bind (run row27686Orientation.signs 9 0x826182a086b996b898b661a5a6719671a271)) = box27686_28_gram2781_run32 := by decide +kernel

private theorem box27686_28_gram2781_run : box27686_28_gram2779_right.bind (run row27686Orientation.signs 41 0x826182a086b996b898b661a5a6719671a2718621762182a0984021306175a2713271762184a021308273807397537653615252a1403132702130632084a732a787a35273a0739043a072a371537143717031) = box27686_28_gram2781_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826182a086b996b898b661a5a6719671a2718621762182a0984021306175a2713271762184a021308273807397537653615252a1403132702130632084a732a787a35273a0739043a072a371537143717031 box27686_28_gram2781_run0_eq (box27686_28_gram2781_run32_eq)

def box27686_28_gram2781 : Tree 12 := .close 41 0x826182a086b996b898b661a5a6719671a2718621762182a0984021306175a2713271762184a021308273807397537653615252a1403132702130632084a732a787a35273a0739043a072a371537143717031
private theorem box27686_28_gram2781_checked : box27686_28_gram2781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2779_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2781_run (by decide +kernel)

def box27686_28_gram2779 : Tree 12 := .split 12 0x60219541213091435471327043a732a775a1a471a3717031 3 7 (109169274574467) box27686_28_gram2780 box27686_28_gram2781
private theorem box27686_28_gram2779_checked : box27686_28_gram2779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2778_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2779_run box27686_28_gram2779_left_eq box27686_28_gram2779_right_eq box27686_28_gram2780_checked box27686_28_gram2781_checked

private def box27686_28_gram2782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2778_right.bind (run row27686Orientation.signs 13 0x321021a7a2712130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_28_gram2782_run0 : Option (Grid 12) := box27686_28_gram2782_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2782_run0_eq : (box27686_28_gram2778_right.bind (run row27686Orientation.signs 13 0x321021a7a2712130321021a7a2712130321032a721a7a371a271)) = box27686_28_gram2782_run0 := by decide +kernel

private theorem box27686_28_gram2782_run : box27686_28_gram2778_right.bind (run row27686Orientation.signs 13 0x321021a7a2712130321021a7a2712130321032a721a7a371a271) = box27686_28_gram2782_run0 :=
  box27686_28_gram2782_run0_eq

def box27686_28_gram2782 : Tree 12 := .close 13 0x321021a7a2712130321021a7a2712130321032a721a7a371a271
private theorem box27686_28_gram2782_checked : box27686_28_gram2782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2778_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2782_run (by decide +kernel)

def box27686_28_gram2778 : Tree 12 := .split 0 0x0 1 7 (-39887057426491) box27686_28_gram2779 box27686_28_gram2782
private theorem box27686_28_gram2778_checked : box27686_28_gram2778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2777_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2778_run box27686_28_gram2778_left_eq box27686_28_gram2778_right_eq box27686_28_gram2779_checked box27686_28_gram2782_checked

private def box27686_28_gram2783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2777_right.bind (run row27686Orientation.signs 4 0x3210213032a7a371))).map Grid.toRows)
private def box27686_28_gram2783_run0 : Option (Grid 12) := box27686_28_gram2783_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2783_run0_eq : (box27686_28_gram2777_right.bind (run row27686Orientation.signs 4 0x3210213032a7a371)) = box27686_28_gram2783_run0 := by decide +kernel

private theorem box27686_28_gram2783_run : box27686_28_gram2777_right.bind (run row27686Orientation.signs 4 0x3210213032a7a371) = box27686_28_gram2783_run0 :=
  box27686_28_gram2783_run0_eq

private def box27686_28_gram2783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2783_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram2783_left : Option (Grid 12) := box27686_28_gram2783_leftRows.map Grid.ofRows
private theorem box27686_28_gram2783_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2783_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram2783_left := by decide +kernel

private def box27686_28_gram2783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2783_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram2783_right : Option (Grid 12) := box27686_28_gram2783_rightRows.map Grid.ofRows
private theorem box27686_28_gram2783_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2783_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram2783_right := by decide +kernel

private def box27686_28_gram2784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2783_left.bind (run row27686Orientation.signs 10 0x312021a7a2712130321032a721a7a371a2712130))).map Grid.toRows)
private def box27686_28_gram2784_run0 : Option (Grid 12) := box27686_28_gram2784_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2784_run0_eq : (box27686_28_gram2783_left.bind (run row27686Orientation.signs 10 0x312021a7a2712130321032a721a7a371a2712130)) = box27686_28_gram2784_run0 := by decide +kernel

private theorem box27686_28_gram2784_run : box27686_28_gram2783_left.bind (run row27686Orientation.signs 10 0x312021a7a2712130321032a721a7a371a2712130) = box27686_28_gram2784_run0 :=
  box27686_28_gram2784_run0_eq

def box27686_28_gram2784 : Tree 12 := .close 10 0x312021a7a2712130321032a721a7a371a2712130
private theorem box27686_28_gram2784_checked : box27686_28_gram2784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2783_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2784_run (by decide +kernel)

private def box27686_28_gram2785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2783_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130))).map Grid.toRows)
private def box27686_28_gram2785_run0 : Option (Grid 12) := box27686_28_gram2785_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2785_run0_eq : (box27686_28_gram2783_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130)) = box27686_28_gram2785_run0 := by decide +kernel

private theorem box27686_28_gram2785_run : box27686_28_gram2783_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130) = box27686_28_gram2785_run0 :=
  box27686_28_gram2785_run0_eq

def box27686_28_gram2785 : Tree 12 := .close 6 0x321032a721a7a371a2712130
private theorem box27686_28_gram2785_checked : box27686_28_gram2785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2783_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2785_run (by decide +kernel)

def box27686_28_gram2783 : Tree 12 := .split 4 0x3210213032a7a371 1 7 (-39887057426491) box27686_28_gram2784 box27686_28_gram2785
private theorem box27686_28_gram2783_checked : box27686_28_gram2783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2777_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2783_run box27686_28_gram2783_left_eq box27686_28_gram2783_right_eq box27686_28_gram2784_checked box27686_28_gram2785_checked

def box27686_28_gram2777 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 10 (130234429369519) box27686_28_gram2778 box27686_28_gram2783
private theorem box27686_28_gram2777_checked : box27686_28_gram2777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2761_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2777_run box27686_28_gram2777_left_eq box27686_28_gram2777_right_eq box27686_28_gram2778_checked box27686_28_gram2783_checked

def box27686_28_gram2761 : Tree 12 := .split 0 0x0 3 7 (103288366973610) box27686_28_gram2762 box27686_28_gram2777
theorem box27686_28_gram2761_checked : box27686_28_gram2761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2733_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2761_run box27686_28_gram2761_left_eq box27686_28_gram2761_right_eq box27686_28_gram2762_checked box27686_28_gram2777_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
