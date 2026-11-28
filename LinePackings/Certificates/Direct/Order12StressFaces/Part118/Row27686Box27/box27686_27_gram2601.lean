module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram2601_run : box27686_27_gram2573_right.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2573_right :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2573_right

private def box27686_27_gram2601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2573_right 0 0 3 7 (102968586979595) false).map Grid.toRows)
private def box27686_27_gram2601_left : Option (Grid 12) := box27686_27_gram2601_leftRows.map Grid.ofRows
private theorem box27686_27_gram2601_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2573_right 0 0 3 7 (102968586979595) false = box27686_27_gram2601_left := by decide +kernel

private def box27686_27_gram2601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2573_right 0 0 3 7 (102968586979595) true).map Grid.toRows)
private def box27686_27_gram2601_right : Option (Grid 12) := box27686_27_gram2601_rightRows.map Grid.ofRows
private theorem box27686_27_gram2601_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2573_right 0 0 3 7 (102968586979595) true = box27686_27_gram2601_right := by decide +kernel

private def box27686_27_gram2602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2601_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_27_gram2602_run0 : Option (Grid 12) := box27686_27_gram2602_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2602_run0_eq : (box27686_27_gram2601_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_27_gram2602_run0 := by decide +kernel

private theorem box27686_27_gram2602_run : box27686_27_gram2601_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_27_gram2602_run0 :=
  box27686_27_gram2602_run0_eq

private def box27686_27_gram2602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2602_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2602_left : Option (Grid 12) := box27686_27_gram2602_leftRows.map Grid.ofRows
private theorem box27686_27_gram2602_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2602_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2602_left := by decide +kernel

private def box27686_27_gram2602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2602_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2602_right : Option (Grid 12) := box27686_27_gram2602_rightRows.map Grid.ofRows
private theorem box27686_27_gram2602_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2602_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2602_right := by decide +kernel

private def box27686_27_gram2603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2602_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_27_gram2603_run0 : Option (Grid 12) := box27686_27_gram2603_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2603_run0_eq : (box27686_27_gram2602_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_27_gram2603_run0 := by decide +kernel

private theorem box27686_27_gram2603_run : box27686_27_gram2602_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_27_gram2603_run0 :=
  box27686_27_gram2603_run0_eq

private def box27686_27_gram2603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2603_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2603_left : Option (Grid 12) := box27686_27_gram2603_leftRows.map Grid.ofRows
private theorem box27686_27_gram2603_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2603_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2603_left := by decide +kernel

private def box27686_27_gram2603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2603_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2603_right : Option (Grid 12) := box27686_27_gram2603_rightRows.map Grid.ofRows
private theorem box27686_27_gram2603_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2603_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2603_right := by decide +kernel

private def box27686_27_gram2604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2603_left.bind (run row27686Orientation.signs 9 0x954191435471403143a775a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2604_run0 : Option (Grid 12) := box27686_27_gram2604_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2604_run0_eq : (box27686_27_gram2603_left.bind (run row27686Orientation.signs 9 0x954191435471403143a775a1a471a3717031)) = box27686_27_gram2604_run0 := by decide +kernel

private theorem box27686_27_gram2604_run : box27686_27_gram2603_left.bind (run row27686Orientation.signs 9 0x954191435471403143a775a1a471a3717031) = box27686_27_gram2604_run0 :=
  box27686_27_gram2604_run0_eq

private def box27686_27_gram2604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2604_run0 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram2604_left : Option (Grid 12) := box27686_27_gram2604_leftRows.map Grid.ofRows
private theorem box27686_27_gram2604_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2604_run0 0 0 3 7 (97080175932041) false = box27686_27_gram2604_left := by decide +kernel

private def box27686_27_gram2604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2604_run0 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram2604_right : Option (Grid 12) := box27686_27_gram2604_rightRows.map Grid.ofRows
private theorem box27686_27_gram2604_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2604_run0 0 0 3 7 (97080175932041) true = box27686_27_gram2604_right := by decide +kernel

private def box27686_27_gram2605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2604_left.bind (run row27686Orientation.signs 18 0x6372213084935273765363724031327032a787a376536372a072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2605_run0 : Option (Grid 12) := box27686_27_gram2605_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2605_run0_eq : (box27686_27_gram2604_left.bind (run row27686Orientation.signs 18 0x6372213084935273765363724031327032a787a376536372a072a3715371437170313270)) = box27686_27_gram2605_run0 := by decide +kernel

private theorem box27686_27_gram2605_run : box27686_27_gram2604_left.bind (run row27686Orientation.signs 18 0x6372213084935273765363724031327032a787a376536372a072a3715371437170313270) = box27686_27_gram2605_run0 :=
  box27686_27_gram2605_run0_eq

private def box27686_27_gram2605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2605_run0 0 0 1 10 (124242844696180) false).map Grid.toRows)
private def box27686_27_gram2605_left : Option (Grid 12) := box27686_27_gram2605_leftRows.map Grid.ofRows
private theorem box27686_27_gram2605_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2605_run0 0 0 1 10 (124242844696180) false = box27686_27_gram2605_left := by decide +kernel

private def box27686_27_gram2605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2605_run0 0 0 1 10 (124242844696180) true).map Grid.toRows)
private def box27686_27_gram2605_right : Option (Grid 12) := box27686_27_gram2605_rightRows.map Grid.ofRows
private theorem box27686_27_gram2605_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2605_run0 0 0 1 10 (124242844696180) true = box27686_27_gram2605_right := by decide +kernel

private def box27686_27_gram2606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2605_left.bind (run row27686Orientation.signs 32 0x98b6967598a3a38286718261762186b996b896758675617598a3975395718571954186217621a940974061a5819385738273984391434031a62198a084a0a94043a761a587a3a273a0738073a6537653635275a154a152a1a471a371))).map Grid.toRows)
private def box27686_27_gram2606_run0 : Option (Grid 12) := box27686_27_gram2606_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2606_run0_eq : (box27686_27_gram2605_left.bind (run row27686Orientation.signs 32 0x98b6967598a3a38286718261762186b996b896758675617598a3975395718571954186217621a940974061a5819385738273984391434031a62198a084a0a94043a761a587a3a273a0738073a6537653635275a154a152a1a471a371)) = box27686_27_gram2606_run0 := by decide +kernel

private def box27686_27_gram2606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2606_run0.bind (run row27686Orientation.signs 14 0x98b6967598a3a38286718261762186b996b896758675617598a39753))).map Grid.toRows)
private def box27686_27_gram2606_run32 : Option (Grid 12) := box27686_27_gram2606_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2606_run32_eq : (box27686_27_gram2606_run0.bind (run row27686Orientation.signs 14 0x98b6967598a3a38286718261762186b996b896758675617598a39753)) = box27686_27_gram2606_run32 := by decide +kernel

private theorem box27686_27_gram2606_run : box27686_27_gram2605_left.bind (run row27686Orientation.signs 46 0x98b6967598a3a38286718261762186b996b896758675617598a3975395718571954186217621a940974061a5819385738273984391434031a62198a084a0a94043a761a587a3a273a0738073a6537653635275a154a152a1a471a371) = box27686_27_gram2606_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b6967598a3a38286718261762186b996b896758675617598a3975395718571954186217621a940974061a5819385738273984391434031a62198a084a0a94043a761a587a3a273a0738073a6537653635275a154a152a1a471a371 box27686_27_gram2606_run0_eq (box27686_27_gram2606_run32_eq)

def box27686_27_gram2606 : Tree 12 := .close 46 0x98b6967598a3a38286718261762186b996b896758675617598a3975395718571954186217621a940974061a5819385738273984391434031a62198a084a0a94043a761a587a3a273a0738073a6537653635275a154a152a1a471a371
private theorem box27686_27_gram2606_checked : box27686_27_gram2606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2605_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2606_run (by decide +kernel)

private def box27686_27_gram2607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2605_right.bind (run row27686Orientation.signs 32 0x98b698a3a3829671867182617621a940984086b996b89675867561759571857195418621762184a09840974021a761a58573a2738273817380739753a6539143635252a1403184a0213043a732a721a787a3a2735273a073807375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram2607_run0 : Option (Grid 12) := box27686_27_gram2607_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2607_run0_eq : (box27686_27_gram2605_right.bind (run row27686Orientation.signs 32 0x98b698a3a3829671867182617621a940984086b996b89675867561759571857195418621762184a09840974021a761a58573a2738273817380739753a6539143635252a1403184a0213043a732a721a787a3a2735273a073807375a154a1a471a371)) = box27686_27_gram2607_run0 := by decide +kernel

private def box27686_27_gram2607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2607_run0.bind (run row27686Orientation.signs 17 0x98b698a3a3829671867182617621a940984086b996b8967586756175957185719541))).map Grid.toRows)
private def box27686_27_gram2607_run32 : Option (Grid 12) := box27686_27_gram2607_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2607_run32_eq : (box27686_27_gram2607_run0.bind (run row27686Orientation.signs 17 0x98b698a3a3829671867182617621a940984086b996b8967586756175957185719541)) = box27686_27_gram2607_run32 := by decide +kernel

private theorem box27686_27_gram2607_run : box27686_27_gram2605_right.bind (run row27686Orientation.signs 49 0x98b698a3a3829671867182617621a940984086b996b89675867561759571857195418621762184a09840974021a761a58573a2738273817380739753a6539143635252a1403184a0213043a732a721a787a3a2735273a073807375a154a1a471a371) = box27686_27_gram2607_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98b698a3a3829671867182617621a940984086b996b89675867561759571857195418621762184a09840974021a761a58573a2738273817380739753a6539143635252a1403184a0213043a732a721a787a3a2735273a073807375a154a1a471a371 box27686_27_gram2607_run0_eq (box27686_27_gram2607_run32_eq)

def box27686_27_gram2607 : Tree 12 := .close 49 0x98b698a3a3829671867182617621a940984086b996b89675867561759571857195418621762184a09840974021a761a58573a2738273817380739753a6539143635252a1403184a0213043a732a721a787a3a2735273a073807375a154a1a471a371
private theorem box27686_27_gram2607_checked : box27686_27_gram2607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2605_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2607_run (by decide +kernel)

def box27686_27_gram2605 : Tree 12 := .split 18 0x6372213084935273765363724031327032a787a376536372a072a3715371437170313270 1 10 (124242844696180) box27686_27_gram2606 box27686_27_gram2607
private theorem box27686_27_gram2605_checked : box27686_27_gram2605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2604_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2605_run box27686_27_gram2605_left_eq box27686_27_gram2605_right_eq box27686_27_gram2606_checked box27686_27_gram2607_checked

private def box27686_27_gram2608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2604_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b6967561758671762161757621984076536352615252a1957184a09740213063208493a2738273527380734031602198a03270a940213043a732a787a3a073807397539143a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2608_run0 : Option (Grid 12) := box27686_27_gram2608_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2608_run0_eq : (box27686_27_gram2604_right.bind (run row27686Orientation.signs 32 0x108381a280a2826186b996b898b6967561758671762161757621984076536352615252a1957184a09740213063208493a2738273527380734031602198a03270a940213043a732a787a3a073807397539143a0726072a3715371437170313270)) = box27686_27_gram2608_run0 := by decide +kernel

private def box27686_27_gram2608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2608_run0.bind (run row27686Orientation.signs 16 0x108381a280a2826186b996b898b6967561758671762161757621984076536352))).map Grid.toRows)
private def box27686_27_gram2608_run32 : Option (Grid 12) := box27686_27_gram2608_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2608_run32_eq : (box27686_27_gram2608_run0.bind (run row27686Orientation.signs 16 0x108381a280a2826186b996b898b6967561758671762161757621984076536352)) = box27686_27_gram2608_run32 := by decide +kernel

private theorem box27686_27_gram2608_run : box27686_27_gram2604_right.bind (run row27686Orientation.signs 48 0x108381a280a2826186b996b898b6967561758671762161757621984076536352615252a1957184a09740213063208493a2738273527380734031602198a03270a940213043a732a787a3a073807397539143a0726072a3715371437170313270) = box27686_27_gram2608_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x108381a280a2826186b996b898b6967561758671762161757621984076536352615252a1957184a09740213063208493a2738273527380734031602198a03270a940213043a732a787a3a073807397539143a0726072a3715371437170313270 box27686_27_gram2608_run0_eq (box27686_27_gram2608_run32_eq)

def box27686_27_gram2608 : Tree 12 := .close 48 0x108381a280a2826186b996b898b6967561758671762161757621984076536352615252a1957184a09740213063208493a2738273527380734031602198a03270a940213043a732a787a3a073807397539143a0726072a3715371437170313270
private theorem box27686_27_gram2608_checked : box27686_27_gram2608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2604_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2608_run (by decide +kernel)

def box27686_27_gram2604 : Tree 12 := .split 9 0x954191435471403143a775a1a471a3717031 3 7 (97080175932041) box27686_27_gram2605 box27686_27_gram2608
private theorem box27686_27_gram2604_checked : box27686_27_gram2604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2603_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2604_run box27686_27_gram2604_left_eq box27686_27_gram2604_right_eq box27686_27_gram2605_checked box27686_27_gram2608_checked

private def box27686_27_gram2609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2603_right.bind (run row27686Orientation.signs 32 0x96b821a798b661a587a38073a372a67196718671a271762198a02130321021a761a587a38073a372a671a27176212130321021a761a587a3a372a671a27176212130321021a76175a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a2712130321021a7a271a94097402130321021a79753a271a0517051405195415031213021a7a27352735073914350a15371327043a732a7a072607287a175a1a4715471a37143717031))).map Grid.toRows)
private def box27686_27_gram2609_run0 : Option (Grid 12) := box27686_27_gram2609_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2609_run0_eq : (box27686_27_gram2603_right.bind (run row27686Orientation.signs 32 0x96b821a798b661a587a38073a372a67196718671a271762198a02130321021a761a587a38073a372a671a27176212130321021a761a587a3a372a671a27176212130321021a76175a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a2712130321021a7a271a94097402130321021a79753a271a0517051405195415031213021a7a27352735073914350a15371327043a732a7a072607287a175a1a4715471a37143717031)) = box27686_27_gram2609_run0 := by decide +kernel

private def box27686_27_gram2609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2609_run0.bind (run row27686Orientation.signs 32 0x96b821a798b661a587a38073a372a67196718671a271762198a02130321021a761a587a38073a372a671a27176212130321021a761a587a3a372a671a27176212130321021a76175a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a2712130321021a7a271))).map Grid.toRows)
private def box27686_27_gram2609_run32 : Option (Grid 12) := box27686_27_gram2609_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2609_run32_eq : (box27686_27_gram2609_run0.bind (run row27686Orientation.signs 32 0x96b821a798b661a587a38073a372a67196718671a271762198a02130321021a761a587a38073a372a671a27176212130321021a761a587a3a372a671a27176212130321021a76175a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a2712130321021a7a271)) = box27686_27_gram2609_run32 := by decide +kernel

private def box27686_27_gram2609_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2609_run32.bind (run row27686Orientation.signs 32 0x96b821a798b661a587a38073a372a67196718671a271762198a02130321021a761a587a38073a372a671a27176212130321021a761a587a3a372a671a27176212130321021a76175a271))).map Grid.toRows)
private def box27686_27_gram2609_run64 : Option (Grid 12) := box27686_27_gram2609_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2609_run64_eq : (box27686_27_gram2609_run32.bind (run row27686Orientation.signs 32 0x96b821a798b661a587a38073a372a67196718671a271762198a02130321021a761a587a38073a372a671a27176212130321021a761a587a3a372a671a27176212130321021a76175a271)) = box27686_27_gram2609_run64 := by decide +kernel

private def box27686_27_gram2609_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2609_run64.bind (run row27686Orientation.signs 5 0x96b821a798b661a587a3))).map Grid.toRows)
private def box27686_27_gram2609_run96 : Option (Grid 12) := box27686_27_gram2609_run96Rows.map Grid.ofRows
private theorem box27686_27_gram2609_run96_eq : (box27686_27_gram2609_run64.bind (run row27686Orientation.signs 5 0x96b821a798b661a587a3)) = box27686_27_gram2609_run96 := by decide +kernel

private theorem box27686_27_gram2609_run : box27686_27_gram2603_right.bind (run row27686Orientation.signs 101 0x96b821a798b661a587a38073a372a67196718671a271762198a02130321021a761a587a38073a372a671a27176212130321021a761a587a3a372a671a27176212130321021a76175a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a2712130321021a7a271a94097402130321021a79753a271a0517051405195415031213021a7a27352735073914350a15371327043a732a7a072607287a175a1a4715471a37143717031) = box27686_27_gram2609_run96 :=
  run_from_eq row27686Orientation.signs 32 69 0x96b821a798b661a587a38073a372a67196718671a271762198a02130321021a761a587a38073a372a671a27176212130321021a761a587a3a372a671a27176212130321021a76175a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a2712130321021a7a271a94097402130321021a79753a271a0517051405195415031213021a7a27352735073914350a15371327043a732a7a072607287a175a1a4715471a37143717031 box27686_27_gram2609_run0_eq (run_from_eq row27686Orientation.signs 32 37 0x96b821a798b661a587a38073a372a67196718671a271762198a02130321021a761a587a38073a372a671a27176212130321021a761a587a3a372a671a27176212130321021a76175a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a2712130321021a7a271 box27686_27_gram2609_run32_eq (run_from_eq row27686Orientation.signs 32 5 0x96b821a798b661a587a38073a372a67196718671a271762198a02130321021a761a587a38073a372a671a27176212130321021a761a587a3a372a671a27176212130321021a76175a271 box27686_27_gram2609_run64_eq (box27686_27_gram2609_run96_eq)))

private def box27686_27_gram2609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2609_run96 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram2609_left : Option (Grid 12) := box27686_27_gram2609_leftRows.map Grid.ofRows
private theorem box27686_27_gram2609_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2609_run96 0 0 3 7 (97080175932041) false = box27686_27_gram2609_left := by decide +kernel

private def box27686_27_gram2609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2609_run96 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram2609_right : Option (Grid 12) := box27686_27_gram2609_rightRows.map Grid.ofRows
private theorem box27686_27_gram2609_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2609_run96 0 0 3 7 (97080175932041) true = box27686_27_gram2609_right := by decide +kernel

private def box27686_27_gram2610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2609_left.bind (run row27686Orientation.signs 29 0x63b996b898b6b3a6ba86a67186716371a6217621632198a0a9402130321086b996b8b39832a721a798b687a3a273a0738073a0728671a3717031))).map Grid.toRows)
private def box27686_27_gram2610_run0 : Option (Grid 12) := box27686_27_gram2610_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2610_run0_eq : (box27686_27_gram2609_left.bind (run row27686Orientation.signs 29 0x63b996b898b6b3a6ba86a67186716371a6217621632198a0a9402130321086b996b8b39832a721a798b687a3a273a0738073a0728671a3717031)) = box27686_27_gram2610_run0 := by decide +kernel

private theorem box27686_27_gram2610_run : box27686_27_gram2609_left.bind (run row27686Orientation.signs 29 0x63b996b898b6b3a6ba86a67186716371a6217621632198a0a9402130321086b996b8b39832a721a798b687a3a273a0738073a0728671a3717031) = box27686_27_gram2610_run0 :=
  box27686_27_gram2610_run0_eq

def box27686_27_gram2610 : Tree 12 := .close 29 0x63b996b898b6b3a6ba86a67186716371a6217621632198a0a9402130321086b996b8b39832a721a798b687a3a273a0738073a0728671a3717031
private theorem box27686_27_gram2610_checked : box27686_27_gram2610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2609_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2610_run (by decide +kernel)

private def box27686_27_gram2611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2609_right.bind (run row27686Orientation.signs 32 0xa09898b6967598a390a3a9838673a07380739753a37270326371a271327195417621632198a0a94097402130321086b996b832a721a798b661a587a3a273a07380739143a372a072a67196718671a371537143717031762198a021303210))).map Grid.toRows)
private def box27686_27_gram2611_run0 : Option (Grid 12) := box27686_27_gram2611_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2611_run0_eq : (box27686_27_gram2609_right.bind (run row27686Orientation.signs 32 0xa09898b6967598a390a3a9838673a07380739753a37270326371a271327195417621632198a0a94097402130321086b996b832a721a798b661a587a3a273a07380739143a372a072a67196718671a371537143717031762198a021303210)) = box27686_27_gram2611_run0 := by decide +kernel

private def box27686_27_gram2611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2611_run0.bind (run row27686Orientation.signs 15 0xa09898b6967598a390a3a9838673a07380739753a37270326371a2713271))).map Grid.toRows)
private def box27686_27_gram2611_run32 : Option (Grid 12) := box27686_27_gram2611_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2611_run32_eq : (box27686_27_gram2611_run0.bind (run row27686Orientation.signs 15 0xa09898b6967598a390a3a9838673a07380739753a37270326371a2713271)) = box27686_27_gram2611_run32 := by decide +kernel

private theorem box27686_27_gram2611_run : box27686_27_gram2609_right.bind (run row27686Orientation.signs 47 0xa09898b6967598a390a3a9838673a07380739753a37270326371a271327195417621632198a0a94097402130321086b996b832a721a798b661a587a3a273a07380739143a372a072a67196718671a371537143717031762198a021303210) = box27686_27_gram2611_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0xa09898b6967598a390a3a9838673a07380739753a37270326371a271327195417621632198a0a94097402130321086b996b832a721a798b661a587a3a273a07380739143a372a072a67196718671a371537143717031762198a021303210 box27686_27_gram2611_run0_eq (box27686_27_gram2611_run32_eq)

def box27686_27_gram2611 : Tree 12 := .close 47 0xa09898b6967598a390a3a9838673a07380739753a37270326371a271327195417621632198a0a94097402130321086b996b832a721a798b661a587a3a273a07380739143a372a072a67196718671a371537143717031762198a021303210
private theorem box27686_27_gram2611_checked : box27686_27_gram2611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2609_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2611_run (by decide +kernel)

def box27686_27_gram2609 : Tree 12 := .split 101 0x96b821a798b661a587a38073a372a67196718671a271762198a02130321021a761a587a38073a372a671a27176212130321021a761a587a3a372a671a27176212130321021a76175a27176212130321021a76175a27176212130321021a761a576536352a271a62121306320321021a76152a271527160212130321021a76152a2712130321021a7a271a94097402130321021a79753a271a0517051405195415031213021a7a27352735073914350a15371327043a732a7a072607287a175a1a4715471a37143717031 3 7 (97080175932041) box27686_27_gram2610 box27686_27_gram2611
private theorem box27686_27_gram2609_checked : box27686_27_gram2609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2603_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2609_run box27686_27_gram2609_left_eq box27686_27_gram2609_right_eq box27686_27_gram2610_checked box27686_27_gram2611_checked

def box27686_27_gram2603 : Tree 12 := .split 1 0x54a1 1 7 (-39416545444152) box27686_27_gram2604 box27686_27_gram2609
private theorem box27686_27_gram2603_checked : box27686_27_gram2603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2602_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2603_run box27686_27_gram2603_left_eq box27686_27_gram2603_right_eq box27686_27_gram2604_checked box27686_27_gram2609_checked

private def box27686_27_gram2612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2602_right.bind (run row27686Orientation.signs 6 0x2130327043a732a7a471a371))).map Grid.toRows)
private def box27686_27_gram2612_run0 : Option (Grid 12) := box27686_27_gram2612_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2612_run0_eq : (box27686_27_gram2602_right.bind (run row27686Orientation.signs 6 0x2130327043a732a7a471a371)) = box27686_27_gram2612_run0 := by decide +kernel

private theorem box27686_27_gram2612_run : box27686_27_gram2602_right.bind (run row27686Orientation.signs 6 0x2130327043a732a7a471a371) = box27686_27_gram2612_run0 :=
  box27686_27_gram2612_run0_eq

private def box27686_27_gram2612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2612_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2612_left : Option (Grid 12) := box27686_27_gram2612_leftRows.map Grid.ofRows
private theorem box27686_27_gram2612_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2612_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2612_left := by decide +kernel

private def box27686_27_gram2612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2612_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2612_right : Option (Grid 12) := box27686_27_gram2612_rightRows.map Grid.ofRows
private theorem box27686_27_gram2612_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2612_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2612_right := by decide +kernel

private def box27686_27_gram2613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2612_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a38193a372a6719671a2718621762198a02130321086b996b821a798b661a582a3807370a2a372a6719671a2718261862198a02130321021a761a587a382a380a38273a372a671a2718261762182a097402130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a621a94021306320321021a797536152a2715271a051954150316021213021a7a2735273547153714031327032a791435043a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram2613_run0 : Option (Grid 12) := box27686_27_gram2613_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2613_run0_eq : (box27686_27_gram2612_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a38193a372a6719671a2718621762198a02130321086b996b821a798b661a582a3807370a2a372a6719671a2718261862198a02130321021a761a587a382a380a38273a372a671a2718261762182a097402130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a621a94021306320321021a797536152a2715271a051954150316021213021a7a2735273547153714031327032a791435043a072607275a1a471a37143717031)) = box27686_27_gram2613_run0 := by decide +kernel

private def box27686_27_gram2613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2613_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a38193a372a6719671a2718621762198a02130321086b996b821a798b661a582a3807370a2a372a6719671a2718261862198a02130321021a761a587a382a380a38273a372a671a2718261762182a097402130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271))).map Grid.toRows)
private def box27686_27_gram2613_run32 : Option (Grid 12) := box27686_27_gram2613_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2613_run32_eq : (box27686_27_gram2613_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a38193a372a6719671a2718621762198a02130321086b996b821a798b661a582a3807370a2a372a6719671a2718261862198a02130321021a761a587a382a380a38273a372a671a2718261762182a097402130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271)) = box27686_27_gram2613_run32 := by decide +kernel

private def box27686_27_gram2613_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2613_run32.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a38193a372a6719671a2718621762198a02130321086b996b821a798b661a582a3807370a2a372a6719671a2718261862198a02130321021a761a5))).map Grid.toRows)
private def box27686_27_gram2613_run64 : Option (Grid 12) := box27686_27_gram2613_run64Rows.map Grid.ofRows
private theorem box27686_27_gram2613_run64_eq : (box27686_27_gram2613_run32.bind (run row27686Orientation.signs 32 0x826186b996b898b661a582a38193a372a6719671a2718621762198a02130321086b996b821a798b661a582a3807370a2a372a6719671a2718261862198a02130321021a761a5)) = box27686_27_gram2613_run64 := by decide +kernel

private def box27686_27_gram2613_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2613_run64.bind (run row27686Orientation.signs 3 0x826186b996b8))).map Grid.toRows)
private def box27686_27_gram2613_run96 : Option (Grid 12) := box27686_27_gram2613_run96Rows.map Grid.ofRows
private theorem box27686_27_gram2613_run96_eq : (box27686_27_gram2613_run64.bind (run row27686Orientation.signs 3 0x826186b996b8)) = box27686_27_gram2613_run96 := by decide +kernel

private theorem box27686_27_gram2613_run : box27686_27_gram2612_left.bind (run row27686Orientation.signs 99 0x826186b996b898b661a582a38193a372a6719671a2718621762198a02130321086b996b821a798b661a582a3807370a2a372a6719671a2718261862198a02130321021a761a587a382a380a38273a372a671a2718261762182a097402130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a621a94021306320321021a797536152a2715271a051954150316021213021a7a2735273547153714031327032a791435043a072607275a1a471a37143717031) = box27686_27_gram2613_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0x826186b996b898b661a582a38193a372a6719671a2718621762198a02130321086b996b821a798b661a582a3807370a2a372a6719671a2718261862198a02130321021a761a587a382a380a38273a372a671a2718261762182a097402130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a621a94021306320321021a797536152a2715271a051954150316021213021a7a2735273547153714031327032a791435043a072607275a1a471a37143717031 box27686_27_gram2613_run0_eq (run_from_eq row27686Orientation.signs 32 35 0x826186b996b898b661a582a38193a372a6719671a2718621762198a02130321086b996b821a798b661a582a3807370a2a372a6719671a2718261862198a02130321021a761a587a382a380a38273a372a671a2718261762182a097402130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271 box27686_27_gram2613_run32_eq (run_from_eq row27686Orientation.signs 32 3 0x826186b996b898b661a582a38193a372a6719671a2718621762198a02130321086b996b821a798b661a582a3807370a2a372a6719671a2718261862198a02130321021a761a5 box27686_27_gram2613_run64_eq (box27686_27_gram2613_run96_eq)))

def box27686_27_gram2613 : Tree 12 := .close 99 0x826186b996b898b661a582a38193a372a6719671a2718621762198a02130321086b996b821a798b661a582a3807370a2a372a6719671a2718261862198a02130321021a761a587a382a380a38273a372a671a2718261762182a097402130321021a7617587a3a372a27176212130321021a76175a27176212130321021a761a576536352a271a621a94021306320321021a797536152a2715271a051954150316021213021a7a2735273547153714031327032a791435043a072607275a1a471a37143717031
private theorem box27686_27_gram2613_checked : box27686_27_gram2613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2612_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2613_run (by decide +kernel)

private def box27686_27_gram2614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2612_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_27_gram2614_run0 : Option (Grid 12) := box27686_27_gram2614_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2614_run0_eq : (box27686_27_gram2612_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a273a371)) = box27686_27_gram2614_run0 := by decide +kernel

private theorem box27686_27_gram2614_run : box27686_27_gram2612_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a273a371) = box27686_27_gram2614_run0 :=
  box27686_27_gram2614_run0_eq

def box27686_27_gram2614 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a273a371
private theorem box27686_27_gram2614_checked : box27686_27_gram2614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2612_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2614_run (by decide +kernel)

def box27686_27_gram2612 : Tree 12 := .split 6 0x2130327043a732a7a471a371 1 7 (-39416545444152) box27686_27_gram2613 box27686_27_gram2614
private theorem box27686_27_gram2612_checked : box27686_27_gram2612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2602_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2612_run box27686_27_gram2612_left_eq box27686_27_gram2612_right_eq box27686_27_gram2613_checked box27686_27_gram2614_checked

def box27686_27_gram2602 : Tree 12 := .split 1 0x7031 1 10 (129890654105473) box27686_27_gram2603 box27686_27_gram2612
private theorem box27686_27_gram2602_checked : box27686_27_gram2602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2601_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2602_run box27686_27_gram2602_left_eq box27686_27_gram2602_right_eq box27686_27_gram2603_checked box27686_27_gram2612_checked

private def box27686_27_gram2615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2601_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031))).map Grid.toRows)
private def box27686_27_gram2615_run0 : Option (Grid 12) := box27686_27_gram2615_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2615_run0_eq : (box27686_27_gram2601_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031)) = box27686_27_gram2615_run0 := by decide +kernel

private theorem box27686_27_gram2615_run : box27686_27_gram2601_right.bind (run row27686Orientation.signs 6 0x2130327032a7a273a3717031) = box27686_27_gram2615_run0 :=
  box27686_27_gram2615_run0_eq

private def box27686_27_gram2615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2615_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram2615_left : Option (Grid 12) := box27686_27_gram2615_leftRows.map Grid.ofRows
private theorem box27686_27_gram2615_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2615_run0 0 0 1 10 (129890654105473) false = box27686_27_gram2615_left := by decide +kernel

private def box27686_27_gram2615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2615_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram2615_right : Option (Grid 12) := box27686_27_gram2615_rightRows.map Grid.ofRows
private theorem box27686_27_gram2615_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2615_run0 0 0 1 10 (129890654105473) true = box27686_27_gram2615_right := by decide +kernel

private theorem box27686_27_gram2616_run : box27686_27_gram2615_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram2615_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram2615_left

private def box27686_27_gram2616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2615_left 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2616_left : Option (Grid 12) := box27686_27_gram2616_leftRows.map Grid.ofRows
private theorem box27686_27_gram2616_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2615_left 0 0 1 7 (-39416545444152) false = box27686_27_gram2616_left := by decide +kernel

private def box27686_27_gram2616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2615_left 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2616_right : Option (Grid 12) := box27686_27_gram2616_rightRows.map Grid.ofRows
private theorem box27686_27_gram2616_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2615_left 0 0 1 7 (-39416545444152) true = box27686_27_gram2616_right := by decide +kernel

private def box27686_27_gram2617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2616_left.bind (run row27686Orientation.signs 12 0x95416021213091435471327043a732a775a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram2617_run0 : Option (Grid 12) := box27686_27_gram2617_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2617_run0_eq : (box27686_27_gram2616_left.bind (run row27686Orientation.signs 12 0x95416021213091435471327043a732a775a1a471a3717031)) = box27686_27_gram2617_run0 := by decide +kernel

private theorem box27686_27_gram2617_run : box27686_27_gram2616_left.bind (run row27686Orientation.signs 12 0x95416021213091435471327043a732a775a1a471a3717031) = box27686_27_gram2617_run0 :=
  box27686_27_gram2617_run0_eq

private def box27686_27_gram2617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2617_run0 0 0 3 7 (108856998027149) false).map Grid.toRows)
private def box27686_27_gram2617_left : Option (Grid 12) := box27686_27_gram2617_leftRows.map Grid.ofRows
private theorem box27686_27_gram2617_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2617_run0 0 0 3 7 (108856998027149) false = box27686_27_gram2617_left := by decide +kernel

private def box27686_27_gram2617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2617_run0 0 0 3 7 (108856998027149) true).map Grid.toRows)
private def box27686_27_gram2617_right : Option (Grid 12) := box27686_27_gram2617_rightRows.map Grid.ofRows
private theorem box27686_27_gram2617_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2617_run0 0 0 3 7 (108856998027149) true = box27686_27_gram2617_right := by decide +kernel

private def box27686_27_gram2618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2617_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758671762182a061759571a271762198a0a940974021308073765391436352615252a1403132702130632043a732a787a35273a0739753a0726072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram2618_run0 : Option (Grid 12) := box27686_27_gram2618_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2618_run0_eq : (box27686_27_gram2617_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758671762182a061759571a271762198a0a940974021308073765391436352615252a1403132702130632043a732a787a35273a0739753a0726072a3715371437170313270)) = box27686_27_gram2618_run0 := by decide +kernel

private def box27686_27_gram2618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2618_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b69675617586717621))).map Grid.toRows)
private def box27686_27_gram2618_run32 : Option (Grid 12) := box27686_27_gram2618_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2618_run32_eq : (box27686_27_gram2618_run0.bind (run row27686Orientation.signs 8 0x826186b996b898b69675617586717621)) = box27686_27_gram2618_run32 := by decide +kernel

private theorem box27686_27_gram2618_run : box27686_27_gram2617_left.bind (run row27686Orientation.signs 40 0x826186b996b898b6967561758671762182a061759571a271762198a0a940974021308073765391436352615252a1403132702130632043a732a787a35273a0739753a0726072a3715371437170313270) = box27686_27_gram2618_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x826186b996b898b6967561758671762182a061759571a271762198a0a940974021308073765391436352615252a1403132702130632043a732a787a35273a0739753a0726072a3715371437170313270 box27686_27_gram2618_run0_eq (box27686_27_gram2618_run32_eq)

def box27686_27_gram2618 : Tree 12 := .close 40 0x826186b996b898b6967561758671762182a061759571a271762198a0a940974021308073765391436352615252a1403132702130632043a732a787a35273a0739753a0726072a3715371437170313270
private theorem box27686_27_gram2618_checked : box27686_27_gram2618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2617_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2618_run (by decide +kernel)

private def box27686_27_gram2619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2617_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762182a0984086b996756175762198a084a0a940213021a78273807397537653615252a19571a271403132702130632084a732a787a35273a073a072a3715371437197317031))).map Grid.toRows)
private def box27686_27_gram2619_run0 : Option (Grid 12) := box27686_27_gram2619_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2619_run0_eq : (box27686_27_gram2617_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762182a0984086b996756175762198a084a0a940213021a78273807397537653615252a19571a271403132702130632084a732a787a35273a073a072a3715371437197317031)) = box27686_27_gram2619_run0 := by decide +kernel

private def box27686_27_gram2619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2619_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696718621762182a09840))).map Grid.toRows)
private def box27686_27_gram2619_run32 : Option (Grid 12) := box27686_27_gram2619_run32Rows.map Grid.ofRows
private theorem box27686_27_gram2619_run32_eq : (box27686_27_gram2619_run0.bind (run row27686Orientation.signs 8 0x86b996b898b696718621762182a09840)) = box27686_27_gram2619_run32 := by decide +kernel

private theorem box27686_27_gram2619_run : box27686_27_gram2617_right.bind (run row27686Orientation.signs 40 0x86b996b898b696718621762182a0984086b996756175762198a084a0a940213021a78273807397537653615252a19571a271403132702130632084a732a787a35273a073a072a3715371437197317031) = box27686_27_gram2619_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x86b996b898b696718621762182a0984086b996756175762198a084a0a940213021a78273807397537653615252a19571a271403132702130632084a732a787a35273a073a072a3715371437197317031 box27686_27_gram2619_run0_eq (box27686_27_gram2619_run32_eq)

def box27686_27_gram2619 : Tree 12 := .close 40 0x86b996b898b696718621762182a0984086b996756175762198a084a0a940213021a78273807397537653615252a19571a271403132702130632084a732a787a35273a073a072a3715371437197317031
private theorem box27686_27_gram2619_checked : box27686_27_gram2619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2617_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2619_run (by decide +kernel)

def box27686_27_gram2617 : Tree 12 := .split 12 0x95416021213091435471327043a732a775a1a471a3717031 3 7 (108856998027149) box27686_27_gram2618 box27686_27_gram2619
private theorem box27686_27_gram2617_checked : box27686_27_gram2617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2616_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2617_run box27686_27_gram2617_left_eq box27686_27_gram2617_right_eq box27686_27_gram2618_checked box27686_27_gram2619_checked

private def box27686_27_gram2620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2616_right.bind (run row27686Orientation.signs 14 0x321021a7a273a3722130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_27_gram2620_run0 : Option (Grid 12) := box27686_27_gram2620_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2620_run0_eq : (box27686_27_gram2616_right.bind (run row27686Orientation.signs 14 0x321021a7a273a3722130321021a7a2712130321032a721a7a371a271)) = box27686_27_gram2620_run0 := by decide +kernel

private theorem box27686_27_gram2620_run : box27686_27_gram2616_right.bind (run row27686Orientation.signs 14 0x321021a7a273a3722130321021a7a2712130321032a721a7a371a271) = box27686_27_gram2620_run0 :=
  box27686_27_gram2620_run0_eq

def box27686_27_gram2620 : Tree 12 := .close 14 0x321021a7a273a3722130321021a7a2712130321032a721a7a371a271
private theorem box27686_27_gram2620_checked : box27686_27_gram2620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2616_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2620_run (by decide +kernel)

def box27686_27_gram2616 : Tree 12 := .split 0 0x0 1 7 (-39416545444152) box27686_27_gram2617 box27686_27_gram2620
private theorem box27686_27_gram2616_checked : box27686_27_gram2616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2615_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2616_run box27686_27_gram2616_left_eq box27686_27_gram2616_right_eq box27686_27_gram2617_checked box27686_27_gram2620_checked

private def box27686_27_gram2621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2615_right.bind (run row27686Orientation.signs 2 0x32a7a371))).map Grid.toRows)
private def box27686_27_gram2621_run0 : Option (Grid 12) := box27686_27_gram2621_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2621_run0_eq : (box27686_27_gram2615_right.bind (run row27686Orientation.signs 2 0x32a7a371)) = box27686_27_gram2621_run0 := by decide +kernel

private theorem box27686_27_gram2621_run : box27686_27_gram2615_right.bind (run row27686Orientation.signs 2 0x32a7a371) = box27686_27_gram2621_run0 :=
  box27686_27_gram2621_run0_eq

private def box27686_27_gram2621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2621_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram2621_left : Option (Grid 12) := box27686_27_gram2621_leftRows.map Grid.ofRows
private theorem box27686_27_gram2621_left_eq : splitChild? row27686Orientation.signs box27686_27_gram2621_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram2621_left := by decide +kernel

private def box27686_27_gram2621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram2621_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram2621_right : Option (Grid 12) := box27686_27_gram2621_rightRows.map Grid.ofRows
private theorem box27686_27_gram2621_right_eq : splitChild? row27686Orientation.signs box27686_27_gram2621_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram2621_right := by decide +kernel

private def box27686_27_gram2622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2621_left.bind (run row27686Orientation.signs 10 0x312021a7a2712130321032a721a7a371a2712130))).map Grid.toRows)
private def box27686_27_gram2622_run0 : Option (Grid 12) := box27686_27_gram2622_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2622_run0_eq : (box27686_27_gram2621_left.bind (run row27686Orientation.signs 10 0x312021a7a2712130321032a721a7a371a2712130)) = box27686_27_gram2622_run0 := by decide +kernel

private theorem box27686_27_gram2622_run : box27686_27_gram2621_left.bind (run row27686Orientation.signs 10 0x312021a7a2712130321032a721a7a371a2712130) = box27686_27_gram2622_run0 :=
  box27686_27_gram2622_run0_eq

def box27686_27_gram2622 : Tree 12 := .close 10 0x312021a7a2712130321032a721a7a371a2712130
private theorem box27686_27_gram2622_checked : box27686_27_gram2622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2621_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2622_run (by decide +kernel)

private def box27686_27_gram2623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram2621_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130))).map Grid.toRows)
private def box27686_27_gram2623_run0 : Option (Grid 12) := box27686_27_gram2623_run0Rows.map Grid.ofRows
private theorem box27686_27_gram2623_run0_eq : (box27686_27_gram2621_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130)) = box27686_27_gram2623_run0 := by decide +kernel

private theorem box27686_27_gram2623_run : box27686_27_gram2621_right.bind (run row27686Orientation.signs 6 0x321032a721a7a371a2712130) = box27686_27_gram2623_run0 :=
  box27686_27_gram2623_run0_eq

def box27686_27_gram2623 : Tree 12 := .close 6 0x321032a721a7a371a2712130
private theorem box27686_27_gram2623_checked : box27686_27_gram2623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2621_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram2623_run (by decide +kernel)

def box27686_27_gram2621 : Tree 12 := .split 2 0x32a7a371 1 7 (-39416545444152) box27686_27_gram2622 box27686_27_gram2623
private theorem box27686_27_gram2621_checked : box27686_27_gram2621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2615_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2621_run box27686_27_gram2621_left_eq box27686_27_gram2621_right_eq box27686_27_gram2622_checked box27686_27_gram2623_checked

def box27686_27_gram2615 : Tree 12 := .split 6 0x2130327032a7a273a3717031 1 10 (129890654105473) box27686_27_gram2616 box27686_27_gram2621
private theorem box27686_27_gram2615_checked : box27686_27_gram2615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2601_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2615_run box27686_27_gram2615_left_eq box27686_27_gram2615_right_eq box27686_27_gram2616_checked box27686_27_gram2621_checked

def box27686_27_gram2601 : Tree 12 := .split 0 0x0 3 7 (102968586979595) box27686_27_gram2602 box27686_27_gram2615
theorem box27686_27_gram2601_checked : box27686_27_gram2601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram2573_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram2601_run box27686_27_gram2601_left_eq box27686_27_gram2601_right_eq box27686_27_gram2602_checked box27686_27_gram2615_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
