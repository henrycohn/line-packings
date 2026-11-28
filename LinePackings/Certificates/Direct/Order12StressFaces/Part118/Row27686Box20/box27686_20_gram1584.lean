module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1556_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_20_gram1584_run0 : Option (Grid 12) := box27686_20_gram1584_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1584_run0_eq : (box27686_20_gram1556_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_20_gram1584_run0 := by decide +kernel

private theorem box27686_20_gram1584_run : box27686_20_gram1556_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_20_gram1584_run0 :=
  box27686_20_gram1584_run0_eq

private def box27686_20_gram1584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1584_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram1584_left : Option (Grid 12) := box27686_20_gram1584_leftRows.map Grid.ofRows
private theorem box27686_20_gram1584_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1584_run0 0 0 3 7 (76987106416912) false = box27686_20_gram1584_left := by decide +kernel

private def box27686_20_gram1584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1584_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram1584_right : Option (Grid 12) := box27686_20_gram1584_rightRows.map Grid.ofRows
private theorem box27686_20_gram1584_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1584_run0 0 0 3 7 (76987106416912) true = box27686_20_gram1584_right := by decide +kernel

private def box27686_20_gram1585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1584_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_20_gram1585_run0 : Option (Grid 12) := box27686_20_gram1585_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1585_run0_eq : (box27686_20_gram1584_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_20_gram1585_run0 := by decide +kernel

private theorem box27686_20_gram1585_run : box27686_20_gram1584_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_20_gram1585_run0 :=
  box27686_20_gram1585_run0_eq

private def box27686_20_gram1585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1585_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1585_left : Option (Grid 12) := box27686_20_gram1585_leftRows.map Grid.ofRows
private theorem box27686_20_gram1585_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1585_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram1585_left := by decide +kernel

private def box27686_20_gram1585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1585_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1585_right : Option (Grid 12) := box27686_20_gram1585_rightRows.map Grid.ofRows
private theorem box27686_20_gram1585_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1585_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram1585_right := by decide +kernel

private def box27686_20_gram1586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1585_left.bind (run row27686Orientation.signs 6 0x76a2a2733270507375a17031))).map Grid.toRows)
private def box27686_20_gram1586_run0 : Option (Grid 12) := box27686_20_gram1586_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1586_run0_eq : (box27686_20_gram1585_left.bind (run row27686Orientation.signs 6 0x76a2a2733270507375a17031)) = box27686_20_gram1586_run0 := by decide +kernel

private theorem box27686_20_gram1586_run : box27686_20_gram1585_left.bind (run row27686Orientation.signs 6 0x76a2a2733270507375a17031) = box27686_20_gram1586_run0 :=
  box27686_20_gram1586_run0_eq

private def box27686_20_gram1586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1586_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1586_left : Option (Grid 12) := box27686_20_gram1586_leftRows.map Grid.ofRows
private theorem box27686_20_gram1586_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1586_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1586_left := by decide +kernel

private def box27686_20_gram1586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1586_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1586_right : Option (Grid 12) := box27686_20_gram1586_rightRows.map Grid.ofRows
private theorem box27686_20_gram1586_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1586_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1586_right := by decide +kernel

private def box27686_20_gram1587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1586_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_20_gram1587_run0 : Option (Grid 12) := box27686_20_gram1587_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1587_run0_eq : (box27686_20_gram1586_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_20_gram1587_run0 := by decide +kernel

private theorem box27686_20_gram1587_run : box27686_20_gram1586_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_20_gram1587_run0 :=
  box27686_20_gram1587_run0_eq

private def box27686_20_gram1587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1587_run0 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram1587_left : Option (Grid 12) := box27686_20_gram1587_leftRows.map Grid.ofRows
private theorem box27686_20_gram1587_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1587_run0 0 0 3 7 (71047113064894) false = box27686_20_gram1587_left := by decide +kernel

private def box27686_20_gram1587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1587_run0 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram1587_right : Option (Grid 12) := box27686_20_gram1587_rightRows.map Grid.ofRows
private theorem box27686_20_gram1587_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1587_run0 0 0 3 7 (71047113064894) true = box27686_20_gram1587_right := by decide +kernel

private def box27686_20_gram1588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1587_left.bind (run row27686Orientation.signs 32 0x819798b687a39873a3828732967182618621762186b998b661a59671a62186217621984084a761a5819387a19731a6219840974061a58493a273827321738073a653765391439043635240313270984084a743a787a3527380736372a3715371973170313270))).map Grid.toRows)
private def box27686_20_gram1588_run0 : Option (Grid 12) := box27686_20_gram1588_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1588_run0_eq : (box27686_20_gram1587_left.bind (run row27686Orientation.signs 32 0x819798b687a39873a3828732967182618621762186b998b661a59671a62186217621984084a761a5819387a19731a6219840974061a58493a273827321738073a653765391439043635240313270984084a743a787a3527380736372a3715371973170313270)) = box27686_20_gram1588_run0 := by decide +kernel

private def box27686_20_gram1588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1588_run0.bind (run row27686Orientation.signs 19 0x819798b687a39873a3828732967182618621762186b998b661a59671a62186217621984084a7))).map Grid.toRows)
private def box27686_20_gram1588_run32 : Option (Grid 12) := box27686_20_gram1588_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1588_run32_eq : (box27686_20_gram1588_run0.bind (run row27686Orientation.signs 19 0x819798b687a39873a3828732967182618621762186b998b661a59671a62186217621984084a7)) = box27686_20_gram1588_run32 := by decide +kernel

private theorem box27686_20_gram1588_run : box27686_20_gram1587_left.bind (run row27686Orientation.signs 51 0x819798b687a39873a3828732967182618621762186b998b661a59671a62186217621984084a761a5819387a19731a6219840974061a58493a273827321738073a653765391439043635240313270984084a743a787a3527380736372a3715371973170313270) = box27686_20_gram1588_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x819798b687a39873a3828732967182618621762186b998b661a59671a62186217621984084a761a5819387a19731a6219840974061a58493a273827321738073a653765391439043635240313270984084a743a787a3527380736372a3715371973170313270 box27686_20_gram1588_run0_eq (box27686_20_gram1588_run32_eq)

def box27686_20_gram1588 : Tree 12 := .close 51 0x819798b687a39873a3828732967182618621762186b998b661a59671a62186217621984084a761a5819387a19731a6219840974061a58493a273827321738073a653765391439043635240313270984084a743a787a3527380736372a3715371973170313270
private theorem box27686_20_gram1588_checked : box27686_20_gram1588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1587_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1588_run (by decide +kernel)

private def box27686_20_gram1589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1587_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b898b661a5819398739671a62186217621984061a584938193a62198a084a0a940974061a5a273827321738073a653914390436352a05150314031327084a743a732a787a352736372a072a371537197317031))).map Grid.toRows)
private def box27686_20_gram1589_run0 : Option (Grid 12) := box27686_20_gram1589_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1589_run0_eq : (box27686_20_gram1587_right.bind (run row27686Orientation.signs 32 0x608280726072768160818261862186b996b898b661a5819398739671a62186217621984061a584938193a62198a084a0a940974061a5a273827321738073a653914390436352a05150314031327084a743a732a787a352736372a072a371537197317031)) = box27686_20_gram1589_run0 := by decide +kernel

private def box27686_20_gram1589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1589_run0.bind (run row27686Orientation.signs 18 0x608280726072768160818261862186b996b898b661a5819398739671a621862176219840))).map Grid.toRows)
private def box27686_20_gram1589_run32 : Option (Grid 12) := box27686_20_gram1589_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1589_run32_eq : (box27686_20_gram1589_run0.bind (run row27686Orientation.signs 18 0x608280726072768160818261862186b996b898b661a5819398739671a621862176219840)) = box27686_20_gram1589_run32 := by decide +kernel

private theorem box27686_20_gram1589_run : box27686_20_gram1587_right.bind (run row27686Orientation.signs 50 0x608280726072768160818261862186b996b898b661a5819398739671a62186217621984061a584938193a62198a084a0a940974061a5a273827321738073a653914390436352a05150314031327084a743a732a787a352736372a072a371537197317031) = box27686_20_gram1589_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x608280726072768160818261862186b996b898b661a5819398739671a62186217621984061a584938193a62198a084a0a940974061a5a273827321738073a653914390436352a05150314031327084a743a732a787a352736372a072a371537197317031 box27686_20_gram1589_run0_eq (box27686_20_gram1589_run32_eq)

def box27686_20_gram1589 : Tree 12 := .close 50 0x608280726072768160818261862186b996b898b661a5819398739671a62186217621984061a584938193a62198a084a0a940974061a5a273827321738073a653914390436352a05150314031327084a743a732a787a352736372a072a371537197317031
private theorem box27686_20_gram1589_checked : box27686_20_gram1589.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1587_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1589_run (by decide +kernel)

def box27686_20_gram1587 : Tree 12 := .split 2 0x75a1a471 3 7 (71047113064894) box27686_20_gram1588 box27686_20_gram1589
private theorem box27686_20_gram1587_checked : box27686_20_gram1587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1586_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1587_run box27686_20_gram1587_left_eq box27686_20_gram1587_right_eq box27686_20_gram1588_checked box27686_20_gram1589_checked

private def box27686_20_gram1590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1586_right.bind (run row27686Orientation.signs 32 0x6175762161a5a621213061a5a273a6213270a94061a5a653765370a26352a05150315273637253714031213043a732a721a7a67587a3a27387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1590_run0 : Option (Grid 12) := box27686_20_gram1590_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1590_run0_eq : (box27686_20_gram1586_right.bind (run row27686Orientation.signs 32 0x6175762161a5a621213061a5a273a6213270a94061a5a653765370a26352a05150315273637253714031213043a732a721a7a67587a3a27387a175a1a471a371)) = box27686_20_gram1590_run0 := by decide +kernel

private theorem box27686_20_gram1590_run : box27686_20_gram1586_right.bind (run row27686Orientation.signs 32 0x6175762161a5a621213061a5a273a6213270a94061a5a653765370a26352a05150315273637253714031213043a732a721a7a67587a3a27387a175a1a471a371) = box27686_20_gram1590_run0 :=
  box27686_20_gram1590_run0_eq

private def box27686_20_gram1590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1590_run0 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram1590_left : Option (Grid 12) := box27686_20_gram1590_leftRows.map Grid.ofRows
private theorem box27686_20_gram1590_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1590_run0 0 0 3 7 (71047113064894) false = box27686_20_gram1590_left := by decide +kernel

private def box27686_20_gram1590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1590_run0 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram1590_right : Option (Grid 12) := box27686_20_gram1590_rightRows.map Grid.ofRows
private theorem box27686_20_gram1590_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1590_run0 0 0 3 7 (71047113064894) true = box27686_20_gram1590_right := by decide +kernel

private def box27686_20_gram1591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1590_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198409740213086b921a761a5a273827380739143904396714031a621762132a098409740213084a743a732a721a7617597a387a390a380a3a27380739143a072a3714371703176213270))).map Grid.toRows)
private def box27686_20_gram1591_run0 : Option (Grid 12) := box27686_20_gram1591_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1591_run0_eq : (box27686_20_gram1590_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6637596718621762198409740213086b921a761a5a273827380739143904396714031a621762132a098409740213084a743a732a721a7617597a387a390a380a3a27380739143a072a3714371703176213270)) = box27686_20_gram1591_run0 := by decide +kernel

private def box27686_20_gram1591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1591_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6637596718621762198409740213086b921a7))).map Grid.toRows)
private def box27686_20_gram1591_run32 : Option (Grid 12) := box27686_20_gram1591_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1591_run32_eq : (box27686_20_gram1591_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b6637596718621762198409740213086b921a7)) = box27686_20_gram1591_run32 := by decide +kernel

private theorem box27686_20_gram1591_run : box27686_20_gram1590_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b6637596718621762198409740213086b921a761a5a273827380739143904396714031a621762132a098409740213084a743a732a721a7617597a387a390a380a3a27380739143a072a3714371703176213270) = box27686_20_gram1591_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b6637596718621762198409740213086b921a761a5a273827380739143904396714031a621762132a098409740213084a743a732a721a7617597a387a390a380a3a27380739143a072a3714371703176213270 box27686_20_gram1591_run0_eq (box27686_20_gram1591_run32_eq)

def box27686_20_gram1591 : Tree 12 := .close 45 0x63b996b8b39898b6637596718621762198409740213086b921a761a5a273827380739143904396714031a621762132a098409740213084a743a732a721a7617597a387a390a380a3a27380739143a072a3714371703176213270
private theorem box27686_20_gram1591_checked : box27686_20_gram1591.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1590_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1591_run (by decide +kernel)

private def box27686_20_gram1592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1590_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762198409740213086b921a798b661a5a2738273807391439043a6719671403186217621327098409740213084a743a732a721a7617587a3a273827380739143a37143719731703176213270))).map Grid.toRows)
private def box27686_20_gram1592_run0 : Option (Grid 12) := box27686_20_gram1592_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1592_run0_eq : (box27686_20_gram1590_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762198409740213086b921a798b661a5a2738273807391439043a6719671403186217621327098409740213084a743a732a721a7617587a3a273827380739143a37143719731703176213270)) = box27686_20_gram1592_run0 := by decide +kernel

private def box27686_20_gram1592_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1592_run0.bind (run row27686Orientation.signs 10 0x96b898b696718621762198409740213086b921a7))).map Grid.toRows)
private def box27686_20_gram1592_run32 : Option (Grid 12) := box27686_20_gram1592_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1592_run32_eq : (box27686_20_gram1592_run0.bind (run row27686Orientation.signs 10 0x96b898b696718621762198409740213086b921a7)) = box27686_20_gram1592_run32 := by decide +kernel

private theorem box27686_20_gram1592_run : box27686_20_gram1590_right.bind (run row27686Orientation.signs 42 0x96b898b696718621762198409740213086b921a798b661a5a2738273807391439043a6719671403186217621327098409740213084a743a732a721a7617587a3a273827380739143a37143719731703176213270) = box27686_20_gram1592_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x96b898b696718621762198409740213086b921a798b661a5a2738273807391439043a6719671403186217621327098409740213084a743a732a721a7617587a3a273827380739143a37143719731703176213270 box27686_20_gram1592_run0_eq (box27686_20_gram1592_run32_eq)

def box27686_20_gram1592 : Tree 12 := .close 42 0x96b898b696718621762198409740213086b921a798b661a5a2738273807391439043a6719671403186217621327098409740213084a743a732a721a7617587a3a273827380739143a37143719731703176213270
private theorem box27686_20_gram1592_checked : box27686_20_gram1592.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1590_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1592_run (by decide +kernel)

def box27686_20_gram1590 : Tree 12 := .split 32 0x6175762161a5a621213061a5a273a6213270a94061a5a653765370a26352a05150315273637253714031213043a732a721a7a67587a3a27387a175a1a471a371 3 7 (71047113064894) box27686_20_gram1591 box27686_20_gram1592
private theorem box27686_20_gram1590_checked : box27686_20_gram1590.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1586_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1590_run box27686_20_gram1590_left_eq box27686_20_gram1590_right_eq box27686_20_gram1591_checked box27686_20_gram1592_checked

def box27686_20_gram1586 : Tree 12 := .split 6 0x76a2a2733270507375a17031 1 10 (150397822255976) box27686_20_gram1587 box27686_20_gram1590
private theorem box27686_20_gram1586_checked : box27686_20_gram1586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1585_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1586_run box27686_20_gram1586_left_eq box27686_20_gram1586_right_eq box27686_20_gram1587_checked box27686_20_gram1590_checked

private def box27686_20_gram1593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1585_right.bind (run row27686Orientation.signs 10 0x637276536372537140313270a07275a143717031))).map Grid.toRows)
private def box27686_20_gram1593_run0 : Option (Grid 12) := box27686_20_gram1593_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1593_run0_eq : (box27686_20_gram1585_right.bind (run row27686Orientation.signs 10 0x637276536372537140313270a07275a143717031)) = box27686_20_gram1593_run0 := by decide +kernel

private theorem box27686_20_gram1593_run : box27686_20_gram1585_right.bind (run row27686Orientation.signs 10 0x637276536372537140313270a07275a143717031) = box27686_20_gram1593_run0 :=
  box27686_20_gram1593_run0_eq

private def box27686_20_gram1593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1593_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1593_left : Option (Grid 12) := box27686_20_gram1593_leftRows.map Grid.ofRows
private theorem box27686_20_gram1593_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1593_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1593_left := by decide +kernel

private def box27686_20_gram1593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1593_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1593_right : Option (Grid 12) := box27686_20_gram1593_rightRows.map Grid.ofRows
private theorem box27686_20_gram1593_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1593_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1593_right := by decide +kernel

private def box27686_20_gram1594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1593_left.bind (run row27686Orientation.signs 32 0x6175762121a76175217382a1762132a06175a273762132a061a5217376536352a0515031a62132a021a761a5a273527321735073a6536352537132a087a3a2735273a07387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1594_run0 : Option (Grid 12) := box27686_20_gram1594_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1594_run0_eq : (box27686_20_gram1593_left.bind (run row27686Orientation.signs 32 0x6175762121a76175217382a1762132a06175a273762132a061a5217376536352a0515031a62132a021a761a5a273527321735073a6536352537132a087a3a2735273a07387a175a1a471a371)) = box27686_20_gram1594_run0 := by decide +kernel

private def box27686_20_gram1594_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1594_run0.bind (run row27686Orientation.signs 6 0x6175762121a76175217382a1))).map Grid.toRows)
private def box27686_20_gram1594_run32 : Option (Grid 12) := box27686_20_gram1594_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1594_run32_eq : (box27686_20_gram1594_run0.bind (run row27686Orientation.signs 6 0x6175762121a76175217382a1)) = box27686_20_gram1594_run32 := by decide +kernel

private theorem box27686_20_gram1594_run : box27686_20_gram1593_left.bind (run row27686Orientation.signs 38 0x6175762121a76175217382a1762132a06175a273762132a061a5217376536352a0515031a62132a021a761a5a273527321735073a6536352537132a087a3a2735273a07387a175a1a471a371) = box27686_20_gram1594_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x6175762121a76175217382a1762132a06175a273762132a061a5217376536352a0515031a62132a021a761a5a273527321735073a6536352537132a087a3a2735273a07387a175a1a471a371 box27686_20_gram1594_run0_eq (box27686_20_gram1594_run32_eq)

private def box27686_20_gram1594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1594_run32 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram1594_left : Option (Grid 12) := box27686_20_gram1594_leftRows.map Grid.ofRows
private theorem box27686_20_gram1594_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1594_run32 0 0 3 7 (71047113064894) false = box27686_20_gram1594_left := by decide +kernel

private def box27686_20_gram1594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1594_run32 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram1594_right : Option (Grid 12) := box27686_20_gram1594_rightRows.map Grid.ofRows
private theorem box27686_20_gram1594_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1594_run32 0 0 3 7 (71047113064894) true = box27686_20_gram1594_right := by decide +kernel

private def box27686_20_gram1595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1594_left.bind (run row27686Orientation.signs 32 0x632132a0213063b996b8b39832a721a798b661a5a273a382a671967182618621762186b998b661a58273217382a196719731a6218621762198a032a0a94021a76175a27382732173807391439043a05150314031762132a043a732a721a787a3a2732173a072a371537143717031))).map Grid.toRows)
private def box27686_20_gram1595_run0 : Option (Grid 12) := box27686_20_gram1595_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1595_run0_eq : (box27686_20_gram1594_left.bind (run row27686Orientation.signs 32 0x632132a0213063b996b8b39832a721a798b661a5a273a382a671967182618621762186b998b661a58273217382a196719731a6218621762198a032a0a94021a76175a27382732173807391439043a05150314031762132a043a732a721a787a3a2732173a072a371537143717031)) = box27686_20_gram1595_run0 := by decide +kernel

private def box27686_20_gram1595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1595_run0.bind (run row27686Orientation.signs 23 0x632132a0213063b996b8b39832a721a798b661a5a273a382a671967182618621762186b998b661a58273217382a1))).map Grid.toRows)
private def box27686_20_gram1595_run32 : Option (Grid 12) := box27686_20_gram1595_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1595_run32_eq : (box27686_20_gram1595_run0.bind (run row27686Orientation.signs 23 0x632132a0213063b996b8b39832a721a798b661a5a273a382a671967182618621762186b998b661a58273217382a1)) = box27686_20_gram1595_run32 := by decide +kernel

private theorem box27686_20_gram1595_run : box27686_20_gram1594_left.bind (run row27686Orientation.signs 55 0x632132a0213063b996b8b39832a721a798b661a5a273a382a671967182618621762186b998b661a58273217382a196719731a6218621762198a032a0a94021a76175a27382732173807391439043a05150314031762132a043a732a721a787a3a2732173a072a371537143717031) = box27686_20_gram1595_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x632132a0213063b996b8b39832a721a798b661a5a273a382a671967182618621762186b998b661a58273217382a196719731a6218621762198a032a0a94021a76175a27382732173807391439043a05150314031762132a043a732a721a787a3a2732173a072a371537143717031 box27686_20_gram1595_run0_eq (box27686_20_gram1595_run32_eq)

def box27686_20_gram1595 : Tree 12 := .close 55 0x632132a0213063b996b8b39832a721a798b661a5a273a382a671967182618621762186b998b661a58273217382a196719731a6218621762198a032a0a94021a76175a27382732173807391439043a05150314031762132a043a732a721a787a3a2732173a072a371537143717031
private theorem box27686_20_gram1595_checked : box27686_20_gram1595.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1594_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1595_run (by decide +kernel)

private def box27686_20_gram1596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1594_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186719731762198a0a9409740213086b921a798b661a587a380a3a27391439043a372a6719671a0519731503140318621762198a032a0a9409740213043a732a721a7a2738273a073807391439043a072a371537143717031))).map Grid.toRows)
private def box27686_20_gram1596_run0 : Option (Grid 12) := box27686_20_gram1596_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1596_run0_eq : (box27686_20_gram1594_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186719731762198a0a9409740213086b921a798b661a587a380a3a27391439043a372a6719671a0519731503140318621762198a032a0a9409740213043a732a721a7a2738273a073807391439043a072a371537143717031)) = box27686_20_gram1596_run0 := by decide +kernel

private def box27686_20_gram1596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1596_run0.bind (run row27686Orientation.signs 16 0x86b996b898b6967186719731762198a0a9409740213086b921a798b661a587a3))).map Grid.toRows)
private def box27686_20_gram1596_run32 : Option (Grid 12) := box27686_20_gram1596_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1596_run32_eq : (box27686_20_gram1596_run0.bind (run row27686Orientation.signs 16 0x86b996b898b6967186719731762198a0a9409740213086b921a798b661a587a3)) = box27686_20_gram1596_run32 := by decide +kernel

private theorem box27686_20_gram1596_run : box27686_20_gram1594_right.bind (run row27686Orientation.signs 48 0x86b996b898b6967186719731762198a0a9409740213086b921a798b661a587a380a3a27391439043a372a6719671a0519731503140318621762198a032a0a9409740213043a732a721a7a2738273a073807391439043a072a371537143717031) = box27686_20_gram1596_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x86b996b898b6967186719731762198a0a9409740213086b921a798b661a587a380a3a27391439043a372a6719671a0519731503140318621762198a032a0a9409740213043a732a721a7a2738273a073807391439043a072a371537143717031 box27686_20_gram1596_run0_eq (box27686_20_gram1596_run32_eq)

def box27686_20_gram1596 : Tree 12 := .close 48 0x86b996b898b6967186719731762198a0a9409740213086b921a798b661a587a380a3a27391439043a372a6719671a0519731503140318621762198a032a0a9409740213043a732a721a7a2738273a073807391439043a072a371537143717031
private theorem box27686_20_gram1596_checked : box27686_20_gram1596.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1594_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1596_run (by decide +kernel)

def box27686_20_gram1594 : Tree 12 := .split 38 0x6175762121a76175217382a1762132a06175a273762132a061a5217376536352a0515031a62132a021a761a5a273527321735073a6536352537132a087a3a2735273a07387a175a1a471a371 3 7 (71047113064894) box27686_20_gram1595 box27686_20_gram1596
private theorem box27686_20_gram1594_checked : box27686_20_gram1594.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1593_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1594_run box27686_20_gram1594_left_eq box27686_20_gram1594_right_eq box27686_20_gram1595_checked box27686_20_gram1596_checked

private def box27686_20_gram1597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1593_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a3212130321021a7a27332a0213032a7a273a073a371))).map Grid.toRows)
private def box27686_20_gram1597_run0 : Option (Grid 12) := box27686_20_gram1597_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1597_run0_eq : (box27686_20_gram1593_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a3212130321021a7a27332a0213032a7a273a073a371)) = box27686_20_gram1597_run0 := by decide +kernel

private theorem box27686_20_gram1597_run : box27686_20_gram1593_right.bind (run row27686Orientation.signs 16 0x312032a721a7a273a372a3212130321021a7a27332a0213032a7a273a073a371) = box27686_20_gram1597_run0 :=
  box27686_20_gram1597_run0_eq

def box27686_20_gram1597 : Tree 12 := .close 16 0x312032a721a7a273a372a3212130321021a7a27332a0213032a7a273a073a371
private theorem box27686_20_gram1597_checked : box27686_20_gram1597.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1593_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1597_run (by decide +kernel)

def box27686_20_gram1593 : Tree 12 := .split 10 0x637276536372537140313270a07275a143717031 1 10 (150397822255976) box27686_20_gram1594 box27686_20_gram1597
private theorem box27686_20_gram1593_checked : box27686_20_gram1593.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1585_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1593_run box27686_20_gram1593_left_eq box27686_20_gram1593_right_eq box27686_20_gram1594_checked box27686_20_gram1597_checked

def box27686_20_gram1585 : Tree 12 := .split 2 0x43a7a371 1 7 (-58767201607449) box27686_20_gram1586 box27686_20_gram1593
private theorem box27686_20_gram1585_checked : box27686_20_gram1585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1584_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1585_run box27686_20_gram1585_left_eq box27686_20_gram1585_right_eq box27686_20_gram1586_checked box27686_20_gram1593_checked

private def box27686_20_gram1598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1584_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_20_gram1598_run0 : Option (Grid 12) := box27686_20_gram1598_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1598_run0_eq : (box27686_20_gram1584_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_20_gram1598_run0 := by decide +kernel

private theorem box27686_20_gram1598_run : box27686_20_gram1584_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_20_gram1598_run0 :=
  box27686_20_gram1598_run0_eq

private def box27686_20_gram1598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1598_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1598_left : Option (Grid 12) := box27686_20_gram1598_leftRows.map Grid.ofRows
private theorem box27686_20_gram1598_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1598_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram1598_left := by decide +kernel

private def box27686_20_gram1598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1598_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1598_right : Option (Grid 12) := box27686_20_gram1598_rightRows.map Grid.ofRows
private theorem box27686_20_gram1598_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1598_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram1598_right := by decide +kernel

private def box27686_20_gram1599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1598_left.bind (run row27686Orientation.signs 10 0x503153719731327032a7507375a1a37143717031))).map Grid.toRows)
private def box27686_20_gram1599_run0 : Option (Grid 12) := box27686_20_gram1599_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1599_run0_eq : (box27686_20_gram1598_left.bind (run row27686Orientation.signs 10 0x503153719731327032a7507375a1a37143717031)) = box27686_20_gram1599_run0 := by decide +kernel

private theorem box27686_20_gram1599_run : box27686_20_gram1598_left.bind (run row27686Orientation.signs 10 0x503153719731327032a7507375a1a37143717031) = box27686_20_gram1599_run0 :=
  box27686_20_gram1599_run0_eq

private def box27686_20_gram1599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1599_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1599_left : Option (Grid 12) := box27686_20_gram1599_leftRows.map Grid.ofRows
private theorem box27686_20_gram1599_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1599_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1599_left := by decide +kernel

private def box27686_20_gram1599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1599_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1599_right : Option (Grid 12) := box27686_20_gram1599_rightRows.map Grid.ofRows
private theorem box27686_20_gram1599_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1599_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1599_right := by decide +kernel

private def box27686_20_gram1600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1599_left.bind (run row27686Orientation.signs 3 0x705175a1a471))).map Grid.toRows)
private def box27686_20_gram1600_run0 : Option (Grid 12) := box27686_20_gram1600_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1600_run0_eq : (box27686_20_gram1599_left.bind (run row27686Orientation.signs 3 0x705175a1a471)) = box27686_20_gram1600_run0 := by decide +kernel

private theorem box27686_20_gram1600_run : box27686_20_gram1599_left.bind (run row27686Orientation.signs 3 0x705175a1a471) = box27686_20_gram1600_run0 :=
  box27686_20_gram1600_run0_eq

private def box27686_20_gram1600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1600_run0 0 0 3 7 (82927099768930) false).map Grid.toRows)
private def box27686_20_gram1600_left : Option (Grid 12) := box27686_20_gram1600_leftRows.map Grid.ofRows
private theorem box27686_20_gram1600_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1600_run0 0 0 3 7 (82927099768930) false = box27686_20_gram1600_left := by decide +kernel

private def box27686_20_gram1600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1600_run0 0 0 3 7 (82927099768930) true).map Grid.toRows)
private def box27686_20_gram1600_right : Option (Grid 12) := box27686_20_gram1600_rightRows.map Grid.ofRows
private theorem box27686_20_gram1600_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1600_run0 0 0 3 7 (82927099768930) true = box27686_20_gram1600_right := by decide +kernel

private def box27686_20_gram1601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1600_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3828732967182618621762186b99675617581939571762198a0a9409740213061a5a27382738073a6537653914390436352a05150314031327043a732a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_20_gram1601_run0 : Option (Grid 12) := box27686_20_gram1601_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1601_run0_eq : (box27686_20_gram1600_left.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3828732967182618621762186b99675617581939571762198a0a9409740213061a5a27382738073a6537653914390436352a05150314031327043a732a787a352736372a371537170313270)) = box27686_20_gram1601_run0 := by decide +kernel

private def box27686_20_gram1601_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1601_run0.bind (run row27686Orientation.signs 10 0x409884a798b687a3a38287329671826186217621))).map Grid.toRows)
private def box27686_20_gram1601_run32 : Option (Grid 12) := box27686_20_gram1601_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1601_run32_eq : (box27686_20_gram1601_run0.bind (run row27686Orientation.signs 10 0x409884a798b687a3a38287329671826186217621)) = box27686_20_gram1601_run32 := by decide +kernel

private theorem box27686_20_gram1601_run : box27686_20_gram1600_left.bind (run row27686Orientation.signs 42 0x409884a798b687a3a3828732967182618621762186b99675617581939571762198a0a9409740213061a5a27382738073a6537653914390436352a05150314031327043a732a787a352736372a371537170313270) = box27686_20_gram1601_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409884a798b687a3a3828732967182618621762186b99675617581939571762198a0a9409740213061a5a27382738073a6537653914390436352a05150314031327043a732a787a352736372a371537170313270 box27686_20_gram1601_run0_eq (box27686_20_gram1601_run32_eq)

def box27686_20_gram1601 : Tree 12 := .close 42 0x409884a798b687a3a3828732967182618621762186b99675617581939571762198a0a9409740213061a5a27382738073a6537653914390436352a05150314031327043a732a787a352736372a371537170313270
private theorem box27686_20_gram1601_checked : box27686_20_gram1601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1600_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1601_run (by decide +kernel)

private def box27686_20_gram1602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1600_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b99675617581939571762198a0a9409740213061a5a27382738073a6537653914390436352a0514031327043a732a787a352736372a371537170313270))).map Grid.toRows)
private def box27686_20_gram1602_run0 : Option (Grid 12) := box27686_20_gram1602_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1602_run0_eq : (box27686_20_gram1600_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a382873296718261862186b99675617581939571762198a0a9409740213061a5a27382738073a6537653914390436352a0514031327043a732a787a352736372a371537170313270)) = box27686_20_gram1602_run0 := by decide +kernel

private def box27686_20_gram1602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1602_run0.bind (run row27686Orientation.signs 8 0x409884a798b687a3a382873296718261))).map Grid.toRows)
private def box27686_20_gram1602_run32 : Option (Grid 12) := box27686_20_gram1602_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1602_run32_eq : (box27686_20_gram1602_run0.bind (run row27686Orientation.signs 8 0x409884a798b687a3a382873296718261)) = box27686_20_gram1602_run32 := by decide +kernel

private theorem box27686_20_gram1602_run : box27686_20_gram1600_right.bind (run row27686Orientation.signs 40 0x409884a798b687a3a382873296718261862186b99675617581939571762198a0a9409740213061a5a27382738073a6537653914390436352a0514031327043a732a787a352736372a371537170313270) = box27686_20_gram1602_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409884a798b687a3a382873296718261862186b99675617581939571762198a0a9409740213061a5a27382738073a6537653914390436352a0514031327043a732a787a352736372a371537170313270 box27686_20_gram1602_run0_eq (box27686_20_gram1602_run32_eq)

def box27686_20_gram1602 : Tree 12 := .close 40 0x409884a798b687a3a382873296718261862186b99675617581939571762198a0a9409740213061a5a27382738073a6537653914390436352a0514031327043a732a787a352736372a371537170313270
private theorem box27686_20_gram1602_checked : box27686_20_gram1602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1600_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1602_run (by decide +kernel)

def box27686_20_gram1600 : Tree 12 := .split 3 0x705175a1a471 3 7 (82927099768930) box27686_20_gram1601 box27686_20_gram1602
private theorem box27686_20_gram1600_checked : box27686_20_gram1600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1599_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1600_run box27686_20_gram1600_left_eq box27686_20_gram1600_right_eq box27686_20_gram1601_checked box27686_20_gram1602_checked

private def box27686_20_gram1603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1599_right.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b69176984086b996b884a798b69671876186217621213086b998b661a56375a671967186217621327098409740213086b921a761a5a2738273807370a2a6719671a6217621327098409740213032a721a76175a273807370a2a351a05150317621327061a5914376a26372537170514031a621213084a743a732a761a5a675a27387a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1603_run0 : Option (Grid 12) := box27686_20_gram1603_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1603_run0_eq : (box27686_20_gram1599_right.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b69176984086b996b884a798b69671876186217621213086b998b661a56375a671967186217621327098409740213086b921a761a5a2738273807370a2a6719671a6217621327098409740213032a721a76175a273807370a2a351a05150317621327061a5914376a26372537170514031a621213084a743a732a761a5a675a27387a175a1a471a371)) = box27686_20_gram1603_run0 := by decide +kernel

private def box27686_20_gram1603_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1603_run0.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b69176984086b996b884a798b69671876186217621213086b998b661a56375a671967186217621327098409740213086b921a761a5a2738273807370a2a6719671a621762132709840))).map Grid.toRows)
private def box27686_20_gram1603_run32 : Option (Grid 12) := box27686_20_gram1603_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1603_run32_eq : (box27686_20_gram1603_run0.bind (run row27686Orientation.signs 32 0x963163b996b8b39898b69176984086b996b884a798b69671876186217621213086b998b661a56375a671967186217621327098409740213086b921a761a5a2738273807370a2a6719671a621762132709840)) = box27686_20_gram1603_run32 := by decide +kernel

private def box27686_20_gram1603_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1603_run32.bind (run row27686Orientation.signs 9 0x963163b996b8b39898b69176984086b996b8))).map Grid.toRows)
private def box27686_20_gram1603_run64 : Option (Grid 12) := box27686_20_gram1603_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1603_run64_eq : (box27686_20_gram1603_run32.bind (run row27686Orientation.signs 9 0x963163b996b8b39898b69176984086b996b8)) = box27686_20_gram1603_run64 := by decide +kernel

private theorem box27686_20_gram1603_run : box27686_20_gram1599_right.bind (run row27686Orientation.signs 73 0x963163b996b8b39898b69176984086b996b884a798b69671876186217621213086b998b661a56375a671967186217621327098409740213086b921a761a5a2738273807370a2a6719671a6217621327098409740213032a721a76175a273807370a2a351a05150317621327061a5914376a26372537170514031a621213084a743a732a761a5a675a27387a175a1a471a371) = box27686_20_gram1603_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0x963163b996b8b39898b69176984086b996b884a798b69671876186217621213086b998b661a56375a671967186217621327098409740213086b921a761a5a2738273807370a2a6719671a6217621327098409740213032a721a76175a273807370a2a351a05150317621327061a5914376a26372537170514031a621213084a743a732a761a5a675a27387a175a1a471a371 box27686_20_gram1603_run0_eq (run_from_eq row27686Orientation.signs 32 9 0x963163b996b8b39898b69176984086b996b884a798b69671876186217621213086b998b661a56375a671967186217621327098409740213086b921a761a5a2738273807370a2a6719671a621762132709840 box27686_20_gram1603_run32_eq (box27686_20_gram1603_run64_eq))

def box27686_20_gram1603 : Tree 12 := .close 73 0x963163b996b8b39898b69176984086b996b884a798b69671876186217621213086b998b661a56375a671967186217621327098409740213086b921a761a5a2738273807370a2a6719671a6217621327098409740213032a721a76175a273807370a2a351a05150317621327061a5914376a26372537170514031a621213084a743a732a761a5a675a27387a175a1a471a371
private theorem box27686_20_gram1603_checked : box27686_20_gram1603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1599_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1603_run (by decide +kernel)

def box27686_20_gram1599 : Tree 12 := .split 10 0x503153719731327032a7507375a1a37143717031 1 10 (150397822255976) box27686_20_gram1600 box27686_20_gram1603
private theorem box27686_20_gram1599_checked : box27686_20_gram1599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1598_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1599_run box27686_20_gram1599_left_eq box27686_20_gram1599_right_eq box27686_20_gram1600_checked box27686_20_gram1603_checked

private def box27686_20_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1598_right.bind (run row27686Orientation.signs 10 0x21304031327032a75073a07275a1a37143717031))).map Grid.toRows)
private def box27686_20_gram1604_run0 : Option (Grid 12) := box27686_20_gram1604_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1604_run0_eq : (box27686_20_gram1598_right.bind (run row27686Orientation.signs 10 0x21304031327032a75073a07275a1a37143717031)) = box27686_20_gram1604_run0 := by decide +kernel

private theorem box27686_20_gram1604_run : box27686_20_gram1598_right.bind (run row27686Orientation.signs 10 0x21304031327032a75073a07275a1a37143717031) = box27686_20_gram1604_run0 :=
  box27686_20_gram1604_run0_eq

private def box27686_20_gram1604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1604_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram1604_left : Option (Grid 12) := box27686_20_gram1604_leftRows.map Grid.ofRows
private theorem box27686_20_gram1604_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1604_run0 0 0 1 10 (150397822255976) false = box27686_20_gram1604_left := by decide +kernel

private def box27686_20_gram1604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1604_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram1604_right : Option (Grid 12) := box27686_20_gram1604_rightRows.map Grid.ofRows
private theorem box27686_20_gram1604_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1604_run0 0 0 1 10 (150397822255976) true = box27686_20_gram1604_right := by decide +kernel

private def box27686_20_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1604_left.bind (run row27686Orientation.signs 28 0x61a5a671762161a5a62161a5a62161a5a62161a570a2a621213021a7a27332a06152a051503121a7a27352736372537187a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1605_run0 : Option (Grid 12) := box27686_20_gram1605_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1605_run0_eq : (box27686_20_gram1604_left.bind (run row27686Orientation.signs 28 0x61a5a671762161a5a62161a5a62161a5a62161a570a2a621213021a7a27332a06152a051503121a7a27352736372537187a175a1a471a371)) = box27686_20_gram1605_run0 := by decide +kernel

private theorem box27686_20_gram1605_run : box27686_20_gram1604_left.bind (run row27686Orientation.signs 28 0x61a5a671762161a5a62161a5a62161a5a62161a570a2a621213021a7a27332a06152a051503121a7a27352736372537187a175a1a471a371) = box27686_20_gram1605_run0 :=
  box27686_20_gram1605_run0_eq

private def box27686_20_gram1605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1605_run0 0 0 3 7 (82927099768930) false).map Grid.toRows)
private def box27686_20_gram1605_left : Option (Grid 12) := box27686_20_gram1605_leftRows.map Grid.ofRows
private theorem box27686_20_gram1605_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1605_run0 0 0 3 7 (82927099768930) false = box27686_20_gram1605_left := by decide +kernel

private def box27686_20_gram1605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1605_run0 0 0 3 7 (82927099768930) true).map Grid.toRows)
private def box27686_20_gram1605_right : Option (Grid 12) := box27686_20_gram1605_rightRows.map Grid.ofRows
private theorem box27686_20_gram1605_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1605_run0 0 0 3 7 (82927099768930) true = box27686_20_gram1605_right := by decide +kernel

private def box27686_20_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1605_left.bind (run row27686Orientation.signs 32 0x8621213086b996b821a798b661a582a38673a2738273a372a6719671637182619731762198a082a032a0a94097402130321032a721a761a587a380a3a27380739143a072a671a371437170313270))).map Grid.toRows)
private def box27686_20_gram1606_run0 : Option (Grid 12) := box27686_20_gram1606_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1606_run0_eq : (box27686_20_gram1605_left.bind (run row27686Orientation.signs 32 0x8621213086b996b821a798b661a582a38673a2738273a372a6719671637182619731762198a082a032a0a94097402130321032a721a761a587a380a3a27380739143a072a671a371437170313270)) = box27686_20_gram1606_run0 := by decide +kernel

private def box27686_20_gram1606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1606_run0.bind (run row27686Orientation.signs 7 0x8621213086b996b821a798b661a5))).map Grid.toRows)
private def box27686_20_gram1606_run32 : Option (Grid 12) := box27686_20_gram1606_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1606_run32_eq : (box27686_20_gram1606_run0.bind (run row27686Orientation.signs 7 0x8621213086b996b821a798b661a5)) = box27686_20_gram1606_run32 := by decide +kernel

private theorem box27686_20_gram1606_run : box27686_20_gram1605_left.bind (run row27686Orientation.signs 39 0x8621213086b996b821a798b661a582a38673a2738273a372a6719671637182619731762198a082a032a0a94097402130321032a721a761a587a380a3a27380739143a072a671a371437170313270) = box27686_20_gram1606_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x8621213086b996b821a798b661a582a38673a2738273a372a6719671637182619731762198a082a032a0a94097402130321032a721a761a587a380a3a27380739143a072a671a371437170313270 box27686_20_gram1606_run0_eq (box27686_20_gram1606_run32_eq)

def box27686_20_gram1606 : Tree 12 := .close 39 0x8621213086b996b821a798b661a582a38673a2738273a372a6719671637182619731762198a082a032a0a94097402130321032a721a761a587a380a3a27380739143a072a671a371437170313270
private theorem box27686_20_gram1606_checked : box27686_20_gram1606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1605_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1606_run (by decide +kernel)

private def box27686_20_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1605_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b821a798b661a582a38673a2738273a372a67196716371826197317621632198a082a032a0a940213032a761a587a380a3a2739143a072a671a3717031))).map Grid.toRows)
private def box27686_20_gram1607_run0 : Option (Grid 12) := box27686_20_gram1607_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1607_run0_eq : (box27686_20_gram1605_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b821a798b661a582a38673a2738273a372a67196716371826197317621632198a082a032a0a940213032a761a587a380a3a2739143a072a671a3717031)) = box27686_20_gram1607_run0 := by decide +kernel

private def box27686_20_gram1607_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1607_run0.bind (run row27686Orientation.signs 3 0x862121303210))).map Grid.toRows)
private def box27686_20_gram1607_run32 : Option (Grid 12) := box27686_20_gram1607_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1607_run32_eq : (box27686_20_gram1607_run0.bind (run row27686Orientation.signs 3 0x862121303210)) = box27686_20_gram1607_run32 := by decide +kernel

private theorem box27686_20_gram1607_run : box27686_20_gram1605_right.bind (run row27686Orientation.signs 35 0x86212130321086b996b821a798b661a582a38673a2738273a372a67196716371826197317621632198a082a032a0a940213032a761a587a380a3a2739143a072a671a3717031) = box27686_20_gram1607_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x86212130321086b996b821a798b661a582a38673a2738273a372a67196716371826197317621632198a082a032a0a940213032a761a587a380a3a2739143a072a671a3717031 box27686_20_gram1607_run0_eq (box27686_20_gram1607_run32_eq)

def box27686_20_gram1607 : Tree 12 := .close 35 0x86212130321086b996b821a798b661a582a38673a2738273a372a67196716371826197317621632198a082a032a0a940213032a761a587a380a3a2739143a072a671a3717031
private theorem box27686_20_gram1607_checked : box27686_20_gram1607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1605_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1607_run (by decide +kernel)

def box27686_20_gram1605 : Tree 12 := .split 28 0x61a5a671762161a5a62161a5a62161a5a62161a570a2a621213021a7a27332a06152a051503121a7a27352736372537187a175a1a471a371 3 7 (82927099768930) box27686_20_gram1606 box27686_20_gram1607
private theorem box27686_20_gram1605_checked : box27686_20_gram1605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1604_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1605_run box27686_20_gram1605_left_eq box27686_20_gram1605_right_eq box27686_20_gram1606_checked box27686_20_gram1607_checked

private def box27686_20_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1604_right.bind (run row27686Orientation.signs 10 0x21a7a273a372a2712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_20_gram1608_run0 : Option (Grid 12) := box27686_20_gram1608_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1608_run0_eq : (box27686_20_gram1604_right.bind (run row27686Orientation.signs 10 0x21a7a273a372a2712130321032a721a7a273a371)) = box27686_20_gram1608_run0 := by decide +kernel

private theorem box27686_20_gram1608_run : box27686_20_gram1604_right.bind (run row27686Orientation.signs 10 0x21a7a273a372a2712130321032a721a7a273a371) = box27686_20_gram1608_run0 :=
  box27686_20_gram1608_run0_eq

def box27686_20_gram1608 : Tree 12 := .close 10 0x21a7a273a372a2712130321032a721a7a273a371
private theorem box27686_20_gram1608_checked : box27686_20_gram1608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1604_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1608_run (by decide +kernel)

def box27686_20_gram1604 : Tree 12 := .split 10 0x21304031327032a75073a07275a1a37143717031 1 10 (150397822255976) box27686_20_gram1605 box27686_20_gram1608
private theorem box27686_20_gram1604_checked : box27686_20_gram1604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1598_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1604_run box27686_20_gram1604_left_eq box27686_20_gram1604_right_eq box27686_20_gram1605_checked box27686_20_gram1608_checked

def box27686_20_gram1598 : Tree 12 := .split 2 0x43a7a371 1 7 (-58767201607449) box27686_20_gram1599 box27686_20_gram1604
private theorem box27686_20_gram1598_checked : box27686_20_gram1598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1584_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1598_run box27686_20_gram1598_left_eq box27686_20_gram1598_right_eq box27686_20_gram1599_checked box27686_20_gram1604_checked

def box27686_20_gram1584 : Tree 12 := .split 1 0xa471 3 7 (76987106416912) box27686_20_gram1585 box27686_20_gram1598
theorem box27686_20_gram1584_checked : box27686_20_gram1584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1556_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1584_run box27686_20_gram1584_left_eq box27686_20_gram1584_right_eq box27686_20_gram1585_checked box27686_20_gram1598_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
