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
private def box27686_20_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1610_left.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_20_gram1611_run0 : Option (Grid 12) := box27686_20_gram1611_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1611_run0_eq : (box27686_20_gram1610_left.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_20_gram1611_run0 := by decide +kernel

private theorem box27686_20_gram1611_run : box27686_20_gram1610_left.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_20_gram1611_run0 :=
  box27686_20_gram1611_run0_eq

private def box27686_20_gram1611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1611_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram1611_left : Option (Grid 12) := box27686_20_gram1611_leftRows.map Grid.ofRows
private theorem box27686_20_gram1611_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1611_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram1611_left := by decide +kernel

private def box27686_20_gram1611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1611_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram1611_right : Option (Grid 12) := box27686_20_gram1611_rightRows.map Grid.ofRows
private theorem box27686_20_gram1611_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1611_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram1611_right := by decide +kernel

private def box27686_20_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1611_left.bind (run row27686Orientation.signs 10 0x637276535371403132706372a07275a143717031))).map Grid.toRows)
private def box27686_20_gram1612_run0 : Option (Grid 12) := box27686_20_gram1612_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1612_run0_eq : (box27686_20_gram1611_left.bind (run row27686Orientation.signs 10 0x637276535371403132706372a07275a143717031)) = box27686_20_gram1612_run0 := by decide +kernel

private theorem box27686_20_gram1612_run : box27686_20_gram1611_left.bind (run row27686Orientation.signs 10 0x637276535371403132706372a07275a143717031) = box27686_20_gram1612_run0 :=
  box27686_20_gram1612_run0_eq

private def box27686_20_gram1612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1612_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1612_left : Option (Grid 12) := box27686_20_gram1612_leftRows.map Grid.ofRows
private theorem box27686_20_gram1612_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1612_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1612_left := by decide +kernel

private def box27686_20_gram1612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1612_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1612_right : Option (Grid 12) := box27686_20_gram1612_rightRows.map Grid.ofRows
private theorem box27686_20_gram1612_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1612_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1612_right := by decide +kernel

private def box27686_20_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1612_left.bind (run row27686Orientation.signs 7 0x52735471537187a375a1a471a371))).map Grid.toRows)
private def box27686_20_gram1613_run0 : Option (Grid 12) := box27686_20_gram1613_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1613_run0_eq : (box27686_20_gram1612_left.bind (run row27686Orientation.signs 7 0x52735471537187a375a1a471a371)) = box27686_20_gram1613_run0 := by decide +kernel

private theorem box27686_20_gram1613_run : box27686_20_gram1612_left.bind (run row27686Orientation.signs 7 0x52735471537187a375a1a471a371) = box27686_20_gram1613_run0 :=
  box27686_20_gram1613_run0_eq

private def box27686_20_gram1613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1613_run0 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram1613_left : Option (Grid 12) := box27686_20_gram1613_leftRows.map Grid.ofRows
private theorem box27686_20_gram1613_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1613_run0 0 0 3 7 (71047113064894) false = box27686_20_gram1613_left := by decide +kernel

private def box27686_20_gram1613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1613_run0 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram1613_right : Option (Grid 12) := box27686_20_gram1613_rightRows.map Grid.ofRows
private theorem box27686_20_gram1613_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1613_run0 0 0 3 7 (71047113064894) true = box27686_20_gram1613_right := by decide +kernel

private def box27686_20_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1613_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175967195719541973186217621984061a582738173217380737653914387a14031a62184a0327084a743a761a587a3a2732173a0738073a653a0726352a3715371437170313270))).map Grid.toRows)
private def box27686_20_gram1614_run0 : Option (Grid 12) := box27686_20_gram1614_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1614_run0_eq : (box27686_20_gram1613_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175967195719541973186217621984061a582738173217380737653914387a14031a62184a0327084a743a761a587a3a2732173a0738073a653a0726352a3715371437170313270)) = box27686_20_gram1614_run0 := by decide +kernel

private def box27686_20_gram1614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1614_run0.bind (run row27686Orientation.signs 9 0x826186b996b898b696756175967195719541))).map Grid.toRows)
private def box27686_20_gram1614_run32 : Option (Grid 12) := box27686_20_gram1614_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1614_run32_eq : (box27686_20_gram1614_run0.bind (run row27686Orientation.signs 9 0x826186b996b898b696756175967195719541)) = box27686_20_gram1614_run32 := by decide +kernel

private theorem box27686_20_gram1614_run : box27686_20_gram1613_left.bind (run row27686Orientation.signs 41 0x826186b996b898b696756175967195719541973186217621984061a582738173217380737653914387a14031a62184a0327084a743a761a587a3a2732173a0738073a653a0726352a3715371437170313270) = box27686_20_gram1614_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826186b996b898b696756175967195719541973186217621984061a582738173217380737653914387a14031a62184a0327084a743a761a587a3a2732173a0738073a653a0726352a3715371437170313270 box27686_20_gram1614_run0_eq (box27686_20_gram1614_run32_eq)

def box27686_20_gram1614 : Tree 12 := .close 41 0x826186b996b898b696756175967195719541973186217621984061a582738173217380737653914387a14031a62184a0327084a743a761a587a3a2732173a0738073a653a0726352a3715371437170313270
private theorem box27686_20_gram1614_checked : box27686_20_gram1614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1613_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1614_run (by decide +kernel)

private def box27686_20_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1613_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758193967195719541973186217621984061a5819382732173914376a24031a62198a084a03270a94084a743a761a587a3a2732173a0738073a6536352a37170313270))).map Grid.toRows)
private def box27686_20_gram1615_run0 : Option (Grid 12) := box27686_20_gram1615_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1615_run0_eq : (box27686_20_gram1613_right.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758193967195719541973186217621984061a5819382732173914376a24031a62198a084a03270a94084a743a761a587a3a2732173a0738073a6536352a37170313270)) = box27686_20_gram1615_run0 := by decide +kernel

private def box27686_20_gram1615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1615_run0.bind (run row27686Orientation.signs 7 0x826186b996b898b6967561758193))).map Grid.toRows)
private def box27686_20_gram1615_run32 : Option (Grid 12) := box27686_20_gram1615_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1615_run32_eq : (box27686_20_gram1615_run0.bind (run row27686Orientation.signs 7 0x826186b996b898b6967561758193)) = box27686_20_gram1615_run32 := by decide +kernel

private theorem box27686_20_gram1615_run : box27686_20_gram1613_right.bind (run row27686Orientation.signs 39 0x826186b996b898b6967561758193967195719541973186217621984061a5819382732173914376a24031a62198a084a03270a94084a743a761a587a3a2732173a0738073a6536352a37170313270) = box27686_20_gram1615_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826186b996b898b6967561758193967195719541973186217621984061a5819382732173914376a24031a62198a084a03270a94084a743a761a587a3a2732173a0738073a6536352a37170313270 box27686_20_gram1615_run0_eq (box27686_20_gram1615_run32_eq)

def box27686_20_gram1615 : Tree 12 := .close 39 0x826186b996b898b6967561758193967195719541973186217621984061a5819382732173914376a24031a62198a084a03270a94084a743a761a587a3a2732173a0738073a6536352a37170313270
private theorem box27686_20_gram1615_checked : box27686_20_gram1615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1613_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1615_run (by decide +kernel)

def box27686_20_gram1613 : Tree 12 := .split 7 0x52735471537187a375a1a471a371 3 7 (71047113064894) box27686_20_gram1614 box27686_20_gram1615
private theorem box27686_20_gram1613_checked : box27686_20_gram1613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1612_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1613_run box27686_20_gram1613_left_eq box27686_20_gram1613_right_eq box27686_20_gram1614_checked box27686_20_gram1615_checked

private def box27686_20_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1612_right.bind (run row27686Orientation.signs 27 0x6175762132a06175217387a1a05170515031762132a061a5a27321735073a65376536352537132a087a3a2735273a07375a1a471a371))).map Grid.toRows)
private def box27686_20_gram1616_run0 : Option (Grid 12) := box27686_20_gram1616_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1616_run0_eq : (box27686_20_gram1612_right.bind (run row27686Orientation.signs 27 0x6175762132a06175217387a1a05170515031762132a061a5a27321735073a65376536352537132a087a3a2735273a07375a1a471a371)) = box27686_20_gram1616_run0 := by decide +kernel

private theorem box27686_20_gram1616_run : box27686_20_gram1612_right.bind (run row27686Orientation.signs 27 0x6175762132a06175217387a1a05170515031762132a061a5a27321735073a65376536352537132a087a3a2735273a07375a1a471a371) = box27686_20_gram1616_run0 :=
  box27686_20_gram1616_run0_eq

private def box27686_20_gram1616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1616_run0 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram1616_left : Option (Grid 12) := box27686_20_gram1616_leftRows.map Grid.ofRows
private theorem box27686_20_gram1616_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1616_run0 0 0 3 7 (71047113064894) false = box27686_20_gram1616_left := by decide +kernel

private def box27686_20_gram1616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1616_run0 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram1616_right : Option (Grid 12) := box27686_20_gram1616_rightRows.map Grid.ofRows
private theorem box27686_20_gram1616_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1616_run0 0 0 3 7 (71047113064894) true = box27686_20_gram1616_right := by decide +kernel

private def box27686_20_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1616_left.bind (run row27686Orientation.signs 28 0x81628132826186b996b898b66175827381732173967186719731762198a032a0a94087a3a27381732173a07380739143a072a37143717031))).map Grid.toRows)
private def box27686_20_gram1617_run0 : Option (Grid 12) := box27686_20_gram1617_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1617_run0_eq : (box27686_20_gram1616_left.bind (run row27686Orientation.signs 28 0x81628132826186b996b898b66175827381732173967186719731762198a032a0a94087a3a27381732173a07380739143a072a37143717031)) = box27686_20_gram1617_run0 := by decide +kernel

private theorem box27686_20_gram1617_run : box27686_20_gram1616_left.bind (run row27686Orientation.signs 28 0x81628132826186b996b898b66175827381732173967186719731762198a032a0a94087a3a27381732173a07380739143a072a37143717031) = box27686_20_gram1617_run0 :=
  box27686_20_gram1617_run0_eq

def box27686_20_gram1617 : Tree 12 := .close 28 0x81628132826186b996b898b66175827381732173967186719731762198a032a0a94087a3a27381732173a07380739143a072a37143717031
private theorem box27686_20_gram1617_checked : box27686_20_gram1617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1616_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1617_run (by decide +kernel)

private def box27686_20_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1616_right.bind (run row27686Orientation.signs 26 0x826186b996b898b66175827381732173967186719731762198a032a0a94087a3a27381732173a07380739143a072a37143717031))).map Grid.toRows)
private def box27686_20_gram1618_run0 : Option (Grid 12) := box27686_20_gram1618_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1618_run0_eq : (box27686_20_gram1616_right.bind (run row27686Orientation.signs 26 0x826186b996b898b66175827381732173967186719731762198a032a0a94087a3a27381732173a07380739143a072a37143717031)) = box27686_20_gram1618_run0 := by decide +kernel

private theorem box27686_20_gram1618_run : box27686_20_gram1616_right.bind (run row27686Orientation.signs 26 0x826186b996b898b66175827381732173967186719731762198a032a0a94087a3a27381732173a07380739143a072a37143717031) = box27686_20_gram1618_run0 :=
  box27686_20_gram1618_run0_eq

def box27686_20_gram1618 : Tree 12 := .close 26 0x826186b996b898b66175827381732173967186719731762198a032a0a94087a3a27381732173a07380739143a072a37143717031
private theorem box27686_20_gram1618_checked : box27686_20_gram1618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1616_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1618_run (by decide +kernel)

def box27686_20_gram1616 : Tree 12 := .split 27 0x6175762132a06175217387a1a05170515031762132a061a5a27321735073a65376536352537132a087a3a2735273a07375a1a471a371 3 7 (71047113064894) box27686_20_gram1617 box27686_20_gram1618
private theorem box27686_20_gram1616_checked : box27686_20_gram1616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1612_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1616_run box27686_20_gram1616_left_eq box27686_20_gram1616_right_eq box27686_20_gram1617_checked box27686_20_gram1618_checked

def box27686_20_gram1612 : Tree 12 := .split 10 0x637276535371403132706372a07275a143717031 1 10 (127490167093844) box27686_20_gram1613 box27686_20_gram1616
private theorem box27686_20_gram1612_checked : box27686_20_gram1612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1611_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1612_run box27686_20_gram1612_left_eq box27686_20_gram1612_right_eq box27686_20_gram1613_checked box27686_20_gram1616_checked

private def box27686_20_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1611_right.bind (run row27686Orientation.signs 24 0x635232a0a273527321737653635232a0a273527353714031632032102173a073a072607275a15471a371437170312130))).map Grid.toRows)
private def box27686_20_gram1619_run0 : Option (Grid 12) := box27686_20_gram1619_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1619_run0_eq : (box27686_20_gram1611_right.bind (run row27686Orientation.signs 24 0x635232a0a273527321737653635232a0a273527353714031632032102173a073a072607275a15471a371437170312130)) = box27686_20_gram1619_run0 := by decide +kernel

private theorem box27686_20_gram1619_run : box27686_20_gram1611_right.bind (run row27686Orientation.signs 24 0x635232a0a273527321737653635232a0a273527353714031632032102173a073a072607275a15471a371437170312130) = box27686_20_gram1619_run0 :=
  box27686_20_gram1619_run0_eq

private def box27686_20_gram1619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1619_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1619_left : Option (Grid 12) := box27686_20_gram1619_leftRows.map Grid.ofRows
private theorem box27686_20_gram1619_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1619_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1619_left := by decide +kernel

private def box27686_20_gram1619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1619_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1619_right : Option (Grid 12) := box27686_20_gram1619_rightRows.map Grid.ofRows
private theorem box27686_20_gram1619_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1619_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1619_right := by decide +kernel

private def box27686_20_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1619_left.bind (run row27686Orientation.signs 19 0x87a132a06175a273762132a06175a27381732173762161a587a3a073a65387a175a154a1a371))).map Grid.toRows)
private def box27686_20_gram1620_run0 : Option (Grid 12) := box27686_20_gram1620_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1620_run0_eq : (box27686_20_gram1619_left.bind (run row27686Orientation.signs 19 0x87a132a06175a273762132a06175a27381732173762161a587a3a073a65387a175a154a1a371)) = box27686_20_gram1620_run0 := by decide +kernel

private theorem box27686_20_gram1620_run : box27686_20_gram1619_left.bind (run row27686Orientation.signs 19 0x87a132a06175a273762132a06175a27381732173762161a587a3a073a65387a175a154a1a371) = box27686_20_gram1620_run0 :=
  box27686_20_gram1620_run0_eq

private def box27686_20_gram1620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1620_run0 0 0 3 7 (71047113064894) false).map Grid.toRows)
private def box27686_20_gram1620_left : Option (Grid 12) := box27686_20_gram1620_leftRows.map Grid.ofRows
private theorem box27686_20_gram1620_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1620_run0 0 0 3 7 (71047113064894) false = box27686_20_gram1620_left := by decide +kernel

private def box27686_20_gram1620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1620_run0 0 0 3 7 (71047113064894) true).map Grid.toRows)
private def box27686_20_gram1620_right : Option (Grid 12) := box27686_20_gram1620_rightRows.map Grid.ofRows
private theorem box27686_20_gram1620_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1620_run0 0 0 3 7 (71047113064894) true = box27686_20_gram1620_right := by decide +kernel

private def box27686_20_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1620_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758273217397539671867195419731762132a0984096b884a76175a273817321738073914387a186714031762132a0984084a743a787a3a27381732173a0738073a072a37153717031))).map Grid.toRows)
private def box27686_20_gram1621_run0 : Option (Grid 12) := box27686_20_gram1621_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1621_run0_eq : (box27686_20_gram1620_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6967561758273217397539671867195419731762132a0984096b884a76175a273817321738073914387a186714031762132a0984084a743a787a3a27381732173a0738073a072a37153717031)) = box27686_20_gram1621_run0 := by decide +kernel

private def box27686_20_gram1621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1621_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6967561758273217397539671))).map Grid.toRows)
private def box27686_20_gram1621_run32 : Option (Grid 12) := box27686_20_gram1621_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1621_run32_eq : (box27686_20_gram1621_run0.bind (run row27686Orientation.signs 10 0x826186b996b898b6967561758273217397539671)) = box27686_20_gram1621_run32 := by decide +kernel

private theorem box27686_20_gram1621_run : box27686_20_gram1620_left.bind (run row27686Orientation.signs 42 0x826186b996b898b6967561758273217397539671867195419731762132a0984096b884a76175a273817321738073914387a186714031762132a0984084a743a787a3a27381732173a0738073a072a37153717031) = box27686_20_gram1621_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b898b6967561758273217397539671867195419731762132a0984096b884a76175a273817321738073914387a186714031762132a0984084a743a787a3a27381732173a0738073a072a37153717031 box27686_20_gram1621_run0_eq (box27686_20_gram1621_run32_eq)

def box27686_20_gram1621 : Tree 12 := .close 42 0x826186b996b898b6967561758273217397539671867195419731762132a0984096b884a76175a273817321738073914387a186714031762132a0984084a743a787a3a27381732173a0738073a072a37153717031
private theorem box27686_20_gram1621_checked : box27686_20_gram1621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1620_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1621_run (by decide +kernel)

private def box27686_20_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1620_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867195417621984096b898b6967561758173217380739753914396718671954197314031762132a0984084a743a787a3a2732173a07380739143a072a37143717031))).map Grid.toRows)
private def box27686_20_gram1622_run0 : Option (Grid 12) := box27686_20_gram1622_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1622_run0_eq : (box27686_20_gram1620_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867195417621984096b898b6967561758173217380739753914396718671954197314031762132a0984084a743a787a3a2732173a07380739143a072a37143717031)) = box27686_20_gram1622_run0 := by decide +kernel

private def box27686_20_gram1622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1622_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758671))).map Grid.toRows)
private def box27686_20_gram1622_run32 : Option (Grid 12) := box27686_20_gram1622_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1622_run32_eq : (box27686_20_gram1622_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696758671)) = box27686_20_gram1622_run32 := by decide +kernel

private theorem box27686_20_gram1622_run : box27686_20_gram1620_right.bind (run row27686Orientation.signs 37 0x86b996b898b69675867195417621984096b898b6967561758173217380739753914396718671954197314031762132a0984084a743a787a3a2732173a07380739143a072a37143717031) = box27686_20_gram1622_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b69675867195417621984096b898b6967561758173217380739753914396718671954197314031762132a0984084a743a787a3a2732173a07380739143a072a37143717031 box27686_20_gram1622_run0_eq (box27686_20_gram1622_run32_eq)

def box27686_20_gram1622 : Tree 12 := .close 37 0x86b996b898b69675867195417621984096b898b6967561758173217380739753914396718671954197314031762132a0984084a743a787a3a2732173a07380739143a072a37143717031
private theorem box27686_20_gram1622_checked : box27686_20_gram1622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1620_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1622_run (by decide +kernel)

def box27686_20_gram1620 : Tree 12 := .split 19 0x87a132a06175a273762132a06175a27381732173762161a587a3a073a65387a175a154a1a371 3 7 (71047113064894) box27686_20_gram1621 box27686_20_gram1622
private theorem box27686_20_gram1620_checked : box27686_20_gram1620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1619_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1620_run box27686_20_gram1620_left_eq box27686_20_gram1620_right_eq box27686_20_gram1621_checked box27686_20_gram1622_checked

private def box27686_20_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1619_right.bind (run row27686Orientation.signs 32 0x1032326132a063b996b8b39821a798b6a273a382826186219840964086b996b884a798b66475617587a382a381738073a37287a16471826186217621602132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a16471826186217621602132a0984084a782a721a7617587a382a380a3a273817321738073a37287a1762132a087a3a2738273817321739753a37296716451a051705195419731503132a021a7617587a3a273a07350739143a372537153414031762132a043a761a5a273a073a65387a175a154a1a371))).map Grid.toRows)
private def box27686_20_gram1623_run0 : Option (Grid 12) := box27686_20_gram1623_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1623_run0_eq : (box27686_20_gram1619_right.bind (run row27686Orientation.signs 32 0x1032326132a063b996b8b39821a798b6a273a382826186219840964086b996b884a798b66475617587a382a381738073a37287a16471826186217621602132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a16471826186217621602132a0984084a782a721a7617587a382a380a3a273817321738073a37287a1762132a087a3a2738273817321739753a37296716451a051705195419731503132a021a7617587a3a273a07350739143a372537153414031762132a043a761a5a273a073a65387a175a154a1a371)) = box27686_20_gram1623_run0 := by decide +kernel

private def box27686_20_gram1623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1623_run0.bind (run row27686Orientation.signs 32 0x1032326132a063b996b8b39821a798b6a273a382826186219840964086b996b884a798b66475617587a382a381738073a37287a16471826186217621602132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a16471826186217621602132a0984084a782a721a7617587a382a380a3a273817321738073a37287a1762132a087a3a273827381732173))).map Grid.toRows)
private def box27686_20_gram1623_run32 : Option (Grid 12) := box27686_20_gram1623_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1623_run32_eq : (box27686_20_gram1623_run0.bind (run row27686Orientation.signs 32 0x1032326132a063b996b8b39821a798b6a273a382826186219840964086b996b884a798b66475617587a382a381738073a37287a16471826186217621602132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a16471826186217621602132a0984084a782a721a7617587a382a380a3a273817321738073a37287a1762132a087a3a273827381732173)) = box27686_20_gram1623_run32 := by decide +kernel

private def box27686_20_gram1623_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1623_run32.bind (run row27686Orientation.signs 32 0x1032326132a063b996b8b39821a798b6a273a382826186219840964086b996b884a798b66475617587a382a381738073a37287a16471826186217621602132a09840964096b884a721a798b696756475617587a382a3a273))).map Grid.toRows)
private def box27686_20_gram1623_run64 : Option (Grid 12) := box27686_20_gram1623_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1623_run64_eq : (box27686_20_gram1623_run32.bind (run row27686Orientation.signs 32 0x1032326132a063b996b8b39821a798b6a273a382826186219840964086b996b884a798b66475617587a382a381738073a37287a16471826186217621602132a09840964096b884a721a798b696756475617587a382a3a273)) = box27686_20_gram1623_run64 := by decide +kernel

private def box27686_20_gram1623_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1623_run64.bind (run row27686Orientation.signs 12 0x1032326132a063b996b8b39821a798b6a273a38282618621))).map Grid.toRows)
private def box27686_20_gram1623_run96 : Option (Grid 12) := box27686_20_gram1623_run96Rows.map Grid.ofRows
private theorem box27686_20_gram1623_run96_eq : (box27686_20_gram1623_run64.bind (run row27686Orientation.signs 12 0x1032326132a063b996b8b39821a798b6a273a38282618621)) = box27686_20_gram1623_run96 := by decide +kernel

private theorem box27686_20_gram1623_run : box27686_20_gram1619_right.bind (run row27686Orientation.signs 108 0x1032326132a063b996b8b39821a798b6a273a382826186219840964086b996b884a798b66475617587a382a381738073a37287a16471826186217621602132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a16471826186217621602132a0984084a782a721a7617587a382a380a3a273817321738073a37287a1762132a087a3a2738273817321739753a37296716451a051705195419731503132a021a7617587a3a273a07350739143a372537153414031762132a043a761a5a273a073a65387a175a154a1a371) = box27686_20_gram1623_run96 :=
  run_from_eq row27686Orientation.signs 32 76 0x1032326132a063b996b8b39821a798b6a273a382826186219840964086b996b884a798b66475617587a382a381738073a37287a16471826186217621602132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a16471826186217621602132a0984084a782a721a7617587a382a380a3a273817321738073a37287a1762132a087a3a2738273817321739753a37296716451a051705195419731503132a021a7617587a3a273a07350739143a372537153414031762132a043a761a5a273a073a65387a175a154a1a371 box27686_20_gram1623_run0_eq (run_from_eq row27686Orientation.signs 32 44 0x1032326132a063b996b8b39821a798b6a273a382826186219840964086b996b884a798b66475617587a382a381738073a37287a16471826186217621602132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a16471826186217621602132a0984084a782a721a7617587a382a380a3a273817321738073a37287a1762132a087a3a273827381732173 box27686_20_gram1623_run32_eq (run_from_eq row27686Orientation.signs 32 12 0x1032326132a063b996b8b39821a798b6a273a382826186219840964086b996b884a798b66475617587a382a381738073a37287a16471826186217621602132a09840964096b884a721a798b696756475617587a382a3a273 box27686_20_gram1623_run64_eq (box27686_20_gram1623_run96_eq)))

def box27686_20_gram1623 : Tree 12 := .close 108 0x1032326132a063b996b8b39821a798b6a273a382826186219840964086b996b884a798b66475617587a382a381738073a37287a16471826186217621602132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a16471826186217621602132a0984084a782a721a7617587a382a380a3a273817321738073a37287a1762132a087a3a2738273817321739753a37296716451a051705195419731503132a021a7617587a3a273a07350739143a372537153414031762132a043a761a5a273a073a65387a175a154a1a371
private theorem box27686_20_gram1623_checked : box27686_20_gram1623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1619_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1623_run (by decide +kernel)

def box27686_20_gram1619 : Tree 12 := .split 24 0x635232a0a273527321737653635232a0a273527353714031632032102173a073a072607275a15471a371437170312130 1 10 (127490167093844) box27686_20_gram1620 box27686_20_gram1623
private theorem box27686_20_gram1619_checked : box27686_20_gram1619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1611_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1619_run box27686_20_gram1619_left_eq box27686_20_gram1619_right_eq box27686_20_gram1620_checked box27686_20_gram1623_checked

def box27686_20_gram1611 : Tree 12 := .split 2 0x43a7a371 1 7 (-35859546445317) box27686_20_gram1612 box27686_20_gram1619
theorem box27686_20_gram1611_checked : box27686_20_gram1611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1610_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1611_run box27686_20_gram1611_left_eq box27686_20_gram1611_right_eq box27686_20_gram1612_checked box27686_20_gram1619_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
