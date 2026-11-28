module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1610_right.bind (run row27686Orientation.signs 2 0x637243a7))).map Grid.toRows)
private def box27686_22_gram1624_run0 : Option (Grid 12) := box27686_22_gram1624_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1624_run0_eq : (box27686_22_gram1610_right.bind (run row27686Orientation.signs 2 0x637243a7)) = box27686_22_gram1624_run0 := by decide +kernel

private theorem box27686_22_gram1624_run : box27686_22_gram1610_right.bind (run row27686Orientation.signs 2 0x637243a7) = box27686_22_gram1624_run0 :=
  box27686_22_gram1624_run0_eq

private def box27686_22_gram1624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1624_run0 0 0 1 7 (-59722300216938) false).map Grid.toRows)
private def box27686_22_gram1624_left : Option (Grid 12) := box27686_22_gram1624_leftRows.map Grid.ofRows
private theorem box27686_22_gram1624_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1624_run0 0 0 1 7 (-59722300216938) false = box27686_22_gram1624_left := by decide +kernel

private def box27686_22_gram1624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1624_run0 0 0 1 7 (-59722300216938) true).map Grid.toRows)
private def box27686_22_gram1624_right : Option (Grid 12) := box27686_22_gram1624_rightRows.map Grid.ofRows
private theorem box27686_22_gram1624_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1624_run0 0 0 1 7 (-59722300216938) true = box27686_22_gram1624_right := by decide +kernel

private def box27686_22_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1624_left.bind (run row27686Orientation.signs 4 0x63723270a0727031))).map Grid.toRows)
private def box27686_22_gram1625_run0 : Option (Grid 12) := box27686_22_gram1625_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1625_run0_eq : (box27686_22_gram1624_left.bind (run row27686Orientation.signs 4 0x63723270a0727031)) = box27686_22_gram1625_run0 := by decide +kernel

private theorem box27686_22_gram1625_run : box27686_22_gram1624_left.bind (run row27686Orientation.signs 4 0x63723270a0727031) = box27686_22_gram1625_run0 :=
  box27686_22_gram1625_run0_eq

private def box27686_22_gram1625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1625_run0 0 0 1 10 (150223089805714) false).map Grid.toRows)
private def box27686_22_gram1625_left : Option (Grid 12) := box27686_22_gram1625_leftRows.map Grid.ofRows
private theorem box27686_22_gram1625_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1625_run0 0 0 1 10 (150223089805714) false = box27686_22_gram1625_left := by decide +kernel

private def box27686_22_gram1625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1625_run0 0 0 1 10 (150223089805714) true).map Grid.toRows)
private def box27686_22_gram1625_right : Option (Grid 12) := box27686_22_gram1625_rightRows.map Grid.ofRows
private theorem box27686_22_gram1625_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1625_run0 0 0 1 10 (150223089805714) true = box27686_22_gram1625_right := by decide +kernel

private def box27686_22_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1625_left.bind (run row27686Orientation.signs 4 0x87a175a182a1a471))).map Grid.toRows)
private def box27686_22_gram1626_run0 : Option (Grid 12) := box27686_22_gram1626_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1626_run0_eq : (box27686_22_gram1625_left.bind (run row27686Orientation.signs 4 0x87a175a182a1a471)) = box27686_22_gram1626_run0 := by decide +kernel

private theorem box27686_22_gram1626_run : box27686_22_gram1625_left.bind (run row27686Orientation.signs 4 0x87a175a182a1a471) = box27686_22_gram1626_run0 :=
  box27686_22_gram1626_run0_eq

private def box27686_22_gram1626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1626_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1626_left : Option (Grid 12) := box27686_22_gram1626_leftRows.map Grid.ofRows
private theorem box27686_22_gram1626_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1626_run0 0 0 3 7 (59900810191492) false = box27686_22_gram1626_left := by decide +kernel

private def box27686_22_gram1626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1626_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1626_right : Option (Grid 12) := box27686_22_gram1626_rightRows.map Grid.ofRows
private theorem box27686_22_gram1626_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1626_run0 0 0 3 7 (59900810191492) true = box27686_22_gram1626_right := by decide +kernel

private def box27686_22_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1626_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a59671a6218621762186b961a59671a621762161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a371537170313270))).map Grid.toRows)
private def box27686_22_gram1627_run0 : Option (Grid 12) := box27686_22_gram1627_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1627_run0_eq : (box27686_22_gram1626_left.bind (run row27686Orientation.signs 32 0xa283a273a382826186b996b898b661a59671a6218621762186b961a59671a621762161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a371537170313270)) = box27686_22_gram1627_run0 := by decide +kernel

private def box27686_22_gram1627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1627_run0.bind (run row27686Orientation.signs 11 0xa283a273a382826186b996b898b661a59671a6218621))).map Grid.toRows)
private def box27686_22_gram1627_run32 : Option (Grid 12) := box27686_22_gram1627_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1627_run32_eq : (box27686_22_gram1627_run0.bind (run row27686Orientation.signs 11 0xa283a273a382826186b996b898b661a59671a6218621)) = box27686_22_gram1627_run32 := by decide +kernel

private theorem box27686_22_gram1627_run : box27686_22_gram1626_left.bind (run row27686Orientation.signs 43 0xa283a273a382826186b996b898b661a59671a6218621762186b961a59671a621762161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a371537170313270) = box27686_22_gram1627_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa283a273a382826186b996b898b661a59671a6218621762186b961a59671a621762161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a371537170313270 box27686_22_gram1627_run0_eq (box27686_22_gram1627_run32_eq)

def box27686_22_gram1627 : Tree 12 := .close 43 0xa283a273a382826186b996b898b661a59671a6218621762186b961a59671a621762161a59731a6219840974061a5a273827321738073a653765391439043635297314031327084a743a787a35273a371537170313270
private theorem box27686_22_gram1627_checked : box27686_22_gram1627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1626_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1627_run (by decide +kernel)

private def box27686_22_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1626_right.bind (run row27686Orientation.signs 32 0x819798b697a387a38193a9839873a382873296718261862186b996b898b661a5819396718261a6218621762186b961a59671a621762161a59731a621a9409840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a073a3715371973170313270))).map Grid.toRows)
private def box27686_22_gram1628_run0 : Option (Grid 12) := box27686_22_gram1628_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1628_run0_eq : (box27686_22_gram1626_right.bind (run row27686Orientation.signs 32 0x819798b697a387a38193a9839873a382873296718261862186b996b898b661a5819396718261a6218621762186b961a59671a621762161a59731a621a9409840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a073a3715371973170313270)) = box27686_22_gram1628_run0 := by decide +kernel

private def box27686_22_gram1628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1628_run0.bind (run row27686Orientation.signs 23 0x819798b697a387a38193a9839873a382873296718261862186b996b898b661a5819396718261a6218621762186b9))).map Grid.toRows)
private def box27686_22_gram1628_run32 : Option (Grid 12) := box27686_22_gram1628_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1628_run32_eq : (box27686_22_gram1628_run0.bind (run row27686Orientation.signs 23 0x819798b697a387a38193a9839873a382873296718261862186b996b898b661a5819396718261a6218621762186b9)) = box27686_22_gram1628_run32 := by decide +kernel

private theorem box27686_22_gram1628_run : box27686_22_gram1626_right.bind (run row27686Orientation.signs 55 0x819798b697a387a38193a9839873a382873296718261862186b996b898b661a5819396718261a6218621762186b961a59671a621762161a59731a621a9409840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a073a3715371973170313270) = box27686_22_gram1628_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x819798b697a387a38193a9839873a382873296718261862186b996b898b661a5819396718261a6218621762186b961a59671a621762161a59731a621a9409840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a073a3715371973170313270 box27686_22_gram1628_run0_eq (box27686_22_gram1628_run32_eq)

def box27686_22_gram1628 : Tree 12 := .close 55 0x819798b697a387a38193a9839873a382873296718261862186b996b898b661a5819396718261a6218621762186b961a59671a621762161a59731a621a9409840974061a5a273827321738073a65376539143904363524031327084a743a787a35273a073a3715371973170313270
private theorem box27686_22_gram1628_checked : box27686_22_gram1628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1626_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1628_run (by decide +kernel)

def box27686_22_gram1626 : Tree 12 := .split 4 0x87a175a182a1a471 3 7 (59900810191492) box27686_22_gram1627 box27686_22_gram1628
private theorem box27686_22_gram1626_checked : box27686_22_gram1626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1625_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1626_run box27686_22_gram1626_left_eq box27686_22_gram1626_right_eq box27686_22_gram1627_checked box27686_22_gram1628_checked

private def box27686_22_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1625_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a52173a62132a0a94021a761a590a3a2732173a62132a0a94061a5a27321737653a62132a021a761a5a273a6536352a05150315273217350735371403143a7a67587a387a175a1a471a371))).map Grid.toRows)
private def box27686_22_gram1629_run0 : Option (Grid 12) := box27686_22_gram1629_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1629_run0_eq : (box27686_22_gram1625_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a52173a62132a0a94021a761a590a3a2732173a62132a0a94061a5a27321737653a62132a021a761a5a273a6536352a05150315273217350735371403143a7a67587a387a175a1a471a371)) = box27686_22_gram1629_run0 := by decide +kernel

private def box27686_22_gram1629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1629_run0.bind (run row27686Orientation.signs 10 0x61a5a62161a5a62161a52173a62132a0a94021a7))).map Grid.toRows)
private def box27686_22_gram1629_run32 : Option (Grid 12) := box27686_22_gram1629_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1629_run32_eq : (box27686_22_gram1629_run0.bind (run row27686Orientation.signs 10 0x61a5a62161a5a62161a52173a62132a0a94021a7)) = box27686_22_gram1629_run32 := by decide +kernel

private theorem box27686_22_gram1629_run : box27686_22_gram1625_right.bind (run row27686Orientation.signs 42 0x61a5a62161a5a62161a52173a62132a0a94021a761a590a3a2732173a62132a0a94061a5a27321737653a62132a021a761a5a273a6536352a05150315273217350735371403143a7a67587a387a175a1a471a371) = box27686_22_gram1629_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a5a62161a5a62161a52173a62132a0a94021a761a590a3a2732173a62132a0a94061a5a27321737653a62132a021a761a5a273a6536352a05150315273217350735371403143a7a67587a387a175a1a471a371 box27686_22_gram1629_run0_eq (box27686_22_gram1629_run32_eq)

private def box27686_22_gram1629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1629_run32 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1629_left : Option (Grid 12) := box27686_22_gram1629_leftRows.map Grid.ofRows
private theorem box27686_22_gram1629_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1629_run32 0 0 3 7 (59900810191492) false = box27686_22_gram1629_left := by decide +kernel

private def box27686_22_gram1629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1629_run32 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1629_right : Option (Grid 12) := box27686_22_gram1629_rightRows.map Grid.ofRows
private theorem box27686_22_gram1629_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1629_run32 0 0 3 7 (59900810191492) true = box27686_22_gram1629_right := by decide +kernel

private def box27686_22_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1629_left.bind (run row27686Orientation.signs 32 0x98b69873873296718261862186b996b898b661a59671a621862176219840974086b921a761a5a2738273217380739143904382a196714031a621762132a09840974084a743a761a597a387a390a380a3a273217380739143a072a37143717031a6213270))).map Grid.toRows)
private def box27686_22_gram1630_run0 : Option (Grid 12) := box27686_22_gram1630_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1630_run0_eq : (box27686_22_gram1629_left.bind (run row27686Orientation.signs 32 0x98b69873873296718261862186b996b898b661a59671a621862176219840974086b921a761a5a2738273217380739143904382a196714031a621762132a09840974084a743a761a597a387a390a380a3a273217380739143a072a37143717031a6213270)) = box27686_22_gram1630_run0 := by decide +kernel

private def box27686_22_gram1630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1630_run0.bind (run row27686Orientation.signs 18 0x98b69873873296718261862186b996b898b661a59671a621862176219840974086b921a7))).map Grid.toRows)
private def box27686_22_gram1630_run32 : Option (Grid 12) := box27686_22_gram1630_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1630_run32_eq : (box27686_22_gram1630_run0.bind (run row27686Orientation.signs 18 0x98b69873873296718261862186b996b898b661a59671a621862176219840974086b921a7)) = box27686_22_gram1630_run32 := by decide +kernel

private theorem box27686_22_gram1630_run : box27686_22_gram1629_left.bind (run row27686Orientation.signs 50 0x98b69873873296718261862186b996b898b661a59671a621862176219840974086b921a761a5a2738273217380739143904382a196714031a621762132a09840974084a743a761a597a387a390a380a3a273217380739143a072a37143717031a6213270) = box27686_22_gram1630_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b69873873296718261862186b996b898b661a59671a621862176219840974086b921a761a5a2738273217380739143904382a196714031a621762132a09840974084a743a761a597a387a390a380a3a273217380739143a072a37143717031a6213270 box27686_22_gram1630_run0_eq (box27686_22_gram1630_run32_eq)

def box27686_22_gram1630 : Tree 12 := .close 50 0x98b69873873296718261862186b996b898b661a59671a621862176219840974086b921a761a5a2738273217380739143904382a196714031a621762132a09840974084a743a761a597a387a390a380a3a273217380739143a072a37143717031a6213270
private theorem box27686_22_gram1630_checked : box27686_22_gram1630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1629_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1630_run (by decide +kernel)

private def box27686_22_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1629_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b921a798b661a5a273827321739671a6218621762132a09840974086b921a761a5a2738273217380739143904382a196714031a621762132a09840974084a743a732a721a761a597a387a390a3a273217380739143a072a37143717031a621))).map Grid.toRows)
private def box27686_22_gram1631_run0 : Option (Grid 12) := box27686_22_gram1631_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1631_run0_eq : (box27686_22_gram1629_right.bind (run row27686Orientation.signs 32 0x96b898b696718621762186b921a798b661a5a273827321739671a6218621762132a09840974086b921a761a5a2738273217380739143904382a196714031a621762132a09840974084a743a732a721a761a597a387a390a3a273217380739143a072a37143717031a621)) = box27686_22_gram1631_run0 := by decide +kernel

private def box27686_22_gram1631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1631_run0.bind (run row27686Orientation.signs 21 0x96b898b696718621762186b921a798b661a5a273827321739671a6218621762132a09840974086b921a7))).map Grid.toRows)
private def box27686_22_gram1631_run32 : Option (Grid 12) := box27686_22_gram1631_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1631_run32_eq : (box27686_22_gram1631_run0.bind (run row27686Orientation.signs 21 0x96b898b696718621762186b921a798b661a5a273827321739671a6218621762132a09840974086b921a7)) = box27686_22_gram1631_run32 := by decide +kernel

private theorem box27686_22_gram1631_run : box27686_22_gram1629_right.bind (run row27686Orientation.signs 53 0x96b898b696718621762186b921a798b661a5a273827321739671a6218621762132a09840974086b921a761a5a2738273217380739143904382a196714031a621762132a09840974084a743a732a721a761a597a387a390a3a273217380739143a072a37143717031a621) = box27686_22_gram1631_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x96b898b696718621762186b921a798b661a5a273827321739671a6218621762132a09840974086b921a761a5a2738273217380739143904382a196714031a621762132a09840974084a743a732a721a761a597a387a390a3a273217380739143a072a37143717031a621 box27686_22_gram1631_run0_eq (box27686_22_gram1631_run32_eq)

def box27686_22_gram1631 : Tree 12 := .close 53 0x96b898b696718621762186b921a798b661a5a273827321739671a6218621762132a09840974086b921a761a5a2738273217380739143904382a196714031a621762132a09840974084a743a732a721a761a597a387a390a3a273217380739143a072a37143717031a621
private theorem box27686_22_gram1631_checked : box27686_22_gram1631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1629_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1631_run (by decide +kernel)

def box27686_22_gram1629 : Tree 12 := .split 42 0x61a5a62161a5a62161a52173a62132a0a94021a761a590a3a2732173a62132a0a94061a5a27321737653a62132a021a761a5a273a6536352a05150315273217350735371403143a7a67587a387a175a1a471a371 3 7 (59900810191492) box27686_22_gram1630 box27686_22_gram1631
private theorem box27686_22_gram1629_checked : box27686_22_gram1629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1625_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1629_run box27686_22_gram1629_left_eq box27686_22_gram1629_right_eq box27686_22_gram1630_checked box27686_22_gram1631_checked

def box27686_22_gram1625 : Tree 12 := .split 4 0x63723270a0727031 1 10 (150223089805714) box27686_22_gram1626 box27686_22_gram1629
private theorem box27686_22_gram1625_checked : box27686_22_gram1625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1624_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1625_run box27686_22_gram1625_left_eq box27686_22_gram1625_right_eq box27686_22_gram1626_checked box27686_22_gram1629_checked

private def box27686_22_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1624_right.bind (run row27686Orientation.signs 28 0x61a5a653635232a0a2735273217332a0a273a0737051503132a0a273a07363725371973140313270507376539143a07275a1a37143717031))).map Grid.toRows)
private def box27686_22_gram1632_run0 : Option (Grid 12) := box27686_22_gram1632_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1632_run0_eq : (box27686_22_gram1624_right.bind (run row27686Orientation.signs 28 0x61a5a653635232a0a2735273217332a0a273a0737051503132a0a273a07363725371973140313270507376539143a07275a1a37143717031)) = box27686_22_gram1632_run0 := by decide +kernel

private theorem box27686_22_gram1632_run : box27686_22_gram1624_right.bind (run row27686Orientation.signs 28 0x61a5a653635232a0a2735273217332a0a273a0737051503132a0a273a07363725371973140313270507376539143a07275a1a37143717031) = box27686_22_gram1632_run0 :=
  box27686_22_gram1632_run0_eq

private def box27686_22_gram1632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1632_run0 0 0 1 10 (150223089805714) false).map Grid.toRows)
private def box27686_22_gram1632_left : Option (Grid 12) := box27686_22_gram1632_leftRows.map Grid.ofRows
private theorem box27686_22_gram1632_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1632_run0 0 0 1 10 (150223089805714) false = box27686_22_gram1632_left := by decide +kernel

private def box27686_22_gram1632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1632_run0 0 0 1 10 (150223089805714) true).map Grid.toRows)
private def box27686_22_gram1632_right : Option (Grid 12) := box27686_22_gram1632_rightRows.map Grid.ofRows
private theorem box27686_22_gram1632_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1632_run0 0 0 1 10 (150223089805714) true = box27686_22_gram1632_right := by decide +kernel

private def box27686_22_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1632_left.bind (run row27686Orientation.signs 21 0x617576216175762132a0a273217332a0a051503161a5765363525371a62161a5527387a175a1a471a621))).map Grid.toRows)
private def box27686_22_gram1633_run0 : Option (Grid 12) := box27686_22_gram1633_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1633_run0_eq : (box27686_22_gram1632_left.bind (run row27686Orientation.signs 21 0x617576216175762132a0a273217332a0a051503161a5765363525371a62161a5527387a175a1a471a621)) = box27686_22_gram1633_run0 := by decide +kernel

private theorem box27686_22_gram1633_run : box27686_22_gram1632_left.bind (run row27686Orientation.signs 21 0x617576216175762132a0a273217332a0a051503161a5765363525371a62161a5527387a175a1a471a621) = box27686_22_gram1633_run0 :=
  box27686_22_gram1633_run0_eq

private def box27686_22_gram1633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1633_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1633_left : Option (Grid 12) := box27686_22_gram1633_leftRows.map Grid.ofRows
private theorem box27686_22_gram1633_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1633_run0 0 0 3 7 (59900810191492) false = box27686_22_gram1633_left := by decide +kernel

private def box27686_22_gram1633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1633_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1633_right : Option (Grid 12) := box27686_22_gram1633_rightRows.map Grid.ofRows
private theorem box27686_22_gram1633_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1633_run0 0 0 3 7 (59900810191492) true = box27686_22_gram1633_right := by decide +kernel

private def box27686_22_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1633_left.bind (run row27686Orientation.signs 32 0x763263713261763163b996b8b39898b6862186b998b661a58273967182619731a62186217621914086b998b661a5217382a196719731a6218621762132a0984061a5a2738273217380739143904382a14031a62132a084a743a787a3a2732173a072a37143717031))).map Grid.toRows)
private def box27686_22_gram1634_run0 : Option (Grid 12) := box27686_22_gram1634_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1634_run0_eq : (box27686_22_gram1633_left.bind (run row27686Orientation.signs 32 0x763263713261763163b996b8b39898b6862186b998b661a58273967182619731a62186217621914086b998b661a5217382a196719731a6218621762132a0984061a5a2738273217380739143904382a14031a62132a084a743a787a3a2732173a072a37143717031)) = box27686_22_gram1634_run0 := by decide +kernel

private def box27686_22_gram1634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1634_run0.bind (run row27686Orientation.signs 20 0x763263713261763163b996b8b39898b6862186b998b661a58273967182619731a621862176219140))).map Grid.toRows)
private def box27686_22_gram1634_run32 : Option (Grid 12) := box27686_22_gram1634_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1634_run32_eq : (box27686_22_gram1634_run0.bind (run row27686Orientation.signs 20 0x763263713261763163b996b8b39898b6862186b998b661a58273967182619731a621862176219140)) = box27686_22_gram1634_run32 := by decide +kernel

private theorem box27686_22_gram1634_run : box27686_22_gram1633_left.bind (run row27686Orientation.signs 52 0x763263713261763163b996b8b39898b6862186b998b661a58273967182619731a62186217621914086b998b661a5217382a196719731a6218621762132a0984061a5a2738273217380739143904382a14031a62132a084a743a787a3a2732173a072a37143717031) = box27686_22_gram1634_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x763263713261763163b996b8b39898b6862186b998b661a58273967182619731a62186217621914086b998b661a5217382a196719731a6218621762132a0984061a5a2738273217380739143904382a14031a62132a084a743a787a3a2732173a072a37143717031 box27686_22_gram1634_run0_eq (box27686_22_gram1634_run32_eq)

def box27686_22_gram1634 : Tree 12 := .close 52 0x763263713261763163b996b8b39898b6862186b998b661a58273967182619731a62186217621914086b998b661a5217382a196719731a6218621762132a0984061a5a2738273217380739143904382a14031a62132a084a743a787a3a2732173a072a37143717031
private theorem box27686_22_gram1634_checked : box27686_22_gram1634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1633_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1634_run (by decide +kernel)

private def box27686_22_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1633_right.bind (run row27686Orientation.signs 32 0x10636372607276327631603163b996b8b39898b696718621762186b998b661a58273217396718261a6218621762132a086b998b661a5a2738273217396719731a6218621762132a0984061a5a2738273217380739143904382a1a05150314031a62132a084a743a787a3a2732173a073a072a37153717031))).map Grid.toRows)
private def box27686_22_gram1635_run0 : Option (Grid 12) := box27686_22_gram1635_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1635_run0_eq : (box27686_22_gram1633_right.bind (run row27686Orientation.signs 32 0x10636372607276327631603163b996b8b39898b696718621762186b998b661a58273217396718261a6218621762132a086b998b661a5a2738273217396719731a6218621762132a0984061a5a2738273217380739143904382a1a05150314031a62132a084a743a787a3a2732173a073a072a37153717031)) = box27686_22_gram1635_run0 := by decide +kernel

private def box27686_22_gram1635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1635_run0.bind (run row27686Orientation.signs 28 0x10636372607276327631603163b996b8b39898b696718621762186b998b661a58273217396718261a6218621762132a086b998b661a5a273))).map Grid.toRows)
private def box27686_22_gram1635_run32 : Option (Grid 12) := box27686_22_gram1635_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1635_run32_eq : (box27686_22_gram1635_run0.bind (run row27686Orientation.signs 28 0x10636372607276327631603163b996b8b39898b696718621762186b998b661a58273217396718261a6218621762132a086b998b661a5a273)) = box27686_22_gram1635_run32 := by decide +kernel

private theorem box27686_22_gram1635_run : box27686_22_gram1633_right.bind (run row27686Orientation.signs 60 0x10636372607276327631603163b996b8b39898b696718621762186b998b661a58273217396718261a6218621762132a086b998b661a5a2738273217396719731a6218621762132a0984061a5a2738273217380739143904382a1a05150314031a62132a084a743a787a3a2732173a073a072a37153717031) = box27686_22_gram1635_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x10636372607276327631603163b996b8b39898b696718621762186b998b661a58273217396718261a6218621762132a086b998b661a5a2738273217396719731a6218621762132a0984061a5a2738273217380739143904382a1a05150314031a62132a084a743a787a3a2732173a073a072a37153717031 box27686_22_gram1635_run0_eq (box27686_22_gram1635_run32_eq)

def box27686_22_gram1635 : Tree 12 := .close 60 0x10636372607276327631603163b996b8b39898b696718621762186b998b661a58273217396718261a6218621762132a086b998b661a5a2738273217396719731a6218621762132a0984061a5a2738273217380739143904382a1a05150314031a62132a084a743a787a3a2732173a073a072a37153717031
private theorem box27686_22_gram1635_checked : box27686_22_gram1635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1633_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1635_run (by decide +kernel)

def box27686_22_gram1633 : Tree 12 := .split 21 0x617576216175762132a0a273217332a0a051503161a5765363525371a62161a5527387a175a1a471a621 3 7 (59900810191492) box27686_22_gram1634 box27686_22_gram1635
private theorem box27686_22_gram1633_checked : box27686_22_gram1633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1632_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1633_run box27686_22_gram1633_left_eq box27686_22_gram1633_right_eq box27686_22_gram1634_checked box27686_22_gram1635_checked

private def box27686_22_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1632_right.bind (run row27686Orientation.signs 32 0x86b998b686b998b6967186b998b661a597a39671a62186217621a940984061a597a390a382732173a62132a0a940914021a761a580a3a2732173a0515031a62132a061a590a3a2732173a07353717051a62132a0a94084a782a721a787a3a273a07387a175a180a1a471a371))).map Grid.toRows)
private def box27686_22_gram1636_run0 : Option (Grid 12) := box27686_22_gram1636_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1636_run0_eq : (box27686_22_gram1632_right.bind (run row27686Orientation.signs 32 0x86b998b686b998b6967186b998b661a597a39671a62186217621a940984061a597a390a382732173a62132a0a940914021a761a580a3a2732173a0515031a62132a061a590a3a2732173a07353717051a62132a0a94084a782a721a787a3a273a07387a175a180a1a471a371)) = box27686_22_gram1636_run0 := by decide +kernel

private def box27686_22_gram1636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1636_run0.bind (run row27686Orientation.signs 22 0x86b998b686b998b6967186b998b661a597a39671a62186217621a940984061a597a390a382732173a62132a0))).map Grid.toRows)
private def box27686_22_gram1636_run32 : Option (Grid 12) := box27686_22_gram1636_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1636_run32_eq : (box27686_22_gram1636_run0.bind (run row27686Orientation.signs 22 0x86b998b686b998b6967186b998b661a597a39671a62186217621a940984061a597a390a382732173a62132a0)) = box27686_22_gram1636_run32 := by decide +kernel

private theorem box27686_22_gram1636_run : box27686_22_gram1632_right.bind (run row27686Orientation.signs 54 0x86b998b686b998b6967186b998b661a597a39671a62186217621a940984061a597a390a382732173a62132a0a940914021a761a580a3a2732173a0515031a62132a061a590a3a2732173a07353717051a62132a0a94084a782a721a787a3a273a07387a175a180a1a471a371) = box27686_22_gram1636_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b998b686b998b6967186b998b661a597a39671a62186217621a940984061a597a390a382732173a62132a0a940914021a761a580a3a2732173a0515031a62132a061a590a3a2732173a07353717051a62132a0a94084a782a721a787a3a273a07387a175a180a1a471a371 box27686_22_gram1636_run0_eq (box27686_22_gram1636_run32_eq)

private def box27686_22_gram1636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1636_run32 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1636_left : Option (Grid 12) := box27686_22_gram1636_leftRows.map Grid.ofRows
private theorem box27686_22_gram1636_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1636_run32 0 0 3 7 (59900810191492) false = box27686_22_gram1636_left := by decide +kernel

private def box27686_22_gram1636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1636_run32 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1636_right : Option (Grid 12) := box27686_22_gram1636_rightRows.map Grid.ofRows
private theorem box27686_22_gram1636_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1636_run32 0 0 3 7 (59900810191492) true = box27686_22_gram1636_right := by decide +kernel

private def box27686_22_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1636_left.bind (run row27686Orientation.signs 32 0x61b8b19898b681b661a5b1938173914398a2b1628732967182619731a6218621762192a032a0a940914086b9b39843a721a798b6b29661a597a387a390a3a2738273817321739143a3729671a051973150314031a6218621762192a032a0a94098409740914086b984a743a732a721a798b687a390a3a27382738173217380739143a0729671a3715371437197317031))).map Grid.toRows)
private def box27686_22_gram1637_run0 : Option (Grid 12) := box27686_22_gram1637_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1637_run0_eq : (box27686_22_gram1636_left.bind (run row27686Orientation.signs 32 0x61b8b19898b681b661a5b1938173914398a2b1628732967182619731a6218621762192a032a0a940914086b9b39843a721a798b6b29661a597a387a390a3a2738273817321739143a3729671a051973150314031a6218621762192a032a0a94098409740914086b984a743a732a721a798b687a390a3a27382738173217380739143a0729671a3715371437197317031)) = box27686_22_gram1637_run0 := by decide +kernel

private def box27686_22_gram1637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1637_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b681b661a5b1938173914398a2b1628732967182619731a6218621762192a032a0a940914086b9b39843a721a798b6b29661a597a387a390a3a2738273817321739143a3729671a0519731))).map Grid.toRows)
private def box27686_22_gram1637_run32 : Option (Grid 12) := box27686_22_gram1637_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1637_run32_eq : (box27686_22_gram1637_run0.bind (run row27686Orientation.signs 32 0x61b8b19898b681b661a5b1938173914398a2b1628732967182619731a6218621762192a032a0a940914086b9b39843a721a798b6b29661a597a387a390a3a2738273817321739143a3729671a0519731)) = box27686_22_gram1637_run32 := by decide +kernel

private def box27686_22_gram1637_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1637_run32.bind (run row27686Orientation.signs 8 0x61b8b19898b681b661a5b19381739143))).map Grid.toRows)
private def box27686_22_gram1637_run64 : Option (Grid 12) := box27686_22_gram1637_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1637_run64_eq : (box27686_22_gram1637_run32.bind (run row27686Orientation.signs 8 0x61b8b19898b681b661a5b19381739143)) = box27686_22_gram1637_run64 := by decide +kernel

private theorem box27686_22_gram1637_run : box27686_22_gram1636_left.bind (run row27686Orientation.signs 72 0x61b8b19898b681b661a5b1938173914398a2b1628732967182619731a6218621762192a032a0a940914086b9b39843a721a798b6b29661a597a387a390a3a2738273817321739143a3729671a051973150314031a6218621762192a032a0a94098409740914086b984a743a732a721a798b687a390a3a27382738173217380739143a0729671a3715371437197317031) = box27686_22_gram1637_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x61b8b19898b681b661a5b1938173914398a2b1628732967182619731a6218621762192a032a0a940914086b9b39843a721a798b6b29661a597a387a390a3a2738273817321739143a3729671a051973150314031a6218621762192a032a0a94098409740914086b984a743a732a721a798b687a390a3a27382738173217380739143a0729671a3715371437197317031 box27686_22_gram1637_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x61b8b19898b681b661a5b1938173914398a2b1628732967182619731a6218621762192a032a0a940914086b9b39843a721a798b6b29661a597a387a390a3a2738273817321739143a3729671a0519731 box27686_22_gram1637_run32_eq (box27686_22_gram1637_run64_eq))

def box27686_22_gram1637 : Tree 12 := .close 72 0x61b8b19898b681b661a5b1938173914398a2b1628732967182619731a6218621762192a032a0a940914086b9b39843a721a798b6b29661a597a387a390a3a2738273817321739143a3729671a051973150314031a6218621762192a032a0a94098409740914086b984a743a732a721a798b687a390a3a27382738173217380739143a0729671a3715371437197317031
private theorem box27686_22_gram1637_checked : box27686_22_gram1637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1636_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1637_run (by decide +kernel)

private def box27686_22_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1636_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b66375967197318621762198409740213086b984a732a721a798b687a390a3a2738273817380739143a372a0729671a371437197317031))).map Grid.toRows)
private def box27686_22_gram1638_run0 : Option (Grid 12) := box27686_22_gram1638_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1638_run0_eq : (box27686_22_gram1636_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b66375967197318621762198409740213086b984a732a721a798b687a390a3a2738273817380739143a372a0729671a371437197317031)) = box27686_22_gram1638_run0 := by decide +kernel

private theorem box27686_22_gram1638_run : box27686_22_gram1636_right.bind (run row27686Orientation.signs 31 0x63b996b8b39898b66375967197318621762198409740213086b984a732a721a798b687a390a3a2738273817380739143a372a0729671a371437197317031) = box27686_22_gram1638_run0 :=
  box27686_22_gram1638_run0_eq

def box27686_22_gram1638 : Tree 12 := .close 31 0x63b996b8b39898b66375967197318621762198409740213086b984a732a721a798b687a390a3a2738273817380739143a372a0729671a371437197317031
private theorem box27686_22_gram1638_checked : box27686_22_gram1638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1636_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1638_run (by decide +kernel)

def box27686_22_gram1636 : Tree 12 := .split 54 0x86b998b686b998b6967186b998b661a597a39671a62186217621a940984061a597a390a382732173a62132a0a940914021a761a580a3a2732173a0515031a62132a061a590a3a2732173a07353717051a62132a0a94084a782a721a787a3a273a07387a175a180a1a471a371 3 7 (59900810191492) box27686_22_gram1637 box27686_22_gram1638
private theorem box27686_22_gram1636_checked : box27686_22_gram1636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1632_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1636_run box27686_22_gram1636_left_eq box27686_22_gram1636_right_eq box27686_22_gram1637_checked box27686_22_gram1638_checked

def box27686_22_gram1632 : Tree 12 := .split 28 0x61a5a653635232a0a2735273217332a0a273a0737051503132a0a273a07363725371973140313270507376539143a07275a1a37143717031 1 10 (150223089805714) box27686_22_gram1633 box27686_22_gram1636
private theorem box27686_22_gram1632_checked : box27686_22_gram1632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1624_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1632_run box27686_22_gram1632_left_eq box27686_22_gram1632_right_eq box27686_22_gram1633_checked box27686_22_gram1636_checked

def box27686_22_gram1624 : Tree 12 := .split 2 0x637243a7 1 7 (-59722300216938) box27686_22_gram1625 box27686_22_gram1632
theorem box27686_22_gram1624_checked : box27686_22_gram1624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1610_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1624_run box27686_22_gram1624_left_eq box27686_22_gram1624_right_eq box27686_22_gram1625_checked box27686_22_gram1632_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
