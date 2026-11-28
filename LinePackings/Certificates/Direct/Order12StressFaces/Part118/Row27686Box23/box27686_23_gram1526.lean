module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1510_right.bind (run row27686Orientation.signs 4 0x9230914343713270))).map Grid.toRows)
private def box27686_23_gram1526_run0 : Option (Grid 12) := box27686_23_gram1526_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1526_run0_eq : (box27686_23_gram1510_right.bind (run row27686Orientation.signs 4 0x9230914343713270)) = box27686_23_gram1526_run0 := by decide +kernel

private theorem box27686_23_gram1526_run : box27686_23_gram1510_right.bind (run row27686Orientation.signs 4 0x9230914343713270) = box27686_23_gram1526_run0 :=
  box27686_23_gram1526_run0_eq

private def box27686_23_gram1526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1526_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1526_left : Option (Grid 12) := box27686_23_gram1526_leftRows.map Grid.ofRows
private theorem box27686_23_gram1526_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1526_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram1526_left := by decide +kernel

private def box27686_23_gram1526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1526_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1526_right : Option (Grid 12) := box27686_23_gram1526_rightRows.map Grid.ofRows
private theorem box27686_23_gram1526_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1526_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram1526_right := by decide +kernel

private def box27686_23_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1526_left.bind (run row27686Orientation.signs 10 0x403132705073a471637143713271974175317031))).map Grid.toRows)
private def box27686_23_gram1527_run0 : Option (Grid 12) := box27686_23_gram1527_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1527_run0_eq : (box27686_23_gram1526_left.bind (run row27686Orientation.signs 10 0x403132705073a471637143713271974175317031)) = box27686_23_gram1527_run0 := by decide +kernel

private theorem box27686_23_gram1527_run : box27686_23_gram1526_left.bind (run row27686Orientation.signs 10 0x403132705073a471637143713271974175317031) = box27686_23_gram1527_run0 :=
  box27686_23_gram1527_run0_eq

private def box27686_23_gram1527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1527_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1527_left : Option (Grid 12) := box27686_23_gram1527_leftRows.map Grid.ofRows
private theorem box27686_23_gram1527_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1527_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1527_left := by decide +kernel

private def box27686_23_gram1527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1527_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1527_right : Option (Grid 12) := box27686_23_gram1527_rightRows.map Grid.ofRows
private theorem box27686_23_gram1527_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1527_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1527_right := by decide +kernel

private def box27686_23_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1527_left.bind (run row27686Orientation.signs 19 0x32a090a3a2735031a9835371a341a940984084a7a67587a3a073807375a182a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram1528_run0 : Option (Grid 12) := box27686_23_gram1528_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1528_run0_eq : (box27686_23_gram1527_left.bind (run row27686Orientation.signs 19 0x32a090a3a2735031a9835371a341a940984084a7a67587a3a073807375a182a1a471a051a341)) = box27686_23_gram1528_run0 := by decide +kernel

private theorem box27686_23_gram1528_run : box27686_23_gram1527_left.bind (run row27686Orientation.signs 19 0x32a090a3a2735031a9835371a341a940984084a7a67587a3a073807375a182a1a471a051a341) = box27686_23_gram1528_run0 :=
  box27686_23_gram1528_run0_eq

private def box27686_23_gram1528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1528_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1528_left : Option (Grid 12) := box27686_23_gram1528_leftRows.map Grid.ofRows
private theorem box27686_23_gram1528_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1528_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1528_left := by decide +kernel

private def box27686_23_gram1528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1528_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1528_right : Option (Grid 12) := box27686_23_gram1528_rightRows.map Grid.ofRows
private theorem box27686_23_gram1528_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1528_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1528_right := by decide +kernel

private def box27686_23_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1528_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a5a621862186b982a761a596a387938193978398738273a653765396726352a94098409740914084a787a392a390a3a983a273527321736372a3414031327076539143637243717031))).map Grid.toRows)
private def box27686_23_gram1529_run0 : Option (Grid 12) := box27686_23_gram1529_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1529_run0_eq : (box27686_23_gram1528_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b996b861a5a621862186b982a761a596a387938193978398738273a653765396726352a94098409740914084a787a392a390a3a983a273527321736372a3414031327076539143637243717031)) = box27686_23_gram1529_run0 := by decide +kernel

private def box27686_23_gram1529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1529_run0.bind (run row27686Orientation.signs 11 0x98b696718621762186b996b861a5a621862186b982a7))).map Grid.toRows)
private def box27686_23_gram1529_run32 : Option (Grid 12) := box27686_23_gram1529_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1529_run32_eq : (box27686_23_gram1529_run0.bind (run row27686Orientation.signs 11 0x98b696718621762186b996b861a5a621862186b982a7)) = box27686_23_gram1529_run32 := by decide +kernel

private theorem box27686_23_gram1529_run : box27686_23_gram1528_left.bind (run row27686Orientation.signs 43 0x98b696718621762186b996b861a5a621862186b982a761a596a387938193978398738273a653765396726352a94098409740914084a787a392a390a3a983a273527321736372a3414031327076539143637243717031) = box27686_23_gram1529_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b696718621762186b996b861a5a621862186b982a761a596a387938193978398738273a653765396726352a94098409740914084a787a392a390a3a983a273527321736372a3414031327076539143637243717031 box27686_23_gram1529_run0_eq (box27686_23_gram1529_run32_eq)

def box27686_23_gram1529 : Tree 12 := .close 43 0x98b696718621762186b996b861a5a621862186b982a761a596a387938193978398738273a653765396726352a94098409740914084a787a392a390a3a983a273527321736372a3414031327076539143637243717031
private theorem box27686_23_gram1529_checked : box27686_23_gram1529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1528_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1529_run (by decide +kernel)

private def box27686_23_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1528_right.bind (run row27686Orientation.signs 32 0x409898b6807396718621762184a082a086b996b882a761a596a387939873807376536352a621862182a0a940974086b961a587a396a390a38193a9839873a273527321738073a6536352a341403198a03270a9409740a67587a35273a0738073914363726371537143713271705175317031))).map Grid.toRows)
private def box27686_23_gram1530_run0 : Option (Grid 12) := box27686_23_gram1530_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1530_run0_eq : (box27686_23_gram1528_right.bind (run row27686Orientation.signs 32 0x409898b6807396718621762184a082a086b996b882a761a596a387939873807376536352a621862182a0a940974086b961a587a396a390a38193a9839873a273527321738073a6536352a341403198a03270a9409740a67587a35273a0738073914363726371537143713271705175317031)) = box27686_23_gram1530_run0 := by decide +kernel

private def box27686_23_gram1530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1530_run0.bind (run row27686Orientation.signs 25 0x409898b6807396718621762184a082a086b996b882a761a596a387939873807376536352a621862182a0a940974086b961a5))).map Grid.toRows)
private def box27686_23_gram1530_run32 : Option (Grid 12) := box27686_23_gram1530_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1530_run32_eq : (box27686_23_gram1530_run0.bind (run row27686Orientation.signs 25 0x409898b6807396718621762184a082a086b996b882a761a596a387939873807376536352a621862182a0a940974086b961a5)) = box27686_23_gram1530_run32 := by decide +kernel

private theorem box27686_23_gram1530_run : box27686_23_gram1528_right.bind (run row27686Orientation.signs 57 0x409898b6807396718621762184a082a086b996b882a761a596a387939873807376536352a621862182a0a940974086b961a587a396a390a38193a9839873a273527321738073a6536352a341403198a03270a9409740a67587a35273a0738073914363726371537143713271705175317031) = box27686_23_gram1530_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x409898b6807396718621762184a082a086b996b882a761a596a387939873807376536352a621862182a0a940974086b961a587a396a390a38193a9839873a273527321738073a6536352a341403198a03270a9409740a67587a35273a0738073914363726371537143713271705175317031 box27686_23_gram1530_run0_eq (box27686_23_gram1530_run32_eq)

def box27686_23_gram1530 : Tree 12 := .close 57 0x409898b6807396718621762184a082a086b996b882a761a596a387939873807376536352a621862182a0a940974086b961a587a396a390a38193a9839873a273527321738073a6536352a341403198a03270a9409740a67587a35273a0738073914363726371537143713271705175317031
private theorem box27686_23_gram1530_checked : box27686_23_gram1530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1528_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1530_run (by decide +kernel)

def box27686_23_gram1528 : Tree 12 := .split 19 0x32a090a3a2735031a9835371a341a940984084a7a67587a3a073807375a182a1a471a051a341 3 7 (60268909748020) box27686_23_gram1529 box27686_23_gram1530
private theorem box27686_23_gram1528_checked : box27686_23_gram1528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1527_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1528_run box27686_23_gram1528_left_eq box27686_23_gram1528_right_eq box27686_23_gram1529_checked box27686_23_gram1530_checked

private def box27686_23_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1527_right.bind (run row27686Orientation.signs 32 0x98b696838621632186b963a996b898b661a596718261a6218621762186b961a581939873827321739671a621762132a09740914061a590a3a2732173a62132a0a94061a54031a62161a587a390a3a2732173a6539143635232a0a94043a7a27352736372a0517051503132a0a273765363725371a34132a0984084a743a7a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_23_gram1531_run0 : Option (Grid 12) := box27686_23_gram1531_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1531_run0_eq : (box27686_23_gram1527_right.bind (run row27686Orientation.signs 32 0x98b696838621632186b963a996b898b661a596718261a6218621762186b961a581939873827321739671a621762132a09740914061a590a3a2732173a62132a0a94061a54031a62161a587a390a3a2732173a6539143635232a0a94043a7a27352736372a0517051503132a0a273765363725371a34132a0984084a743a7a67587a380a3a273a07375a1a471a051a341)) = box27686_23_gram1531_run0 := by decide +kernel

private def box27686_23_gram1531_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1531_run0.bind (run row27686Orientation.signs 32 0x98b696838621632186b963a996b898b661a596718261a6218621762186b961a581939873827321739671a621762132a09740914061a590a3a2732173a62132a0a94061a54031a62161a587a390a3a273))).map Grid.toRows)
private def box27686_23_gram1531_run32 : Option (Grid 12) := box27686_23_gram1531_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1531_run32_eq : (box27686_23_gram1531_run0.bind (run row27686Orientation.signs 32 0x98b696838621632186b963a996b898b661a596718261a6218621762186b961a581939873827321739671a621762132a09740914061a590a3a2732173a62132a0a94061a54031a62161a587a390a3a273)) = box27686_23_gram1531_run32 := by decide +kernel

private def box27686_23_gram1531_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1531_run32.bind (run row27686Orientation.signs 8 0x98b696838621632186b963a996b898b6))).map Grid.toRows)
private def box27686_23_gram1531_run64 : Option (Grid 12) := box27686_23_gram1531_run64Rows.map Grid.ofRows
private theorem box27686_23_gram1531_run64_eq : (box27686_23_gram1531_run32.bind (run row27686Orientation.signs 8 0x98b696838621632186b963a996b898b6)) = box27686_23_gram1531_run64 := by decide +kernel

private theorem box27686_23_gram1531_run : box27686_23_gram1527_right.bind (run row27686Orientation.signs 72 0x98b696838621632186b963a996b898b661a596718261a6218621762186b961a581939873827321739671a621762132a09740914061a590a3a2732173a62132a0a94061a54031a62161a587a390a3a2732173a6539143635232a0a94043a7a27352736372a0517051503132a0a273765363725371a34132a0984084a743a7a67587a380a3a273a07375a1a471a051a341) = box27686_23_gram1531_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x98b696838621632186b963a996b898b661a596718261a6218621762186b961a581939873827321739671a621762132a09740914061a590a3a2732173a62132a0a94061a54031a62161a587a390a3a2732173a6539143635232a0a94043a7a27352736372a0517051503132a0a273765363725371a34132a0984084a743a7a67587a380a3a273a07375a1a471a051a341 box27686_23_gram1531_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x98b696838621632186b963a996b898b661a596718261a6218621762186b961a581939873827321739671a621762132a09740914061a590a3a2732173a62132a0a94061a54031a62161a587a390a3a273 box27686_23_gram1531_run32_eq (box27686_23_gram1531_run64_eq))

def box27686_23_gram1531 : Tree 12 := .close 72 0x98b696838621632186b963a996b898b661a596718261a6218621762186b961a581939873827321739671a621762132a09740914061a590a3a2732173a62132a0a94061a54031a62161a587a390a3a2732173a6539143635232a0a94043a7a27352736372a0517051503132a0a273765363725371a34132a0984084a743a7a67587a380a3a273a07375a1a471a051a341
private theorem box27686_23_gram1531_checked : box27686_23_gram1531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1527_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1531_run (by decide +kernel)

def box27686_23_gram1527 : Tree 12 := .split 10 0x403132705073a471637143713271974175317031 1 10 (151290085734442) box27686_23_gram1528 box27686_23_gram1531
private theorem box27686_23_gram1527_checked : box27686_23_gram1527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1526_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1527_run box27686_23_gram1527_left_eq box27686_23_gram1527_right_eq box27686_23_gram1528_checked box27686_23_gram1531_checked

private def box27686_23_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1526_right.bind (run row27686Orientation.signs 3 0x327097417031))).map Grid.toRows)
private def box27686_23_gram1532_run0 : Option (Grid 12) := box27686_23_gram1532_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1532_run0_eq : (box27686_23_gram1526_right.bind (run row27686Orientation.signs 3 0x327097417031)) = box27686_23_gram1532_run0 := by decide +kernel

private theorem box27686_23_gram1532_run : box27686_23_gram1526_right.bind (run row27686Orientation.signs 3 0x327097417031) = box27686_23_gram1532_run0 :=
  box27686_23_gram1532_run0_eq

private def box27686_23_gram1532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1532_run0 0 0 1 10 (151290085734442) false).map Grid.toRows)
private def box27686_23_gram1532_left : Option (Grid 12) := box27686_23_gram1532_leftRows.map Grid.ofRows
private theorem box27686_23_gram1532_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1532_run0 0 0 1 10 (151290085734442) false = box27686_23_gram1532_left := by decide +kernel

private def box27686_23_gram1532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1532_run0 0 0 1 10 (151290085734442) true).map Grid.toRows)
private def box27686_23_gram1532_right : Option (Grid 12) := box27686_23_gram1532_rightRows.map Grid.ofRows
private theorem box27686_23_gram1532_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1532_run0 0 0 1 10 (151290085734442) true = box27686_23_gram1532_right := by decide +kernel

private def box27686_23_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1532_left.bind (run row27686Orientation.signs 6 0x76536372537175a182a1a471))).map Grid.toRows)
private def box27686_23_gram1533_run0 : Option (Grid 12) := box27686_23_gram1533_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1533_run0_eq : (box27686_23_gram1532_left.bind (run row27686Orientation.signs 6 0x76536372537175a182a1a471)) = box27686_23_gram1533_run0 := by decide +kernel

private theorem box27686_23_gram1533_run : box27686_23_gram1532_left.bind (run row27686Orientation.signs 6 0x76536372537175a182a1a471) = box27686_23_gram1533_run0 :=
  box27686_23_gram1533_run0_eq

private def box27686_23_gram1533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1533_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1533_left : Option (Grid 12) := box27686_23_gram1533_leftRows.map Grid.ofRows
private theorem box27686_23_gram1533_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1533_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1533_left := by decide +kernel

private def box27686_23_gram1533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1533_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1533_right : Option (Grid 12) := box27686_23_gram1533_rightRows.map Grid.ofRows
private theorem box27686_23_gram1533_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1533_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1533_right := by decide +kernel

private def box27686_23_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1533_left.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b961a59675819398738273967195714031a62176219740914061a587a39143904376a2a341a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a37170313270))).map Grid.toRows)
private def box27686_23_gram1534_run0 : Option (Grid 12) := box27686_23_gram1534_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1534_run0_eq : (box27686_23_gram1533_left.bind (run row27686Orientation.signs 32 0x96b898b698739671862176219740914086b961a59675819398738273967195714031a62176219740914061a587a39143904376a2a341a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a37170313270)) = box27686_23_gram1534_run0 := by decide +kernel

private def box27686_23_gram1534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1534_run0.bind (run row27686Orientation.signs 20 0x96b898b698739671862176219740914086b961a59675819398738273967195714031a62176219740))).map Grid.toRows)
private def box27686_23_gram1534_run32 : Option (Grid 12) := box27686_23_gram1534_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1534_run32_eq : (box27686_23_gram1534_run0.bind (run row27686Orientation.signs 20 0x96b898b698739671862176219740914086b961a59675819398738273967195714031a62176219740)) = box27686_23_gram1534_run32 := by decide +kernel

private theorem box27686_23_gram1534_run : box27686_23_gram1533_left.bind (run row27686Orientation.signs 52 0x96b898b698739671862176219740914086b961a59675819398738273967195714031a62176219740914061a587a39143904376a2a341a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a37170313270) = box27686_23_gram1534_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x96b898b698739671862176219740914086b961a59675819398738273967195714031a62176219740914061a587a39143904376a2a341a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a37170313270 box27686_23_gram1534_run0_eq (box27686_23_gram1534_run32_eq)

def box27686_23_gram1534 : Tree 12 := .close 52 0x96b898b698739671862176219740914086b961a59675819398738273967195714031a62176219740914061a587a39143904376a2a341a621984084a743a761a587a38493a27321738073a6536352a34140313270984084a743a787a3527380736372a37170313270
private theorem box27686_23_gram1534_checked : box27686_23_gram1534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1533_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1534_run (by decide +kernel)

private def box27686_23_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1533_right.bind (run row27686Orientation.signs 32 0x976276919671976196b898b661a59671a6218621762186b961a5967581939873827396719571a6217621974061a587a392a391439043a3414031a62192a0a940984043a761a58493a27321738073a653765390436352a34140313270984084a743a787a35273a07380736372a371537170313270))).map Grid.toRows)
private def box27686_23_gram1535_run0 : Option (Grid 12) := box27686_23_gram1535_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1535_run0_eq : (box27686_23_gram1533_right.bind (run row27686Orientation.signs 32 0x976276919671976196b898b661a59671a6218621762186b961a5967581939873827396719571a6217621974061a587a392a391439043a3414031a62192a0a940984043a761a58493a27321738073a653765390436352a34140313270984084a743a787a35273a07380736372a371537170313270)) = box27686_23_gram1535_run0 := by decide +kernel

private def box27686_23_gram1535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1535_run0.bind (run row27686Orientation.signs 26 0x976276919671976196b898b661a59671a6218621762186b961a5967581939873827396719571a6217621974061a587a392a39143))).map Grid.toRows)
private def box27686_23_gram1535_run32 : Option (Grid 12) := box27686_23_gram1535_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1535_run32_eq : (box27686_23_gram1535_run0.bind (run row27686Orientation.signs 26 0x976276919671976196b898b661a59671a6218621762186b961a5967581939873827396719571a6217621974061a587a392a39143)) = box27686_23_gram1535_run32 := by decide +kernel

private theorem box27686_23_gram1535_run : box27686_23_gram1533_right.bind (run row27686Orientation.signs 58 0x976276919671976196b898b661a59671a6218621762186b961a5967581939873827396719571a6217621974061a587a392a391439043a3414031a62192a0a940984043a761a58493a27321738073a653765390436352a34140313270984084a743a787a35273a07380736372a371537170313270) = box27686_23_gram1535_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x976276919671976196b898b661a59671a6218621762186b961a5967581939873827396719571a6217621974061a587a392a391439043a3414031a62192a0a940984043a761a58493a27321738073a653765390436352a34140313270984084a743a787a35273a07380736372a371537170313270 box27686_23_gram1535_run0_eq (box27686_23_gram1535_run32_eq)

def box27686_23_gram1535 : Tree 12 := .close 58 0x976276919671976196b898b661a59671a6218621762186b961a5967581939873827396719571a6217621974061a587a392a391439043a3414031a62192a0a940984043a761a58493a27321738073a653765390436352a34140313270984084a743a787a35273a07380736372a371537170313270
private theorem box27686_23_gram1535_checked : box27686_23_gram1535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1533_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1535_run (by decide +kernel)

def box27686_23_gram1533 : Tree 12 := .split 6 0x76536372537175a182a1a471 3 7 (60268909748020) box27686_23_gram1534 box27686_23_gram1535
private theorem box27686_23_gram1533_checked : box27686_23_gram1533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1532_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1533_run box27686_23_gram1533_left_eq box27686_23_gram1533_right_eq box27686_23_gram1534_checked box27686_23_gram1535_checked

private def box27686_23_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1532_right.bind (run row27686Orientation.signs 20 0xa9408073904376a2a051a3415031403184a743a787a3a27350735371a34143a7a67575a1a471a341))).map Grid.toRows)
private def box27686_23_gram1536_run0 : Option (Grid 12) := box27686_23_gram1536_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1536_run0_eq : (box27686_23_gram1532_right.bind (run row27686Orientation.signs 20 0xa9408073904376a2a051a3415031403184a743a787a3a27350735371a34143a7a67575a1a471a341)) = box27686_23_gram1536_run0 := by decide +kernel

private theorem box27686_23_gram1536_run : box27686_23_gram1532_right.bind (run row27686Orientation.signs 20 0xa9408073904376a2a051a3415031403184a743a787a3a27350735371a34143a7a67575a1a471a341) = box27686_23_gram1536_run0 :=
  box27686_23_gram1536_run0_eq

private def box27686_23_gram1536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1536_run0 0 0 3 7 (60268909748020) false).map Grid.toRows)
private def box27686_23_gram1536_left : Option (Grid 12) := box27686_23_gram1536_leftRows.map Grid.ofRows
private theorem box27686_23_gram1536_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1536_run0 0 0 3 7 (60268909748020) false = box27686_23_gram1536_left := by decide +kernel

private def box27686_23_gram1536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1536_run0 0 0 3 7 (60268909748020) true).map Grid.toRows)
private def box27686_23_gram1536_right : Option (Grid 12) := box27686_23_gram1536_rightRows.map Grid.ofRows
private theorem box27686_23_gram1536_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1536_run0 0 0 3 7 (60268909748020) true = box27686_23_gram1536_right := by decide +kernel

private def box27686_23_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1536_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b996a561a5819398738273914395714031a621a940974043a761a587a3a2732173a6539143904396726352a34140313270974043a792a3a27352736372703132709840))).map Grid.toRows)
private def box27686_23_gram1537_run0 : Option (Grid 12) := box27686_23_gram1537_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1537_run0_eq : (box27686_23_gram1536_left.bind (run row27686Orientation.signs 32 0x96b898b69873967186217621974086b996a561a5819398738273914395714031a621a940974043a761a587a3a2732173a6539143904396726352a34140313270974043a792a3a27352736372703132709840)) = box27686_23_gram1537_run0 := by decide +kernel

private def box27686_23_gram1537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1537_run0.bind (run row27686Orientation.signs 9 0x96b898b69873967186217621974086b996a5))).map Grid.toRows)
private def box27686_23_gram1537_run32 : Option (Grid 12) := box27686_23_gram1537_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1537_run32_eq : (box27686_23_gram1537_run0.bind (run row27686Orientation.signs 9 0x96b898b69873967186217621974086b996a5)) = box27686_23_gram1537_run32 := by decide +kernel

private theorem box27686_23_gram1537_run : box27686_23_gram1536_left.bind (run row27686Orientation.signs 41 0x96b898b69873967186217621974086b996a561a5819398738273914395714031a621a940974043a761a587a3a2732173a6539143904396726352a34140313270974043a792a3a27352736372703132709840) = box27686_23_gram1537_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x96b898b69873967186217621974086b996a561a5819398738273914395714031a621a940974043a761a587a3a2732173a6539143904396726352a34140313270974043a792a3a27352736372703132709840 box27686_23_gram1537_run0_eq (box27686_23_gram1537_run32_eq)

def box27686_23_gram1537 : Tree 12 := .close 41 0x96b898b69873967186217621974086b996a561a5819398738273914395714031a621a940974043a761a587a3a2732173a6539143904396726352a34140313270974043a792a3a27352736372703132709840
private theorem box27686_23_gram1537_checked : box27686_23_gram1537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1536_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1537_run (by decide +kernel)

private def box27686_23_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1536_right.bind (run row27686Orientation.signs 32 0x706276916081602186b996b898b661a59671a6218621762186b996a561a5819398739571a621a940974061a587a3a273827321738073a653914390436352a051a34150314031327043a732a787a3527363725371703132709840))).map Grid.toRows)
private def box27686_23_gram1538_run0 : Option (Grid 12) := box27686_23_gram1538_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1538_run0_eq : (box27686_23_gram1536_right.bind (run row27686Orientation.signs 32 0x706276916081602186b996b898b661a59671a6218621762186b996a561a5819398739571a621a940974061a587a3a273827321738073a653914390436352a051a34150314031327043a732a787a3527363725371703132709840)) = box27686_23_gram1538_run0 := by decide +kernel

private def box27686_23_gram1538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1538_run0.bind (run row27686Orientation.signs 13 0x706276916081602186b996b898b661a59671a6218621762186b9))).map Grid.toRows)
private def box27686_23_gram1538_run32 : Option (Grid 12) := box27686_23_gram1538_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1538_run32_eq : (box27686_23_gram1538_run0.bind (run row27686Orientation.signs 13 0x706276916081602186b996b898b661a59671a6218621762186b9)) = box27686_23_gram1538_run32 := by decide +kernel

private theorem box27686_23_gram1538_run : box27686_23_gram1536_right.bind (run row27686Orientation.signs 45 0x706276916081602186b996b898b661a59671a6218621762186b996a561a5819398739571a621a940974061a587a3a273827321738073a653914390436352a051a34150314031327043a732a787a3527363725371703132709840) = box27686_23_gram1538_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x706276916081602186b996b898b661a59671a6218621762186b996a561a5819398739571a621a940974061a587a3a273827321738073a653914390436352a051a34150314031327043a732a787a3527363725371703132709840 box27686_23_gram1538_run0_eq (box27686_23_gram1538_run32_eq)

def box27686_23_gram1538 : Tree 12 := .close 45 0x706276916081602186b996b898b661a59671a6218621762186b996a561a5819398739571a621a940974061a587a3a273827321738073a653914390436352a051a34150314031327043a732a787a3527363725371703132709840
private theorem box27686_23_gram1538_checked : box27686_23_gram1538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1536_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1538_run (by decide +kernel)

def box27686_23_gram1536 : Tree 12 := .split 20 0xa9408073904376a2a051a3415031403184a743a787a3a27350735371a34143a7a67575a1a471a341 3 7 (60268909748020) box27686_23_gram1537 box27686_23_gram1538
private theorem box27686_23_gram1536_checked : box27686_23_gram1536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1532_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1536_run box27686_23_gram1536_left_eq box27686_23_gram1536_right_eq box27686_23_gram1537_checked box27686_23_gram1538_checked

def box27686_23_gram1532 : Tree 12 := .split 3 0x327097417031 1 10 (151290085734442) box27686_23_gram1533 box27686_23_gram1536
private theorem box27686_23_gram1532_checked : box27686_23_gram1532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1526_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1532_run box27686_23_gram1532_left_eq box27686_23_gram1532_right_eq box27686_23_gram1533_checked box27686_23_gram1536_checked

def box27686_23_gram1526 : Tree 12 := .split 4 0x9230914343713270 1 7 (-82972851789727) box27686_23_gram1527 box27686_23_gram1532
theorem box27686_23_gram1526_checked : box27686_23_gram1526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1510_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1526_run box27686_23_gram1526_left_eq box27686_23_gram1526_right_eq box27686_23_gram1527_checked box27686_23_gram1532_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
