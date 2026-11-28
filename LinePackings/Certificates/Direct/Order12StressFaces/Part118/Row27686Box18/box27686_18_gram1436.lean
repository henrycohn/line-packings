module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram1436_run : box27686_18_gram1408_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1408_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1408_right

private def box27686_18_gram1436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1408_right 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram1436_left : Option (Grid 12) := box27686_18_gram1436_leftRows.map Grid.ofRows
private theorem box27686_18_gram1436_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1408_right 0 0 3 7 (76300079227523) false = box27686_18_gram1436_left := by decide +kernel

private def box27686_18_gram1436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1408_right 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram1436_right : Option (Grid 12) := box27686_18_gram1436_rightRows.map Grid.ofRows
private theorem box27686_18_gram1436_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1408_right 0 0 3 7 (76300079227523) true = box27686_18_gram1436_right := by decide +kernel

private def box27686_18_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1436_left.bind (run row27686Orientation.signs 3 0x327092307031))).map Grid.toRows)
private def box27686_18_gram1437_run0 : Option (Grid 12) := box27686_18_gram1437_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1437_run0_eq : (box27686_18_gram1436_left.bind (run row27686Orientation.signs 3 0x327092307031)) = box27686_18_gram1437_run0 := by decide +kernel

private theorem box27686_18_gram1437_run : box27686_18_gram1436_left.bind (run row27686Orientation.signs 3 0x327092307031) = box27686_18_gram1437_run0 :=
  box27686_18_gram1437_run0_eq

private def box27686_18_gram1437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1437_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1437_left : Option (Grid 12) := box27686_18_gram1437_leftRows.map Grid.ofRows
private theorem box27686_18_gram1437_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1437_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1437_left := by decide +kernel

private def box27686_18_gram1437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1437_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1437_right : Option (Grid 12) := box27686_18_gram1437_rightRows.map Grid.ofRows
private theorem box27686_18_gram1437_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1437_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1437_right := by decide +kernel

private theorem box27686_18_gram1438_run : box27686_18_gram1437_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1437_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1437_left

private def box27686_18_gram1438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1437_left 0 0 1 7 (-57813678873001) false).map Grid.toRows)
private def box27686_18_gram1438_left : Option (Grid 12) := box27686_18_gram1438_leftRows.map Grid.ofRows
private theorem box27686_18_gram1438_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1437_left 0 0 1 7 (-57813678873001) false = box27686_18_gram1438_left := by decide +kernel

private def box27686_18_gram1438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1437_left 0 0 1 7 (-57813678873001) true).map Grid.toRows)
private def box27686_18_gram1438_right : Option (Grid 12) := box27686_18_gram1438_rightRows.map Grid.ofRows
private theorem box27686_18_gram1438_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1437_left 0 0 1 7 (-57813678873001) true = box27686_18_gram1438_right := by decide +kernel

private def box27686_18_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1438_left.bind (run row27686Orientation.signs 10 0xa05150315371403143a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_18_gram1439_run0 : Option (Grid 12) := box27686_18_gram1439_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1439_run0_eq : (box27686_18_gram1438_left.bind (run row27686Orientation.signs 10 0xa05150315371403143a7507375a1a471a3717031)) = box27686_18_gram1439_run0 := by decide +kernel

private theorem box27686_18_gram1439_run : box27686_18_gram1438_left.bind (run row27686Orientation.signs 10 0xa05150315371403143a7507375a1a471a3717031) = box27686_18_gram1439_run0 :=
  box27686_18_gram1439_run0_eq

private def box27686_18_gram1439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1439_run0 0 0 3 7 (70345649908121) false).map Grid.toRows)
private def box27686_18_gram1439_left : Option (Grid 12) := box27686_18_gram1439_leftRows.map Grid.ofRows
private theorem box27686_18_gram1439_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1439_run0 0 0 3 7 (70345649908121) false = box27686_18_gram1439_left := by decide +kernel

private def box27686_18_gram1439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1439_run0 0 0 3 7 (70345649908121) true).map Grid.toRows)
private def box27686_18_gram1439_right : Option (Grid 12) := box27686_18_gram1439_rightRows.map Grid.ofRows
private theorem box27686_18_gram1439_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1439_run0 0 0 3 7 (70345649908121) true = box27686_18_gram1439_right := by decide +kernel

private def box27686_18_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1439_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b9967561758193987396719571762198a0974061a5827321738073a6539143769296726352403192a03270a940974043a787a3a273527390436372a072a3714371973170313270))).map Grid.toRows)
private def box27686_18_gram1440_run0 : Option (Grid 12) := box27686_18_gram1440_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1440_run0_eq : (box27686_18_gram1439_left.bind (run row27686Orientation.signs 32 0x98b696718621762186b9967561758193987396719571762198a0974061a5827321738073a6539143769296726352403192a03270a940974043a787a3a273527390436372a072a3714371973170313270)) = box27686_18_gram1440_run0 := by decide +kernel

private def box27686_18_gram1440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1440_run0.bind (run row27686Orientation.signs 8 0x98b696718621762186b9967561758193))).map Grid.toRows)
private def box27686_18_gram1440_run32 : Option (Grid 12) := box27686_18_gram1440_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1440_run32_eq : (box27686_18_gram1440_run0.bind (run row27686Orientation.signs 8 0x98b696718621762186b9967561758193)) = box27686_18_gram1440_run32 := by decide +kernel

private theorem box27686_18_gram1440_run : box27686_18_gram1439_left.bind (run row27686Orientation.signs 40 0x98b696718621762186b9967561758193987396719571762198a0974061a5827321738073a6539143769296726352403192a03270a940974043a787a3a273527390436372a072a3714371973170313270) = box27686_18_gram1440_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b696718621762186b9967561758193987396719571762198a0974061a5827321738073a6539143769296726352403192a03270a940974043a787a3a273527390436372a072a3714371973170313270 box27686_18_gram1440_run0_eq (box27686_18_gram1440_run32_eq)

def box27686_18_gram1440 : Tree 12 := .close 40 0x98b696718621762186b9967561758193987396719571762198a0974061a5827321738073a6539143769296726352403192a03270a940974043a787a3a273527390436372a072a3714371973170313270
private theorem box27686_18_gram1440_checked : box27686_18_gram1440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1439_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1440_run (by decide +kernel)

private def box27686_18_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1439_right.bind (run row27686Orientation.signs 32 0x98b69671862186b9967561758193987396719571762198a0974061a5827321738073a653765391439043635240313270a94043a732a787a352736372a3715371973170313270))).map Grid.toRows)
private def box27686_18_gram1441_run0 : Option (Grid 12) := box27686_18_gram1441_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1441_run0_eq : (box27686_18_gram1439_right.bind (run row27686Orientation.signs 32 0x98b69671862186b9967561758193987396719571762198a0974061a5827321738073a653765391439043635240313270a94043a732a787a352736372a3715371973170313270)) = box27686_18_gram1441_run0 := by decide +kernel

private def box27686_18_gram1441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1441_run0.bind (run row27686Orientation.signs 3 0x98b696718621))).map Grid.toRows)
private def box27686_18_gram1441_run32 : Option (Grid 12) := box27686_18_gram1441_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1441_run32_eq : (box27686_18_gram1441_run0.bind (run row27686Orientation.signs 3 0x98b696718621)) = box27686_18_gram1441_run32 := by decide +kernel

private theorem box27686_18_gram1441_run : box27686_18_gram1439_right.bind (run row27686Orientation.signs 35 0x98b69671862186b9967561758193987396719571762198a0974061a5827321738073a653765391439043635240313270a94043a732a787a352736372a3715371973170313270) = box27686_18_gram1441_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b69671862186b9967561758193987396719571762198a0974061a5827321738073a653765391439043635240313270a94043a732a787a352736372a3715371973170313270 box27686_18_gram1441_run0_eq (box27686_18_gram1441_run32_eq)

def box27686_18_gram1441 : Tree 12 := .close 35 0x98b69671862186b9967561758193987396719571762198a0974061a5827321738073a653765391439043635240313270a94043a732a787a352736372a3715371973170313270
private theorem box27686_18_gram1441_checked : box27686_18_gram1441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1439_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1441_run (by decide +kernel)

def box27686_18_gram1439 : Tree 12 := .split 10 0xa05150315371403143a7507375a1a471a3717031 3 7 (70345649908121) box27686_18_gram1440 box27686_18_gram1441
private theorem box27686_18_gram1439_checked : box27686_18_gram1439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1438_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1439_run box27686_18_gram1439_left_eq box27686_18_gram1439_right_eq box27686_18_gram1440_checked box27686_18_gram1441_checked

private def box27686_18_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1438_right.bind (run row27686Orientation.signs 32 0x826186216175762121a761752173762132a0a2738273217332a021a7a27332a0a94061a5a65376536352a051503132a0a273527363725371a0514031327043a75073a07287a175a1a471a3717031))).map Grid.toRows)
private def box27686_18_gram1442_run0 : Option (Grid 12) := box27686_18_gram1442_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1442_run0_eq : (box27686_18_gram1438_right.bind (run row27686Orientation.signs 32 0x826186216175762121a761752173762132a0a2738273217332a021a7a27332a0a94061a5a65376536352a051503132a0a273527363725371a0514031327043a75073a07287a175a1a471a3717031)) = box27686_18_gram1442_run0 := by decide +kernel

private def box27686_18_gram1442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1442_run0.bind (run row27686Orientation.signs 7 0x826186216175762121a761752173))).map Grid.toRows)
private def box27686_18_gram1442_run32 : Option (Grid 12) := box27686_18_gram1442_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1442_run32_eq : (box27686_18_gram1442_run0.bind (run row27686Orientation.signs 7 0x826186216175762121a761752173)) = box27686_18_gram1442_run32 := by decide +kernel

private theorem box27686_18_gram1442_run : box27686_18_gram1438_right.bind (run row27686Orientation.signs 39 0x826186216175762121a761752173762132a0a2738273217332a021a7a27332a0a94061a5a65376536352a051503132a0a273527363725371a0514031327043a75073a07287a175a1a471a3717031) = box27686_18_gram1442_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x826186216175762121a761752173762132a0a2738273217332a021a7a27332a0a94061a5a65376536352a051503132a0a273527363725371a0514031327043a75073a07287a175a1a471a3717031 box27686_18_gram1442_run0_eq (box27686_18_gram1442_run32_eq)

private def box27686_18_gram1442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1442_run32 0 0 3 7 (70345649908121) false).map Grid.toRows)
private def box27686_18_gram1442_left : Option (Grid 12) := box27686_18_gram1442_leftRows.map Grid.ofRows
private theorem box27686_18_gram1442_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1442_run32 0 0 3 7 (70345649908121) false = box27686_18_gram1442_left := by decide +kernel

private def box27686_18_gram1442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1442_run32 0 0 3 7 (70345649908121) true).map Grid.toRows)
private def box27686_18_gram1442_right : Option (Grid 12) := box27686_18_gram1442_rightRows.map Grid.ofRows
private theorem box27686_18_gram1442_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1442_run32 0 0 3 7 (70345649908121) true = box27686_18_gram1442_right := by decide +kernel

private def box27686_18_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1442_left.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a073a382a37287329671826197318621762198a032a0a94086b921a798b661a5a2738273217380739143a67196718261a0519731503140318621762198a082a032a0a94043a721a787a390a380a3a273217380739143a072a371537143717031))).map Grid.toRows)
private def box27686_18_gram1443_run0 : Option (Grid 12) := box27686_18_gram1443_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1443_run0_eq : (box27686_18_gram1442_left.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a3a073a382a37287329671826197318621762198a032a0a94086b921a798b661a5a2738273217380739143a67196718261a0519731503140318621762198a082a032a0a94043a721a787a390a380a3a273217380739143a072a371537143717031)) = box27686_18_gram1443_run0 := by decide +kernel

private def box27686_18_gram1443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1443_run0.bind (run row27686Orientation.signs 22 0x409884a798b687a390a380a3a073a382a37287329671826197318621762198a032a0a94086b921a798b661a5))).map Grid.toRows)
private def box27686_18_gram1443_run32 : Option (Grid 12) := box27686_18_gram1443_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1443_run32_eq : (box27686_18_gram1443_run0.bind (run row27686Orientation.signs 22 0x409884a798b687a390a380a3a073a382a37287329671826197318621762198a032a0a94086b921a798b661a5)) = box27686_18_gram1443_run32 := by decide +kernel

private theorem box27686_18_gram1443_run : box27686_18_gram1442_left.bind (run row27686Orientation.signs 54 0x409884a798b687a390a380a3a073a382a37287329671826197318621762198a032a0a94086b921a798b661a5a2738273217380739143a67196718261a0519731503140318621762198a082a032a0a94043a721a787a390a380a3a273217380739143a072a371537143717031) = box27686_18_gram1443_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x409884a798b687a390a380a3a073a382a37287329671826197318621762198a032a0a94086b921a798b661a5a2738273217380739143a67196718261a0519731503140318621762198a082a032a0a94043a721a787a390a380a3a273217380739143a072a371537143717031 box27686_18_gram1443_run0_eq (box27686_18_gram1443_run32_eq)

def box27686_18_gram1443 : Tree 12 := .close 54 0x409884a798b687a390a380a3a073a382a37287329671826197318621762198a032a0a94086b921a798b661a5a2738273217380739143a67196718261a0519731503140318621762198a082a032a0a94043a721a787a390a380a3a273217380739143a072a371537143717031
private theorem box27686_18_gram1443_checked : box27686_18_gram1443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1442_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1443_run (by decide +kernel)

private def box27686_18_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1442_right.bind (run row27686Orientation.signs 27 0x81628132826186b996b898b6617582a3a2738273a372967186719731762198a032a0213032a787a380a3a2739143a072a37143717031))).map Grid.toRows)
private def box27686_18_gram1444_run0 : Option (Grid 12) := box27686_18_gram1444_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1444_run0_eq : (box27686_18_gram1442_right.bind (run row27686Orientation.signs 27 0x81628132826186b996b898b6617582a3a2738273a372967186719731762198a032a0213032a787a380a3a2739143a072a37143717031)) = box27686_18_gram1444_run0 := by decide +kernel

private theorem box27686_18_gram1444_run : box27686_18_gram1442_right.bind (run row27686Orientation.signs 27 0x81628132826186b996b898b6617582a3a2738273a372967186719731762198a032a0213032a787a380a3a2739143a072a37143717031) = box27686_18_gram1444_run0 :=
  box27686_18_gram1444_run0_eq

def box27686_18_gram1444 : Tree 12 := .close 27 0x81628132826186b996b898b6617582a3a2738273a372967186719731762198a032a0213032a787a380a3a2739143a072a37143717031
private theorem box27686_18_gram1444_checked : box27686_18_gram1444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1442_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1444_run (by decide +kernel)

def box27686_18_gram1442 : Tree 12 := .split 39 0x826186216175762121a761752173762132a0a2738273217332a021a7a27332a0a94061a5a65376536352a051503132a0a273527363725371a0514031327043a75073a07287a175a1a471a3717031 3 7 (70345649908121) box27686_18_gram1443 box27686_18_gram1444
private theorem box27686_18_gram1442_checked : box27686_18_gram1442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1438_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1442_run box27686_18_gram1442_left_eq box27686_18_gram1442_right_eq box27686_18_gram1443_checked box27686_18_gram1444_checked

def box27686_18_gram1438 : Tree 12 := .split 0 0x0 1 7 (-57813678873001) box27686_18_gram1439 box27686_18_gram1442
private theorem box27686_18_gram1438_checked : box27686_18_gram1438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1437_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1438_run box27686_18_gram1438_left_eq box27686_18_gram1438_right_eq box27686_18_gram1439_checked box27686_18_gram1442_checked

private def box27686_18_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1437_right.bind (run row27686Orientation.signs 5 0x637243a787a1a471a371))).map Grid.toRows)
private def box27686_18_gram1445_run0 : Option (Grid 12) := box27686_18_gram1445_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1445_run0_eq : (box27686_18_gram1437_right.bind (run row27686Orientation.signs 5 0x637243a787a1a471a371)) = box27686_18_gram1445_run0 := by decide +kernel

private theorem box27686_18_gram1445_run : box27686_18_gram1437_right.bind (run row27686Orientation.signs 5 0x637243a787a1a471a371) = box27686_18_gram1445_run0 :=
  box27686_18_gram1445_run0_eq

private def box27686_18_gram1445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1445_run0 0 0 1 7 (-57813678873001) false).map Grid.toRows)
private def box27686_18_gram1445_left : Option (Grid 12) := box27686_18_gram1445_leftRows.map Grid.ofRows
private theorem box27686_18_gram1445_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1445_run0 0 0 1 7 (-57813678873001) false = box27686_18_gram1445_left := by decide +kernel

private def box27686_18_gram1445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1445_run0 0 0 1 7 (-57813678873001) true).map Grid.toRows)
private def box27686_18_gram1445_right : Option (Grid 12) := box27686_18_gram1445_rightRows.map Grid.ofRows
private theorem box27686_18_gram1445_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1445_run0 0 0 1 7 (-57813678873001) true = box27686_18_gram1445_right := by decide +kernel

private def box27686_18_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1445_left.bind (run row27686Orientation.signs 32 0x61a5a671a6517621213061a5a67121a761a5a671762132a06175a2737621a94098409740213061a5a62132a0213021a761a580a3a273a653765370a26352a051503132a0a27352738073914363725371a05197314031327084a743a732a7a67587a3507376539143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1446_run0 : Option (Grid 12) := box27686_18_gram1446_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1446_run0_eq : (box27686_18_gram1445_left.bind (run row27686Orientation.signs 32 0x61a5a671a6517621213061a5a67121a761a5a671762132a06175a2737621a94098409740213061a5a62132a0213021a761a580a3a273a653765370a26352a051503132a0a27352738073914363725371a05197314031327084a743a732a7a67587a3507376539143a07275a1a471a37143717031)) = box27686_18_gram1446_run0 := by decide +kernel

private def box27686_18_gram1446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1446_run0.bind (run row27686Orientation.signs 26 0x61a5a671a6517621213061a5a67121a761a5a671762132a06175a2737621a94098409740213061a5a62132a0213021a761a580a3))).map Grid.toRows)
private def box27686_18_gram1446_run32 : Option (Grid 12) := box27686_18_gram1446_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1446_run32_eq : (box27686_18_gram1446_run0.bind (run row27686Orientation.signs 26 0x61a5a671a6517621213061a5a67121a761a5a671762132a06175a2737621a94098409740213061a5a62132a0213021a761a580a3)) = box27686_18_gram1446_run32 := by decide +kernel

private theorem box27686_18_gram1446_run : box27686_18_gram1445_left.bind (run row27686Orientation.signs 58 0x61a5a671a6517621213061a5a67121a761a5a671762132a06175a2737621a94098409740213061a5a62132a0213021a761a580a3a273a653765370a26352a051503132a0a27352738073914363725371a05197314031327084a743a732a7a67587a3507376539143a07275a1a471a37143717031) = box27686_18_gram1446_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x61a5a671a6517621213061a5a67121a761a5a671762132a06175a2737621a94098409740213061a5a62132a0213021a761a580a3a273a653765370a26352a051503132a0a27352738073914363725371a05197314031327084a743a732a7a67587a3507376539143a07275a1a471a37143717031 box27686_18_gram1446_run0_eq (box27686_18_gram1446_run32_eq)

private def box27686_18_gram1446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1446_run32 0 0 3 7 (70345649908121) false).map Grid.toRows)
private def box27686_18_gram1446_left : Option (Grid 12) := box27686_18_gram1446_leftRows.map Grid.ofRows
private theorem box27686_18_gram1446_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1446_run32 0 0 3 7 (70345649908121) false = box27686_18_gram1446_left := by decide +kernel

private def box27686_18_gram1446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1446_run32 0 0 3 7 (70345649908121) true).map Grid.toRows)
private def box27686_18_gram1446_right : Option (Grid 12) := box27686_18_gram1446_rightRows.map Grid.ofRows
private theorem box27686_18_gram1446_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1446_run32 0 0 3 7 (70345649908121) true = box27686_18_gram1446_right := by decide +kernel

private def box27686_18_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1446_left.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a2a382a3728732967182618621762132a098409740213086b921a798b661a590a3a273827380739143a671967182614031a6218621762132a0a94098409740213086b984a743a732a721a761a587a390a380a3a273827380739143a072a6719671a3714371703176213270))).map Grid.toRows)
private def box27686_18_gram1447_run0 : Option (Grid 12) := box27686_18_gram1447_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1447_run0_eq : (box27686_18_gram1446_left.bind (run row27686Orientation.signs 32 0x409884a798b687a390a380a2a382a3728732967182618621762132a098409740213086b921a798b661a590a3a273827380739143a671967182614031a6218621762132a0a94098409740213086b984a743a732a721a761a587a390a380a3a273827380739143a072a6719671a3714371703176213270)) = box27686_18_gram1447_run0 := by decide +kernel

private def box27686_18_gram1447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1447_run0.bind (run row27686Orientation.signs 27 0x409884a798b687a390a380a2a382a3728732967182618621762132a098409740213086b921a798b661a590a3a273827380739143a671))).map Grid.toRows)
private def box27686_18_gram1447_run32 : Option (Grid 12) := box27686_18_gram1447_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1447_run32_eq : (box27686_18_gram1447_run0.bind (run row27686Orientation.signs 27 0x409884a798b687a390a380a2a382a3728732967182618621762132a098409740213086b921a798b661a590a3a273827380739143a671)) = box27686_18_gram1447_run32 := by decide +kernel

private theorem box27686_18_gram1447_run : box27686_18_gram1446_left.bind (run row27686Orientation.signs 59 0x409884a798b687a390a380a2a382a3728732967182618621762132a098409740213086b921a798b661a590a3a273827380739143a671967182614031a6218621762132a0a94098409740213086b984a743a732a721a761a587a390a380a3a273827380739143a072a6719671a3714371703176213270) = box27686_18_gram1447_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x409884a798b687a390a380a2a382a3728732967182618621762132a098409740213086b921a798b661a590a3a273827380739143a671967182614031a6218621762132a0a94098409740213086b984a743a732a721a761a587a390a380a3a273827380739143a072a6719671a3714371703176213270 box27686_18_gram1447_run0_eq (box27686_18_gram1447_run32_eq)

def box27686_18_gram1447 : Tree 12 := .close 59 0x409884a798b687a390a380a2a382a3728732967182618621762132a098409740213086b921a798b661a590a3a273827380739143a671967182614031a6218621762132a0a94098409740213086b984a743a732a721a761a587a390a380a3a273827380739143a072a6719671a3714371703176213270
private theorem box27686_18_gram1447_checked : box27686_18_gram1447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1446_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1447_run (by decide +kernel)

private def box27686_18_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1446_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a38073a382a372873296718261403186217621213086b921a798b661a587a3a27382739143a6719671a6218621762132a098409740213086b943a732a7a2738273807391439043a0729671a371437170313270))).map Grid.toRows)
private def box27686_18_gram1448_run0 : Option (Grid 12) := box27686_18_gram1448_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1448_run0_eq : (box27686_18_gram1446_right.bind (run row27686Orientation.signs 32 0x409884a798b687a390a38073a382a372873296718261403186217621213086b921a798b661a587a3a27382739143a6719671a6218621762132a098409740213086b943a732a7a2738273807391439043a0729671a371437170313270)) = box27686_18_gram1448_run0 := by decide +kernel

private def box27686_18_gram1448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1448_run0.bind (run row27686Orientation.signs 14 0x409884a798b687a390a38073a382a372873296718261403186217621))).map Grid.toRows)
private def box27686_18_gram1448_run32 : Option (Grid 12) := box27686_18_gram1448_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1448_run32_eq : (box27686_18_gram1448_run0.bind (run row27686Orientation.signs 14 0x409884a798b687a390a38073a382a372873296718261403186217621)) = box27686_18_gram1448_run32 := by decide +kernel

private theorem box27686_18_gram1448_run : box27686_18_gram1446_right.bind (run row27686Orientation.signs 46 0x409884a798b687a390a38073a382a372873296718261403186217621213086b921a798b661a587a3a27382739143a6719671a6218621762132a098409740213086b943a732a7a2738273807391439043a0729671a371437170313270) = box27686_18_gram1448_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409884a798b687a390a38073a382a372873296718261403186217621213086b921a798b661a587a3a27382739143a6719671a6218621762132a098409740213086b943a732a7a2738273807391439043a0729671a371437170313270 box27686_18_gram1448_run0_eq (box27686_18_gram1448_run32_eq)

def box27686_18_gram1448 : Tree 12 := .close 46 0x409884a798b687a390a38073a382a372873296718261403186217621213086b921a798b661a587a3a27382739143a6719671a6218621762132a098409740213086b943a732a7a2738273807391439043a0729671a371437170313270
private theorem box27686_18_gram1448_checked : box27686_18_gram1448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1446_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1448_run (by decide +kernel)

def box27686_18_gram1446 : Tree 12 := .split 58 0x61a5a671a6517621213061a5a67121a761a5a671762132a06175a2737621a94098409740213061a5a62132a0213021a761a580a3a273a653765370a26352a051503132a0a27352738073914363725371a05197314031327084a743a732a7a67587a3507376539143a07275a1a471a37143717031 3 7 (70345649908121) box27686_18_gram1447 box27686_18_gram1448
private theorem box27686_18_gram1446_checked : box27686_18_gram1446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1445_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1446_run box27686_18_gram1446_left_eq box27686_18_gram1446_right_eq box27686_18_gram1447_checked box27686_18_gram1448_checked

private def box27686_18_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1445_right.bind (run row27686Orientation.signs 29 0x10a3a073a372a072a32170212130321032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a2732173a073a072a3717031))).map Grid.toRows)
private def box27686_18_gram1449_run0 : Option (Grid 12) := box27686_18_gram1449_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1449_run0_eq : (box27686_18_gram1445_right.bind (run row27686Orientation.signs 29 0x10a3a073a372a072a32170212130321032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a2732173a073a072a3717031)) = box27686_18_gram1449_run0 := by decide +kernel

private theorem box27686_18_gram1449_run : box27686_18_gram1445_right.bind (run row27686Orientation.signs 29 0x10a3a073a372a072a32170212130321032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a2732173a073a072a3717031) = box27686_18_gram1449_run0 :=
  box27686_18_gram1449_run0_eq

def box27686_18_gram1449 : Tree 12 := .close 29 0x10a3a073a372a072a32170212130321032a721a7a273a372a3212130321021a7a273a37232a02130321032a721a7a2732173a073a072a3717031
private theorem box27686_18_gram1449_checked : box27686_18_gram1449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1445_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1449_run (by decide +kernel)

def box27686_18_gram1445 : Tree 12 := .split 5 0x637243a787a1a471a371 1 7 (-57813678873001) box27686_18_gram1446 box27686_18_gram1449
private theorem box27686_18_gram1445_checked : box27686_18_gram1445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1437_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1445_run box27686_18_gram1445_left_eq box27686_18_gram1445_right_eq box27686_18_gram1446_checked box27686_18_gram1449_checked

def box27686_18_gram1437 : Tree 12 := .split 3 0x327092307031 1 10 (149803737569230) box27686_18_gram1438 box27686_18_gram1445
private theorem box27686_18_gram1437_checked : box27686_18_gram1437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1436_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1437_run box27686_18_gram1437_left_eq box27686_18_gram1437_right_eq box27686_18_gram1438_checked box27686_18_gram1445_checked

private def box27686_18_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1436_right.bind (run row27686Orientation.signs 2 0xa3717031))).map Grid.toRows)
private def box27686_18_gram1450_run0 : Option (Grid 12) := box27686_18_gram1450_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1450_run0_eq : (box27686_18_gram1436_right.bind (run row27686Orientation.signs 2 0xa3717031)) = box27686_18_gram1450_run0 := by decide +kernel

private theorem box27686_18_gram1450_run : box27686_18_gram1436_right.bind (run row27686Orientation.signs 2 0xa3717031) = box27686_18_gram1450_run0 :=
  box27686_18_gram1450_run0_eq

private def box27686_18_gram1450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1450_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1450_left : Option (Grid 12) := box27686_18_gram1450_leftRows.map Grid.ofRows
private theorem box27686_18_gram1450_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1450_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1450_left := by decide +kernel

private def box27686_18_gram1450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1450_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1450_right : Option (Grid 12) := box27686_18_gram1450_rightRows.map Grid.ofRows
private theorem box27686_18_gram1450_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1450_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1450_right := by decide +kernel

private def box27686_18_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1450_left.bind (run row27686Orientation.signs 5 0x507343a775a182a1a471))).map Grid.toRows)
private def box27686_18_gram1451_run0 : Option (Grid 12) := box27686_18_gram1451_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1451_run0_eq : (box27686_18_gram1450_left.bind (run row27686Orientation.signs 5 0x507343a775a182a1a471)) = box27686_18_gram1451_run0 := by decide +kernel

private theorem box27686_18_gram1451_run : box27686_18_gram1450_left.bind (run row27686Orientation.signs 5 0x507343a775a182a1a471) = box27686_18_gram1451_run0 :=
  box27686_18_gram1451_run0_eq

private def box27686_18_gram1451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1451_run0 0 0 1 7 (-57813678873001) false).map Grid.toRows)
private def box27686_18_gram1451_left : Option (Grid 12) := box27686_18_gram1451_leftRows.map Grid.ofRows
private theorem box27686_18_gram1451_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1451_run0 0 0 1 7 (-57813678873001) false = box27686_18_gram1451_left := by decide +kernel

private def box27686_18_gram1451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1451_run0 0 0 1 7 (-57813678873001) true).map Grid.toRows)
private def box27686_18_gram1451_right : Option (Grid 12) := box27686_18_gram1451_rightRows.map Grid.ofRows
private theorem box27686_18_gram1451_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1451_run0 0 0 1 7 (-57813678873001) true = box27686_18_gram1451_right := by decide +kernel

private def box27686_18_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1451_left.bind (run row27686Orientation.signs 16 0x98408073a051705197315031403184a743a732a787a375a1a471a37153717031))).map Grid.toRows)
private def box27686_18_gram1452_run0 : Option (Grid 12) := box27686_18_gram1452_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1452_run0_eq : (box27686_18_gram1451_left.bind (run row27686Orientation.signs 16 0x98408073a051705197315031403184a743a732a787a375a1a471a37153717031)) = box27686_18_gram1452_run0 := by decide +kernel

private theorem box27686_18_gram1452_run : box27686_18_gram1451_left.bind (run row27686Orientation.signs 16 0x98408073a051705197315031403184a743a732a787a375a1a471a37153717031) = box27686_18_gram1452_run0 :=
  box27686_18_gram1452_run0_eq

private def box27686_18_gram1452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1452_run0 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram1452_left : Option (Grid 12) := box27686_18_gram1452_leftRows.map Grid.ofRows
private theorem box27686_18_gram1452_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1452_run0 0 0 3 7 (82254508546925) false = box27686_18_gram1452_left := by decide +kernel

private def box27686_18_gram1452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1452_run0 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram1452_right : Option (Grid 12) := box27686_18_gram1452_rightRows.map Grid.ofRows
private theorem box27686_18_gram1452_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1452_run0 0 0 3 7 (82254508546925) true = box27686_18_gram1452_right := by decide +kernel

private def box27686_18_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1452_left.bind (run row27686Orientation.signs 32 0x60828072607287a176816081826186b996b898b6967561758193984395718621762184a09740213061a5819382738073a6537653914390436352a051503140313270984084a743a732a787a380a38493527390436372a072a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram1453_run0 : Option (Grid 12) := box27686_18_gram1453_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1453_run0_eq : (box27686_18_gram1452_left.bind (run row27686Orientation.signs 32 0x60828072607287a176816081826186b996b898b6967561758193984395718621762184a09740213061a5819382738073a6537653914390436352a051503140313270984084a743a732a787a380a38493527390436372a072a3715371437170313270)) = box27686_18_gram1453_run0 := by decide +kernel

private def box27686_18_gram1453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1453_run0.bind (run row27686Orientation.signs 17 0x60828072607287a176816081826186b996b898b69675617581939843957186217621))).map Grid.toRows)
private def box27686_18_gram1453_run32 : Option (Grid 12) := box27686_18_gram1453_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1453_run32_eq : (box27686_18_gram1453_run0.bind (run row27686Orientation.signs 17 0x60828072607287a176816081826186b996b898b69675617581939843957186217621)) = box27686_18_gram1453_run32 := by decide +kernel

private theorem box27686_18_gram1453_run : box27686_18_gram1452_left.bind (run row27686Orientation.signs 49 0x60828072607287a176816081826186b996b898b6967561758193984395718621762184a09740213061a5819382738073a6537653914390436352a051503140313270984084a743a732a787a380a38493527390436372a072a3715371437170313270) = box27686_18_gram1453_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x60828072607287a176816081826186b996b898b6967561758193984395718621762184a09740213061a5819382738073a6537653914390436352a051503140313270984084a743a732a787a380a38493527390436372a072a3715371437170313270 box27686_18_gram1453_run0_eq (box27686_18_gram1453_run32_eq)

def box27686_18_gram1453 : Tree 12 := .close 49 0x60828072607287a176816081826186b996b898b6967561758193984395718621762184a09740213061a5819382738073a6537653914390436352a051503140313270984084a743a732a787a380a38493527390436372a072a3715371437170313270
private theorem box27686_18_gram1453_checked : box27686_18_gram1453.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1452_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1453_run (by decide +kernel)

private def box27686_18_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1452_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561758193984395718621762198a084a0a9409740213061a5819382738073a653765391439043635240313270984084a743a732a787a380a352736372a371537170313270))).map Grid.toRows)
private def box27686_18_gram1454_run0 : Option (Grid 12) := box27686_18_gram1454_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1454_run0_eq : (box27686_18_gram1452_right.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561758193984395718621762198a084a0a9409740213061a5819382738073a653765391439043635240313270984084a743a732a787a380a352736372a371537170313270)) = box27686_18_gram1454_run0 := by decide +kernel

private def box27686_18_gram1454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1454_run0.bind (run row27686Orientation.signs 7 0x862186b996b898b6967561758193))).map Grid.toRows)
private def box27686_18_gram1454_run32 : Option (Grid 12) := box27686_18_gram1454_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1454_run32_eq : (box27686_18_gram1454_run0.bind (run row27686Orientation.signs 7 0x862186b996b898b6967561758193)) = box27686_18_gram1454_run32 := by decide +kernel

private theorem box27686_18_gram1454_run : box27686_18_gram1452_right.bind (run row27686Orientation.signs 39 0x862186b996b898b6967561758193984395718621762198a084a0a9409740213061a5819382738073a653765391439043635240313270984084a743a732a787a380a352736372a371537170313270) = box27686_18_gram1454_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x862186b996b898b6967561758193984395718621762198a084a0a9409740213061a5819382738073a653765391439043635240313270984084a743a732a787a380a352736372a371537170313270 box27686_18_gram1454_run0_eq (box27686_18_gram1454_run32_eq)

def box27686_18_gram1454 : Tree 12 := .close 39 0x862186b996b898b6967561758193984395718621762198a084a0a9409740213061a5819382738073a653765391439043635240313270984084a743a732a787a380a352736372a371537170313270
private theorem box27686_18_gram1454_checked : box27686_18_gram1454.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1452_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1454_run (by decide +kernel)

def box27686_18_gram1452 : Tree 12 := .split 16 0x98408073a051705197315031403184a743a732a787a375a1a471a37153717031 3 7 (82254508546925) box27686_18_gram1453 box27686_18_gram1454
private theorem box27686_18_gram1452_checked : box27686_18_gram1452.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1451_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1452_run box27686_18_gram1452_left_eq box27686_18_gram1452_right_eq box27686_18_gram1453_checked box27686_18_gram1454_checked

private def box27686_18_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1451_right.bind (run row27686Orientation.signs 32 0x61a5a67161a58273a67182618621762132a021306175a273762198a032a061a5a27382738073765370a26352a62132a0a94063726152a05150319740213021a7a27352737653637253714031327032a787a39143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1455_run0 : Option (Grid 12) := box27686_18_gram1455_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1455_run0_eq : (box27686_18_gram1451_right.bind (run row27686Orientation.signs 32 0x61a5a67161a58273a67182618621762132a021306175a273762198a032a061a5a27382738073765370a26352a62132a0a94063726152a05150319740213021a7a27352737653637253714031327032a787a39143a07275a1a471a37143717031)) = box27686_18_gram1455_run0 := by decide +kernel

private def box27686_18_gram1455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1455_run0.bind (run row27686Orientation.signs 16 0x61a5a67161a58273a67182618621762132a021306175a273762198a032a061a5))).map Grid.toRows)
private def box27686_18_gram1455_run32 : Option (Grid 12) := box27686_18_gram1455_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1455_run32_eq : (box27686_18_gram1455_run0.bind (run row27686Orientation.signs 16 0x61a5a67161a58273a67182618621762132a021306175a273762198a032a061a5)) = box27686_18_gram1455_run32 := by decide +kernel

private theorem box27686_18_gram1455_run : box27686_18_gram1451_right.bind (run row27686Orientation.signs 48 0x61a5a67161a58273a67182618621762132a021306175a273762198a032a061a5a27382738073765370a26352a62132a0a94063726152a05150319740213021a7a27352737653637253714031327032a787a39143a07275a1a471a37143717031) = box27686_18_gram1455_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x61a5a67161a58273a67182618621762132a021306175a273762198a032a061a5a27382738073765370a26352a62132a0a94063726152a05150319740213021a7a27352737653637253714031327032a787a39143a07275a1a471a37143717031 box27686_18_gram1455_run0_eq (box27686_18_gram1455_run32_eq)

private def box27686_18_gram1455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1455_run32 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram1455_left : Option (Grid 12) := box27686_18_gram1455_leftRows.map Grid.ofRows
private theorem box27686_18_gram1455_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1455_run32 0 0 3 7 (82254508546925) false = box27686_18_gram1455_left := by decide +kernel

private def box27686_18_gram1455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1455_run32 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram1455_right : Option (Grid 12) := box27686_18_gram1455_rightRows.map Grid.ofRows
private theorem box27686_18_gram1455_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1455_run32 0 0 3 7 (82254508546925) true = box27686_18_gram1455_right := by decide +kernel

private def box27686_18_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1455_left.bind (run row27686Orientation.signs 16 0x96b898b6967186719731762198a0213032a787a380a39143a072a37143717031))).map Grid.toRows)
private def box27686_18_gram1456_run0 : Option (Grid 12) := box27686_18_gram1456_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1456_run0_eq : (box27686_18_gram1455_left.bind (run row27686Orientation.signs 16 0x96b898b6967186719731762198a0213032a787a380a39143a072a37143717031)) = box27686_18_gram1456_run0 := by decide +kernel

private theorem box27686_18_gram1456_run : box27686_18_gram1455_left.bind (run row27686Orientation.signs 16 0x96b898b6967186719731762198a0213032a787a380a39143a072a37143717031) = box27686_18_gram1456_run0 :=
  box27686_18_gram1456_run0_eq

def box27686_18_gram1456 : Tree 12 := .close 16 0x96b898b6967186719731762198a0213032a787a380a39143a072a37143717031
private theorem box27686_18_gram1456_checked : box27686_18_gram1456.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1455_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1456_run (by decide +kernel)

private def box27686_18_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1455_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a38673a073a372703296716371a2718761973140317621632198a032a097402130321086b943a732a721a798b661a587a380a3a2739143a372a072a6719671a3714371973170318621))).map Grid.toRows)
private def box27686_18_gram1457_run0 : Option (Grid 12) := box27686_18_gram1457_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1457_run0_eq : (box27686_18_gram1455_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a38673a073a372703296716371a2718761973140317621632198a032a097402130321086b943a732a721a798b661a587a380a3a2739143a372a072a6719671a3714371973170318621)) = box27686_18_gram1457_run0 := by decide +kernel

private def box27686_18_gram1457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1457_run0.bind (run row27686Orientation.signs 9 0x409884a798b687a380a38673a073a3727032))).map Grid.toRows)
private def box27686_18_gram1457_run32 : Option (Grid 12) := box27686_18_gram1457_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1457_run32_eq : (box27686_18_gram1457_run0.bind (run row27686Orientation.signs 9 0x409884a798b687a380a38673a073a3727032)) = box27686_18_gram1457_run32 := by decide +kernel

private theorem box27686_18_gram1457_run : box27686_18_gram1455_right.bind (run row27686Orientation.signs 41 0x409884a798b687a380a38673a073a372703296716371a2718761973140317621632198a032a097402130321086b943a732a721a798b661a587a380a3a2739143a372a072a6719671a3714371973170318621) = box27686_18_gram1457_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x409884a798b687a380a38673a073a372703296716371a2718761973140317621632198a032a097402130321086b943a732a721a798b661a587a380a3a2739143a372a072a6719671a3714371973170318621 box27686_18_gram1457_run0_eq (box27686_18_gram1457_run32_eq)

def box27686_18_gram1457 : Tree 12 := .close 41 0x409884a798b687a380a38673a073a372703296716371a2718761973140317621632198a032a097402130321086b943a732a721a798b661a587a380a3a2739143a372a072a6719671a3714371973170318621
private theorem box27686_18_gram1457_checked : box27686_18_gram1457.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1455_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1457_run (by decide +kernel)

def box27686_18_gram1455 : Tree 12 := .split 48 0x61a5a67161a58273a67182618621762132a021306175a273762198a032a061a5a27382738073765370a26352a62132a0a94063726152a05150319740213021a7a27352737653637253714031327032a787a39143a07275a1a471a37143717031 3 7 (82254508546925) box27686_18_gram1456 box27686_18_gram1457
private theorem box27686_18_gram1455_checked : box27686_18_gram1455.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1451_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1455_run box27686_18_gram1455_left_eq box27686_18_gram1455_right_eq box27686_18_gram1456_checked box27686_18_gram1457_checked

def box27686_18_gram1451 : Tree 12 := .split 5 0x507343a775a182a1a471 1 7 (-57813678873001) box27686_18_gram1452 box27686_18_gram1455
private theorem box27686_18_gram1451_checked : box27686_18_gram1451.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1450_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1451_run box27686_18_gram1451_left_eq box27686_18_gram1451_right_eq box27686_18_gram1452_checked box27686_18_gram1455_checked

private def box27686_18_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1450_right.bind (run row27686Orientation.signs 15 0x327070a22130a2733270a0515031537132a761a5a675507387a175a1a371))).map Grid.toRows)
private def box27686_18_gram1458_run0 : Option (Grid 12) := box27686_18_gram1458_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1458_run0_eq : (box27686_18_gram1450_right.bind (run row27686Orientation.signs 15 0x327070a22130a2733270a0515031537132a761a5a675507387a175a1a371)) = box27686_18_gram1458_run0 := by decide +kernel

private theorem box27686_18_gram1458_run : box27686_18_gram1450_right.bind (run row27686Orientation.signs 15 0x327070a22130a2733270a0515031537132a761a5a675507387a175a1a371) = box27686_18_gram1458_run0 :=
  box27686_18_gram1458_run0_eq

private def box27686_18_gram1458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1458_run0 0 0 1 7 (-57813678873001) false).map Grid.toRows)
private def box27686_18_gram1458_left : Option (Grid 12) := box27686_18_gram1458_leftRows.map Grid.ofRows
private theorem box27686_18_gram1458_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1458_run0 0 0 1 7 (-57813678873001) false = box27686_18_gram1458_left := by decide +kernel

private def box27686_18_gram1458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1458_run0 0 0 1 7 (-57813678873001) true).map Grid.toRows)
private def box27686_18_gram1458_right : Option (Grid 12) := box27686_18_gram1458_rightRows.map Grid.ofRows
private theorem box27686_18_gram1458_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1458_run0 0 0 1 7 (-57813678873001) true = box27686_18_gram1458_right := by decide +kernel

private def box27686_18_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1458_left.bind (run row27686Orientation.signs 32 0x436563946493643163b996b8b39898b661a56375a67196716471862176219840974086b998b661a52174807370a2a67196714271a62186217621213086b961a59675a2738273a67195717621327098409740213032a761a52174807370a24271a351a0515031a62132702130632061a52174a2739543914370a29571547153714271a05170519731423150314031a6213270213084a743a742a732a7a675a273914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_18_gram1459_run0 : Option (Grid 12) := box27686_18_gram1459_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1459_run0_eq : (box27686_18_gram1458_left.bind (run row27686Orientation.signs 32 0x436563946493643163b996b8b39898b661a56375a67196716471862176219840974086b998b661a52174807370a2a67196714271a62186217621213086b961a59675a2738273a67195717621327098409740213032a761a52174807370a24271a351a0515031a62132702130632061a52174a2739543914370a29571547153714271a05170519731423150314031a6213270213084a743a742a732a7a675a273914375a1a471a371537143717031)) = box27686_18_gram1459_run0 := by decide +kernel

private def box27686_18_gram1459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1459_run0.bind (run row27686Orientation.signs 32 0x436563946493643163b996b8b39898b661a56375a67196716471862176219840974086b998b661a52174807370a2a67196714271a62186217621213086b961a59675a2738273a67195717621327098409740213032a761a52174807370a24271a351a0515031a621327021306320))).map Grid.toRows)
private def box27686_18_gram1459_run32 : Option (Grid 12) := box27686_18_gram1459_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1459_run32_eq : (box27686_18_gram1459_run0.bind (run row27686Orientation.signs 32 0x436563946493643163b996b8b39898b661a56375a67196716471862176219840974086b998b661a52174807370a2a67196714271a62186217621213086b961a59675a2738273a67195717621327098409740213032a761a52174807370a24271a351a0515031a621327021306320)) = box27686_18_gram1459_run32 := by decide +kernel

private def box27686_18_gram1459_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1459_run32.bind (run row27686Orientation.signs 23 0x436563946493643163b996b8b39898b661a56375a67196716471862176219840974086b998b661a52174807370a2))).map Grid.toRows)
private def box27686_18_gram1459_run64 : Option (Grid 12) := box27686_18_gram1459_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1459_run64_eq : (box27686_18_gram1459_run32.bind (run row27686Orientation.signs 23 0x436563946493643163b996b8b39898b661a56375a67196716471862176219840974086b998b661a52174807370a2)) = box27686_18_gram1459_run64 := by decide +kernel

private theorem box27686_18_gram1459_run : box27686_18_gram1458_left.bind (run row27686Orientation.signs 87 0x436563946493643163b996b8b39898b661a56375a67196716471862176219840974086b998b661a52174807370a2a67196714271a62186217621213086b961a59675a2738273a67195717621327098409740213032a761a52174807370a24271a351a0515031a62132702130632061a52174a2739543914370a29571547153714271a05170519731423150314031a6213270213084a743a742a732a7a675a273914375a1a471a371537143717031) = box27686_18_gram1459_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x436563946493643163b996b8b39898b661a56375a67196716471862176219840974086b998b661a52174807370a2a67196714271a62186217621213086b961a59675a2738273a67195717621327098409740213032a761a52174807370a24271a351a0515031a62132702130632061a52174a2739543914370a29571547153714271a05170519731423150314031a6213270213084a743a742a732a7a675a273914375a1a471a371537143717031 box27686_18_gram1459_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x436563946493643163b996b8b39898b661a56375a67196716471862176219840974086b998b661a52174807370a2a67196714271a62186217621213086b961a59675a2738273a67195717621327098409740213032a761a52174807370a24271a351a0515031a621327021306320 box27686_18_gram1459_run32_eq (box27686_18_gram1459_run64_eq))

def box27686_18_gram1459 : Tree 12 := .close 87 0x436563946493643163b996b8b39898b661a56375a67196716471862176219840974086b998b661a52174807370a2a67196714271a62186217621213086b961a59675a2738273a67195717621327098409740213032a761a52174807370a24271a351a0515031a62132702130632061a52174a2739543914370a29571547153714271a05170519731423150314031a6213270213084a743a742a732a7a675a273914375a1a471a371537143717031
private theorem box27686_18_gram1459_checked : box27686_18_gram1459.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1458_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1459_run (by decide +kernel)

private def box27686_18_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1458_right.bind (run row27686Orientation.signs 10 0x321021a7a27332712130321032a721a7a273a371))).map Grid.toRows)
private def box27686_18_gram1460_run0 : Option (Grid 12) := box27686_18_gram1460_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1460_run0_eq : (box27686_18_gram1458_right.bind (run row27686Orientation.signs 10 0x321021a7a27332712130321032a721a7a273a371)) = box27686_18_gram1460_run0 := by decide +kernel

private theorem box27686_18_gram1460_run : box27686_18_gram1458_right.bind (run row27686Orientation.signs 10 0x321021a7a27332712130321032a721a7a273a371) = box27686_18_gram1460_run0 :=
  box27686_18_gram1460_run0_eq

def box27686_18_gram1460 : Tree 12 := .close 10 0x321021a7a27332712130321032a721a7a273a371
private theorem box27686_18_gram1460_checked : box27686_18_gram1460.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1458_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1460_run (by decide +kernel)

def box27686_18_gram1458 : Tree 12 := .split 15 0x327070a22130a2733270a0515031537132a761a5a675507387a175a1a371 1 7 (-57813678873001) box27686_18_gram1459 box27686_18_gram1460
private theorem box27686_18_gram1458_checked : box27686_18_gram1458.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1450_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1458_run box27686_18_gram1458_left_eq box27686_18_gram1458_right_eq box27686_18_gram1459_checked box27686_18_gram1460_checked

def box27686_18_gram1450 : Tree 12 := .split 2 0xa3717031 1 10 (149803737569230) box27686_18_gram1451 box27686_18_gram1458
private theorem box27686_18_gram1450_checked : box27686_18_gram1450.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1436_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1450_run box27686_18_gram1450_left_eq box27686_18_gram1450_right_eq box27686_18_gram1451_checked box27686_18_gram1458_checked

def box27686_18_gram1436 : Tree 12 := .split 0 0x0 3 7 (76300079227523) box27686_18_gram1437 box27686_18_gram1450
theorem box27686_18_gram1436_checked : box27686_18_gram1436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1408_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1436_run box27686_18_gram1436_left_eq box27686_18_gram1436_right_eq box27686_18_gram1437_checked box27686_18_gram1450_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
