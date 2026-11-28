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
private def box27686_18_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1461_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_18_gram1462_run0 : Option (Grid 12) := box27686_18_gram1462_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1462_run0_eq : (box27686_18_gram1461_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_18_gram1462_run0 := by decide +kernel

private theorem box27686_18_gram1462_run : box27686_18_gram1461_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_18_gram1462_run0 :=
  box27686_18_gram1462_run0_eq

private def box27686_18_gram1462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1462_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram1462_left : Option (Grid 12) := box27686_18_gram1462_leftRows.map Grid.ofRows
private theorem box27686_18_gram1462_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1462_run0 0 0 3 7 (76300079227523) false = box27686_18_gram1462_left := by decide +kernel

private def box27686_18_gram1462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1462_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram1462_right : Option (Grid 12) := box27686_18_gram1462_rightRows.map Grid.ofRows
private theorem box27686_18_gram1462_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1462_run0 0 0 3 7 (76300079227523) true = box27686_18_gram1462_right := by decide +kernel

private def box27686_18_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1462_left.bind (run row27686Orientation.signs 6 0x2130321043a72173a3713270))).map Grid.toRows)
private def box27686_18_gram1463_run0 : Option (Grid 12) := box27686_18_gram1463_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1463_run0_eq : (box27686_18_gram1462_left.bind (run row27686Orientation.signs 6 0x2130321043a72173a3713270)) = box27686_18_gram1463_run0 := by decide +kernel

private theorem box27686_18_gram1463_run : box27686_18_gram1462_left.bind (run row27686Orientation.signs 6 0x2130321043a72173a3713270) = box27686_18_gram1463_run0 :=
  box27686_18_gram1463_run0_eq

private def box27686_18_gram1463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1463_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram1463_left : Option (Grid 12) := box27686_18_gram1463_leftRows.map Grid.ofRows
private theorem box27686_18_gram1463_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1463_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram1463_left := by decide +kernel

private def box27686_18_gram1463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1463_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram1463_right : Option (Grid 12) := box27686_18_gram1463_rightRows.map Grid.ofRows
private theorem box27686_18_gram1463_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1463_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram1463_right := by decide +kernel

private def box27686_18_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1463_left.bind (run row27686Orientation.signs 11 0x632021735371403132709143a072607275a143717031))).map Grid.toRows)
private def box27686_18_gram1464_run0 : Option (Grid 12) := box27686_18_gram1464_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1464_run0_eq : (box27686_18_gram1463_left.bind (run row27686Orientation.signs 11 0x632021735371403132709143a072607275a143717031)) = box27686_18_gram1464_run0 := by decide +kernel

private theorem box27686_18_gram1464_run : box27686_18_gram1463_left.bind (run row27686Orientation.signs 11 0x632021735371403132709143a072607275a143717031) = box27686_18_gram1464_run0 :=
  box27686_18_gram1464_run0_eq

private def box27686_18_gram1464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1464_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1464_left : Option (Grid 12) := box27686_18_gram1464_leftRows.map Grid.ofRows
private theorem box27686_18_gram1464_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1464_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1464_left := by decide +kernel

private def box27686_18_gram1464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1464_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1464_right : Option (Grid 12) := box27686_18_gram1464_rightRows.map Grid.ofRows
private theorem box27686_18_gram1464_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1464_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1464_right := by decide +kernel

private def box27686_18_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1464_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69671867186b996b8617596718671762198406175762184a061a5817380737653635287a1a62161a5a27352732173a621327061a5a273217370515031a621327061a57051534197315031a62161a5a6539143635254715371403184a743a787a3a2735273a073507375a1a471a371))).map Grid.toRows)
private def box27686_18_gram1465_run0 : Option (Grid 12) := box27686_18_gram1465_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1465_run0_eq : (box27686_18_gram1464_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b69671867186b996b8617596718671762198406175762184a061a5817380737653635287a1a62161a5a27352732173a621327061a5a273217370515031a621327061a57051534197315031a62161a5a6539143635254715371403184a743a787a3a2735273a073507375a1a471a371)) = box27686_18_gram1465_run0 := by decide +kernel

private def box27686_18_gram1465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1465_run0.bind (run row27686Orientation.signs 29 0x70627681608186b996b898b69671867186b996b8617596718671762198406175762184a061a5817380737653635287a1a62161a5a27352732173))).map Grid.toRows)
private def box27686_18_gram1465_run32 : Option (Grid 12) := box27686_18_gram1465_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1465_run32_eq : (box27686_18_gram1465_run0.bind (run row27686Orientation.signs 29 0x70627681608186b996b898b69671867186b996b8617596718671762198406175762184a061a5817380737653635287a1a62161a5a27352732173)) = box27686_18_gram1465_run32 := by decide +kernel

private theorem box27686_18_gram1465_run : box27686_18_gram1464_left.bind (run row27686Orientation.signs 61 0x70627681608186b996b898b69671867186b996b8617596718671762198406175762184a061a5817380737653635287a1a62161a5a27352732173a621327061a5a273217370515031a621327061a57051534197315031a62161a5a6539143635254715371403184a743a787a3a2735273a073507375a1a471a371) = box27686_18_gram1465_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x70627681608186b996b898b69671867186b996b8617596718671762198406175762184a061a5817380737653635287a1a62161a5a27352732173a621327061a5a273217370515031a621327061a57051534197315031a62161a5a6539143635254715371403184a743a787a3a2735273a073507375a1a471a371 box27686_18_gram1465_run0_eq (box27686_18_gram1465_run32_eq)

def box27686_18_gram1465 : Tree 12 := .close 61 0x70627681608186b996b898b69671867186b996b8617596718671762198406175762184a061a5817380737653635287a1a62161a5a27352732173a621327061a5a273217370515031a621327061a57051534197315031a62161a5a6539143635254715371403184a743a787a3a2735273a073507375a1a471a371
private theorem box27686_18_gram1465_checked : box27686_18_gram1465.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1464_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1465_run (by decide +kernel)

private def box27686_18_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1464_right.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b898b6617582a3a273a382967182618621762132a086b996b898b62173967182618621617582a3a27382618621762198a032a0a94097406175a27381732173807387a1a05170515031762132a061a5a273827381732173a0739753a653765395436352547153717051954132a087a3a2735273a073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram1466_run0 : Option (Grid 12) := box27686_18_gram1466_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1466_run0_eq : (box27686_18_gram1464_right.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b898b6617582a3a273a382967182618621762132a086b996b898b62173967182618621617582a3a27382618621762198a032a0a94097406175a27381732173807387a1a05170515031762132a061a5a273827381732173a0739753a653765395436352547153717051954132a087a3a2735273a073507387a175a154a1a471a371)) = box27686_18_gram1466_run0 := by decide +kernel

private def box27686_18_gram1466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1466_run0.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b898b6617582a3a273a382967182618621762132a086b996b898b62173967182618621617582a3a27382618621762198a032a0a94097406175a273817321738073))).map Grid.toRows)
private def box27686_18_gram1466_run32 : Option (Grid 12) := box27686_18_gram1466_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1466_run32_eq : (box27686_18_gram1466_run0.bind (run row27686Orientation.signs 32 0x81628132826132a086b996b898b6617582a3a273a382967182618621762132a086b996b898b62173967182618621617582a3a27382618621762198a032a0a94097406175a273817321738073)) = box27686_18_gram1466_run32 := by decide +kernel

private def box27686_18_gram1466_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1466_run32.bind (run row27686Orientation.signs 6 0x81628132826132a086b996b8))).map Grid.toRows)
private def box27686_18_gram1466_run64 : Option (Grid 12) := box27686_18_gram1466_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1466_run64_eq : (box27686_18_gram1466_run32.bind (run row27686Orientation.signs 6 0x81628132826132a086b996b8)) = box27686_18_gram1466_run64 := by decide +kernel

private theorem box27686_18_gram1466_run : box27686_18_gram1464_right.bind (run row27686Orientation.signs 70 0x81628132826132a086b996b898b6617582a3a273a382967182618621762132a086b996b898b62173967182618621617582a3a27382618621762198a032a0a94097406175a27381732173807387a1a05170515031762132a061a5a273827381732173a0739753a653765395436352547153717051954132a087a3a2735273a073507387a175a154a1a471a371) = box27686_18_gram1466_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x81628132826132a086b996b898b6617582a3a273a382967182618621762132a086b996b898b62173967182618621617582a3a27382618621762198a032a0a94097406175a27381732173807387a1a05170515031762132a061a5a273827381732173a0739753a653765395436352547153717051954132a087a3a2735273a073507387a175a154a1a471a371 box27686_18_gram1466_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x81628132826132a086b996b898b6617582a3a273a382967182618621762132a086b996b898b62173967182618621617582a3a27382618621762198a032a0a94097406175a273817321738073 box27686_18_gram1466_run32_eq (box27686_18_gram1466_run64_eq))

def box27686_18_gram1466 : Tree 12 := .close 70 0x81628132826132a086b996b898b6617582a3a273a382967182618621762132a086b996b898b62173967182618621617582a3a27382618621762198a032a0a94097406175a27381732173807387a1a05170515031762132a061a5a273827381732173a0739753a653765395436352547153717051954132a087a3a2735273a073507387a175a154a1a471a371
private theorem box27686_18_gram1466_checked : box27686_18_gram1466.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1464_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1466_run (by decide +kernel)

def box27686_18_gram1464 : Tree 12 := .split 11 0x632021735371403132709143a072607275a143717031 1 10 (126806222895172) box27686_18_gram1465 box27686_18_gram1466
private theorem box27686_18_gram1464_checked : box27686_18_gram1464.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1463_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1464_run box27686_18_gram1464_left_eq box27686_18_gram1464_right_eq box27686_18_gram1465_checked box27686_18_gram1466_checked

private def box27686_18_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1463_right.bind (run row27686Orientation.signs 32 0x7621617576212130321061a5a6537653635221303210527353719541403132a021306320321043a7a2732173a0739143a072607275a15471a371437170313210))).map Grid.toRows)
private def box27686_18_gram1467_run0 : Option (Grid 12) := box27686_18_gram1467_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1467_run0_eq : (box27686_18_gram1463_right.bind (run row27686Orientation.signs 32 0x7621617576212130321061a5a6537653635221303210527353719541403132a021306320321043a7a2732173a0739143a072607275a15471a371437170313210)) = box27686_18_gram1467_run0 := by decide +kernel

private theorem box27686_18_gram1467_run : box27686_18_gram1463_right.bind (run row27686Orientation.signs 32 0x7621617576212130321061a5a6537653635221303210527353719541403132a021306320321043a7a2732173a0739143a072607275a15471a371437170313210) = box27686_18_gram1467_run0 :=
  box27686_18_gram1467_run0_eq

private def box27686_18_gram1467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1467_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1467_left : Option (Grid 12) := box27686_18_gram1467_leftRows.map Grid.ofRows
private theorem box27686_18_gram1467_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1467_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1467_left := by decide +kernel

private def box27686_18_gram1467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1467_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1467_right : Option (Grid 12) := box27686_18_gram1467_rightRows.map Grid.ofRows
private theorem box27686_18_gram1467_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1467_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1467_right := by decide +kernel

private def box27686_18_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1467_left.bind (run row27686Orientation.signs 27 0x96b886716175762132a09840213084a7a27387a132a0a2738173807387a132a0a27381739671617587a3a073975387a175a154a1a371))).map Grid.toRows)
private def box27686_18_gram1468_run0 : Option (Grid 12) := box27686_18_gram1468_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1468_run0_eq : (box27686_18_gram1467_left.bind (run row27686Orientation.signs 27 0x96b886716175762132a09840213084a7a27387a132a0a2738173807387a132a0a27381739671617587a3a073975387a175a154a1a371)) = box27686_18_gram1468_run0 := by decide +kernel

private theorem box27686_18_gram1468_run : box27686_18_gram1467_left.bind (run row27686Orientation.signs 27 0x96b886716175762132a09840213084a7a27387a132a0a2738173807387a132a0a27381739671617587a3a073975387a175a154a1a371) = box27686_18_gram1468_run0 :=
  box27686_18_gram1468_run0_eq

private def box27686_18_gram1468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1468_run0 0 0 3 7 (70345649908121) false).map Grid.toRows)
private def box27686_18_gram1468_left : Option (Grid 12) := box27686_18_gram1468_leftRows.map Grid.ofRows
private theorem box27686_18_gram1468_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1468_run0 0 0 3 7 (70345649908121) false = box27686_18_gram1468_left := by decide +kernel

private def box27686_18_gram1468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1468_run0 0 0 3 7 (70345649908121) true).map Grid.toRows)
private def box27686_18_gram1468_right : Option (Grid 12) := box27686_18_gram1468_rightRows.map Grid.ofRows
private theorem box27686_18_gram1468_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1468_run0 0 0 3 7 (70345649908121) true = box27686_18_gram1468_right := by decide +kernel

private def box27686_18_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1468_left.bind (run row27686Orientation.signs 32 0x409884a798b687a38073a382873287a1967186718261973176219840321086b996b898b6967561759574827381732173807397539543914386714031762132a098402130321084a743a787a3a27381732173a0738073a072a371537197317031))).map Grid.toRows)
private def box27686_18_gram1469_run0 : Option (Grid 12) := box27686_18_gram1469_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1469_run0_eq : (box27686_18_gram1468_left.bind (run row27686Orientation.signs 32 0x409884a798b687a38073a382873287a1967186718261973176219840321086b996b898b6967561759574827381732173807397539543914386714031762132a098402130321084a743a787a3a27381732173a0738073a072a371537197317031)) = box27686_18_gram1469_run0 := by decide +kernel

private def box27686_18_gram1469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1469_run0.bind (run row27686Orientation.signs 16 0x409884a798b687a38073a382873287a1967186718261973176219840321086b9))).map Grid.toRows)
private def box27686_18_gram1469_run32 : Option (Grid 12) := box27686_18_gram1469_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1469_run32_eq : (box27686_18_gram1469_run0.bind (run row27686Orientation.signs 16 0x409884a798b687a38073a382873287a1967186718261973176219840321086b9)) = box27686_18_gram1469_run32 := by decide +kernel

private theorem box27686_18_gram1469_run : box27686_18_gram1468_left.bind (run row27686Orientation.signs 48 0x409884a798b687a38073a382873287a1967186718261973176219840321086b996b898b6967561759574827381732173807397539543914386714031762132a098402130321084a743a787a3a27381732173a0738073a072a371537197317031) = box27686_18_gram1469_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x409884a798b687a38073a382873287a1967186718261973176219840321086b996b898b6967561759574827381732173807397539543914386714031762132a098402130321084a743a787a3a27381732173a0738073a072a371537197317031 box27686_18_gram1469_run0_eq (box27686_18_gram1469_run32_eq)

def box27686_18_gram1469 : Tree 12 := .close 48 0x409884a798b687a38073a382873287a1967186718261973176219840321086b996b898b6967561759574827381732173807397539543914386714031762132a098402130321084a743a787a3a27381732173a0738073a072a371537197317031
private theorem box27686_18_gram1469_checked : box27686_18_gram1469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1468_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1469_run (by decide +kernel)

private def box27686_18_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1468_right.bind (run row27686Orientation.signs 32 0x817381628732826132a086b996b898b696756175a27382738173217397539543a072867195419731762132a0984084a743a787a3a27381732173a07380739143a072a371537143717031))).map Grid.toRows)
private def box27686_18_gram1470_run0 : Option (Grid 12) := box27686_18_gram1470_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1470_run0_eq : (box27686_18_gram1468_right.bind (run row27686Orientation.signs 32 0x817381628732826132a086b996b898b696756175a27382738173217397539543a072867195419731762132a0984084a743a787a3a27381732173a07380739143a072a371537143717031)) = box27686_18_gram1470_run0 := by decide +kernel

private def box27686_18_gram1470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1470_run0.bind (run row27686Orientation.signs 5 0x817381628732826132a0))).map Grid.toRows)
private def box27686_18_gram1470_run32 : Option (Grid 12) := box27686_18_gram1470_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1470_run32_eq : (box27686_18_gram1470_run0.bind (run row27686Orientation.signs 5 0x817381628732826132a0)) = box27686_18_gram1470_run32 := by decide +kernel

private theorem box27686_18_gram1470_run : box27686_18_gram1468_right.bind (run row27686Orientation.signs 37 0x817381628732826132a086b996b898b696756175a27382738173217397539543a072867195419731762132a0984084a743a787a3a27381732173a07380739143a072a371537143717031) = box27686_18_gram1470_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x817381628732826132a086b996b898b696756175a27382738173217397539543a072867195419731762132a0984084a743a787a3a27381732173a07380739143a072a371537143717031 box27686_18_gram1470_run0_eq (box27686_18_gram1470_run32_eq)

def box27686_18_gram1470 : Tree 12 := .close 37 0x817381628732826132a086b996b898b696756175a27382738173217397539543a072867195419731762132a0984084a743a787a3a27381732173a07380739143a072a371537143717031
private theorem box27686_18_gram1470_checked : box27686_18_gram1470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1468_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1470_run (by decide +kernel)

def box27686_18_gram1468 : Tree 12 := .split 27 0x96b886716175762132a09840213084a7a27387a132a0a2738173807387a132a0a27381739671617587a3a073975387a175a154a1a371 3 7 (70345649908121) box27686_18_gram1469 box27686_18_gram1470
private theorem box27686_18_gram1468_checked : box27686_18_gram1468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1467_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1468_run box27686_18_gram1468_left_eq box27686_18_gram1468_right_eq box27686_18_gram1469_checked box27686_18_gram1470_checked

private def box27686_18_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1467_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661758621762132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a186716471826186217621602132a0984084a7617587a3a2738173217380739753a37287a19671a0517051954197315031762132a021a787a3a27382732173a07350739143a37264a1a67164715341403132a043a7617587a3a273a07375a154a1a371))).map Grid.toRows)
private def box27686_18_gram1471_run0 : Option (Grid 12) := box27686_18_gram1471_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1471_run0_eq : (box27686_18_gram1467_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661758621762132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a186716471826186217621602132a0984084a7617587a3a2738173217380739753a37287a19671a0517051954197315031762132a021a787a3a27382732173a07350739143a37264a1a67164715341403132a043a7617587a3a273a07375a154a1a371)) = box27686_18_gram1471_run0 := by decide +kernel

private def box27686_18_gram1471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1471_run0.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661758621762132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a186716471826186217621602132a0984084a7617587a3a2738173217380739753a372))).map Grid.toRows)
private def box27686_18_gram1471_run32 : Option (Grid 12) := box27686_18_gram1471_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1471_run32_eq : (box27686_18_gram1471_run0.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661758621762132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a186716471826186217621602132a0984084a7617587a3a2738173217380739753a372)) = box27686_18_gram1471_run32 := by decide +kernel

private def box27686_18_gram1471_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1471_run32.bind (run row27686Orientation.signs 12 0x81628132826186b996b898b661758621762132a098409640))).map Grid.toRows)
private def box27686_18_gram1471_run64 : Option (Grid 12) := box27686_18_gram1471_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1471_run64_eq : (box27686_18_gram1471_run32.bind (run row27686Orientation.signs 12 0x81628132826186b996b898b661758621762132a098409640)) = box27686_18_gram1471_run64 := by decide +kernel

private theorem box27686_18_gram1471_run : box27686_18_gram1467_right.bind (run row27686Orientation.signs 76 0x81628132826186b996b898b661758621762132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a186716471826186217621602132a0984084a7617587a3a2738173217380739753a37287a19671a0517051954197315031762132a021a787a3a27382732173a07350739143a37264a1a67164715341403132a043a7617587a3a273a07375a154a1a371) = box27686_18_gram1471_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x81628132826186b996b898b661758621762132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a186716471826186217621602132a0984084a7617587a3a2738173217380739753a37287a19671a0517051954197315031762132a021a787a3a27382732173a07350739143a37264a1a67164715341403132a043a7617587a3a273a07375a154a1a371 box27686_18_gram1471_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x81628132826186b996b898b661758621762132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a186716471826186217621602132a0984084a7617587a3a2738173217380739753a372 box27686_18_gram1471_run32_eq (box27686_18_gram1471_run64_eq))

def box27686_18_gram1471 : Tree 12 := .close 76 0x81628132826186b996b898b661758621762132a09840964096b884a721a798b696756475617587a382a3a273817321738073a37287a186716471826186217621602132a0984084a7617587a3a2738173217380739753a37287a19671a0517051954197315031762132a021a787a3a27382732173a07350739143a37264a1a67164715341403132a043a7617587a3a273a07375a154a1a371
private theorem box27686_18_gram1471_checked : box27686_18_gram1471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1467_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1471_run (by decide +kernel)

def box27686_18_gram1467 : Tree 12 := .split 32 0x7621617576212130321061a5a6537653635221303210527353719541403132a021306320321043a7a2732173a0739143a072607275a15471a371437170313210 1 10 (126806222895172) box27686_18_gram1468 box27686_18_gram1471
private theorem box27686_18_gram1467_checked : box27686_18_gram1467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1463_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1467_run box27686_18_gram1467_left_eq box27686_18_gram1467_right_eq box27686_18_gram1468_checked box27686_18_gram1471_checked

def box27686_18_gram1463 : Tree 12 := .split 6 0x2130321043a72173a3713270 1 7 (-34816164198943) box27686_18_gram1464 box27686_18_gram1467
private theorem box27686_18_gram1463_checked : box27686_18_gram1463.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1462_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1463_run box27686_18_gram1463_left_eq box27686_18_gram1463_right_eq box27686_18_gram1464_checked box27686_18_gram1467_checked

private def box27686_18_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1462_right.bind (run row27686Orientation.signs 2 0x43a7a371))).map Grid.toRows)
private def box27686_18_gram1472_run0 : Option (Grid 12) := box27686_18_gram1472_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1472_run0_eq : (box27686_18_gram1462_right.bind (run row27686Orientation.signs 2 0x43a7a371)) = box27686_18_gram1472_run0 := by decide +kernel

private theorem box27686_18_gram1472_run : box27686_18_gram1462_right.bind (run row27686Orientation.signs 2 0x43a7a371) = box27686_18_gram1472_run0 :=
  box27686_18_gram1472_run0_eq

private def box27686_18_gram1472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1472_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram1472_left : Option (Grid 12) := box27686_18_gram1472_leftRows.map Grid.ofRows
private theorem box27686_18_gram1472_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1472_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram1472_left := by decide +kernel

private def box27686_18_gram1472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1472_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram1472_right : Option (Grid 12) := box27686_18_gram1472_rightRows.map Grid.ofRows
private theorem box27686_18_gram1472_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1472_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram1472_right := by decide +kernel

private def box27686_18_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1472_left.bind (run row27686Orientation.signs 7 0x403132709143a072607243717031))).map Grid.toRows)
private def box27686_18_gram1473_run0 : Option (Grid 12) := box27686_18_gram1473_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1473_run0_eq : (box27686_18_gram1472_left.bind (run row27686Orientation.signs 7 0x403132709143a072607243717031)) = box27686_18_gram1473_run0 := by decide +kernel

private theorem box27686_18_gram1473_run : box27686_18_gram1472_left.bind (run row27686Orientation.signs 7 0x403132709143a072607243717031) = box27686_18_gram1473_run0 :=
  box27686_18_gram1473_run0_eq

private def box27686_18_gram1473_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1473_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1473_left : Option (Grid 12) := box27686_18_gram1473_leftRows.map Grid.ofRows
private theorem box27686_18_gram1473_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1473_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1473_left := by decide +kernel

private def box27686_18_gram1473_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1473_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1473_right : Option (Grid 12) := box27686_18_gram1473_rightRows.map Grid.ofRows
private theorem box27686_18_gram1473_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1473_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1473_right := by decide +kernel

private def box27686_18_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1473_left.bind (run row27686Orientation.signs 5 0x547187a375a1a471a371))).map Grid.toRows)
private def box27686_18_gram1474_run0 : Option (Grid 12) := box27686_18_gram1474_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1474_run0_eq : (box27686_18_gram1473_left.bind (run row27686Orientation.signs 5 0x547187a375a1a471a371)) = box27686_18_gram1474_run0 := by decide +kernel

private theorem box27686_18_gram1474_run : box27686_18_gram1473_left.bind (run row27686Orientation.signs 5 0x547187a375a1a471a371) = box27686_18_gram1474_run0 :=
  box27686_18_gram1474_run0_eq

private def box27686_18_gram1474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1474_run0 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram1474_left : Option (Grid 12) := box27686_18_gram1474_leftRows.map Grid.ofRows
private theorem box27686_18_gram1474_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1474_run0 0 0 3 7 (82254508546925) false = box27686_18_gram1474_left := by decide +kernel

private def box27686_18_gram1474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1474_run0 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram1474_right : Option (Grid 12) := box27686_18_gram1474_rightRows.map Grid.ofRows
private theorem box27686_18_gram1474_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1474_run0 0 0 3 7 (82254508546925) true = box27686_18_gram1474_right := by decide +kernel

private def box27686_18_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1474_left.bind (run row27686Orientation.signs 32 0x862186b996b898b696756175967195719541973186217621984061a584938193827321738073a65376539143635287a1403198a084a03270a940632043a787a384935273a0738073a072a3715371437170313270))).map Grid.toRows)
private def box27686_18_gram1475_run0 : Option (Grid 12) := box27686_18_gram1475_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1475_run0_eq : (box27686_18_gram1474_left.bind (run row27686Orientation.signs 32 0x862186b996b898b696756175967195719541973186217621984061a584938193827321738073a65376539143635287a1403198a084a03270a940632043a787a384935273a0738073a072a3715371437170313270)) = box27686_18_gram1475_run0 := by decide +kernel

private def box27686_18_gram1475_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1475_run0.bind (run row27686Orientation.signs 10 0x862186b996b898b6967561759671957195419731))).map Grid.toRows)
private def box27686_18_gram1475_run32 : Option (Grid 12) := box27686_18_gram1475_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1475_run32_eq : (box27686_18_gram1475_run0.bind (run row27686Orientation.signs 10 0x862186b996b898b6967561759671957195419731)) = box27686_18_gram1475_run32 := by decide +kernel

private theorem box27686_18_gram1475_run : box27686_18_gram1474_left.bind (run row27686Orientation.signs 42 0x862186b996b898b696756175967195719541973186217621984061a584938193827321738073a65376539143635287a1403198a084a03270a940632043a787a384935273a0738073a072a3715371437170313270) = box27686_18_gram1475_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x862186b996b898b696756175967195719541973186217621984061a584938193827321738073a65376539143635287a1403198a084a03270a940632043a787a384935273a0738073a072a3715371437170313270 box27686_18_gram1475_run0_eq (box27686_18_gram1475_run32_eq)

def box27686_18_gram1475 : Tree 12 := .close 42 0x862186b996b898b696756175967195719541973186217621984061a584938193827321738073a65376539143635287a1403198a084a03270a940632043a787a384935273a0738073a072a3715371437170313270
private theorem box27686_18_gram1475_checked : box27686_18_gram1475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1474_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1475_run (by decide +kernel)

private def box27686_18_gram1476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1474_right.bind (run row27686Orientation.signs 32 0x826186b996b89675617598a3975396719571954186217621a940984021a761a581939783a273827321738073a653765391436352403198a084a03270a940632043a787a384935273a0738073a371537170313270))).map Grid.toRows)
private def box27686_18_gram1476_run0 : Option (Grid 12) := box27686_18_gram1476_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1476_run0_eq : (box27686_18_gram1474_right.bind (run row27686Orientation.signs 32 0x826186b996b89675617598a3975396719571954186217621a940984021a761a581939783a273827321738073a653765391436352403198a084a03270a940632043a787a384935273a0738073a371537170313270)) = box27686_18_gram1476_run0 := by decide +kernel

private def box27686_18_gram1476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1476_run0.bind (run row27686Orientation.signs 10 0x826186b996b89675617598a39753967195719541))).map Grid.toRows)
private def box27686_18_gram1476_run32 : Option (Grid 12) := box27686_18_gram1476_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1476_run32_eq : (box27686_18_gram1476_run0.bind (run row27686Orientation.signs 10 0x826186b996b89675617598a39753967195719541)) = box27686_18_gram1476_run32 := by decide +kernel

private theorem box27686_18_gram1476_run : box27686_18_gram1474_right.bind (run row27686Orientation.signs 42 0x826186b996b89675617598a3975396719571954186217621a940984021a761a581939783a273827321738073a653765391436352403198a084a03270a940632043a787a384935273a0738073a371537170313270) = box27686_18_gram1476_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x826186b996b89675617598a3975396719571954186217621a940984021a761a581939783a273827321738073a653765391436352403198a084a03270a940632043a787a384935273a0738073a371537170313270 box27686_18_gram1476_run0_eq (box27686_18_gram1476_run32_eq)

def box27686_18_gram1476 : Tree 12 := .close 42 0x826186b996b89675617598a3975396719571954186217621a940984021a761a581939783a273827321738073a653765391436352403198a084a03270a940632043a787a384935273a0738073a371537170313270
private theorem box27686_18_gram1476_checked : box27686_18_gram1476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1474_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1476_run (by decide +kernel)

def box27686_18_gram1474 : Tree 12 := .split 5 0x547187a375a1a471a371 3 7 (82254508546925) box27686_18_gram1475 box27686_18_gram1476
private theorem box27686_18_gram1474_checked : box27686_18_gram1474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1473_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1474_run box27686_18_gram1474_left_eq box27686_18_gram1474_right_eq box27686_18_gram1475_checked box27686_18_gram1476_checked

private def box27686_18_gram1477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1473_right.bind (run row27686Orientation.signs 32 0x632132a0213063b996b8b39832a721a798b6a273a073a38296718261862186b996b898b6617582a3967182618621762132a021a7617582a38193a2732173762198a032a0a940974021a761a5a273217380739753a65376536352a05170519541503132a06320a273827352735471537132a082a732a787a3a273a073507387a175a1a471a371))).map Grid.toRows)
private def box27686_18_gram1477_run0 : Option (Grid 12) := box27686_18_gram1477_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1477_run0_eq : (box27686_18_gram1473_right.bind (run row27686Orientation.signs 32 0x632132a0213063b996b8b39832a721a798b6a273a073a38296718261862186b996b898b6617582a3967182618621762132a021a7617582a38193a2732173762198a032a0a940974021a761a5a273217380739753a65376536352a05170519541503132a06320a273827352735471537132a082a732a787a3a273a073507387a175a1a471a371)) = box27686_18_gram1477_run0 := by decide +kernel

private def box27686_18_gram1477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1477_run0.bind (run row27686Orientation.signs 32 0x632132a0213063b996b8b39832a721a798b6a273a073a38296718261862186b996b898b6617582a3967182618621762132a021a7617582a38193a2732173762198a032a0a940))).map Grid.toRows)
private def box27686_18_gram1477_run32 : Option (Grid 12) := box27686_18_gram1477_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1477_run32_eq : (box27686_18_gram1477_run0.bind (run row27686Orientation.signs 32 0x632132a0213063b996b8b39832a721a798b6a273a073a38296718261862186b996b898b6617582a3967182618621762132a021a7617582a38193a2732173762198a032a0a940)) = box27686_18_gram1477_run32 := by decide +kernel

private def box27686_18_gram1477_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1477_run32.bind (run row27686Orientation.signs 3 0x632132a02130))).map Grid.toRows)
private def box27686_18_gram1477_run64 : Option (Grid 12) := box27686_18_gram1477_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1477_run64_eq : (box27686_18_gram1477_run32.bind (run row27686Orientation.signs 3 0x632132a02130)) = box27686_18_gram1477_run64 := by decide +kernel

private theorem box27686_18_gram1477_run : box27686_18_gram1473_right.bind (run row27686Orientation.signs 67 0x632132a0213063b996b8b39832a721a798b6a273a073a38296718261862186b996b898b6617582a3967182618621762132a021a7617582a38193a2732173762198a032a0a940974021a761a5a273217380739753a65376536352a05170519541503132a06320a273827352735471537132a082a732a787a3a273a073507387a175a1a471a371) = box27686_18_gram1477_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x632132a0213063b996b8b39832a721a798b6a273a073a38296718261862186b996b898b6617582a3967182618621762132a021a7617582a38193a2732173762198a032a0a940974021a761a5a273217380739753a65376536352a05170519541503132a06320a273827352735471537132a082a732a787a3a273a073507387a175a1a471a371 box27686_18_gram1477_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x632132a0213063b996b8b39832a721a798b6a273a073a38296718261862186b996b898b6617582a3967182618621762132a021a7617582a38193a2732173762198a032a0a940 box27686_18_gram1477_run32_eq (box27686_18_gram1477_run64_eq))

def box27686_18_gram1477 : Tree 12 := .close 67 0x632132a0213063b996b8b39832a721a798b6a273a073a38296718261862186b996b898b6617582a3967182618621762132a021a7617582a38193a2732173762198a032a0a940974021a761a5a273217380739753a65376536352a05170519541503132a06320a273827352735471537132a082a732a787a3a273a073507387a175a1a471a371
private theorem box27686_18_gram1477_checked : box27686_18_gram1477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1473_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1477_run (by decide +kernel)

def box27686_18_gram1473 : Tree 12 := .split 7 0x403132709143a072607243717031 1 10 (126806222895172) box27686_18_gram1474 box27686_18_gram1477
private theorem box27686_18_gram1473_checked : box27686_18_gram1473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1472_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1473_run box27686_18_gram1473_left_eq box27686_18_gram1473_right_eq box27686_18_gram1474_checked box27686_18_gram1477_checked

private def box27686_18_gram1478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1472_right.bind (run row27686Orientation.signs 25 0x21737653635232a06320a27332a09740a2735273914353714031327043a7a974a073a072607275a15471a371437176517031))).map Grid.toRows)
private def box27686_18_gram1478_run0 : Option (Grid 12) := box27686_18_gram1478_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1478_run0_eq : (box27686_18_gram1472_right.bind (run row27686Orientation.signs 25 0x21737653635232a06320a27332a09740a2735273914353714031327043a7a974a073a072607275a15471a371437176517031)) = box27686_18_gram1478_run0 := by decide +kernel

private theorem box27686_18_gram1478_run : box27686_18_gram1472_right.bind (run row27686Orientation.signs 25 0x21737653635232a06320a27332a09740a2735273914353714031327043a7a974a073a072607275a15471a371437176517031) = box27686_18_gram1478_run0 :=
  box27686_18_gram1478_run0_eq

private def box27686_18_gram1478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1478_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1478_left : Option (Grid 12) := box27686_18_gram1478_leftRows.map Grid.ofRows
private theorem box27686_18_gram1478_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1478_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1478_left := by decide +kernel

private def box27686_18_gram1478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1478_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1478_right : Option (Grid 12) := box27686_18_gram1478_rightRows.map Grid.ofRows
private theorem box27686_18_gram1478_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1478_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1478_right := by decide +kernel

private def box27686_18_gram1479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1478_left.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b6967561758671762196b898b696b821a798b696752173867132a096b898b66175a273762132a096b898b6a2738173217387a1867196b898b6967561758671762198a032a096b821a798b696756175a27381732173807387a196718671762198a032a06175762161a5a2738173217380739753a65363525371954132a0a94087a3a2735273a07387a175a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram1479_run0 : Option (Grid 12) := box27686_18_gram1479_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1479_run0_eq : (box27686_18_gram1478_left.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b6967561758671762196b898b696b821a798b696752173867132a096b898b66175a273762132a096b898b6a2738173217387a1867196b898b6967561758671762198a032a096b821a798b696756175a27381732173807387a196718671762198a032a06175762161a5a2738173217380739753a65363525371954132a0a94087a3a2735273a07387a175a154a1a471a371)) = box27686_18_gram1479_run0 := by decide +kernel

private def box27686_18_gram1479_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1479_run0.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b6967561758671762196b898b696b821a798b696752173867132a096b898b66175a273762132a096b898b6a2738173217387a1867196b898b6967561758671762198a032a096b821a798b696756175a273))).map Grid.toRows)
private def box27686_18_gram1479_run32 : Option (Grid 12) := box27686_18_gram1479_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1479_run32_eq : (box27686_18_gram1479_run0.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b6967561758671762196b898b696b821a798b696752173867132a096b898b66175a273762132a096b898b6a2738173217387a1867196b898b6967561758671762198a032a096b821a798b696756175a273)) = box27686_18_gram1479_run32 := by decide +kernel

private def box27686_18_gram1479_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1479_run32.bind (run row27686Orientation.signs 14 0x96b898b696b898b696b898b6967561758671762196b898b696b821a7))).map Grid.toRows)
private def box27686_18_gram1479_run64 : Option (Grid 12) := box27686_18_gram1479_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1479_run64_eq : (box27686_18_gram1479_run32.bind (run row27686Orientation.signs 14 0x96b898b696b898b696b898b6967561758671762196b898b696b821a7)) = box27686_18_gram1479_run64 := by decide +kernel

private theorem box27686_18_gram1479_run : box27686_18_gram1478_left.bind (run row27686Orientation.signs 78 0x96b898b696b898b696b898b6967561758671762196b898b696b821a798b696752173867132a096b898b66175a273762132a096b898b6a2738173217387a1867196b898b6967561758671762198a032a096b821a798b696756175a27381732173807387a196718671762198a032a06175762161a5a2738173217380739753a65363525371954132a0a94087a3a2735273a07387a175a154a1a471a371) = box27686_18_gram1479_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x96b898b696b898b696b898b6967561758671762196b898b696b821a798b696752173867132a096b898b66175a273762132a096b898b6a2738173217387a1867196b898b6967561758671762198a032a096b821a798b696756175a27381732173807387a196718671762198a032a06175762161a5a2738173217380739753a65363525371954132a0a94087a3a2735273a07387a175a154a1a471a371 box27686_18_gram1479_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x96b898b696b898b696b898b6967561758671762196b898b696b821a798b696752173867132a096b898b66175a273762132a096b898b6a2738173217387a1867196b898b6967561758671762198a032a096b821a798b696756175a273 box27686_18_gram1479_run32_eq (box27686_18_gram1479_run64_eq))

private def box27686_18_gram1479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1479_run64 0 0 3 7 (82254508546925) false).map Grid.toRows)
private def box27686_18_gram1479_left : Option (Grid 12) := box27686_18_gram1479_leftRows.map Grid.ofRows
private theorem box27686_18_gram1479_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1479_run64 0 0 3 7 (82254508546925) false = box27686_18_gram1479_left := by decide +kernel

private def box27686_18_gram1479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1479_run64 0 0 3 7 (82254508546925) true).map Grid.toRows)
private def box27686_18_gram1479_right : Option (Grid 12) := box27686_18_gram1479_rightRows.map Grid.ofRows
private theorem box27686_18_gram1479_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1479_run64 0 0 3 7 (82254508546925) true = box27686_18_gram1479_right := by decide +kernel

private def box27686_18_gram1480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1479_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69675978387a186716371762198a0a94086b996b898b69576967587a381732173a07380739753a072a371537197317031))).map Grid.toRows)
private def box27686_18_gram1480_run0 : Option (Grid 12) := box27686_18_gram1480_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1480_run0_eq : (box27686_18_gram1479_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69675978387a186716371762198a0a94086b996b898b69576967587a381732173a07380739753a072a371537197317031)) = box27686_18_gram1480_run0 := by decide +kernel

private theorem box27686_18_gram1480_run : box27686_18_gram1479_left.bind (run row27686Orientation.signs 28 0x63b996b8b39898b69675978387a186716371762198a0a94086b996b898b69576967587a381732173a07380739753a072a371537197317031) = box27686_18_gram1480_run0 :=
  box27686_18_gram1480_run0_eq

def box27686_18_gram1480 : Tree 12 := .close 28 0x63b996b8b39898b69675978387a186716371762198a0a94086b996b898b69576967587a381732173a07380739753a072a371537197317031
private theorem box27686_18_gram1480_checked : box27686_18_gram1480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1479_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1480_run (by decide +kernel)

private def box27686_18_gram1481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1479_right.bind (run row27686Orientation.signs 23 0xa09898b69675a9749783a0738073867176219840213086b996b884a732a798b69576967587a380739753a3715371))).map Grid.toRows)
private def box27686_18_gram1481_run0 : Option (Grid 12) := box27686_18_gram1481_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1481_run0_eq : (box27686_18_gram1479_right.bind (run row27686Orientation.signs 23 0xa09898b69675a9749783a0738073867176219840213086b996b884a732a798b69576967587a380739753a3715371)) = box27686_18_gram1481_run0 := by decide +kernel

private theorem box27686_18_gram1481_run : box27686_18_gram1479_right.bind (run row27686Orientation.signs 23 0xa09898b69675a9749783a0738073867176219840213086b996b884a732a798b69576967587a380739753a3715371) = box27686_18_gram1481_run0 :=
  box27686_18_gram1481_run0_eq

def box27686_18_gram1481 : Tree 12 := .close 23 0xa09898b69675a9749783a0738073867176219840213086b996b884a732a798b69576967587a380739753a3715371
private theorem box27686_18_gram1481_checked : box27686_18_gram1481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1479_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1481_run (by decide +kernel)

def box27686_18_gram1479 : Tree 12 := .split 78 0x96b898b696b898b696b898b6967561758671762196b898b696b821a798b696752173867132a096b898b66175a273762132a096b898b6a2738173217387a1867196b898b6967561758671762198a032a096b821a798b696756175a27381732173807387a196718671762198a032a06175762161a5a2738173217380739753a65363525371954132a0a94087a3a2735273a07387a175a154a1a471a371 3 7 (82254508546925) box27686_18_gram1480 box27686_18_gram1481
private theorem box27686_18_gram1479_checked : box27686_18_gram1479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1478_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1479_run box27686_18_gram1479_left_eq box27686_18_gram1479_right_eq box27686_18_gram1480_checked box27686_18_gram1481_checked

private def box27686_18_gram1482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1478_right.bind (run row27686Orientation.signs 32 0x2186817686a5617587a385a382a38573a273a372a671a271826186217621a3212130321021a7617587a3a2738273a372762132a02130321032a721a761a5a273a073a65387a175a1a371))).map Grid.toRows)
private def box27686_18_gram1482_run0 : Option (Grid 12) := box27686_18_gram1482_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1482_run0_eq : (box27686_18_gram1478_right.bind (run row27686Orientation.signs 32 0x2186817686a5617587a385a382a38573a273a372a671a271826186217621a3212130321021a7617587a3a2738273a372762132a02130321032a721a761a5a273a073a65387a175a1a371)) = box27686_18_gram1482_run0 := by decide +kernel

private def box27686_18_gram1482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1482_run0.bind (run row27686Orientation.signs 5 0x2186817686a5617587a3))).map Grid.toRows)
private def box27686_18_gram1482_run32 : Option (Grid 12) := box27686_18_gram1482_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1482_run32_eq : (box27686_18_gram1482_run0.bind (run row27686Orientation.signs 5 0x2186817686a5617587a3)) = box27686_18_gram1482_run32 := by decide +kernel

private theorem box27686_18_gram1482_run : box27686_18_gram1478_right.bind (run row27686Orientation.signs 37 0x2186817686a5617587a385a382a38573a273a372a671a271826186217621a3212130321021a7617587a3a2738273a372762132a02130321032a721a761a5a273a073a65387a175a1a371) = box27686_18_gram1482_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x2186817686a5617587a385a382a38573a273a372a671a271826186217621a3212130321021a7617587a3a2738273a372762132a02130321032a721a761a5a273a073a65387a175a1a371 box27686_18_gram1482_run0_eq (box27686_18_gram1482_run32_eq)

def box27686_18_gram1482 : Tree 12 := .close 37 0x2186817686a5617587a385a382a38573a273a372a671a271826186217621a3212130321021a7617587a3a2738273a372762132a02130321032a721a761a5a273a073a65387a175a1a371
private theorem box27686_18_gram1482_checked : box27686_18_gram1482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1478_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1482_run (by decide +kernel)

def box27686_18_gram1478 : Tree 12 := .split 25 0x21737653635232a06320a27332a09740a2735273914353714031327043a7a974a073a072607275a15471a371437176517031 1 10 (126806222895172) box27686_18_gram1479 box27686_18_gram1482
private theorem box27686_18_gram1478_checked : box27686_18_gram1478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1472_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1478_run box27686_18_gram1478_left_eq box27686_18_gram1478_right_eq box27686_18_gram1479_checked box27686_18_gram1482_checked

def box27686_18_gram1472 : Tree 12 := .split 2 0x43a7a371 1 7 (-34816164198943) box27686_18_gram1473 box27686_18_gram1478
private theorem box27686_18_gram1472_checked : box27686_18_gram1472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1462_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1472_run box27686_18_gram1472_left_eq box27686_18_gram1472_right_eq box27686_18_gram1473_checked box27686_18_gram1478_checked

def box27686_18_gram1462 : Tree 12 := .split 2 0x75a1a471 3 7 (76300079227523) box27686_18_gram1463 box27686_18_gram1472
theorem box27686_18_gram1462_checked : box27686_18_gram1462.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1461_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1462_run box27686_18_gram1462_left_eq box27686_18_gram1462_right_eq box27686_18_gram1463_checked box27686_18_gram1472_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
