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
private def box27686_22_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1640_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a273a6212130321061a5a62161a5a2732173a6212130321061a5a2732173a65376536352213032105273217321303210217321306320321043a721736072a3715371))).map Grid.toRows)
private def box27686_22_gram1641_run0 : Option (Grid 12) := box27686_22_gram1641_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1641_run0_eq : (box27686_22_gram1640_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a273a6212130321061a5a62161a5a2732173a6212130321061a5a2732173a65376536352213032105273217321303210217321306320321043a721736072a3715371)) = box27686_22_gram1641_run0 := by decide +kernel

private def box27686_22_gram1641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1641_run0.bind (run row27686Orientation.signs 6 0x61a5a62161a5a62161a5a273))).map Grid.toRows)
private def box27686_22_gram1641_run32 : Option (Grid 12) := box27686_22_gram1641_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1641_run32_eq : (box27686_22_gram1641_run0.bind (run row27686Orientation.signs 6 0x61a5a62161a5a62161a5a273)) = box27686_22_gram1641_run32 := by decide +kernel

private theorem box27686_22_gram1641_run : box27686_22_gram1640_left.bind (run row27686Orientation.signs 38 0x61a5a62161a5a62161a5a273a6212130321061a5a62161a5a2732173a6212130321061a5a2732173a65376536352213032105273217321303210217321306320321043a721736072a3715371) = box27686_22_gram1641_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x61a5a62161a5a62161a5a273a6212130321061a5a62161a5a2732173a6212130321061a5a2732173a65376536352213032105273217321303210217321306320321043a721736072a3715371 box27686_22_gram1641_run0_eq (box27686_22_gram1641_run32_eq)

private def box27686_22_gram1641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1641_run32 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1641_left : Option (Grid 12) := box27686_22_gram1641_leftRows.map Grid.ofRows
private theorem box27686_22_gram1641_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1641_run32 0 0 1 7 (-36904747009045) false = box27686_22_gram1641_left := by decide +kernel

private def box27686_22_gram1641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1641_run32 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1641_right : Option (Grid 12) := box27686_22_gram1641_rightRows.map Grid.ofRows
private theorem box27686_22_gram1641_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1641_run32 0 0 1 7 (-36904747009045) true = box27686_22_gram1641_right := by decide +kernel

private def box27686_22_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1641_left.bind (run row27686Orientation.signs 8 0x762161757621617575a1437170317621))).map Grid.toRows)
private def box27686_22_gram1642_run0 : Option (Grid 12) := box27686_22_gram1642_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1642_run0_eq : (box27686_22_gram1641_left.bind (run row27686Orientation.signs 8 0x762161757621617575a1437170317621)) = box27686_22_gram1642_run0 := by decide +kernel

private theorem box27686_22_gram1642_run : box27686_22_gram1641_left.bind (run row27686Orientation.signs 8 0x762161757621617575a1437170317621) = box27686_22_gram1642_run0 :=
  box27686_22_gram1642_run0_eq

private def box27686_22_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1642_run0 0 0 1 10 (127918485426350) false).map Grid.toRows)
private def box27686_22_gram1642_left : Option (Grid 12) := box27686_22_gram1642_leftRows.map Grid.ofRows
private theorem box27686_22_gram1642_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1642_run0 0 0 1 10 (127918485426350) false = box27686_22_gram1642_left := by decide +kernel

private def box27686_22_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1642_run0 0 0 1 10 (127918485426350) true).map Grid.toRows)
private def box27686_22_gram1642_right : Option (Grid 12) := box27686_22_gram1642_rightRows.map Grid.ofRows
private theorem box27686_22_gram1642_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1642_run0 0 0 1 10 (127918485426350) true = box27686_22_gram1642_right := by decide +kernel

private def box27686_22_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1642_left.bind (run row27686Orientation.signs 29 0x96b898b696b887a18621984084a798b68173807387a1967197318621914082a3827381739143403143a7617587a3a27387a175a182a1a471a371))).map Grid.toRows)
private def box27686_22_gram1643_run0 : Option (Grid 12) := box27686_22_gram1643_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1643_run0_eq : (box27686_22_gram1642_left.bind (run row27686Orientation.signs 29 0x96b898b696b887a18621984084a798b68173807387a1967197318621914082a3827381739143403143a7617587a3a27387a175a182a1a471a371)) = box27686_22_gram1643_run0 := by decide +kernel

private theorem box27686_22_gram1643_run : box27686_22_gram1642_left.bind (run row27686Orientation.signs 29 0x96b898b696b887a18621984084a798b68173807387a1967197318621914082a3827381739143403143a7617587a3a27387a175a182a1a471a371) = box27686_22_gram1643_run0 :=
  box27686_22_gram1643_run0_eq

private def box27686_22_gram1643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1643_run0 0 0 3 7 (48049963321352) false).map Grid.toRows)
private def box27686_22_gram1643_left : Option (Grid 12) := box27686_22_gram1643_leftRows.map Grid.ofRows
private theorem box27686_22_gram1643_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1643_run0 0 0 3 7 (48049963321352) false = box27686_22_gram1643_left := by decide +kernel

private def box27686_22_gram1643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1643_run0 0 0 3 7 (48049963321352) true).map Grid.toRows)
private def box27686_22_gram1643_right : Option (Grid 12) := box27686_22_gram1643_rightRows.map Grid.ofRows
private theorem box27686_22_gram1643_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1643_run0 0 0 3 7 (48049963321352) true = box27686_22_gram1643_right := by decide +kernel

private def box27686_22_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1643_left.bind (run row27686Orientation.signs 30 0x862186b996b898b66175827381732173967197318621762198402130321096b884a798b687a382a3a273827381732173807391439043a37143717031))).map Grid.toRows)
private def box27686_22_gram1644_run0 : Option (Grid 12) := box27686_22_gram1644_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1644_run0_eq : (box27686_22_gram1643_left.bind (run row27686Orientation.signs 30 0x862186b996b898b66175827381732173967197318621762198402130321096b884a798b687a382a3a273827381732173807391439043a37143717031)) = box27686_22_gram1644_run0 := by decide +kernel

private theorem box27686_22_gram1644_run : box27686_22_gram1643_left.bind (run row27686Orientation.signs 30 0x862186b996b898b66175827381732173967197318621762198402130321096b884a798b687a382a3a273827381732173807391439043a37143717031) = box27686_22_gram1644_run0 :=
  box27686_22_gram1644_run0_eq

def box27686_22_gram1644 : Tree 12 := .close 30 0x862186b996b898b66175827381732173967197318621762198402130321096b884a798b687a382a3a273827381732173807391439043a37143717031
private theorem box27686_22_gram1644_checked : box27686_22_gram1644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1643_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1644_run (by decide +kernel)

private def box27686_22_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1643_right.bind (run row27686Orientation.signs 25 0x86b996b898b69671973186217621984086b996b884a798b687a382a3a273827381732173807391439671a371437197317031))).map Grid.toRows)
private def box27686_22_gram1645_run0 : Option (Grid 12) := box27686_22_gram1645_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1645_run0_eq : (box27686_22_gram1643_right.bind (run row27686Orientation.signs 25 0x86b996b898b69671973186217621984086b996b884a798b687a382a3a273827381732173807391439671a371437197317031)) = box27686_22_gram1645_run0 := by decide +kernel

private theorem box27686_22_gram1645_run : box27686_22_gram1643_right.bind (run row27686Orientation.signs 25 0x86b996b898b69671973186217621984086b996b884a798b687a382a3a273827381732173807391439671a371437197317031) = box27686_22_gram1645_run0 :=
  box27686_22_gram1645_run0_eq

def box27686_22_gram1645 : Tree 12 := .close 25 0x86b996b898b69671973186217621984086b996b884a798b687a382a3a273827381732173807391439671a371437197317031
private theorem box27686_22_gram1645_checked : box27686_22_gram1645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1643_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1645_run (by decide +kernel)

def box27686_22_gram1643 : Tree 12 := .split 29 0x96b898b696b887a18621984084a798b68173807387a1967197318621914082a3827381739143403143a7617587a3a27387a175a182a1a471a371 3 7 (48049963321352) box27686_22_gram1644 box27686_22_gram1645
private theorem box27686_22_gram1643_checked : box27686_22_gram1643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1642_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1643_run box27686_22_gram1643_left_eq box27686_22_gram1643_right_eq box27686_22_gram1644_checked box27686_22_gram1645_checked

private def box27686_22_gram1646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1642_right.bind (run row27686Orientation.signs 4 0x617587a175a1a471))).map Grid.toRows)
private def box27686_22_gram1646_run0 : Option (Grid 12) := box27686_22_gram1646_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1646_run0_eq : (box27686_22_gram1642_right.bind (run row27686Orientation.signs 4 0x617587a175a1a471)) = box27686_22_gram1646_run0 := by decide +kernel

private theorem box27686_22_gram1646_run : box27686_22_gram1642_right.bind (run row27686Orientation.signs 4 0x617587a175a1a471) = box27686_22_gram1646_run0 :=
  box27686_22_gram1646_run0_eq

private def box27686_22_gram1646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1646_run0 0 0 3 7 (48049963321352) false).map Grid.toRows)
private def box27686_22_gram1646_left : Option (Grid 12) := box27686_22_gram1646_leftRows.map Grid.ofRows
private theorem box27686_22_gram1646_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1646_run0 0 0 3 7 (48049963321352) false = box27686_22_gram1646_left := by decide +kernel

private def box27686_22_gram1646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1646_run0 0 0 3 7 (48049963321352) true).map Grid.toRows)
private def box27686_22_gram1646_right : Option (Grid 12) := box27686_22_gram1646_rightRows.map Grid.ofRows
private theorem box27686_22_gram1646_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1646_run0 0 0 3 7 (48049963321352) true = box27686_22_gram1646_right := by decide +kernel

private def box27686_22_gram1647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1646_left.bind (run row27686Orientation.signs 32 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b283827363718261862186b996b8b39898b661a5b16296718261a62186217621321086b998b682618621984086b984a798b661a5a2738273217387a182a19671a62186217621321086b998b661a5a2738273217382a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a19671a621862176219840321084a761a5a27382738173217387a182a1a6213210b794a27381732173807387a197319140321081732173914390434031321043a787a32173a371537143717031))).map Grid.toRows)
private def box27686_22_gram1647_run0 : Option (Grid 12) := box27686_22_gram1647_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1647_run0_eq : (box27686_22_gram1646_left.bind (run row27686Orientation.signs 32 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b283827363718261862186b996b8b39898b661a5b16296718261a62186217621321086b998b682618621984086b984a798b661a5a2738273217387a182a19671a62186217621321086b998b661a5a2738273217382a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a19671a621862176219840321084a761a5a27382738173217387a182a1a6213210b794a27381732173807387a197319140321081732173914390434031321043a787a32173a371537143717031)) = box27686_22_gram1647_run0 := by decide +kernel

private def box27686_22_gram1647_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1647_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b283827363718261862186b996b8b39898b661a5b16296718261a62186217621321086b998b682618621984086b984a798b661a5a2738273217387a182a19671a62186217621321086b998b661a5a2738273217382a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a19671a6218621762198403210))).map Grid.toRows)
private def box27686_22_gram1647_run32 : Option (Grid 12) := box27686_22_gram1647_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1647_run32_eq : (box27686_22_gram1647_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b283827363718261862186b996b8b39898b661a5b16296718261a62186217621321086b998b682618621984086b984a798b661a5a2738273217387a182a19671a62186217621321086b998b661a5a2738273217382a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a19671a6218621762198403210)) = box27686_22_gram1647_run32 := by decide +kernel

private def box27686_22_gram1647_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1647_run32.bind (run row27686Orientation.signs 32 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b283827363718261862186b996b8b39898b661a5b16296718261a62186217621321086b998b682618621984086b984a798b661a5a2738273217387a182a19671a6218621))).map Grid.toRows)
private def box27686_22_gram1647_run64 : Option (Grid 12) := box27686_22_gram1647_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1647_run64_eq : (box27686_22_gram1647_run32.bind (run row27686Orientation.signs 32 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b283827363718261862186b996b8b39898b661a5b16296718261a62186217621321086b998b682618621984086b984a798b661a5a2738273217387a182a19671a6218621)) = box27686_22_gram1647_run64 := by decide +kernel

private def box27686_22_gram1647_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1647_run64.bind (run row27686Orientation.signs 16 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b2838273))).map Grid.toRows)
private def box27686_22_gram1647_run96 : Option (Grid 12) := box27686_22_gram1647_run96Rows.map Grid.ofRows
private theorem box27686_22_gram1647_run96_eq : (box27686_22_gram1647_run64.bind (run row27686Orientation.signs 16 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b2838273)) = box27686_22_gram1647_run96 := by decide +kernel

private theorem box27686_22_gram1647_run : box27686_22_gram1646_left.bind (run row27686Orientation.signs 112 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b283827363718261862186b996b8b39898b661a5b16296718261a62186217621321086b998b682618621984086b984a798b661a5a2738273217387a182a19671a62186217621321086b998b661a5a2738273217382a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a19671a621862176219840321084a761a5a27382738173217387a182a1a6213210b794a27381732173807387a197319140321081732173914390434031321043a787a32173a371537143717031) = box27686_22_gram1647_run96 :=
  run_from_eq row27686Orientation.signs 32 80 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b283827363718261862186b996b8b39898b661a5b16296718261a62186217621321086b998b682618621984086b984a798b661a5a2738273217387a182a19671a62186217621321086b998b661a5a2738273217382a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a19671a621862176219840321084a761a5a27382738173217387a182a1a6213210b794a27381732173807387a197319140321081732173914390434031321043a787a32173a371537143717031 box27686_22_gram1647_run0_eq (run_from_eq row27686Orientation.signs 32 48 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b283827363718261862186b996b8b39898b661a5b16296718261a62186217621321086b998b682618621984086b984a798b661a5a2738273217387a182a19671a62186217621321086b998b661a5a2738273217382a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a19671a6218621762198403210 box27686_22_gram1647_run32_eq (run_from_eq row27686Orientation.signs 32 16 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b283827363718261862186b996b8b39898b661a5b16296718261a62186217621321086b998b682618621984086b984a798b661a5a2738273217387a182a19671a6218621 box27686_22_gram1647_run64_eq (box27686_22_gram1647_run96_eq)))

def box27686_22_gram1647 : Tree 12 := .close 112 0x81b6b17661a56175a6537653b1627632b78163b996b8b39898b6b193b283827363718261862186b996b8b39898b661a5b16296718261a62186217621321086b998b682618621984086b984a798b661a5a2738273217387a182a19671a62186217621321086b998b661a5a2738273217382a19671a621862176219840321086b984a798b661a5a273827381732173807387a182a19671a621862176219840321084a761a5a27382738173217387a182a1a6213210b794a27381732173807387a197319140321081732173914390434031321043a787a32173a371537143717031
private theorem box27686_22_gram1647_checked : box27686_22_gram1647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1646_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1647_run (by decide +kernel)

private def box27686_22_gram1648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1646_right.bind (run row27686Orientation.signs 32 0x7691967197619631763163b996b8b39898b66175967186217621984086b996b884a798b66375617582a3a27381732173807387a19671973186217621984091403210617582a3a2738273817321738073914382a140317621321084a743a787a32173a3717031))).map Grid.toRows)
private def box27686_22_gram1648_run0 : Option (Grid 12) := box27686_22_gram1648_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1648_run0_eq : (box27686_22_gram1646_right.bind (run row27686Orientation.signs 32 0x7691967197619631763163b996b8b39898b66175967186217621984086b996b884a798b66375617582a3a27381732173807387a19671973186217621984091403210617582a3a2738273817321738073914382a140317621321084a743a787a32173a3717031)) = box27686_22_gram1648_run0 := by decide +kernel

private def box27686_22_gram1648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1648_run0.bind (run row27686Orientation.signs 19 0x7691967197619631763163b996b8b39898b66175967186217621984086b996b884a798b66375))).map Grid.toRows)
private def box27686_22_gram1648_run32 : Option (Grid 12) := box27686_22_gram1648_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1648_run32_eq : (box27686_22_gram1648_run0.bind (run row27686Orientation.signs 19 0x7691967197619631763163b996b8b39898b66175967186217621984086b996b884a798b66375)) = box27686_22_gram1648_run32 := by decide +kernel

private theorem box27686_22_gram1648_run : box27686_22_gram1646_right.bind (run row27686Orientation.signs 51 0x7691967197619631763163b996b8b39898b66175967186217621984086b996b884a798b66375617582a3a27381732173807387a19671973186217621984091403210617582a3a2738273817321738073914382a140317621321084a743a787a32173a3717031) = box27686_22_gram1648_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x7691967197619631763163b996b8b39898b66175967186217621984086b996b884a798b66375617582a3a27381732173807387a19671973186217621984091403210617582a3a2738273817321738073914382a140317621321084a743a787a32173a3717031 box27686_22_gram1648_run0_eq (box27686_22_gram1648_run32_eq)

def box27686_22_gram1648 : Tree 12 := .close 51 0x7691967197619631763163b996b8b39898b66175967186217621984086b996b884a798b66375617582a3a27381732173807387a19671973186217621984091403210617582a3a2738273817321738073914382a140317621321084a743a787a32173a3717031
private theorem box27686_22_gram1648_checked : box27686_22_gram1648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1646_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1648_run (by decide +kernel)

def box27686_22_gram1646 : Tree 12 := .split 4 0x617587a175a1a471 3 7 (48049963321352) box27686_22_gram1647 box27686_22_gram1648
private theorem box27686_22_gram1646_checked : box27686_22_gram1646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1642_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1646_run box27686_22_gram1646_left_eq box27686_22_gram1646_right_eq box27686_22_gram1647_checked box27686_22_gram1648_checked

def box27686_22_gram1642 : Tree 12 := .split 8 0x762161757621617575a1437170317621 1 10 (127918485426350) box27686_22_gram1643 box27686_22_gram1646
private theorem box27686_22_gram1642_checked : box27686_22_gram1642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1641_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1642_run box27686_22_gram1642_left_eq box27686_22_gram1642_right_eq box27686_22_gram1643_checked box27686_22_gram1646_checked

private def box27686_22_gram1649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1641_right.bind (run row27686Orientation.signs 12 0x762121303210617576212130321021733210217354714371))).map Grid.toRows)
private def box27686_22_gram1649_run0 : Option (Grid 12) := box27686_22_gram1649_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1649_run0_eq : (box27686_22_gram1641_right.bind (run row27686Orientation.signs 12 0x762121303210617576212130321021733210217354714371)) = box27686_22_gram1649_run0 := by decide +kernel

private theorem box27686_22_gram1649_run : box27686_22_gram1641_right.bind (run row27686Orientation.signs 12 0x762121303210617576212130321021733210217354714371) = box27686_22_gram1649_run0 :=
  box27686_22_gram1649_run0_eq

private def box27686_22_gram1649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1649_run0 0 0 1 10 (127918485426350) false).map Grid.toRows)
private def box27686_22_gram1649_left : Option (Grid 12) := box27686_22_gram1649_leftRows.map Grid.ofRows
private theorem box27686_22_gram1649_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1649_run0 0 0 1 10 (127918485426350) false = box27686_22_gram1649_left := by decide +kernel

private def box27686_22_gram1649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1649_run0 0 0 1 10 (127918485426350) true).map Grid.toRows)
private def box27686_22_gram1649_right : Option (Grid 12) := box27686_22_gram1649_rightRows.map Grid.ofRows
private theorem box27686_22_gram1649_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1649_run0 0 0 1 10 (127918485426350) true = box27686_22_gram1649_right := by decide +kernel

private def box27686_22_gram1650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1649_left.bind (run row27686Orientation.signs 20 0x8261817387a1964064758273817364a1867164714031a621602143a7617587a387a175a154a1a371))).map Grid.toRows)
private def box27686_22_gram1650_run0 : Option (Grid 12) := box27686_22_gram1650_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1650_run0_eq : (box27686_22_gram1649_left.bind (run row27686Orientation.signs 20 0x8261817387a1964064758273817364a1867164714031a621602143a7617587a387a175a154a1a371)) = box27686_22_gram1650_run0 := by decide +kernel

private theorem box27686_22_gram1650_run : box27686_22_gram1649_left.bind (run row27686Orientation.signs 20 0x8261817387a1964064758273817364a1867164714031a621602143a7617587a387a175a154a1a371) = box27686_22_gram1650_run0 :=
  box27686_22_gram1650_run0_eq

private def box27686_22_gram1650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1650_run0 0 0 3 7 (48049963321352) false).map Grid.toRows)
private def box27686_22_gram1650_left : Option (Grid 12) := box27686_22_gram1650_leftRows.map Grid.ofRows
private theorem box27686_22_gram1650_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1650_run0 0 0 3 7 (48049963321352) false = box27686_22_gram1650_left := by decide +kernel

private def box27686_22_gram1650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1650_run0 0 0 3 7 (48049963321352) true).map Grid.toRows)
private def box27686_22_gram1650_right : Option (Grid 12) := box27686_22_gram1650_rightRows.map Grid.ofRows
private theorem box27686_22_gram1650_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1650_run0 0 0 3 7 (48049963321352) true = box27686_22_gram1650_right := by decide +kernel

private def box27686_22_gram1651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1650_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663718621984096402130321096b898b661a564758273817380734031a62186217621602198402130321084a743a787a382a3a273217380737032a371))).map Grid.toRows)
private def box27686_22_gram1651_run0 : Option (Grid 12) := box27686_22_gram1651_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1651_run0_eq : (box27686_22_gram1650_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b663718621984096402130321096b898b661a564758273817380734031a62186217621602198402130321084a743a787a382a3a273217380737032a371)) = box27686_22_gram1651_run0 := by decide +kernel

private def box27686_22_gram1651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1651_run0.bind (run row27686Orientation.signs 2 0x63b996b8))).map Grid.toRows)
private def box27686_22_gram1651_run32 : Option (Grid 12) := box27686_22_gram1651_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1651_run32_eq : (box27686_22_gram1651_run0.bind (run row27686Orientation.signs 2 0x63b996b8)) = box27686_22_gram1651_run32 := by decide +kernel

private theorem box27686_22_gram1651_run : box27686_22_gram1650_left.bind (run row27686Orientation.signs 34 0x63b996b8b39898b663718621984096402130321096b898b661a564758273817380734031a62186217621602198402130321084a743a787a382a3a273217380737032a371) = box27686_22_gram1651_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x63b996b8b39898b663718621984096402130321096b898b661a564758273817380734031a62186217621602198402130321084a743a787a382a3a273217380737032a371 box27686_22_gram1651_run0_eq (box27686_22_gram1651_run32_eq)

def box27686_22_gram1651 : Tree 12 := .close 34 0x63b996b8b39898b663718621984096402130321096b898b661a564758273817380734031a62186217621602198402130321084a743a787a382a3a273217380737032a371
private theorem box27686_22_gram1651_checked : box27686_22_gram1651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1650_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1651_run (by decide +kernel)

private def box27686_22_gram1652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1650_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b686216021984096402130321096b884a798b66475617582a3a2738173807387a164718261403186217621602198402130321084a743a787a382a3a273817321738073a37143717031))).map Grid.toRows)
private def box27686_22_gram1652_run0 : Option (Grid 12) := box27686_22_gram1652_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1652_run0_eq : (box27686_22_gram1650_right.bind (run row27686Orientation.signs 32 0x6431649063b996b8b39898b686216021984096402130321096b884a798b66475617582a3a2738173807387a164718261403186217621602198402130321084a743a787a382a3a273817321738073a37143717031)) = box27686_22_gram1652_run0 := by decide +kernel

private def box27686_22_gram1652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1652_run0.bind (run row27686Orientation.signs 10 0x6431649063b996b8b39898b68621602198409640))).map Grid.toRows)
private def box27686_22_gram1652_run32 : Option (Grid 12) := box27686_22_gram1652_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1652_run32_eq : (box27686_22_gram1652_run0.bind (run row27686Orientation.signs 10 0x6431649063b996b8b39898b68621602198409640)) = box27686_22_gram1652_run32 := by decide +kernel

private theorem box27686_22_gram1652_run : box27686_22_gram1650_right.bind (run row27686Orientation.signs 42 0x6431649063b996b8b39898b686216021984096402130321096b884a798b66475617582a3a2738173807387a164718261403186217621602198402130321084a743a787a382a3a273817321738073a37143717031) = box27686_22_gram1652_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x6431649063b996b8b39898b686216021984096402130321096b884a798b66475617582a3a2738173807387a164718261403186217621602198402130321084a743a787a382a3a273817321738073a37143717031 box27686_22_gram1652_run0_eq (box27686_22_gram1652_run32_eq)

def box27686_22_gram1652 : Tree 12 := .close 42 0x6431649063b996b8b39898b686216021984096402130321096b884a798b66475617582a3a2738173807387a164718261403186217621602198402130321084a743a787a382a3a273817321738073a37143717031
private theorem box27686_22_gram1652_checked : box27686_22_gram1652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1650_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1652_run (by decide +kernel)

def box27686_22_gram1650 : Tree 12 := .split 20 0x8261817387a1964064758273817364a1867164714031a621602143a7617587a387a175a154a1a371 3 7 (48049963321352) box27686_22_gram1651 box27686_22_gram1652
private theorem box27686_22_gram1650_checked : box27686_22_gram1650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1649_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1650_run box27686_22_gram1650_left_eq box27686_22_gram1650_right_eq box27686_22_gram1651_checked box27686_22_gram1652_checked

private def box27686_22_gram1653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1649_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_22_gram1653_run0 : Option (Grid 12) := box27686_22_gram1653_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1653_run0_eq : (box27686_22_gram1649_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_22_gram1653_run0 := by decide +kernel

private theorem box27686_22_gram1653_run : box27686_22_gram1649_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_22_gram1653_run0 :=
  box27686_22_gram1653_run0_eq

private def box27686_22_gram1653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1653_run0 0 0 3 7 (48049963321352) false).map Grid.toRows)
private def box27686_22_gram1653_left : Option (Grid 12) := box27686_22_gram1653_leftRows.map Grid.ofRows
private theorem box27686_22_gram1653_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1653_run0 0 0 3 7 (48049963321352) false = box27686_22_gram1653_left := by decide +kernel

private def box27686_22_gram1653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1653_run0 0 0 3 7 (48049963321352) true).map Grid.toRows)
private def box27686_22_gram1653_right : Option (Grid 12) := box27686_22_gram1653_rightRows.map Grid.ofRows
private theorem box27686_22_gram1653_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1653_run0 0 0 3 7 (48049963321352) true = box27686_22_gram1653_right := by decide +kernel

private def box27686_22_gram1654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1653_left.bind (run row27686Orientation.signs 19 0x9574b7838273b16287a19731213032106175914382a1403176212130321043a787a32173a371))).map Grid.toRows)
private def box27686_22_gram1654_run0 : Option (Grid 12) := box27686_22_gram1654_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1654_run0_eq : (box27686_22_gram1653_left.bind (run row27686Orientation.signs 19 0x9574b7838273b16287a19731213032106175914382a1403176212130321043a787a32173a371)) = box27686_22_gram1654_run0 := by decide +kernel

private theorem box27686_22_gram1654_run : box27686_22_gram1653_left.bind (run row27686Orientation.signs 19 0x9574b7838273b16287a19731213032106175914382a1403176212130321043a787a32173a371) = box27686_22_gram1654_run0 :=
  box27686_22_gram1654_run0_eq

private def box27686_22_gram1654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1654_run0 0 0 1 7 (-31200358707072) false).map Grid.toRows)
private def box27686_22_gram1654_left : Option (Grid 12) := box27686_22_gram1654_leftRows.map Grid.ofRows
private theorem box27686_22_gram1654_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1654_run0 0 0 1 7 (-31200358707072) false = box27686_22_gram1654_left := by decide +kernel

private def box27686_22_gram1654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1654_run0 0 0 1 7 (-31200358707072) true).map Grid.toRows)
private def box27686_22_gram1654_right : Option (Grid 12) := box27686_22_gram1654_rightRows.map Grid.ofRows
private theorem box27686_22_gram1654_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1654_run0 0 0 1 7 (-31200358707072) true = box27686_22_gram1654_right := by decide +kernel

private def box27686_22_gram1655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1654_left.bind (run row27686Orientation.signs 32 0x91b898b681b6b1766175b193b781b3819671867197317621984084a7b1766175b79487a375a380a3b19381732173a073807391439043a37153714371973170317621))).map Grid.toRows)
private def box27686_22_gram1655_run0 : Option (Grid 12) := box27686_22_gram1655_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1655_run0_eq : (box27686_22_gram1654_left.bind (run row27686Orientation.signs 32 0x91b898b681b6b1766175b193b781b3819671867197317621984084a7b1766175b79487a375a380a3b19381732173a073807391439043a37153714371973170317621)) = box27686_22_gram1655_run0 := by decide +kernel

private def box27686_22_gram1655_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1655_run0.bind (run row27686Orientation.signs 1 0x91b8))).map Grid.toRows)
private def box27686_22_gram1655_run32 : Option (Grid 12) := box27686_22_gram1655_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1655_run32_eq : (box27686_22_gram1655_run0.bind (run row27686Orientation.signs 1 0x91b8)) = box27686_22_gram1655_run32 := by decide +kernel

private theorem box27686_22_gram1655_run : box27686_22_gram1654_left.bind (run row27686Orientation.signs 33 0x91b898b681b6b1766175b193b781b3819671867197317621984084a7b1766175b79487a375a380a3b19381732173a073807391439043a37153714371973170317621) = box27686_22_gram1655_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x91b898b681b6b1766175b193b781b3819671867197317621984084a7b1766175b79487a375a380a3b19381732173a073807391439043a37153714371973170317621 box27686_22_gram1655_run0_eq (box27686_22_gram1655_run32_eq)

def box27686_22_gram1655 : Tree 12 := .close 33 0x91b898b681b6b1766175b193b781b3819671867197317621984084a7b1766175b79487a375a380a3b19381732173a073807391439043a37153714371973170317621
private theorem box27686_22_gram1655_checked : box27686_22_gram1655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1654_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1655_run (by decide +kernel)

private def box27686_22_gram1656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1654_right.bind (run row27686Orientation.signs 30 0xb763b753b791b571b3716371537197317621b1766175b794b38475a3b193b7832173975395439143843287a175a184715471a3715371437142717621))).map Grid.toRows)
private def box27686_22_gram1656_run0 : Option (Grid 12) := box27686_22_gram1656_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1656_run0_eq : (box27686_22_gram1654_right.bind (run row27686Orientation.signs 30 0xb763b753b791b571b3716371537197317621b1766175b794b38475a3b193b7832173975395439143843287a175a184715471a3715371437142717621)) = box27686_22_gram1656_run0 := by decide +kernel

private theorem box27686_22_gram1656_run : box27686_22_gram1654_right.bind (run row27686Orientation.signs 30 0xb763b753b791b571b3716371537197317621b1766175b794b38475a3b193b7832173975395439143843287a175a184715471a3715371437142717621) = box27686_22_gram1656_run0 :=
  box27686_22_gram1656_run0_eq

def box27686_22_gram1656 : Tree 12 := .close 30 0xb763b753b791b571b3716371537197317621b1766175b794b38475a3b193b7832173975395439143843287a175a184715471a3715371437142717621
private theorem box27686_22_gram1656_checked : box27686_22_gram1656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1654_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1656_run (by decide +kernel)

def box27686_22_gram1654 : Tree 12 := .split 19 0x9574b7838273b16287a19731213032106175914382a1403176212130321043a787a32173a371 1 7 (-31200358707072) box27686_22_gram1655 box27686_22_gram1656
private theorem box27686_22_gram1654_checked : box27686_22_gram1654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1653_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1654_run box27686_22_gram1654_left_eq box27686_22_gram1654_right_eq box27686_22_gram1655_checked box27686_22_gram1656_checked

private def box27686_22_gram1657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1653_right.bind (run row27686Orientation.signs 10 0xb16287a161752130321043a787a321739143a371))).map Grid.toRows)
private def box27686_22_gram1657_run0 : Option (Grid 12) := box27686_22_gram1657_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1657_run0_eq : (box27686_22_gram1653_right.bind (run row27686Orientation.signs 10 0xb16287a161752130321043a787a321739143a371)) = box27686_22_gram1657_run0 := by decide +kernel

private theorem box27686_22_gram1657_run : box27686_22_gram1653_right.bind (run row27686Orientation.signs 10 0xb16287a161752130321043a787a321739143a371) = box27686_22_gram1657_run0 :=
  box27686_22_gram1657_run0_eq

private def box27686_22_gram1657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1657_run0 0 0 1 7 (-31200358707072) false).map Grid.toRows)
private def box27686_22_gram1657_left : Option (Grid 12) := box27686_22_gram1657_leftRows.map Grid.ofRows
private theorem box27686_22_gram1657_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1657_run0 0 0 1 7 (-31200358707072) false = box27686_22_gram1657_left := by decide +kernel

private def box27686_22_gram1657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1657_run0 0 0 1 7 (-31200358707072) true).map Grid.toRows)
private def box27686_22_gram1657_right : Option (Grid 12) := box27686_22_gram1657_rightRows.map Grid.ofRows
private theorem box27686_22_gram1657_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1657_run0 0 0 1 7 (-31200358707072) true = box27686_22_gram1657_right := by decide +kernel

private def box27686_22_gram1658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1657_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696718671637197317621984084a7617587a380a381732173a0738073914375a1a371437170317621))).map Grid.toRows)
private def box27686_22_gram1658_run0 : Option (Grid 12) := box27686_22_gram1658_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1658_run0_eq : (box27686_22_gram1657_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696718671637197317621984084a7617587a380a381732173a0738073914375a1a371437170317621)) = box27686_22_gram1658_run0 := by decide +kernel

private theorem box27686_22_gram1658_run : box27686_22_gram1657_left.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696718671637197317621984084a7617587a380a381732173a0738073914375a1a371437170317621) = box27686_22_gram1658_run0 :=
  box27686_22_gram1658_run0_eq

def box27686_22_gram1658 : Tree 12 := .close 24 0x63b996b8b39898b696718671637197317621984084a7617587a380a381732173a0738073914375a1a371437170317621
private theorem box27686_22_gram1658_checked : box27686_22_gram1658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1657_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1658_run (by decide +kernel)

private def box27686_22_gram1659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1657_right.bind (run row27686Orientation.signs 32 0x21b66175b265b593b193b2838273527321739543914387a175a154a1b381b571954143a7b1766175b794a17487a375a3b193b78381739743914387a1a4715471a3715371437197317621))).map Grid.toRows)
private def box27686_22_gram1659_run0 : Option (Grid 12) := box27686_22_gram1659_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1659_run0_eq : (box27686_22_gram1657_right.bind (run row27686Orientation.signs 32 0x21b66175b265b593b193b2838273527321739543914387a175a154a1b381b571954143a7b1766175b794a17487a375a3b193b78381739743914387a1a4715471a3715371437197317621)) = box27686_22_gram1659_run0 := by decide +kernel

private def box27686_22_gram1659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1659_run0.bind (run row27686Orientation.signs 5 0x21b66175b265b593b193))).map Grid.toRows)
private def box27686_22_gram1659_run32 : Option (Grid 12) := box27686_22_gram1659_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1659_run32_eq : (box27686_22_gram1659_run0.bind (run row27686Orientation.signs 5 0x21b66175b265b593b193)) = box27686_22_gram1659_run32 := by decide +kernel

private theorem box27686_22_gram1659_run : box27686_22_gram1657_right.bind (run row27686Orientation.signs 37 0x21b66175b265b593b193b2838273527321739543914387a175a154a1b381b571954143a7b1766175b794a17487a375a3b193b78381739743914387a1a4715471a3715371437197317621) = box27686_22_gram1659_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21b66175b265b593b193b2838273527321739543914387a175a154a1b381b571954143a7b1766175b794a17487a375a3b193b78381739743914387a1a4715471a3715371437197317621 box27686_22_gram1659_run0_eq (box27686_22_gram1659_run32_eq)

def box27686_22_gram1659 : Tree 12 := .close 37 0x21b66175b265b593b193b2838273527321739543914387a175a154a1b381b571954143a7b1766175b794a17487a375a3b193b78381739743914387a1a4715471a3715371437197317621
private theorem box27686_22_gram1659_checked : box27686_22_gram1659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1657_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1659_run (by decide +kernel)

def box27686_22_gram1657 : Tree 12 := .split 10 0xb16287a161752130321043a787a321739143a371 1 7 (-31200358707072) box27686_22_gram1658 box27686_22_gram1659
private theorem box27686_22_gram1657_checked : box27686_22_gram1657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1653_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1657_run box27686_22_gram1657_left_eq box27686_22_gram1657_right_eq box27686_22_gram1658_checked box27686_22_gram1659_checked

def box27686_22_gram1653 : Tree 12 := .split 1 0x75a1 3 7 (48049963321352) box27686_22_gram1654 box27686_22_gram1657
private theorem box27686_22_gram1653_checked : box27686_22_gram1653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1649_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1653_run box27686_22_gram1653_left_eq box27686_22_gram1653_right_eq box27686_22_gram1654_checked box27686_22_gram1657_checked

def box27686_22_gram1649 : Tree 12 := .split 12 0x762121303210617576212130321021733210217354714371 1 10 (127918485426350) box27686_22_gram1650 box27686_22_gram1653
private theorem box27686_22_gram1649_checked : box27686_22_gram1649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1641_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1649_run box27686_22_gram1649_left_eq box27686_22_gram1649_right_eq box27686_22_gram1650_checked box27686_22_gram1653_checked

def box27686_22_gram1641 : Tree 12 := .split 38 0x61a5a62161a5a62161a5a273a6212130321061a5a62161a5a2732173a6212130321061a5a2732173a65376536352213032105273217321303210217321306320321043a721736072a3715371 1 7 (-36904747009045) box27686_22_gram1642 box27686_22_gram1649
theorem box27686_22_gram1641_checked : box27686_22_gram1641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1640_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1641_run box27686_22_gram1641_left_eq box27686_22_gram1641_right_eq box27686_22_gram1642_checked box27686_22_gram1649_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
