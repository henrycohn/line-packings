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
private def box27686_22_gram1660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1640_right.bind (run row27686Orientation.signs 3 0x217343a7a371))).map Grid.toRows)
private def box27686_22_gram1660_run0 : Option (Grid 12) := box27686_22_gram1660_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1660_run0_eq : (box27686_22_gram1640_right.bind (run row27686Orientation.signs 3 0x217343a7a371)) = box27686_22_gram1660_run0 := by decide +kernel

private theorem box27686_22_gram1660_run : box27686_22_gram1640_right.bind (run row27686Orientation.signs 3 0x217343a7a371) = box27686_22_gram1660_run0 :=
  box27686_22_gram1660_run0_eq

private def box27686_22_gram1660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1660_run0 0 0 1 7 (-36904747009045) false).map Grid.toRows)
private def box27686_22_gram1660_left : Option (Grid 12) := box27686_22_gram1660_leftRows.map Grid.ofRows
private theorem box27686_22_gram1660_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1660_run0 0 0 1 7 (-36904747009045) false = box27686_22_gram1660_left := by decide +kernel

private def box27686_22_gram1660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1660_run0 0 0 1 7 (-36904747009045) true).map Grid.toRows)
private def box27686_22_gram1660_right : Option (Grid 12) := box27686_22_gram1660_rightRows.map Grid.ofRows
private theorem box27686_22_gram1660_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1660_run0 0 0 1 7 (-36904747009045) true = box27686_22_gram1660_right := by decide +kernel

private def box27686_22_gram1661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1660_left.bind (run row27686Orientation.signs 12 0x2173321021733210217353716372a07275a1437170313210))).map Grid.toRows)
private def box27686_22_gram1661_run0 : Option (Grid 12) := box27686_22_gram1661_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1661_run0_eq : (box27686_22_gram1660_left.bind (run row27686Orientation.signs 12 0x2173321021733210217353716372a07275a1437170313210)) = box27686_22_gram1661_run0 := by decide +kernel

private theorem box27686_22_gram1661_run : box27686_22_gram1660_left.bind (run row27686Orientation.signs 12 0x2173321021733210217353716372a07275a1437170313210) = box27686_22_gram1661_run0 :=
  box27686_22_gram1661_run0_eq

private def box27686_22_gram1661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1661_run0 0 0 1 10 (127918485426350) false).map Grid.toRows)
private def box27686_22_gram1661_left : Option (Grid 12) := box27686_22_gram1661_leftRows.map Grid.ofRows
private theorem box27686_22_gram1661_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1661_run0 0 0 1 10 (127918485426350) false = box27686_22_gram1661_left := by decide +kernel

private def box27686_22_gram1661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1661_run0 0 0 1 10 (127918485426350) true).map Grid.toRows)
private def box27686_22_gram1661_right : Option (Grid 12) := box27686_22_gram1661_rightRows.map Grid.ofRows
private theorem box27686_22_gram1661_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1661_run0 0 0 1 10 (127918485426350) true = box27686_22_gram1661_right := by decide +kernel

private def box27686_22_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1661_left.bind (run row27686Orientation.signs 32 0x617587a176216175762132106175762161a5817321737653635287a15341a621321061a5a273527381732173a65363525471537153414031321043a787a35273217375a154a1a471a3713210))).map Grid.toRows)
private def box27686_22_gram1662_run0 : Option (Grid 12) := box27686_22_gram1662_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1662_run0_eq : (box27686_22_gram1661_left.bind (run row27686Orientation.signs 32 0x617587a176216175762132106175762161a5817321737653635287a15341a621321061a5a273527381732173a65363525471537153414031321043a787a35273217375a154a1a471a3713210)) = box27686_22_gram1662_run0 := by decide +kernel

private def box27686_22_gram1662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1662_run0.bind (run row27686Orientation.signs 6 0x617587a17621617576213210))).map Grid.toRows)
private def box27686_22_gram1662_run32 : Option (Grid 12) := box27686_22_gram1662_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1662_run32_eq : (box27686_22_gram1662_run0.bind (run row27686Orientation.signs 6 0x617587a17621617576213210)) = box27686_22_gram1662_run32 := by decide +kernel

private theorem box27686_22_gram1662_run : box27686_22_gram1661_left.bind (run row27686Orientation.signs 38 0x617587a176216175762132106175762161a5817321737653635287a15341a621321061a5a273527381732173a65363525471537153414031321043a787a35273217375a154a1a471a3713210) = box27686_22_gram1662_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x617587a176216175762132106175762161a5817321737653635287a15341a621321061a5a273527381732173a65363525471537153414031321043a787a35273217375a154a1a471a3713210 box27686_22_gram1662_run0_eq (box27686_22_gram1662_run32_eq)

private def box27686_22_gram1662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1662_run32 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1662_left : Option (Grid 12) := box27686_22_gram1662_leftRows.map Grid.ofRows
private theorem box27686_22_gram1662_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1662_run32 0 0 3 7 (59900810191492) false = box27686_22_gram1662_left := by decide +kernel

private def box27686_22_gram1662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1662_run32 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1662_right : Option (Grid 12) := box27686_22_gram1662_rightRows.map Grid.ofRows
private theorem box27686_22_gram1662_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1662_run32 0 0 3 7 (59900810191492) true = box27686_22_gram1662_right := by decide +kernel

private def box27686_22_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1662_left.bind (run row27686Orientation.signs 32 0x21655273217361828261321086b996b898b6617582738173217387a196719731862176219840321084a787a382a3a273827381732173807391439043a37143717031))).map Grid.toRows)
private def box27686_22_gram1663_run0 : Option (Grid 12) := box27686_22_gram1663_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1663_run0_eq : (box27686_22_gram1662_left.bind (run row27686Orientation.signs 32 0x21655273217361828261321086b996b898b6617582738173217387a196719731862176219840321084a787a382a3a273827381732173807391439043a37143717031)) = box27686_22_gram1663_run0 := by decide +kernel

private def box27686_22_gram1663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1663_run0.bind (run row27686Orientation.signs 1 0x2165))).map Grid.toRows)
private def box27686_22_gram1663_run32 : Option (Grid 12) := box27686_22_gram1663_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1663_run32_eq : (box27686_22_gram1663_run0.bind (run row27686Orientation.signs 1 0x2165)) = box27686_22_gram1663_run32 := by decide +kernel

private theorem box27686_22_gram1663_run : box27686_22_gram1662_left.bind (run row27686Orientation.signs 33 0x21655273217361828261321086b996b898b6617582738173217387a196719731862176219840321084a787a382a3a273827381732173807391439043a37143717031) = box27686_22_gram1663_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x21655273217361828261321086b996b898b6617582738173217387a196719731862176219840321084a787a382a3a273827381732173807391439043a37143717031 box27686_22_gram1663_run0_eq (box27686_22_gram1663_run32_eq)

def box27686_22_gram1663 : Tree 12 := .close 33 0x21655273217361828261321086b996b898b6617582738173217387a196719731862176219840321084a787a382a3a273827381732173807391439043a37143717031
private theorem box27686_22_gram1663_checked : box27686_22_gram1663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1662_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1663_run (by decide +kernel)

private def box27686_22_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1662_right.bind (run row27686Orientation.signs 32 0x819798b687a39783a3828732967182619731862176219840321086b996b884a798b66175a2738273817321738073914387a182a196719731862176213270984084a743a787a382a3a27382738173217380739143a37143717031))).map Grid.toRows)
private def box27686_22_gram1664_run0 : Option (Grid 12) := box27686_22_gram1664_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1664_run0_eq : (box27686_22_gram1662_right.bind (run row27686Orientation.signs 32 0x819798b687a39783a3828732967182619731862176219840321086b996b884a798b66175a2738273817321738073914387a182a196719731862176213270984084a743a787a382a3a27382738173217380739143a37143717031)) = box27686_22_gram1664_run0 := by decide +kernel

private def box27686_22_gram1664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1664_run0.bind (run row27686Orientation.signs 13 0x819798b687a39783a38287329671826197318621762198403210))).map Grid.toRows)
private def box27686_22_gram1664_run32 : Option (Grid 12) := box27686_22_gram1664_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1664_run32_eq : (box27686_22_gram1664_run0.bind (run row27686Orientation.signs 13 0x819798b687a39783a38287329671826197318621762198403210)) = box27686_22_gram1664_run32 := by decide +kernel

private theorem box27686_22_gram1664_run : box27686_22_gram1662_right.bind (run row27686Orientation.signs 45 0x819798b687a39783a3828732967182619731862176219840321086b996b884a798b66175a2738273817321738073914387a182a196719731862176213270984084a743a787a382a3a27382738173217380739143a37143717031) = box27686_22_gram1664_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x819798b687a39783a3828732967182619731862176219840321086b996b884a798b66175a2738273817321738073914387a182a196719731862176213270984084a743a787a382a3a27382738173217380739143a37143717031 box27686_22_gram1664_run0_eq (box27686_22_gram1664_run32_eq)

def box27686_22_gram1664 : Tree 12 := .close 45 0x819798b687a39783a3828732967182619731862176219840321086b996b884a798b66175a2738273817321738073914387a182a196719731862176213270984084a743a787a382a3a27382738173217380739143a37143717031
private theorem box27686_22_gram1664_checked : box27686_22_gram1664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1662_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1664_run (by decide +kernel)

def box27686_22_gram1662 : Tree 12 := .split 38 0x617587a176216175762132106175762161a5817321737653635287a15341a621321061a5a273527381732173a65363525471537153414031321043a787a35273217375a154a1a471a3713210 3 7 (59900810191492) box27686_22_gram1663 box27686_22_gram1664
private theorem box27686_22_gram1662_checked : box27686_22_gram1662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1661_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1662_run box27686_22_gram1662_left_eq box27686_22_gram1662_right_eq box27686_22_gram1663_checked box27686_22_gram1664_checked

private def box27686_22_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1661_right.bind (run row27686Orientation.signs 12 0x217332a061a5a073a65376536352a273527375a1a471a371))).map Grid.toRows)
private def box27686_22_gram1665_run0 : Option (Grid 12) := box27686_22_gram1665_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1665_run0_eq : (box27686_22_gram1661_right.bind (run row27686Orientation.signs 12 0x217332a061a5a073a65376536352a273527375a1a471a371)) = box27686_22_gram1665_run0 := by decide +kernel

private theorem box27686_22_gram1665_run : box27686_22_gram1661_right.bind (run row27686Orientation.signs 12 0x217332a061a5a073a65376536352a273527375a1a471a371) = box27686_22_gram1665_run0 :=
  box27686_22_gram1665_run0_eq

private def box27686_22_gram1665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1665_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1665_left : Option (Grid 12) := box27686_22_gram1665_leftRows.map Grid.ofRows
private theorem box27686_22_gram1665_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1665_run0 0 0 3 7 (59900810191492) false = box27686_22_gram1665_left := by decide +kernel

private def box27686_22_gram1665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1665_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1665_right : Option (Grid 12) := box27686_22_gram1665_rightRows.map Grid.ofRows
private theorem box27686_22_gram1665_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1665_run0 0 0 3 7 (59900810191492) true = box27686_22_gram1665_right := by decide +kernel

private def box27686_22_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1665_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371984086b996b884a798b6617587a1967186217621984084a76175827381732173807387a182a197314031762132a043a7617587a3a2732173a0739143a072a371437170317621))).map Grid.toRows)
private def box27686_22_gram1666_run0 : Option (Grid 12) := box27686_22_gram1666_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1666_run0_eq : (box27686_22_gram1665_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696716371984086b996b884a798b6617587a1967186217621984084a76175827381732173807387a182a197314031762132a043a7617587a3a2732173a0739143a072a371437170317621)) = box27686_22_gram1666_run0 := by decide +kernel

private def box27686_22_gram1666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1666_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696716371984086b996b8))).map Grid.toRows)
private def box27686_22_gram1666_run32 : Option (Grid 12) := box27686_22_gram1666_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1666_run32_eq : (box27686_22_gram1666_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b696716371984086b996b8)) = box27686_22_gram1666_run32 := by decide +kernel

private theorem box27686_22_gram1666_run : box27686_22_gram1665_left.bind (run row27686Orientation.signs 41 0x63b996b8b39898b696716371984086b996b884a798b6617587a1967186217621984084a76175827381732173807387a182a197314031762132a043a7617587a3a2732173a0739143a072a371437170317621) = box27686_22_gram1666_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b696716371984086b996b884a798b6617587a1967186217621984084a76175827381732173807387a182a197314031762132a043a7617587a3a2732173a0739143a072a371437170317621 box27686_22_gram1666_run0_eq (box27686_22_gram1666_run32_eq)

def box27686_22_gram1666 : Tree 12 := .close 41 0x63b996b8b39898b696716371984086b996b884a798b6617587a1967186217621984084a76175827381732173807387a182a197314031762132a043a7617587a3a2732173a0739143a072a371437170317621
private theorem box27686_22_gram1666_checked : box27686_22_gram1666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1665_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1666_run (by decide +kernel)

private def box27686_22_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1665_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661758273967197318621762198a032a0a9406175a273827381732173a0738073914387a1705150314031762132a0617587a3a2732173a0735073a072a3715371437170317621))).map Grid.toRows)
private def box27686_22_gram1667_run0 : Option (Grid 12) := box27686_22_gram1667_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1667_run0_eq : (box27686_22_gram1665_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b661758273967197318621762198a032a0a9406175a273827381732173a0738073914387a1705150314031762132a0617587a3a2732173a0735073a072a3715371437170317621)) = box27686_22_gram1667_run0 := by decide +kernel

private def box27686_22_gram1667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1667_run0.bind (run row27686Orientation.signs 9 0x81628132826186b996b898b6617582739671))).map Grid.toRows)
private def box27686_22_gram1667_run32 : Option (Grid 12) := box27686_22_gram1667_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1667_run32_eq : (box27686_22_gram1667_run0.bind (run row27686Orientation.signs 9 0x81628132826186b996b898b6617582739671)) = box27686_22_gram1667_run32 := by decide +kernel

private theorem box27686_22_gram1667_run : box27686_22_gram1665_right.bind (run row27686Orientation.signs 41 0x81628132826186b996b898b661758273967197318621762198a032a0a9406175a273827381732173a0738073914387a1705150314031762132a0617587a3a2732173a0735073a072a3715371437170317621) = box27686_22_gram1667_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x81628132826186b996b898b661758273967197318621762198a032a0a9406175a273827381732173a0738073914387a1705150314031762132a0617587a3a2732173a0735073a072a3715371437170317621 box27686_22_gram1667_run0_eq (box27686_22_gram1667_run32_eq)

def box27686_22_gram1667 : Tree 12 := .close 41 0x81628132826186b996b898b661758273967197318621762198a032a0a9406175a273827381732173a0738073914387a1705150314031762132a0617587a3a2732173a0735073a072a3715371437170317621
private theorem box27686_22_gram1667_checked : box27686_22_gram1667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1665_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1667_run (by decide +kernel)

def box27686_22_gram1665 : Tree 12 := .split 12 0x217332a061a5a073a65376536352a273527375a1a471a371 3 7 (59900810191492) box27686_22_gram1666 box27686_22_gram1667
private theorem box27686_22_gram1665_checked : box27686_22_gram1665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1661_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1665_run box27686_22_gram1665_left_eq box27686_22_gram1665_right_eq box27686_22_gram1666_checked box27686_22_gram1667_checked

def box27686_22_gram1661 : Tree 12 := .split 12 0x2173321021733210217353716372a07275a1437170313210 1 10 (127918485426350) box27686_22_gram1662 box27686_22_gram1665
private theorem box27686_22_gram1661_checked : box27686_22_gram1661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1660_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1661_run box27686_22_gram1661_left_eq box27686_22_gram1661_right_eq box27686_22_gram1662_checked box27686_22_gram1665_checked

private def box27686_22_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1660_right.bind (run row27686Orientation.signs 28 0x321076212130321061757621213032102130321061a52173a6537653635240316320321043a752732173607275a15471a371537143713210))).map Grid.toRows)
private def box27686_22_gram1668_run0 : Option (Grid 12) := box27686_22_gram1668_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1668_run0_eq : (box27686_22_gram1660_right.bind (run row27686Orientation.signs 28 0x321076212130321061757621213032102130321061a52173a6537653635240316320321043a752732173607275a15471a371537143713210)) = box27686_22_gram1668_run0 := by decide +kernel

private theorem box27686_22_gram1668_run : box27686_22_gram1660_right.bind (run row27686Orientation.signs 28 0x321076212130321061757621213032102130321061a52173a6537653635240316320321043a752732173607275a15471a371537143713210) = box27686_22_gram1668_run0 :=
  box27686_22_gram1668_run0_eq

private def box27686_22_gram1668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1668_run0 0 0 1 10 (127918485426350) false).map Grid.toRows)
private def box27686_22_gram1668_left : Option (Grid 12) := box27686_22_gram1668_leftRows.map Grid.ofRows
private theorem box27686_22_gram1668_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1668_run0 0 0 1 10 (127918485426350) false = box27686_22_gram1668_left := by decide +kernel

private def box27686_22_gram1668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1668_run0 0 0 1 10 (127918485426350) true).map Grid.toRows)
private def box27686_22_gram1668_right : Option (Grid 12) := box27686_22_gram1668_rightRows.map Grid.ofRows
private theorem box27686_22_gram1668_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1668_run0 0 0 1 10 (127918485426350) true = box27686_22_gram1668_right := by decide +kernel

private def box27686_22_gram1669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1668_left.bind (run row27686Orientation.signs 22 0x87a196408173605287a1503164a5527381735073647153719541a621617587a3a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram1669_run0 : Option (Grid 12) := box27686_22_gram1669_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1669_run0_eq : (box27686_22_gram1668_left.bind (run row27686Orientation.signs 22 0x87a196408173605287a1503164a5527381735073647153719541a621617587a3a27387a175a154a1a471a371)) = box27686_22_gram1669_run0 := by decide +kernel

private theorem box27686_22_gram1669_run : box27686_22_gram1668_left.bind (run row27686Orientation.signs 22 0x87a196408173605287a1503164a5527381735073647153719541a621617587a3a27387a175a154a1a471a371) = box27686_22_gram1669_run0 :=
  box27686_22_gram1669_run0_eq

private def box27686_22_gram1669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1669_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1669_left : Option (Grid 12) := box27686_22_gram1669_leftRows.map Grid.ofRows
private theorem box27686_22_gram1669_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1669_run0 0 0 3 7 (59900810191492) false = box27686_22_gram1669_left := by decide +kernel

private def box27686_22_gram1669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1669_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1669_right : Option (Grid 12) := box27686_22_gram1669_rightRows.map Grid.ofRows
private theorem box27686_22_gram1669_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1669_run0 0 0 3 7 (59900810191492) true = box27686_22_gram1669_right := by decide +kernel

private def box27686_22_gram1670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1669_left.bind (run row27686Orientation.signs 32 0x64906480846086b996b898b696718471862176216490984086b996b898b66175827321739753605284a19671867182619541973176219840321096b861755273817321738073975395439143867150314031762198402130321084a743a787a382a3817321738073a37153717031))).map Grid.toRows)
private def box27686_22_gram1670_run0 : Option (Grid 12) := box27686_22_gram1670_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1670_run0_eq : (box27686_22_gram1669_left.bind (run row27686Orientation.signs 32 0x64906480846086b996b898b696718471862176216490984086b996b898b66175827321739753605284a19671867182619541973176219840321096b861755273817321738073975395439143867150314031762198402130321084a743a787a382a3817321738073a37153717031)) = box27686_22_gram1670_run0 := by decide +kernel

private def box27686_22_gram1670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1670_run0.bind (run row27686Orientation.signs 23 0x64906480846086b996b898b696718471862176216490984086b996b898b66175827321739753605284a196718671))).map Grid.toRows)
private def box27686_22_gram1670_run32 : Option (Grid 12) := box27686_22_gram1670_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1670_run32_eq : (box27686_22_gram1670_run0.bind (run row27686Orientation.signs 23 0x64906480846086b996b898b696718471862176216490984086b996b898b66175827321739753605284a196718671)) = box27686_22_gram1670_run32 := by decide +kernel

private theorem box27686_22_gram1670_run : box27686_22_gram1669_left.bind (run row27686Orientation.signs 55 0x64906480846086b996b898b696718471862176216490984086b996b898b66175827321739753605284a19671867182619541973176219840321096b861755273817321738073975395439143867150314031762198402130321084a743a787a382a3817321738073a37153717031) = box27686_22_gram1670_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x64906480846086b996b898b696718471862176216490984086b996b898b66175827321739753605284a19671867182619541973176219840321096b861755273817321738073975395439143867150314031762198402130321084a743a787a382a3817321738073a37153717031 box27686_22_gram1670_run0_eq (box27686_22_gram1670_run32_eq)

def box27686_22_gram1670 : Tree 12 := .close 55 0x64906480846086b996b898b696718471862176216490984086b996b898b66175827321739753605284a19671867182619541973176219840321096b861755273817321738073975395439143867150314031762198402130321084a743a787a382a3817321738073a37153717031
private theorem box27686_22_gram1670_checked : box27686_22_gram1670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1669_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1670_run (by decide +kernel)

private def box27686_22_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1669_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967575a39783a382768186716371826176219840321086b996b898b696756175a273827381732173975387a184a186719541973176219840321096b884a798b696756175957481732173807397539543914387a186719731403176219840321084a743a787a38173217380739143a37143717031))).map Grid.toRows)
private def box27686_22_gram1671_run0 : Option (Grid 12) := box27686_22_gram1671_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1671_run0_eq : (box27686_22_gram1669_right.bind (run row27686Orientation.signs 32 0x63b8b39898b6967575a39783a382768186716371826176219840321086b996b898b696756175a273827381732173975387a184a186719541973176219840321096b884a798b696756175957481732173807397539543914387a186719731403176219840321084a743a787a38173217380739143a37143717031)) = box27686_22_gram1671_run0 := by decide +kernel

private def box27686_22_gram1671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1671_run0.bind (run row27686Orientation.signs 29 0x63b8b39898b6967575a39783a382768186716371826176219840321086b996b898b696756175a273827381732173975387a184a1867195419731))).map Grid.toRows)
private def box27686_22_gram1671_run32 : Option (Grid 12) := box27686_22_gram1671_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1671_run32_eq : (box27686_22_gram1671_run0.bind (run row27686Orientation.signs 29 0x63b8b39898b6967575a39783a382768186716371826176219840321086b996b898b696756175a273827381732173975387a184a1867195419731)) = box27686_22_gram1671_run32 := by decide +kernel

private theorem box27686_22_gram1671_run : box27686_22_gram1669_right.bind (run row27686Orientation.signs 61 0x63b8b39898b6967575a39783a382768186716371826176219840321086b996b898b696756175a273827381732173975387a184a186719541973176219840321096b884a798b696756175957481732173807397539543914387a186719731403176219840321084a743a787a38173217380739143a37143717031) = box27686_22_gram1671_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x63b8b39898b6967575a39783a382768186716371826176219840321086b996b898b696756175a273827381732173975387a184a186719541973176219840321096b884a798b696756175957481732173807397539543914387a186719731403176219840321084a743a787a38173217380739143a37143717031 box27686_22_gram1671_run0_eq (box27686_22_gram1671_run32_eq)

def box27686_22_gram1671 : Tree 12 := .close 61 0x63b8b39898b6967575a39783a382768186716371826176219840321086b996b898b696756175a273827381732173975387a184a186719541973176219840321096b884a798b696756175957481732173807397539543914387a186719731403176219840321084a743a787a38173217380739143a37143717031
private theorem box27686_22_gram1671_checked : box27686_22_gram1671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1669_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1671_run (by decide +kernel)

def box27686_22_gram1669 : Tree 12 := .split 22 0x87a196408173605287a1503164a5527381735073647153719541a621617587a3a27387a175a154a1a471a371 3 7 (59900810191492) box27686_22_gram1670 box27686_22_gram1671
private theorem box27686_22_gram1669_checked : box27686_22_gram1669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1668_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1669_run box27686_22_gram1669_left_eq box27686_22_gram1669_right_eq box27686_22_gram1670_checked box27686_22_gram1671_checked

private def box27686_22_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1668_right.bind (run row27686Orientation.signs 5 0x5371617587a175a154a1))).map Grid.toRows)
private def box27686_22_gram1672_run0 : Option (Grid 12) := box27686_22_gram1672_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1672_run0_eq : (box27686_22_gram1668_right.bind (run row27686Orientation.signs 5 0x5371617587a175a154a1)) = box27686_22_gram1672_run0 := by decide +kernel

private theorem box27686_22_gram1672_run : box27686_22_gram1668_right.bind (run row27686Orientation.signs 5 0x5371617587a175a154a1) = box27686_22_gram1672_run0 :=
  box27686_22_gram1672_run0_eq

private def box27686_22_gram1672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1672_run0 0 0 3 7 (59900810191492) false).map Grid.toRows)
private def box27686_22_gram1672_left : Option (Grid 12) := box27686_22_gram1672_leftRows.map Grid.ofRows
private theorem box27686_22_gram1672_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1672_run0 0 0 3 7 (59900810191492) false = box27686_22_gram1672_left := by decide +kernel

private def box27686_22_gram1672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1672_run0 0 0 3 7 (59900810191492) true).map Grid.toRows)
private def box27686_22_gram1672_right : Option (Grid 12) := box27686_22_gram1672_rightRows.map Grid.ofRows
private theorem box27686_22_gram1672_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1672_run0 0 0 3 7 (59900810191492) true = box27686_22_gram1672_right := by decide +kernel

private def box27686_22_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1672_left.bind (run row27686Orientation.signs 15 0xb162b1756175762181732173914332a043a787a3a273a073a072a3717031))).map Grid.toRows)
private def box27686_22_gram1673_run0 : Option (Grid 12) := box27686_22_gram1673_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1673_run0_eq : (box27686_22_gram1672_left.bind (run row27686Orientation.signs 15 0xb162b1756175762181732173914332a043a787a3a273a073a072a3717031)) = box27686_22_gram1673_run0 := by decide +kernel

private theorem box27686_22_gram1673_run : box27686_22_gram1672_left.bind (run row27686Orientation.signs 15 0xb162b1756175762181732173914332a043a787a3a273a073a072a3717031) = box27686_22_gram1673_run0 :=
  box27686_22_gram1673_run0_eq

private def box27686_22_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1673_run0 0 0 1 7 (-31200358707072) false).map Grid.toRows)
private def box27686_22_gram1673_left : Option (Grid 12) := box27686_22_gram1673_leftRows.map Grid.ofRows
private theorem box27686_22_gram1673_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1673_run0 0 0 1 7 (-31200358707072) false = box27686_22_gram1673_left := by decide +kernel

private def box27686_22_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1673_run0 0 0 1 7 (-31200358707072) true).map Grid.toRows)
private def box27686_22_gram1673_right : Option (Grid 12) := box27686_22_gram1673_rightRows.map Grid.ofRows
private theorem box27686_22_gram1673_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1673_run0 0 0 1 7 (-31200358707072) true = box27686_22_gram1673_right := by decide +kernel

private def box27686_22_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1673_left.bind (run row27686Orientation.signs 21 0x96b898b6967186719731762198a0a9406175a97487a380a32173a07380739143904375a1a37143717031))).map Grid.toRows)
private def box27686_22_gram1674_run0 : Option (Grid 12) := box27686_22_gram1674_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1674_run0_eq : (box27686_22_gram1673_left.bind (run row27686Orientation.signs 21 0x96b898b6967186719731762198a0a9406175a97487a380a32173a07380739143904375a1a37143717031)) = box27686_22_gram1674_run0 := by decide +kernel

private theorem box27686_22_gram1674_run : box27686_22_gram1673_left.bind (run row27686Orientation.signs 21 0x96b898b6967186719731762198a0a9406175a97487a380a32173a07380739143904375a1a37143717031) = box27686_22_gram1674_run0 :=
  box27686_22_gram1674_run0_eq

def box27686_22_gram1674 : Tree 12 := .close 21 0x96b898b6967186719731762198a0a9406175a97487a380a32173a07380739143904375a1a37143717031
private theorem box27686_22_gram1674_checked : box27686_22_gram1674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1673_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1674_run (by decide +kernel)

private def box27686_22_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1673_right.bind (run row27686Orientation.signs 32 0x21b6b176b265b593b193b2838273527321739143b781b381b5419541534132a043a782a7b176b1756175b79487a397439143a07287a175a1b7815471a37153714371973170317621))).map Grid.toRows)
private def box27686_22_gram1675_run0 : Option (Grid 12) := box27686_22_gram1675_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1675_run0_eq : (box27686_22_gram1673_right.bind (run row27686Orientation.signs 32 0x21b6b176b265b593b193b2838273527321739143b781b381b5419541534132a043a782a7b176b1756175b79487a397439143a07287a175a1b7815471a37153714371973170317621)) = box27686_22_gram1675_run0 := by decide +kernel

private def box27686_22_gram1675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1675_run0.bind (run row27686Orientation.signs 4 0x21b6b176b265b593))).map Grid.toRows)
private def box27686_22_gram1675_run32 : Option (Grid 12) := box27686_22_gram1675_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1675_run32_eq : (box27686_22_gram1675_run0.bind (run row27686Orientation.signs 4 0x21b6b176b265b593)) = box27686_22_gram1675_run32 := by decide +kernel

private theorem box27686_22_gram1675_run : box27686_22_gram1673_right.bind (run row27686Orientation.signs 36 0x21b6b176b265b593b193b2838273527321739143b781b381b5419541534132a043a782a7b176b1756175b79487a397439143a07287a175a1b7815471a37153714371973170317621) = box27686_22_gram1675_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x21b6b176b265b593b193b2838273527321739143b781b381b5419541534132a043a782a7b176b1756175b79487a397439143a07287a175a1b7815471a37153714371973170317621 box27686_22_gram1675_run0_eq (box27686_22_gram1675_run32_eq)

def box27686_22_gram1675 : Tree 12 := .close 36 0x21b6b176b265b593b193b2838273527321739143b781b381b5419541534132a043a782a7b176b1756175b79487a397439143a07287a175a1b7815471a37153714371973170317621
private theorem box27686_22_gram1675_checked : box27686_22_gram1675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1673_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1675_run (by decide +kernel)

def box27686_22_gram1673 : Tree 12 := .split 15 0xb162b1756175762181732173914332a043a787a3a273a073a072a3717031 1 7 (-31200358707072) box27686_22_gram1674 box27686_22_gram1675
private theorem box27686_22_gram1673_checked : box27686_22_gram1673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1672_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1673_run box27686_22_gram1673_left_eq box27686_22_gram1673_right_eq box27686_22_gram1674_checked box27686_22_gram1675_checked

private def box27686_22_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1672_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582a38173a372967197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a1954153414031762132a043a787a3a2732173a073a072a37143717031))).map Grid.toRows)
private def box27686_22_gram1676_run0 : Option (Grid 12) := box27686_22_gram1676_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1676_run0_eq : (box27686_22_gram1672_right.bind (run row27686Orientation.signs 32 0x81628132826186b996b898b6617582a38173a372967197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a1954153414031762132a043a787a3a2732173a073a072a37143717031)) = box27686_22_gram1676_run0 := by decide +kernel

private def box27686_22_gram1676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1676_run0.bind (run row27686Orientation.signs 14 0x81628132826186b996b898b6617582a38173a3729671973186217621))).map Grid.toRows)
private def box27686_22_gram1676_run32 : Option (Grid 12) := box27686_22_gram1676_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1676_run32_eq : (box27686_22_gram1676_run0.bind (run row27686Orientation.signs 14 0x81628132826186b996b898b6617582a38173a3729671973186217621)) = box27686_22_gram1676_run32 := by decide +kernel

private theorem box27686_22_gram1676_run : box27686_22_gram1672_right.bind (run row27686Orientation.signs 46 0x81628132826186b996b898b6617582a38173a372967197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a1954153414031762132a043a787a3a2732173a073a072a37143717031) = box27686_22_gram1676_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x81628132826186b996b898b6617582a38173a372967197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a1954153414031762132a043a787a3a2732173a073a072a37143717031 box27686_22_gram1676_run0_eq (box27686_22_gram1676_run32_eq)

def box27686_22_gram1676 : Tree 12 := .close 46 0x81628132826186b996b898b6617582a38173a372967197318621762132a0984084a7617587a382a380a3a273827381732173a0738073975395439143a37282a1954153414031762132a043a787a3a2732173a073a072a37143717031
private theorem box27686_22_gram1676_checked : box27686_22_gram1676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1672_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1676_run (by decide +kernel)

def box27686_22_gram1672 : Tree 12 := .split 5 0x5371617587a175a154a1 3 7 (59900810191492) box27686_22_gram1673 box27686_22_gram1676
private theorem box27686_22_gram1672_checked : box27686_22_gram1672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1668_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1672_run box27686_22_gram1672_left_eq box27686_22_gram1672_right_eq box27686_22_gram1673_checked box27686_22_gram1676_checked

def box27686_22_gram1668 : Tree 12 := .split 28 0x321076212130321061757621213032102130321061a52173a6537653635240316320321043a752732173607275a15471a371537143713210 1 10 (127918485426350) box27686_22_gram1669 box27686_22_gram1672
private theorem box27686_22_gram1668_checked : box27686_22_gram1668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1660_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1668_run box27686_22_gram1668_left_eq box27686_22_gram1668_right_eq box27686_22_gram1669_checked box27686_22_gram1672_checked

def box27686_22_gram1660 : Tree 12 := .split 3 0x217343a7a371 1 7 (-36904747009045) box27686_22_gram1661 box27686_22_gram1668
theorem box27686_22_gram1660_checked : box27686_22_gram1660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1640_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1660_run box27686_22_gram1660_left_eq box27686_22_gram1660_right_eq box27686_22_gram1661_checked box27686_22_gram1668_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
