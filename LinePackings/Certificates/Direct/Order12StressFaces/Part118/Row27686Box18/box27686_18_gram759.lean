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
private def box27686_18_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram743_right.bind (run row27686Orientation.signs 7 0x2130321021733210217332102130))).map Grid.toRows)
private def box27686_18_gram759_run0 : Option (Grid 12) := box27686_18_gram759_run0Rows.map Grid.ofRows
private theorem box27686_18_gram759_run0_eq : (box27686_18_gram743_right.bind (run row27686Orientation.signs 7 0x2130321021733210217332102130)) = box27686_18_gram759_run0 := by decide +kernel

private theorem box27686_18_gram759_run : box27686_18_gram743_right.bind (run row27686Orientation.signs 7 0x2130321021733210217332102130) = box27686_18_gram759_run0 :=
  box27686_18_gram759_run0_eq

private def box27686_18_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram759_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram759_left : Option (Grid 12) := box27686_18_gram759_leftRows.map Grid.ofRows
private theorem box27686_18_gram759_left_eq : splitChild? row27686Orientation.signs box27686_18_gram759_run0 0 0 1 10 (92309950884086) false = box27686_18_gram759_left := by decide +kernel

private def box27686_18_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram759_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram759_right : Option (Grid 12) := box27686_18_gram759_rightRows.map Grid.ofRows
private theorem box27686_18_gram759_right_eq : splitChild? row27686Orientation.signs box27686_18_gram759_run0 0 0 1 10 (92309950884086) true = box27686_18_gram759_right := by decide +kernel

private def box27686_18_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram759_left.bind (run row27686Orientation.signs 10 0x321021303210217321303210217375a121303210))).map Grid.toRows)
private def box27686_18_gram760_run0 : Option (Grid 12) := box27686_18_gram760_run0Rows.map Grid.ofRows
private theorem box27686_18_gram760_run0_eq : (box27686_18_gram759_left.bind (run row27686Orientation.signs 10 0x321021303210217321303210217375a121303210)) = box27686_18_gram760_run0 := by decide +kernel

private theorem box27686_18_gram760_run : box27686_18_gram759_left.bind (run row27686Orientation.signs 10 0x321021303210217321303210217375a121303210) = box27686_18_gram760_run0 :=
  box27686_18_gram760_run0_eq

private def box27686_18_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram760_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram760_left : Option (Grid 12) := box27686_18_gram760_leftRows.map Grid.ofRows
private theorem box27686_18_gram760_left_eq : splitChild? row27686Orientation.signs box27686_18_gram760_run0 0 0 3 7 (52482361949914) false = box27686_18_gram760_left := by decide +kernel

private def box27686_18_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram760_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram760_right : Option (Grid 12) := box27686_18_gram760_rightRows.map Grid.ofRows
private theorem box27686_18_gram760_right_eq : splitChild? row27686Orientation.signs box27686_18_gram760_run0 0 0 3 7 (52482361949914) true = box27686_18_gram760_right := by decide +kernel

private def box27686_18_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram760_left.bind (run row27686Orientation.signs 25 0x817387a184909830213032105273817321738073703287a1213032108173217321303210637221303210217387a184715371))).map Grid.toRows)
private def box27686_18_gram761_run0 : Option (Grid 12) := box27686_18_gram761_run0Rows.map Grid.ofRows
private theorem box27686_18_gram761_run0_eq : (box27686_18_gram760_left.bind (run row27686Orientation.signs 25 0x817387a184909830213032105273817321738073703287a1213032108173217321303210637221303210217387a184715371)) = box27686_18_gram761_run0 := by decide +kernel

private theorem box27686_18_gram761_run : box27686_18_gram760_left.bind (run row27686Orientation.signs 25 0x817387a184909830213032105273817321738073703287a1213032108173217321303210637221303210217387a184715371) = box27686_18_gram761_run0 :=
  box27686_18_gram761_run0_eq

private def box27686_18_gram761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram761_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram761_left : Option (Grid 12) := box27686_18_gram761_leftRows.map Grid.ofRows
private theorem box27686_18_gram761_left_eq : splitChild? row27686Orientation.signs box27686_18_gram761_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram761_left := by decide +kernel

private def box27686_18_gram761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram761_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram761_right : Option (Grid 12) := box27686_18_gram761_rightRows.map Grid.ofRows
private theorem box27686_18_gram761_right_eq : splitChild? row27686Orientation.signs box27686_18_gram761_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram761_right := by decide +kernel

private def box27686_18_gram762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram761_left.bind (run row27686Orientation.signs 32 0x618261727632768186b963b996b8b39861a58173a653635287a198719671973186217621918061a5917497838273527381738073a6537653635287a15371984084a75273817387a175a1a471a37153717031))).map Grid.toRows)
private def box27686_18_gram762_run0 : Option (Grid 12) := box27686_18_gram762_run0Rows.map Grid.ofRows
private theorem box27686_18_gram762_run0_eq : (box27686_18_gram761_left.bind (run row27686Orientation.signs 32 0x618261727632768186b963b996b8b39861a58173a653635287a198719671973186217621918061a5917497838273527381738073a6537653635287a15371984084a75273817387a175a1a471a37153717031)) = box27686_18_gram762_run0 := by decide +kernel

private def box27686_18_gram762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram762_run0.bind (run row27686Orientation.signs 9 0x618261727632768186b963b996b8b39861a5))).map Grid.toRows)
private def box27686_18_gram762_run32 : Option (Grid 12) := box27686_18_gram762_run32Rows.map Grid.ofRows
private theorem box27686_18_gram762_run32_eq : (box27686_18_gram762_run0.bind (run row27686Orientation.signs 9 0x618261727632768186b963b996b8b39861a5)) = box27686_18_gram762_run32 := by decide +kernel

private theorem box27686_18_gram762_run : box27686_18_gram761_left.bind (run row27686Orientation.signs 41 0x618261727632768186b963b996b8b39861a58173a653635287a198719671973186217621918061a5917497838273527381738073a6537653635287a15371984084a75273817387a175a1a471a37153717031) = box27686_18_gram762_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x618261727632768186b963b996b8b39861a58173a653635287a198719671973186217621918061a5917497838273527381738073a6537653635287a15371984084a75273817387a175a1a471a37153717031 box27686_18_gram762_run0_eq (box27686_18_gram762_run32_eq)

def box27686_18_gram762 : Tree 12 := .close 41 0x618261727632768186b963b996b8b39861a58173a653635287a198719671973186217621918061a5917497838273527381738073a6537653635287a15371984084a75273817387a175a1a471a37153717031
private theorem box27686_18_gram762_checked : box27686_18_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram761_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram762_run (by decide +kernel)

private def box27686_18_gram763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram761_right.bind (run row27686Orientation.signs 32 0x81766175763287a163878173635287a1862176212130321063a8a685617585735273a621862176212130321061a5a273827381732173a6537653635287a175a1a3715371))).map Grid.toRows)
private def box27686_18_gram763_run0 : Option (Grid 12) := box27686_18_gram763_run0Rows.map Grid.ofRows
private theorem box27686_18_gram763_run0_eq : (box27686_18_gram761_right.bind (run row27686Orientation.signs 32 0x81766175763287a163878173635287a1862176212130321063a8a685617585735273a621862176212130321061a5a273827381732173a6537653635287a175a1a3715371)) = box27686_18_gram763_run0 := by decide +kernel

private def box27686_18_gram763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram763_run0.bind (run row27686Orientation.signs 2 0x81766175))).map Grid.toRows)
private def box27686_18_gram763_run32 : Option (Grid 12) := box27686_18_gram763_run32Rows.map Grid.ofRows
private theorem box27686_18_gram763_run32_eq : (box27686_18_gram763_run0.bind (run row27686Orientation.signs 2 0x81766175)) = box27686_18_gram763_run32 := by decide +kernel

private theorem box27686_18_gram763_run : box27686_18_gram761_right.bind (run row27686Orientation.signs 34 0x81766175763287a163878173635287a1862176212130321063a8a685617585735273a621862176212130321061a5a273827381732173a6537653635287a175a1a3715371) = box27686_18_gram763_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x81766175763287a163878173635287a1862176212130321063a8a685617585735273a621862176212130321061a5a273827381732173a6537653635287a175a1a3715371 box27686_18_gram763_run0_eq (box27686_18_gram763_run32_eq)

def box27686_18_gram763 : Tree 12 := .close 34 0x81766175763287a163878173635287a1862176212130321063a8a685617585735273a621862176212130321061a5a273827381732173a6537653635287a175a1a3715371
private theorem box27686_18_gram763_checked : box27686_18_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram761_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram763_run (by decide +kernel)

def box27686_18_gram761 : Tree 12 := .split 25 0x817387a184909830213032105273817321738073703287a1213032108173217321303210637221303210217387a184715371 1 7 (-34816164198943) box27686_18_gram762 box27686_18_gram763
private theorem box27686_18_gram761_checked : box27686_18_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram760_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram761_run box27686_18_gram761_left_eq box27686_18_gram761_right_eq box27686_18_gram762_checked box27686_18_gram763_checked

private def box27686_18_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram760_right.bind (run row27686Orientation.signs 19 0x6372849098303210213032102130321080737653637287a1213032108173217387a184717031))).map Grid.toRows)
private def box27686_18_gram764_run0 : Option (Grid 12) := box27686_18_gram764_run0Rows.map Grid.ofRows
private theorem box27686_18_gram764_run0_eq : (box27686_18_gram760_right.bind (run row27686Orientation.signs 19 0x6372849098303210213032102130321080737653637287a1213032108173217387a184717031)) = box27686_18_gram764_run0 := by decide +kernel

private theorem box27686_18_gram764_run : box27686_18_gram760_right.bind (run row27686Orientation.signs 19 0x6372849098303210213032102130321080737653637287a1213032108173217387a184717031) = box27686_18_gram764_run0 :=
  box27686_18_gram764_run0_eq

private def box27686_18_gram764_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram764_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram764_left : Option (Grid 12) := box27686_18_gram764_leftRows.map Grid.ofRows
private theorem box27686_18_gram764_left_eq : splitChild? row27686Orientation.signs box27686_18_gram764_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram764_left := by decide +kernel

private def box27686_18_gram764_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram764_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram764_right : Option (Grid 12) := box27686_18_gram764_rightRows.map Grid.ofRows
private theorem box27686_18_gram764_right_eq : splitChild? row27686Orientation.signs box27686_18_gram764_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram764_right := by decide +kernel

private def box27686_18_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram764_left.bind (run row27686Orientation.signs 32 0x76919671973196b861976175917497838673763287a19840321063b996b8b39881939173807387a190318621984061a59174819397838273917321738073a6539843635287a1847197314031321086a59174849397838573527381732173a653635287a184a1537143719840321084a743a7527381732173807387a175a1a471a37153717031))).map Grid.toRows)
private def box27686_18_gram765_run0 : Option (Grid 12) := box27686_18_gram765_run0Rows.map Grid.ofRows
private theorem box27686_18_gram765_run0_eq : (box27686_18_gram764_left.bind (run row27686Orientation.signs 32 0x76919671973196b861976175917497838673763287a19840321063b996b8b39881939173807387a190318621984061a59174819397838273917321738073a6539843635287a1847197314031321086a59174849397838573527381732173a653635287a184a1537143719840321084a743a7527381732173807387a175a1a471a37153717031)) = box27686_18_gram765_run0 := by decide +kernel

private def box27686_18_gram765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram765_run0.bind (run row27686Orientation.signs 32 0x76919671973196b861976175917497838673763287a19840321063b996b8b39881939173807387a190318621984061a59174819397838273917321738073a6539843635287a1))).map Grid.toRows)
private def box27686_18_gram765_run32 : Option (Grid 12) := box27686_18_gram765_run32Rows.map Grid.ofRows
private theorem box27686_18_gram765_run32_eq : (box27686_18_gram765_run0.bind (run row27686Orientation.signs 32 0x76919671973196b861976175917497838673763287a19840321063b996b8b39881939173807387a190318621984061a59174819397838273917321738073a6539843635287a1)) = box27686_18_gram765_run32 := by decide +kernel

private def box27686_18_gram765_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram765_run32.bind (run row27686Orientation.signs 3 0x769196719731))).map Grid.toRows)
private def box27686_18_gram765_run64 : Option (Grid 12) := box27686_18_gram765_run64Rows.map Grid.ofRows
private theorem box27686_18_gram765_run64_eq : (box27686_18_gram765_run32.bind (run row27686Orientation.signs 3 0x769196719731)) = box27686_18_gram765_run64 := by decide +kernel

private theorem box27686_18_gram765_run : box27686_18_gram764_left.bind (run row27686Orientation.signs 67 0x76919671973196b861976175917497838673763287a19840321063b996b8b39881939173807387a190318621984061a59174819397838273917321738073a6539843635287a1847197314031321086a59174849397838573527381732173a653635287a184a1537143719840321084a743a7527381732173807387a175a1a471a37153717031) = box27686_18_gram765_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x76919671973196b861976175917497838673763287a19840321063b996b8b39881939173807387a190318621984061a59174819397838273917321738073a6539843635287a1847197314031321086a59174849397838573527381732173a653635287a184a1537143719840321084a743a7527381732173807387a175a1a471a37153717031 box27686_18_gram765_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x76919671973196b861976175917497838673763287a19840321063b996b8b39881939173807387a190318621984061a59174819397838273917321738073a6539843635287a1 box27686_18_gram765_run32_eq (box27686_18_gram765_run64_eq))

def box27686_18_gram765 : Tree 12 := .close 67 0x76919671973196b861976175917497838673763287a19840321063b996b8b39881939173807387a190318621984061a59174819397838273917321738073a6539843635287a1847197314031321086a59174849397838573527381732173a653635287a184a1537143719840321084a743a7527381732173807387a175a1a471a37153717031
private theorem box27686_18_gram765_checked : box27686_18_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram764_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram765_run (by decide +kernel)

private def box27686_18_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram764_right.bind (run row27686Orientation.signs 32 0x312021866175827381736173763287a186716371826186217621321063876187617582738173763287a12130321063a8a6858173635287a186718571a62176212130321061758573a2735273817387a176212130321061a58173a6537653635287a153712130321052738173217387a175a1a3715371))).map Grid.toRows)
private def box27686_18_gram766_run0 : Option (Grid 12) := box27686_18_gram766_run0Rows.map Grid.ofRows
private theorem box27686_18_gram766_run0_eq : (box27686_18_gram764_right.bind (run row27686Orientation.signs 32 0x312021866175827381736173763287a186716371826186217621321063876187617582738173763287a12130321063a8a6858173635287a186718571a62176212130321061758573a2735273817387a176212130321061a58173a6537653635287a153712130321052738173217387a175a1a3715371)) = box27686_18_gram766_run0 := by decide +kernel

private def box27686_18_gram766_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram766_run0.bind (run row27686Orientation.signs 27 0x312021866175827381736173763287a186716371826186217621321063876187617582738173763287a12130321063a8a68581736352))).map Grid.toRows)
private def box27686_18_gram766_run32 : Option (Grid 12) := box27686_18_gram766_run32Rows.map Grid.ofRows
private theorem box27686_18_gram766_run32_eq : (box27686_18_gram766_run0.bind (run row27686Orientation.signs 27 0x312021866175827381736173763287a186716371826186217621321063876187617582738173763287a12130321063a8a68581736352)) = box27686_18_gram766_run32 := by decide +kernel

private theorem box27686_18_gram766_run : box27686_18_gram764_right.bind (run row27686Orientation.signs 59 0x312021866175827381736173763287a186716371826186217621321063876187617582738173763287a12130321063a8a6858173635287a186718571a62176212130321061758573a2735273817387a176212130321061a58173a6537653635287a153712130321052738173217387a175a1a3715371) = box27686_18_gram766_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x312021866175827381736173763287a186716371826186217621321063876187617582738173763287a12130321063a8a6858173635287a186718571a62176212130321061758573a2735273817387a176212130321061a58173a6537653635287a153712130321052738173217387a175a1a3715371 box27686_18_gram766_run0_eq (box27686_18_gram766_run32_eq)

def box27686_18_gram766 : Tree 12 := .close 59 0x312021866175827381736173763287a186716371826186217621321063876187617582738173763287a12130321063a8a6858173635287a186718571a62176212130321061758573a2735273817387a176212130321061a58173a6537653635287a153712130321052738173217387a175a1a3715371
private theorem box27686_18_gram766_checked : box27686_18_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram764_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram766_run (by decide +kernel)

def box27686_18_gram764 : Tree 12 := .split 19 0x6372849098303210213032102130321080737653637287a1213032108173217387a184717031 1 7 (-34816164198943) box27686_18_gram765 box27686_18_gram766
private theorem box27686_18_gram764_checked : box27686_18_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram760_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram764_run box27686_18_gram764_left_eq box27686_18_gram764_right_eq box27686_18_gram765_checked box27686_18_gram766_checked

def box27686_18_gram760 : Tree 12 := .split 10 0x321021303210217321303210217375a121303210 3 7 (52482361949914) box27686_18_gram761 box27686_18_gram764
private theorem box27686_18_gram760_checked : box27686_18_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram759_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram760_run box27686_18_gram760_left_eq box27686_18_gram760_right_eq box27686_18_gram761_checked box27686_18_gram764_checked

private def box27686_18_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram759_right.bind (run row27686Orientation.signs 3 0x75a154a13210))).map Grid.toRows)
private def box27686_18_gram767_run0 : Option (Grid 12) := box27686_18_gram767_run0Rows.map Grid.ofRows
private theorem box27686_18_gram767_run0_eq : (box27686_18_gram759_right.bind (run row27686Orientation.signs 3 0x75a154a13210)) = box27686_18_gram767_run0 := by decide +kernel

private theorem box27686_18_gram767_run : box27686_18_gram759_right.bind (run row27686Orientation.signs 3 0x75a154a13210) = box27686_18_gram767_run0 :=
  box27686_18_gram767_run0_eq

private def box27686_18_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram767_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram767_left : Option (Grid 12) := box27686_18_gram767_leftRows.map Grid.ofRows
private theorem box27686_18_gram767_left_eq : splitChild? row27686Orientation.signs box27686_18_gram767_run0 0 0 3 7 (52482361949914) false = box27686_18_gram767_left := by decide +kernel

private def box27686_18_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram767_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram767_right : Option (Grid 12) := box27686_18_gram767_rightRows.map Grid.ofRows
private theorem box27686_18_gram767_right_eq : splitChild? row27686Orientation.signs box27686_18_gram767_run0 0 0 3 7 (52482361949914) true = box27686_18_gram767_right := by decide +kernel

private def box27686_18_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram767_left.bind (run row27686Orientation.signs 32 0x61a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a6212130321061a5a273817387a1a6212130321061a58173217387a1a6212130321061a521303210a27381732173a6537653635287a1321052738173217387a121306320321087a321736072a37153717031))).map Grid.toRows)
private def box27686_18_gram768_run0 : Option (Grid 12) := box27686_18_gram768_run0Rows.map Grid.ofRows
private theorem box27686_18_gram768_run0_eq : (box27686_18_gram767_left.bind (run row27686Orientation.signs 32 0x61a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a6212130321061a5a273817387a1a6212130321061a58173217387a1a6212130321061a521303210a27381732173a6537653635287a1321052738173217387a121306320321087a321736072a37153717031)) = box27686_18_gram768_run0 := by decide +kernel

private def box27686_18_gram768_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram768_run0.bind (run row27686Orientation.signs 31 0x61a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a6212130321061a5a273817387a1a6212130))).map Grid.toRows)
private def box27686_18_gram768_run32 : Option (Grid 12) := box27686_18_gram768_run32Rows.map Grid.ofRows
private theorem box27686_18_gram768_run32_eq : (box27686_18_gram768_run0.bind (run row27686Orientation.signs 31 0x61a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a6212130321061a5a273817387a1a6212130)) = box27686_18_gram768_run32 := by decide +kernel

private theorem box27686_18_gram768_run : box27686_18_gram767_left.bind (run row27686Orientation.signs 63 0x61a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a6212130321061a5a273817387a1a6212130321061a58173217387a1a6212130321061a521303210a27381732173a6537653635287a1321052738173217387a121306320321087a321736072a37153717031) = box27686_18_gram768_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x61a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a6212130321061a5a273817387a1a6212130321061a58173217387a1a6212130321061a521303210a27381732173a6537653635287a1321052738173217387a121306320321087a321736072a37153717031 box27686_18_gram768_run0_eq (box27686_18_gram768_run32_eq)

private def box27686_18_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram768_run32 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram768_left : Option (Grid 12) := box27686_18_gram768_leftRows.map Grid.ofRows
private theorem box27686_18_gram768_left_eq : splitChild? row27686Orientation.signs box27686_18_gram768_run32 0 0 1 7 (-34816164198943) false = box27686_18_gram768_left := by decide +kernel

private def box27686_18_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram768_run32 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram768_right : Option (Grid 12) := box27686_18_gram768_rightRows.map Grid.ofRows
private theorem box27686_18_gram768_right_eq : splitChild? row27686Orientation.signs box27686_18_gram768_run32 0 0 1 7 (-34816164198943) true = box27686_18_gram768_right := by decide +kernel

private def box27686_18_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram768_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984096b861a5849397838473827381738073914387a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a371437170317621))).map Grid.toRows)
private def box27686_18_gram769_run0 : Option (Grid 12) := box27686_18_gram769_run0Rows.map Grid.ofRows
private theorem box27686_18_gram769_run0_eq : (box27686_18_gram768_left.bind (run row27686Orientation.signs 32 0x86b996b898b69671973186217621984096b861a5849397838473827381738073914387a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a371437170317621)) = box27686_18_gram769_run0 := by decide +kernel

private def box27686_18_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram769_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69671973186217621))).map Grid.toRows)
private def box27686_18_gram769_run32 : Option (Grid 12) := box27686_18_gram769_run32Rows.map Grid.ofRows
private theorem box27686_18_gram769_run32_eq : (box27686_18_gram769_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69671973186217621)) = box27686_18_gram769_run32 := by decide +kernel

private theorem box27686_18_gram769_run : box27686_18_gram768_left.bind (run row27686Orientation.signs 39 0x86b996b898b69671973186217621984096b861a5849397838473827381738073914387a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a371437170317621) = box27686_18_gram769_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b69671973186217621984096b861a5849397838473827381738073914387a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a371437170317621 box27686_18_gram769_run0_eq (box27686_18_gram769_run32_eq)

def box27686_18_gram769 : Tree 12 := .close 39 0x86b996b898b69671973186217621984096b861a5849397838473827381738073914387a1437182614031a6218621984084a743a76175a27382738173807387a175a1a4718471a371437170317621
private theorem box27686_18_gram769_checked : box27686_18_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram768_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram769_run (by decide +kernel)

private def box27686_18_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram768_right.bind (run row27686Orientation.signs 32 0x7632768186b963b996b898b6b3a6ba86a38287a1a681867163718261a6217621984096402130321096b8b3a863a8ba8664a561a58173807384a2a382873287a1a6818671647182614231a62186217621602198402130321084a76175a2738273817321738073703287a1403176212130321043a78173217387a175a1a4715471a371))).map Grid.toRows)
private def box27686_18_gram770_run0 : Option (Grid 12) := box27686_18_gram770_run0Rows.map Grid.ofRows
private theorem box27686_18_gram770_run0_eq : (box27686_18_gram768_right.bind (run row27686Orientation.signs 32 0x7632768186b963b996b898b6b3a6ba86a38287a1a681867163718261a6217621984096402130321096b8b3a863a8ba8664a561a58173807384a2a382873287a1a6818671647182614231a62186217621602198402130321084a76175a2738273817321738073703287a1403176212130321043a78173217387a175a1a4715471a371)) = box27686_18_gram770_run0 := by decide +kernel

private def box27686_18_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram770_run0.bind (run row27686Orientation.signs 32 0x7632768186b963b996b898b6b3a6ba86a38287a1a681867163718261a6217621984096402130321096b8b3a863a8ba8664a561a58173807384a2a382873287a1a681))).map Grid.toRows)
private def box27686_18_gram770_run32 : Option (Grid 12) := box27686_18_gram770_run32Rows.map Grid.ofRows
private theorem box27686_18_gram770_run32_eq : (box27686_18_gram770_run0.bind (run row27686Orientation.signs 32 0x7632768186b963b996b898b6b3a6ba86a38287a1a681867163718261a6217621984096402130321096b8b3a863a8ba8664a561a58173807384a2a382873287a1a681)) = box27686_18_gram770_run32 := by decide +kernel

private def box27686_18_gram770_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram770_run32.bind (run row27686Orientation.signs 1 0x7632))).map Grid.toRows)
private def box27686_18_gram770_run64 : Option (Grid 12) := box27686_18_gram770_run64Rows.map Grid.ofRows
private theorem box27686_18_gram770_run64_eq : (box27686_18_gram770_run32.bind (run row27686Orientation.signs 1 0x7632)) = box27686_18_gram770_run64 := by decide +kernel

private theorem box27686_18_gram770_run : box27686_18_gram768_right.bind (run row27686Orientation.signs 65 0x7632768186b963b996b898b6b3a6ba86a38287a1a681867163718261a6217621984096402130321096b8b3a863a8ba8664a561a58173807384a2a382873287a1a6818671647182614231a62186217621602198402130321084a76175a2738273817321738073703287a1403176212130321043a78173217387a175a1a4715471a371) = box27686_18_gram770_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x7632768186b963b996b898b6b3a6ba86a38287a1a681867163718261a6217621984096402130321096b8b3a863a8ba8664a561a58173807384a2a382873287a1a6818671647182614231a62186217621602198402130321084a76175a2738273817321738073703287a1403176212130321043a78173217387a175a1a4715471a371 box27686_18_gram770_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x7632768186b963b996b898b6b3a6ba86a38287a1a681867163718261a6217621984096402130321096b8b3a863a8ba8664a561a58173807384a2a382873287a1a681 box27686_18_gram770_run32_eq (box27686_18_gram770_run64_eq))

def box27686_18_gram770 : Tree 12 := .close 65 0x7632768186b963b996b898b6b3a6ba86a38287a1a681867163718261a6217621984096402130321096b8b3a863a8ba8664a561a58173807384a2a382873287a1a6818671647182614231a62186217621602198402130321084a76175a2738273817321738073703287a1403176212130321043a78173217387a175a1a4715471a371
private theorem box27686_18_gram770_checked : box27686_18_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram768_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram770_run (by decide +kernel)

def box27686_18_gram768 : Tree 12 := .split 63 0x61a5817387a1a62161a5a273817387a1a6212130321061a58173217387a1a6212130321061a58173217387a1a6212130321061a5a273817387a1a6212130321061a58173217387a1a6212130321061a521303210a27381732173a6537653635287a1321052738173217387a121306320321087a321736072a37153717031 1 7 (-34816164198943) box27686_18_gram769 box27686_18_gram770
private theorem box27686_18_gram768_checked : box27686_18_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram767_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram768_run box27686_18_gram768_left_eq box27686_18_gram768_right_eq box27686_18_gram769_checked box27686_18_gram770_checked

private def box27686_18_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram767_right.bind (run row27686Orientation.signs 6 0x32102130321087a32173a371))).map Grid.toRows)
private def box27686_18_gram771_run0 : Option (Grid 12) := box27686_18_gram771_run0Rows.map Grid.ofRows
private theorem box27686_18_gram771_run0_eq : (box27686_18_gram767_right.bind (run row27686Orientation.signs 6 0x32102130321087a32173a371)) = box27686_18_gram771_run0 := by decide +kernel

private theorem box27686_18_gram771_run : box27686_18_gram767_right.bind (run row27686Orientation.signs 6 0x32102130321087a32173a371) = box27686_18_gram771_run0 :=
  box27686_18_gram771_run0_eq

private def box27686_18_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram771_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram771_left : Option (Grid 12) := box27686_18_gram771_leftRows.map Grid.ofRows
private theorem box27686_18_gram771_left_eq : splitChild? row27686Orientation.signs box27686_18_gram771_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram771_left := by decide +kernel

private def box27686_18_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram771_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram771_right : Option (Grid 12) := box27686_18_gram771_rightRows.map Grid.ofRows
private theorem box27686_18_gram771_right_eq : splitChild? row27686Orientation.signs box27686_18_gram771_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram771_right := by decide +kernel

private def box27686_18_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram771_left.bind (run row27686Orientation.signs 32 0x847352738173217387a1321084938173217387a19840321081732173807387a132108173217387a15371437140316320321084a743a781732173607287a175a1a4717031))).map Grid.toRows)
private def box27686_18_gram772_run0 : Option (Grid 12) := box27686_18_gram772_run0Rows.map Grid.ofRows
private theorem box27686_18_gram772_run0_eq : (box27686_18_gram771_left.bind (run row27686Orientation.signs 32 0x847352738173217387a1321084938173217387a19840321081732173807387a132108173217387a15371437140316320321084a743a781732173607287a175a1a4717031)) = box27686_18_gram772_run0 := by decide +kernel

private def box27686_18_gram772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram772_run0.bind (run row27686Orientation.signs 2 0x84735273))).map Grid.toRows)
private def box27686_18_gram772_run32 : Option (Grid 12) := box27686_18_gram772_run32Rows.map Grid.ofRows
private theorem box27686_18_gram772_run32_eq : (box27686_18_gram772_run0.bind (run row27686Orientation.signs 2 0x84735273)) = box27686_18_gram772_run32 := by decide +kernel

private theorem box27686_18_gram772_run : box27686_18_gram771_left.bind (run row27686Orientation.signs 34 0x847352738173217387a1321084938173217387a19840321081732173807387a132108173217387a15371437140316320321084a743a781732173607287a175a1a4717031) = box27686_18_gram772_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x847352738173217387a1321084938173217387a19840321081732173807387a132108173217387a15371437140316320321084a743a781732173607287a175a1a4717031 box27686_18_gram772_run0_eq (box27686_18_gram772_run32_eq)

private def box27686_18_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram772_run32 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram772_left : Option (Grid 12) := box27686_18_gram772_leftRows.map Grid.ofRows
private theorem box27686_18_gram772_left_eq : splitChild? row27686Orientation.signs box27686_18_gram772_run32 0 0 1 10 (103808708221115) false = box27686_18_gram772_left := by decide +kernel

private def box27686_18_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram772_run32 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram772_right : Option (Grid 12) := box27686_18_gram772_rightRows.map Grid.ofRows
private theorem box27686_18_gram772_right_eq : splitChild? row27686Orientation.signs box27686_18_gram772_run32 0 0 1 10 (103808708221115) true = box27686_18_gram772_right := by decide +kernel

private def box27686_18_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram772_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621984096b861a591749783827381738073a6537653635287a1847153718621984061a58273527381738073a653635287a175a184a1a471a371))).map Grid.toRows)
private def box27686_18_gram773_run0 : Option (Grid 12) := box27686_18_gram773_run0Rows.map Grid.ofRows
private theorem box27686_18_gram773_run0_eq : (box27686_18_gram772_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69671973186217621984096b861a591749783827381738073a6537653635287a1847153718621984061a58273527381738073a653635287a175a184a1a471a371)) = box27686_18_gram773_run0 := by decide +kernel

private def box27686_18_gram773_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram773_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_18_gram773_run32 : Option (Grid 12) := box27686_18_gram773_run32Rows.map Grid.ofRows
private theorem box27686_18_gram773_run32_eq : (box27686_18_gram773_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_18_gram773_run32 := by decide +kernel

private theorem box27686_18_gram773_run : box27686_18_gram772_left.bind (run row27686Orientation.signs 36 0x63b996b8b39898b69671973186217621984096b861a591749783827381738073a6537653635287a1847153718621984061a58273527381738073a653635287a175a184a1a471a371) = box27686_18_gram773_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b69671973186217621984096b861a591749783827381738073a6537653635287a1847153718621984061a58273527381738073a653635287a175a184a1a471a371 box27686_18_gram773_run0_eq (box27686_18_gram773_run32_eq)

def box27686_18_gram773 : Tree 12 := .close 36 0x63b996b8b39898b69671973186217621984096b861a591749783827381738073a6537653635287a1847153718621984061a58273527381738073a653635287a175a184a1a471a371
private theorem box27686_18_gram773_checked : box27686_18_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram772_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram773_run (by decide +kernel)

private def box27686_18_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram772_right.bind (run row27686Orientation.signs 32 0x618261727681826186b996b861758273817387a19671862176219840914061a5849397838273817380739753a653765395439143635287a184715471537195414031984043a752738173217387a175a184a154a1a471a3713210))).map Grid.toRows)
private def box27686_18_gram774_run0 : Option (Grid 12) := box27686_18_gram774_run0Rows.map Grid.ofRows
private theorem box27686_18_gram774_run0_eq : (box27686_18_gram772_right.bind (run row27686Orientation.signs 32 0x618261727681826186b996b861758273817387a19671862176219840914061a5849397838273817380739753a653765395439143635287a184715471537195414031984043a752738173217387a175a184a154a1a471a3713210)) = box27686_18_gram774_run0 := by decide +kernel

private def box27686_18_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram774_run0.bind (run row27686Orientation.signs 13 0x618261727681826186b996b861758273817387a1967186217621))).map Grid.toRows)
private def box27686_18_gram774_run32 : Option (Grid 12) := box27686_18_gram774_run32Rows.map Grid.ofRows
private theorem box27686_18_gram774_run32_eq : (box27686_18_gram774_run0.bind (run row27686Orientation.signs 13 0x618261727681826186b996b861758273817387a1967186217621)) = box27686_18_gram774_run32 := by decide +kernel

private theorem box27686_18_gram774_run : box27686_18_gram772_right.bind (run row27686Orientation.signs 45 0x618261727681826186b996b861758273817387a19671862176219840914061a5849397838273817380739753a653765395439143635287a184715471537195414031984043a752738173217387a175a184a154a1a471a3713210) = box27686_18_gram774_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x618261727681826186b996b861758273817387a19671862176219840914061a5849397838273817380739753a653765395439143635287a184715471537195414031984043a752738173217387a175a184a154a1a471a3713210 box27686_18_gram774_run0_eq (box27686_18_gram774_run32_eq)

def box27686_18_gram774 : Tree 12 := .close 45 0x618261727681826186b996b861758273817387a19671862176219840914061a5849397838273817380739753a653765395439143635287a184715471537195414031984043a752738173217387a175a184a154a1a471a3713210
private theorem box27686_18_gram774_checked : box27686_18_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram772_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram774_run (by decide +kernel)

def box27686_18_gram772 : Tree 12 := .split 34 0x847352738173217387a1321084938173217387a19840321081732173807387a132108173217387a15371437140316320321084a743a781732173607287a175a1a4717031 1 10 (103808708221115) box27686_18_gram773 box27686_18_gram774
private theorem box27686_18_gram772_checked : box27686_18_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram771_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram772_run box27686_18_gram772_left_eq box27686_18_gram772_right_eq box27686_18_gram773_checked box27686_18_gram774_checked

private def box27686_18_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram771_right.bind (run row27686Orientation.signs 32 0x84a78173807387a1817387a160216175817387a164717621213032106175817387a17621213032106175817387a1762121303210817387a1817387a1817387a12130321061a58173a65376539143635287a15371403121306320321043a7527381732173607287a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_18_gram775_run0 : Option (Grid 12) := box27686_18_gram775_run0Rows.map Grid.ofRows
private theorem box27686_18_gram775_run0_eq : (box27686_18_gram771_right.bind (run row27686Orientation.signs 32 0x84a78173807387a1817387a160216175817387a164717621213032106175817387a17621213032106175817387a1762121303210817387a1817387a1817387a12130321061a58173a65376539143635287a15371403121306320321043a7527381732173607287a175a1a4715471a371537143717031)) = box27686_18_gram775_run0 := by decide +kernel

private def box27686_18_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram775_run0.bind (run row27686Orientation.signs 27 0x84a78173807387a1817387a160216175817387a164717621213032106175817387a17621213032106175817387a17621213032108173))).map Grid.toRows)
private def box27686_18_gram775_run32 : Option (Grid 12) := box27686_18_gram775_run32Rows.map Grid.ofRows
private theorem box27686_18_gram775_run32_eq : (box27686_18_gram775_run0.bind (run row27686Orientation.signs 27 0x84a78173807387a1817387a160216175817387a164717621213032106175817387a17621213032106175817387a17621213032108173)) = box27686_18_gram775_run32 := by decide +kernel

private theorem box27686_18_gram775_run : box27686_18_gram771_right.bind (run row27686Orientation.signs 59 0x84a78173807387a1817387a160216175817387a164717621213032106175817387a17621213032106175817387a1762121303210817387a1817387a1817387a12130321061a58173a65376539143635287a15371403121306320321043a7527381732173607287a175a1a4715471a371537143717031) = box27686_18_gram775_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x84a78173807387a1817387a160216175817387a164717621213032106175817387a17621213032106175817387a1762121303210817387a1817387a1817387a12130321061a58173a65376539143635287a15371403121306320321043a7527381732173607287a175a1a4715471a371537143717031 box27686_18_gram775_run0_eq (box27686_18_gram775_run32_eq)

private def box27686_18_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram775_run32 0 0 1 10 (103808708221115) false).map Grid.toRows)
private def box27686_18_gram775_left : Option (Grid 12) := box27686_18_gram775_leftRows.map Grid.ofRows
private theorem box27686_18_gram775_left_eq : splitChild? row27686Orientation.signs box27686_18_gram775_run32 0 0 1 10 (103808708221115) false = box27686_18_gram775_left := by decide +kernel

private def box27686_18_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram775_run32 0 0 1 10 (103808708221115) true).map Grid.toRows)
private def box27686_18_gram775_right : Option (Grid 12) := box27686_18_gram775_rightRows.map Grid.ofRows
private theorem box27686_18_gram775_right_eq : splitChild? row27686Orientation.signs box27686_18_gram775_run32 0 0 1 10 (103808708221115) true = box27686_18_gram775_right := by decide +kernel

private def box27686_18_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram775_left.bind (run row27686Orientation.signs 12 0x21868273618287a186718261862161758273817387a175a1))).map Grid.toRows)
private def box27686_18_gram776_run0 : Option (Grid 12) := box27686_18_gram776_run0Rows.map Grid.ofRows
private theorem box27686_18_gram776_run0_eq : (box27686_18_gram775_left.bind (run row27686Orientation.signs 12 0x21868273618287a186718261862161758273817387a175a1)) = box27686_18_gram776_run0 := by decide +kernel

private theorem box27686_18_gram776_run : box27686_18_gram775_left.bind (run row27686Orientation.signs 12 0x21868273618287a186718261862161758273817387a175a1) = box27686_18_gram776_run0 :=
  box27686_18_gram776_run0_eq

def box27686_18_gram776 : Tree 12 := .close 12 0x21868273618287a186718261862161758273817387a175a1
private theorem box27686_18_gram776_checked : box27686_18_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram775_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram776_run (by decide +kernel)

private def box27686_18_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram775_right.bind (run row27686Orientation.signs 32 0x649060a996b898b664a5a9749783a0739753a382607287a1a6817681a671867153718261954140319840964096b843a764a5a68561758573a27382738173807387a185a175a184a154a1a6718671a471a3719840))).map Grid.toRows)
private def box27686_18_gram777_run0 : Option (Grid 12) := box27686_18_gram777_run0Rows.map Grid.ofRows
private theorem box27686_18_gram777_run0_eq : (box27686_18_gram775_right.bind (run row27686Orientation.signs 32 0x649060a996b898b664a5a9749783a0739753a382607287a1a6817681a671867153718261954140319840964096b843a764a5a68561758573a27382738173807387a185a175a184a154a1a6718671a471a3719840)) = box27686_18_gram777_run0 := by decide +kernel

private def box27686_18_gram777_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram777_run0.bind (run row27686Orientation.signs 10 0x649060a996b898b664a5a9749783a0739753a382))).map Grid.toRows)
private def box27686_18_gram777_run32 : Option (Grid 12) := box27686_18_gram777_run32Rows.map Grid.ofRows
private theorem box27686_18_gram777_run32_eq : (box27686_18_gram777_run0.bind (run row27686Orientation.signs 10 0x649060a996b898b664a5a9749783a0739753a382)) = box27686_18_gram777_run32 := by decide +kernel

private theorem box27686_18_gram777_run : box27686_18_gram775_right.bind (run row27686Orientation.signs 42 0x649060a996b898b664a5a9749783a0739753a382607287a1a6817681a671867153718261954140319840964096b843a764a5a68561758573a27382738173807387a185a175a184a154a1a6718671a471a3719840) = box27686_18_gram777_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x649060a996b898b664a5a9749783a0739753a382607287a1a6817681a671867153718261954140319840964096b843a764a5a68561758573a27382738173807387a185a175a184a154a1a6718671a471a3719840 box27686_18_gram777_run0_eq (box27686_18_gram777_run32_eq)

def box27686_18_gram777 : Tree 12 := .close 42 0x649060a996b898b664a5a9749783a0739753a382607287a1a6817681a671867153718261954140319840964096b843a764a5a68561758573a27382738173807387a185a175a184a154a1a6718671a471a3719840
private theorem box27686_18_gram777_checked : box27686_18_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram775_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram777_run (by decide +kernel)

def box27686_18_gram775 : Tree 12 := .split 59 0x84a78173807387a1817387a160216175817387a164717621213032106175817387a17621213032106175817387a1762121303210817387a1817387a1817387a12130321061a58173a65376539143635287a15371403121306320321043a7527381732173607287a175a1a4715471a371537143717031 1 10 (103808708221115) box27686_18_gram776 box27686_18_gram777
private theorem box27686_18_gram775_checked : box27686_18_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram771_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram775_run box27686_18_gram775_left_eq box27686_18_gram775_right_eq box27686_18_gram776_checked box27686_18_gram777_checked

def box27686_18_gram771 : Tree 12 := .split 6 0x32102130321087a32173a371 1 7 (-34816164198943) box27686_18_gram772 box27686_18_gram775
private theorem box27686_18_gram771_checked : box27686_18_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram767_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram771_run box27686_18_gram771_left_eq box27686_18_gram771_right_eq box27686_18_gram772_checked box27686_18_gram775_checked

def box27686_18_gram767 : Tree 12 := .split 3 0x75a154a13210 3 7 (52482361949914) box27686_18_gram768 box27686_18_gram771
private theorem box27686_18_gram767_checked : box27686_18_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram759_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram767_run box27686_18_gram767_left_eq box27686_18_gram767_right_eq box27686_18_gram768_checked box27686_18_gram771_checked

def box27686_18_gram759 : Tree 12 := .split 7 0x2130321021733210217332102130 1 10 (92309950884086) box27686_18_gram760 box27686_18_gram767
theorem box27686_18_gram759_checked : box27686_18_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram743_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram759_run box27686_18_gram759_left_eq box27686_18_gram759_right_eq box27686_18_gram760_checked box27686_18_gram767_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
