module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box12.Bounds

/-! # Gram checks for row 29675 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram2_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_12_gram3_run0 : Option (Grid 12) := box29675_12_gram3_run0Rows.map Grid.ofRows
private theorem box29675_12_gram3_run0_eq : (box29675_12_gram2_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_12_gram3_run0 := by decide +kernel

private theorem box29675_12_gram3_run : box29675_12_gram2_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_12_gram3_run0 :=
  box29675_12_gram3_run0_eq

private def box29675_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram3_run0 0 0 1 8 (-70292803086560) false).map Grid.toRows)
private def box29675_12_gram3_left : Option (Grid 12) := box29675_12_gram3_leftRows.map Grid.ofRows
private theorem box29675_12_gram3_left_eq : splitChild? row29675Orientation.signs box29675_12_gram3_run0 0 0 1 8 (-70292803086560) false = box29675_12_gram3_left := by decide +kernel

private def box29675_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram3_run0 0 0 1 8 (-70292803086560) true).map Grid.toRows)
private def box29675_12_gram3_right : Option (Grid 12) := box29675_12_gram3_rightRows.map Grid.ofRows
private theorem box29675_12_gram3_right_eq : splitChild? row29675Orientation.signs box29675_12_gram3_run0 0 0 1 8 (-70292803086560) true = box29675_12_gram3_right := by decide +kernel

private def box29675_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram3_left.bind (run row29675Orientation.signs 3 0x6182b8919281))).map Grid.toRows)
private def box29675_12_gram4_run0 : Option (Grid 12) := box29675_12_gram4_run0Rows.map Grid.ofRows
private theorem box29675_12_gram4_run0_eq : (box29675_12_gram3_left.bind (run row29675Orientation.signs 3 0x6182b8919281)) = box29675_12_gram4_run0 := by decide +kernel

private theorem box29675_12_gram4_run : box29675_12_gram3_left.bind (run row29675Orientation.signs 3 0x6182b8919281) = box29675_12_gram4_run0 :=
  box29675_12_gram4_run0_eq

private def box29675_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram4_run0 0 0 0 8 (73201915044437) false).map Grid.toRows)
private def box29675_12_gram4_left : Option (Grid 12) := box29675_12_gram4_leftRows.map Grid.ofRows
private theorem box29675_12_gram4_left_eq : splitChild? row29675Orientation.signs box29675_12_gram4_run0 0 0 0 8 (73201915044437) false = box29675_12_gram4_left := by decide +kernel

private def box29675_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram4_run0 0 0 0 8 (73201915044437) true).map Grid.toRows)
private def box29675_12_gram4_right : Option (Grid 12) := box29675_12_gram4_rightRows.map Grid.ofRows
private theorem box29675_12_gram4_right_eq : splitChild? row29675Orientation.signs box29675_12_gram4_run0 0 0 0 8 (73201915044437) true = box29675_12_gram4_right := by decide +kernel

private def box29675_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740))).map Grid.toRows)
private def box29675_12_gram5_run0 : Option (Grid 12) := box29675_12_gram5_run0Rows.map Grid.ofRows
private theorem box29675_12_gram5_run0_eq : (box29675_12_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740)) = box29675_12_gram5_run0 := by decide +kernel

private theorem box29675_12_gram5_run : box29675_12_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740) = box29675_12_gram5_run0 :=
  box29675_12_gram5_run0_eq

def box29675_12_gram5 : Tree 12 := .close 6 0x106360727082608276808740
private theorem box29675_12_gram5_checked : box29675_12_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram5_run (by decide +kernel)

private theorem box29675_12_gram6_run : box29675_12_gram4_right.bind (run row29675Orientation.signs 0 0x0) = box29675_12_gram4_right :=
  run_from_zero row29675Orientation.signs 0 box29675_12_gram4_right

private def box29675_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram4_right 0 0 1 8 (-92145123887611) false).map Grid.toRows)
private def box29675_12_gram6_left : Option (Grid 12) := box29675_12_gram6_leftRows.map Grid.ofRows
private theorem box29675_12_gram6_left_eq : splitChild? row29675Orientation.signs box29675_12_gram4_right 0 0 1 8 (-92145123887611) false = box29675_12_gram6_left := by decide +kernel

private def box29675_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram4_right 0 0 1 8 (-92145123887611) true).map Grid.toRows)
private def box29675_12_gram6_right : Option (Grid 12) := box29675_12_gram6_rightRows.map Grid.ofRows
private theorem box29675_12_gram6_right_eq : splitChild? row29675Orientation.signs box29675_12_gram4_right 0 0 1 8 (-92145123887611) true = box29675_12_gram6_right := by decide +kernel

private def box29675_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram6_left.bind (run row29675Orientation.signs 9 0xb081b451b298b1856182b891548192819081))).map Grid.toRows)
private def box29675_12_gram7_run0 : Option (Grid 12) := box29675_12_gram7_run0Rows.map Grid.ofRows
private theorem box29675_12_gram7_run0_eq : (box29675_12_gram6_left.bind (run row29675Orientation.signs 9 0xb081b451b298b1856182b891548192819081)) = box29675_12_gram7_run0 := by decide +kernel

private theorem box29675_12_gram7_run : box29675_12_gram6_left.bind (run row29675Orientation.signs 9 0xb081b451b298b1856182b891548192819081) = box29675_12_gram7_run0 :=
  box29675_12_gram7_run0_eq

private def box29675_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram7_run0 0 0 0 8 (94476563813772) false).map Grid.toRows)
private def box29675_12_gram7_left : Option (Grid 12) := box29675_12_gram7_leftRows.map Grid.ofRows
private theorem box29675_12_gram7_left_eq : splitChild? row29675Orientation.signs box29675_12_gram7_run0 0 0 0 8 (94476563813772) false = box29675_12_gram7_left := by decide +kernel

private def box29675_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram7_run0 0 0 0 8 (94476563813772) true).map Grid.toRows)
private def box29675_12_gram7_right : Option (Grid 12) := box29675_12_gram7_rightRows.map Grid.ofRows
private theorem box29675_12_gram7_right_eq : splitChild? row29675Orientation.signs box29675_12_gram7_run0 0 0 0 8 (94476563813772) true = box29675_12_gram7_right := by decide +kernel

private def box29675_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram7_left.bind (run row29675Orientation.signs 10 0xb7a6ba407184b062213060827680328087408720))).map Grid.toRows)
private def box29675_12_gram8_run0 : Option (Grid 12) := box29675_12_gram8_run0Rows.map Grid.ofRows
private theorem box29675_12_gram8_run0_eq : (box29675_12_gram7_left.bind (run row29675Orientation.signs 10 0xb7a6ba407184b062213060827680328087408720)) = box29675_12_gram8_run0 := by decide +kernel

private theorem box29675_12_gram8_run : box29675_12_gram7_left.bind (run row29675Orientation.signs 10 0xb7a6ba407184b062213060827680328087408720) = box29675_12_gram8_run0 :=
  box29675_12_gram8_run0_eq

private def box29675_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram8_run0 0 0 1 8 (-103071284288136) false).map Grid.toRows)
private def box29675_12_gram8_left : Option (Grid 12) := box29675_12_gram8_leftRows.map Grid.ofRows
private theorem box29675_12_gram8_left_eq : splitChild? row29675Orientation.signs box29675_12_gram8_run0 0 0 1 8 (-103071284288136) false = box29675_12_gram8_left := by decide +kernel

private def box29675_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram8_run0 0 0 1 8 (-103071284288136) true).map Grid.toRows)
private def box29675_12_gram8_right : Option (Grid 12) := box29675_12_gram8_rightRows.map Grid.ofRows
private theorem box29675_12_gram8_right_eq : splitChild? row29675Orientation.signs box29675_12_gram8_run0 0 0 1 8 (-103071284288136) true = box29675_12_gram8_right := by decide +kernel

private def box29675_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram8_left.bind (run row29675Orientation.signs 27 0x4321438021308320321042b721b7b7a67681b721ba402130b298b485b185b09471846183b891b7815481928142819081b85132808310))).map Grid.toRows)
private def box29675_12_gram9_run0 : Option (Grid 12) := box29675_12_gram9_run0Rows.map Grid.ofRows
private theorem box29675_12_gram9_run0_eq : (box29675_12_gram8_left.bind (run row29675Orientation.signs 27 0x4321438021308320321042b721b7b7a67681b721ba402130b298b485b185b09471846183b891b7815481928142819081b85132808310)) = box29675_12_gram9_run0 := by decide +kernel

private theorem box29675_12_gram9_run : box29675_12_gram8_left.bind (run row29675Orientation.signs 27 0x4321438021308320321042b721b7b7a67681b721ba402130b298b485b185b09471846183b891b7815481928142819081b85132808310) = box29675_12_gram9_run0 :=
  box29675_12_gram9_run0_eq

def box29675_12_gram9 : Tree 12 := .close 27 0x4321438021308320321042b721b7b7a67681b721ba402130b298b485b185b09471846183b891b7815481928142819081b85132808310
private theorem box29675_12_gram9_checked : box29675_12_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram9_run (by decide +kernel)

private def box29675_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram8_right.bind (run row29675Orientation.signs 32 0xb072b752b271b7402130321021b7b18571b4b074b062b081b871b470b740b298b7a6b485b185718460828672b8717680b470ba40b7408720b7a6b094758471847082b7817680a470ba408740b485b09454814081b851))).map Grid.toRows)
private def box29675_12_gram10_run0 : Option (Grid 12) := box29675_12_gram10_run0Rows.map Grid.ofRows
private theorem box29675_12_gram10_run0_eq : (box29675_12_gram8_right.bind (run row29675Orientation.signs 32 0xb072b752b271b7402130321021b7b18571b4b074b062b081b871b470b740b298b7a6b485b185718460828672b8717680b470ba40b7408720b7a6b094758471847082b7817680a470ba408740b485b09454814081b851)) = box29675_12_gram10_run0 := by decide +kernel

private def box29675_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram10_run0.bind (run row29675Orientation.signs 11 0xb072b752b271b7402130321021b7b18571b4b074b062))).map Grid.toRows)
private def box29675_12_gram10_run32 : Option (Grid 12) := box29675_12_gram10_run32Rows.map Grid.ofRows
private theorem box29675_12_gram10_run32_eq : (box29675_12_gram10_run0.bind (run row29675Orientation.signs 11 0xb072b752b271b7402130321021b7b18571b4b074b062)) = box29675_12_gram10_run32 := by decide +kernel

private theorem box29675_12_gram10_run : box29675_12_gram8_right.bind (run row29675Orientation.signs 43 0xb072b752b271b7402130321021b7b18571b4b074b062b081b871b470b740b298b7a6b485b185718460828672b8717680b470ba40b7408720b7a6b094758471847082b7817680a470ba408740b485b09454814081b851) = box29675_12_gram10_run32 :=
  run_from_eq row29675Orientation.signs 32 11 0xb072b752b271b7402130321021b7b18571b4b074b062b081b871b470b740b298b7a6b485b185718460828672b8717680b470ba40b7408720b7a6b094758471847082b7817680a470ba408740b485b09454814081b851 box29675_12_gram10_run0_eq (box29675_12_gram10_run32_eq)

def box29675_12_gram10 : Tree 12 := .close 43 0xb072b752b271b7402130321021b7b18571b4b074b062b081b871b470b740b298b7a6b485b185718460828672b8717680b470ba40b7408720b7a6b094758471847082b7817680a470ba408740b485b09454814081b851
private theorem box29675_12_gram10_checked : box29675_12_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box29675_12_gram10_run (by decide +kernel)

def box29675_12_gram8 : Tree 12 := .split 10 0xb7a6ba407184b062213060827680328087408720 1 8 (-103071284288136) box29675_12_gram9 box29675_12_gram10
private theorem box29675_12_gram8_checked : box29675_12_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box29675_12_gram8_run box29675_12_gram8_left_eq box29675_12_gram8_right_eq box29675_12_gram9_checked box29675_12_gram10_checked

private def box29675_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram7_right.bind (run row29675Orientation.signs 9 0x435071846583618390815081218087408310))).map Grid.toRows)
private def box29675_12_gram11_run0 : Option (Grid 12) := box29675_12_gram11_run0Rows.map Grid.ofRows
private theorem box29675_12_gram11_run0_eq : (box29675_12_gram7_right.bind (run row29675Orientation.signs 9 0x435071846583618390815081218087408310)) = box29675_12_gram11_run0 := by decide +kernel

private theorem box29675_12_gram11_run : box29675_12_gram7_right.bind (run row29675Orientation.signs 9 0x435071846583618390815081218087408310) = box29675_12_gram11_run0 :=
  box29675_12_gram11_run0_eq

private def box29675_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram11_run0 0 0 1 8 (-103071284288136) false).map Grid.toRows)
private def box29675_12_gram11_left : Option (Grid 12) := box29675_12_gram11_leftRows.map Grid.ofRows
private theorem box29675_12_gram11_left_eq : splitChild? row29675Orientation.signs box29675_12_gram11_run0 0 0 1 8 (-103071284288136) false = box29675_12_gram11_left := by decide +kernel

private def box29675_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram11_run0 0 0 1 8 (-103071284288136) true).map Grid.toRows)
private def box29675_12_gram11_right : Option (Grid 12) := box29675_12_gram11_rightRows.map Grid.ofRows
private theorem box29675_12_gram11_right_eq : splitChild? row29675Orientation.signs box29675_12_gram11_run0 0 0 1 8 (-103071284288136) true = box29675_12_gram11_right := by decide +kernel

private def box29675_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram11_left.bind (run row29675Orientation.signs 29 0xb752b27175b0b7407540b710b7a67681b0814031ba40b485b185b094758471845283618321835083b89154815381438190815081872132808310))).map Grid.toRows)
private def box29675_12_gram12_run0 : Option (Grid 12) := box29675_12_gram12_run0Rows.map Grid.ofRows
private theorem box29675_12_gram12_run0_eq : (box29675_12_gram11_left.bind (run row29675Orientation.signs 29 0xb752b27175b0b7407540b710b7a67681b0814031ba40b485b185b094758471845283618321835083b89154815381438190815081872132808310)) = box29675_12_gram12_run0 := by decide +kernel

private theorem box29675_12_gram12_run : box29675_12_gram11_left.bind (run row29675Orientation.signs 29 0xb752b27175b0b7407540b710b7a67681b0814031ba40b485b185b094758471845283618321835083b89154815381438190815081872132808310) = box29675_12_gram12_run0 :=
  box29675_12_gram12_run0_eq

def box29675_12_gram12 : Tree 12 := .close 29 0xb752b27175b0b7407540b710b7a67681b0814031ba40b485b185b094758471845283618321835083b89154815381438190815081872132808310
private theorem box29675_12_gram12_checked : box29675_12_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram12_run (by decide +kernel)

private def box29675_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram11_right.bind (run row29675Orientation.signs 32 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26142b0b4a07680b25064a7618460b26451a4b0b7406194b07464a7b7a696b4768064a760b2a4b0b075b074b470a470b74087407540b7a6b78176814031b7a04350ba408740b09440314350b48575849681548143815081b851))).map Grid.toRows)
private def box29675_12_gram13_run0 : Option (Grid 12) := box29675_12_gram13_run0Rows.map Grid.ofRows
private theorem box29675_12_gram13_run0_eq : (box29675_12_gram11_right.bind (run row29675Orientation.signs 32 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26142b0b4a07680b25064a7618460b26451a4b0b7406194b07464a7b7a696b4768064a760b2a4b0b075b074b470a470b74087407540b7a6b78176814031b7a04350ba408740b09440314350b48575849681548143815081b851)) = box29675_12_gram13_run0 := by decide +kernel

private def box29675_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram13_run0.bind (run row29675Orientation.signs 27 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26142b0b4a07680b25064a7618460b26451a4b0b7406194b074))).map Grid.toRows)
private def box29675_12_gram13_run32 : Option (Grid 12) := box29675_12_gram13_run32Rows.map Grid.ofRows
private theorem box29675_12_gram13_run32_eq : (box29675_12_gram13_run0.bind (run row29675Orientation.signs 27 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26142b0b4a07680b25064a7618460b26451a4b0b7406194b074)) = box29675_12_gram13_run32 := by decide +kernel

private theorem box29675_12_gram13_run : box29675_12_gram11_right.bind (run row29675Orientation.signs 59 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26142b0b4a07680b25064a7618460b26451a4b0b7406194b07464a7b7a696b4768064a760b2a4b0b075b074b470a470b74087407540b7a6b78176814031b7a04350ba408740b09440314350b48575849681548143815081b851) = box29675_12_gram13_run32 :=
  run_from_eq row29675Orientation.signs 32 27 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26142b0b4a07680b25064a7618460b26451a4b0b7406194b07464a7b7a696b4768064a760b2a4b0b075b074b470a470b74087407540b7a6b78176814031b7a04350ba408740b09440314350b48575849681548143815081b851 box29675_12_gram13_run0_eq (box29675_12_gram13_run32_eq)

def box29675_12_gram13 : Tree 12 := .close 59 0x604260326481638132818641321042b764a7a4b621b6b7a661846481b26142b0b4a07680b25064a7618460b26451a4b0b7406194b07464a7b7a696b4768064a760b2a4b0b075b074b470a470b74087407540b7a6b78176814031b7a04350ba408740b09440314350b48575849681548143815081b851
private theorem box29675_12_gram13_checked : box29675_12_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box29675_12_gram13_run (by decide +kernel)

def box29675_12_gram11 : Tree 12 := .split 9 0x435071846583618390815081218087408310 1 8 (-103071284288136) box29675_12_gram12 box29675_12_gram13
private theorem box29675_12_gram11_checked : box29675_12_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box29675_12_gram11_run box29675_12_gram11_left_eq box29675_12_gram11_right_eq box29675_12_gram12_checked box29675_12_gram13_checked

def box29675_12_gram7 : Tree 12 := .split 9 0xb081b451b298b1856182b891548192819081 0 8 (94476563813772) box29675_12_gram8 box29675_12_gram11
private theorem box29675_12_gram7_checked : box29675_12_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box29675_12_gram7_run box29675_12_gram7_left_eq box29675_12_gram7_right_eq box29675_12_gram8_checked box29675_12_gram11_checked

private def box29675_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram6_right.bind (run row29675Orientation.signs 2 0xb4855481))).map Grid.toRows)
private def box29675_12_gram14_run0 : Option (Grid 12) := box29675_12_gram14_run0Rows.map Grid.ofRows
private theorem box29675_12_gram14_run0_eq : (box29675_12_gram6_right.bind (run row29675Orientation.signs 2 0xb4855481)) = box29675_12_gram14_run0 := by decide +kernel

private theorem box29675_12_gram14_run : box29675_12_gram6_right.bind (run row29675Orientation.signs 2 0xb4855481) = box29675_12_gram14_run0 :=
  box29675_12_gram14_run0_eq

private def box29675_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram14_run0 0 0 0 8 (94476563813772) false).map Grid.toRows)
private def box29675_12_gram14_left : Option (Grid 12) := box29675_12_gram14_leftRows.map Grid.ofRows
private theorem box29675_12_gram14_left_eq : splitChild? row29675Orientation.signs box29675_12_gram14_run0 0 0 0 8 (94476563813772) false = box29675_12_gram14_left := by decide +kernel

private def box29675_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram14_run0 0 0 0 8 (94476563813772) true).map Grid.toRows)
private def box29675_12_gram14_right : Option (Grid 12) := box29675_12_gram14_rightRows.map Grid.ofRows
private theorem box29675_12_gram14_right_eq : splitChild? row29675Orientation.signs box29675_12_gram14_run0 0 0 0 8 (94476563813772) true = box29675_12_gram14_right := by decide +kernel

private def box29675_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram14_left.bind (run row29675Orientation.signs 21 0x8672b06276806082a4702130872032104287618771847082874021308720a87440817680328087408310))).map Grid.toRows)
private def box29675_12_gram15_run0 : Option (Grid 12) := box29675_12_gram15_run0Rows.map Grid.ofRows
private theorem box29675_12_gram15_run0_eq : (box29675_12_gram14_left.bind (run row29675Orientation.signs 21 0x8672b06276806082a4702130872032104287618771847082874021308720a87440817680328087408310)) = box29675_12_gram15_run0 := by decide +kernel

private theorem box29675_12_gram15_run : box29675_12_gram14_left.bind (run row29675Orientation.signs 21 0x8672b06276806082a4702130872032104287618771847082874021308720a87440817680328087408310) = box29675_12_gram15_run0 :=
  box29675_12_gram15_run0_eq

private def box29675_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram15_run0 0 0 1 8 (-81218963487086) false).map Grid.toRows)
private def box29675_12_gram15_left : Option (Grid 12) := box29675_12_gram15_leftRows.map Grid.ofRows
private theorem box29675_12_gram15_left_eq : splitChild? row29675Orientation.signs box29675_12_gram15_run0 0 0 1 8 (-81218963487086) false = box29675_12_gram15_left := by decide +kernel

private def box29675_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram15_run0 0 0 1 8 (-81218963487086) true).map Grid.toRows)
private def box29675_12_gram15_right : Option (Grid 12) := box29675_12_gram15_rightRows.map Grid.ofRows
private theorem box29675_12_gram15_right_eq : splitChild? row29675Orientation.signs box29675_12_gram15_run0 0 0 1 8 (-81218963487086) true = box29675_12_gram15_right := by decide +kernel

private def box29675_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram15_left.bind (run row29675Orientation.signs 32 0xb752b27175a0a540a5b6b7a6b17575847184a06365b265726072b261ba21b72176216321a280b750a8408720b7a6a18675847082867261727162b0526132b781b261b8517621a870a470ba4087403210b7a6b485b185b094718461845084647271626132b8915481528142819081408150212180))).map Grid.toRows)
private def box29675_12_gram16_run0 : Option (Grid 12) := box29675_12_gram16_run0Rows.map Grid.ofRows
private theorem box29675_12_gram16_run0_eq : (box29675_12_gram15_left.bind (run row29675Orientation.signs 32 0xb752b27175a0a540a5b6b7a6b17575847184a06365b265726072b261ba21b72176216321a280b750a8408720b7a6a18675847082867261727162b0526132b781b261b8517621a870a470ba4087403210b7a6b485b185b094718461845084647271626132b8915481528142819081408150212180)) = box29675_12_gram16_run0 := by decide +kernel

private def box29675_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram16_run0.bind (run row29675Orientation.signs 26 0xb752b27175a0a540a5b6b7a6b17575847184a06365b265726072b261ba21b72176216321a280b750a8408720b7a6a18675847082))).map Grid.toRows)
private def box29675_12_gram16_run32 : Option (Grid 12) := box29675_12_gram16_run32Rows.map Grid.ofRows
private theorem box29675_12_gram16_run32_eq : (box29675_12_gram16_run0.bind (run row29675Orientation.signs 26 0xb752b27175a0a540a5b6b7a6b17575847184a06365b265726072b261ba21b72176216321a280b750a8408720b7a6a18675847082)) = box29675_12_gram16_run32 := by decide +kernel

private theorem box29675_12_gram16_run : box29675_12_gram15_left.bind (run row29675Orientation.signs 58 0xb752b27175a0a540a5b6b7a6b17575847184a06365b265726072b261ba21b72176216321a280b750a8408720b7a6a18675847082867261727162b0526132b781b261b8517621a870a470ba4087403210b7a6b485b185b094718461845084647271626132b8915481528142819081408150212180) = box29675_12_gram16_run32 :=
  run_from_eq row29675Orientation.signs 32 26 0xb752b27175a0a540a5b6b7a6b17575847184a06365b265726072b261ba21b72176216321a280b750a8408720b7a6a18675847082867261727162b0526132b781b261b8517621a870a470ba4087403210b7a6b485b185b094718461845084647271626132b8915481528142819081408150212180 box29675_12_gram16_run0_eq (box29675_12_gram16_run32_eq)

def box29675_12_gram16 : Tree 12 := .close 58 0xb752b27175a0a540a5b6b7a6b17575847184a06365b265726072b261ba21b72176216321a280b750a8408720b7a6a18675847082867261727162b0526132b781b261b8517621a870a470ba4087403210b7a6b485b185b094718461845084647271626132b8915481528142819081408150212180
private theorem box29675_12_gram16_checked : box29675_12_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram16_run (by decide +kernel)

private def box29675_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram15_right.bind (run row29675Orientation.signs 6 0x106360727082768087404081))).map Grid.toRows)
private def box29675_12_gram17_run0 : Option (Grid 12) := box29675_12_gram17_run0Rows.map Grid.ofRows
private theorem box29675_12_gram17_run0_eq : (box29675_12_gram15_right.bind (run row29675Orientation.signs 6 0x106360727082768087404081)) = box29675_12_gram17_run0 := by decide +kernel

private theorem box29675_12_gram17_run : box29675_12_gram15_right.bind (run row29675Orientation.signs 6 0x106360727082768087404081) = box29675_12_gram17_run0 :=
  box29675_12_gram17_run0_eq

def box29675_12_gram17 : Tree 12 := .close 6 0x106360727082768087404081
private theorem box29675_12_gram17_checked : box29675_12_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box29675_12_gram17_run (by decide +kernel)

def box29675_12_gram15 : Tree 12 := .split 21 0x8672b06276806082a4702130872032104287618771847082874021308720a87440817680328087408310 1 8 (-81218963487086) box29675_12_gram16 box29675_12_gram17
private theorem box29675_12_gram15_checked : box29675_12_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box29675_12_gram15_run box29675_12_gram15_left_eq box29675_12_gram15_right_eq box29675_12_gram16_checked box29675_12_gram17_checked

private def box29675_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram14_right.bind (run row29675Orientation.signs 1 0x9081))).map Grid.toRows)
private def box29675_12_gram18_run0 : Option (Grid 12) := box29675_12_gram18_run0Rows.map Grid.ofRows
private theorem box29675_12_gram18_run0_eq : (box29675_12_gram14_right.bind (run row29675Orientation.signs 1 0x9081)) = box29675_12_gram18_run0 := by decide +kernel

private theorem box29675_12_gram18_run : box29675_12_gram14_right.bind (run row29675Orientation.signs 1 0x9081) = box29675_12_gram18_run0 :=
  box29675_12_gram18_run0_eq

private def box29675_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram18_run0 0 0 1 8 (-81218963487086) false).map Grid.toRows)
private def box29675_12_gram18_left : Option (Grid 12) := box29675_12_gram18_leftRows.map Grid.ofRows
private theorem box29675_12_gram18_left_eq : splitChild? row29675Orientation.signs box29675_12_gram18_run0 0 0 1 8 (-81218963487086) false = box29675_12_gram18_left := by decide +kernel

private def box29675_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram18_run0 0 0 1 8 (-81218963487086) true).map Grid.toRows)
private def box29675_12_gram18_right : Option (Grid 12) := box29675_12_gram18_rightRows.map Grid.ofRows
private theorem box29675_12_gram18_right_eq : splitChild? row29675Orientation.signs box29675_12_gram18_run0 0 0 1 8 (-81218963487086) true = box29675_12_gram18_right := by decide +kernel

private def box29675_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram18_left.bind (run row29675Orientation.signs 7 0x95414350b485b185b89154815081))).map Grid.toRows)
private def box29675_12_gram19_run0 : Option (Grid 12) := box29675_12_gram19_run0Rows.map Grid.ofRows
private theorem box29675_12_gram19_run0_eq : (box29675_12_gram18_left.bind (run row29675Orientation.signs 7 0x95414350b485b185b89154815081)) = box29675_12_gram19_run0 := by decide +kernel

private theorem box29675_12_gram19_run : box29675_12_gram18_left.bind (run row29675Orientation.signs 7 0x95414350b485b185b89154815081) = box29675_12_gram19_run0 :=
  box29675_12_gram19_run0_eq

private def box29675_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram19_run0 0 0 0 8 (105113888198439) false).map Grid.toRows)
private def box29675_12_gram19_left : Option (Grid 12) := box29675_12_gram19_leftRows.map Grid.ofRows
private theorem box29675_12_gram19_left_eq : splitChild? row29675Orientation.signs box29675_12_gram19_run0 0 0 0 8 (105113888198439) false = box29675_12_gram19_left := by decide +kernel

private def box29675_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram19_run0 0 0 0 8 (105113888198439) true).map Grid.toRows)
private def box29675_12_gram19_right : Option (Grid 12) := box29675_12_gram19_rightRows.map Grid.ofRows
private theorem box29675_12_gram19_right_eq : splitChild? row29675Orientation.signs box29675_12_gram19_run0 0 0 0 8 (105113888198439) true = box29675_12_gram19_right := by decide +kernel

private def box29675_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram19_left.bind (run row29675Orientation.signs 9 0x403121307184608243817680328087408310))).map Grid.toRows)
private def box29675_12_gram20_run0 : Option (Grid 12) := box29675_12_gram20_run0Rows.map Grid.ofRows
private theorem box29675_12_gram20_run0_eq : (box29675_12_gram19_left.bind (run row29675Orientation.signs 9 0x403121307184608243817680328087408310)) = box29675_12_gram20_run0 := by decide +kernel

private theorem box29675_12_gram20_run : box29675_12_gram19_left.bind (run row29675Orientation.signs 9 0x403121307184608243817680328087408310) = box29675_12_gram20_run0 :=
  box29675_12_gram20_run0_eq

private def box29675_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram20_run0 0 0 1 8 (-86682043687349) false).map Grid.toRows)
private def box29675_12_gram20_left : Option (Grid 12) := box29675_12_gram20_leftRows.map Grid.ofRows
private theorem box29675_12_gram20_left_eq : splitChild? row29675Orientation.signs box29675_12_gram20_run0 0 0 1 8 (-86682043687349) false = box29675_12_gram20_left := by decide +kernel

private def box29675_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram20_run0 0 0 1 8 (-86682043687349) true).map Grid.toRows)
private def box29675_12_gram20_right : Option (Grid 12) := box29675_12_gram20_rightRows.map Grid.ofRows
private theorem box29675_12_gram20_right_eq : splitChild? row29675Orientation.signs box29675_12_gram20_run0 0 0 1 8 (-86682043687349) true = box29675_12_gram20_right := by decide +kernel

private def box29675_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram20_left.bind (run row29675Orientation.signs 29 0x20b5b0757584b274b470b740b7a6b485b0947082b052b781b851b7a076804280ba408740b485b185b09450844253b8915481438190814081b851))).map Grid.toRows)
private def box29675_12_gram21_run0 : Option (Grid 12) := box29675_12_gram21_run0Rows.map Grid.ofRows
private theorem box29675_12_gram21_run0_eq : (box29675_12_gram20_left.bind (run row29675Orientation.signs 29 0x20b5b0757584b274b470b740b7a6b485b0947082b052b781b851b7a076804280ba408740b485b185b09450844253b8915481438190814081b851)) = box29675_12_gram21_run0 := by decide +kernel

private theorem box29675_12_gram21_run : box29675_12_gram20_left.bind (run row29675Orientation.signs 29 0x20b5b0757584b274b470b740b7a6b485b0947082b052b781b851b7a076804280ba408740b485b185b09450844253b8915481438190814081b851) = box29675_12_gram21_run0 :=
  box29675_12_gram21_run0_eq

def box29675_12_gram21 : Tree 12 := .close 29 0x20b5b0757584b274b470b740b7a6b485b0947082b052b781b851b7a076804280ba408740b485b185b09450844253b8915481438190814081b851
private theorem box29675_12_gram21_checked : box29675_12_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram21_run (by decide +kernel)

private def box29675_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram20_right.bind (run row29675Orientation.signs 32 0x95b7b7a6758497a37352b781534187217621978076807380ba40a94087407540b485b0947584618450849083b792978290827082647271628742643261329581948154814381928152814281508140814251b821328021808310))).map Grid.toRows)
private def box29675_12_gram22_run0 : Option (Grid 12) := box29675_12_gram22_run0Rows.map Grid.ofRows
private theorem box29675_12_gram22_run0_eq : (box29675_12_gram20_right.bind (run row29675Orientation.signs 32 0x95b7b7a6758497a37352b781534187217621978076807380ba40a94087407540b485b0947584618450849083b792978290827082647271628742643261329581948154814381928152814281508140814251b821328021808310)) = box29675_12_gram22_run0 := by decide +kernel

private def box29675_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram22_run0.bind (run row29675Orientation.signs 13 0x95b7b7a6758497a37352b781534187217621978076807380ba40))).map Grid.toRows)
private def box29675_12_gram22_run32 : Option (Grid 12) := box29675_12_gram22_run32Rows.map Grid.ofRows
private theorem box29675_12_gram22_run32_eq : (box29675_12_gram22_run0.bind (run row29675Orientation.signs 13 0x95b7b7a6758497a37352b781534187217621978076807380ba40)) = box29675_12_gram22_run32 := by decide +kernel

private theorem box29675_12_gram22_run : box29675_12_gram20_right.bind (run row29675Orientation.signs 45 0x95b7b7a6758497a37352b781534187217621978076807380ba40a94087407540b485b0947584618450849083b792978290827082647271628742643261329581948154814381928152814281508140814251b821328021808310) = box29675_12_gram22_run32 :=
  run_from_eq row29675Orientation.signs 32 13 0x95b7b7a6758497a37352b781534187217621978076807380ba40a94087407540b485b0947584618450849083b792978290827082647271628742643261329581948154814381928152814281508140814251b821328021808310 box29675_12_gram22_run0_eq (box29675_12_gram22_run32_eq)

def box29675_12_gram22 : Tree 12 := .close 45 0x95b7b7a6758497a37352b781534187217621978076807380ba40a94087407540b485b0947584618450849083b792978290827082647271628742643261329581948154814381928152814281508140814251b821328021808310
private theorem box29675_12_gram22_checked : box29675_12_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box29675_12_gram22_run (by decide +kernel)

def box29675_12_gram20 : Tree 12 := .split 9 0x403121307184608243817680328087408310 1 8 (-86682043687349) box29675_12_gram21 box29675_12_gram22
private theorem box29675_12_gram20_checked : box29675_12_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box29675_12_gram20_run box29675_12_gram20_left_eq box29675_12_gram20_right_eq box29675_12_gram21_checked box29675_12_gram22_checked

private def box29675_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram19_right.bind (run row29675Orientation.signs 10 0xb7a6ba4076808740b09440314381908132808310))).map Grid.toRows)
private def box29675_12_gram23_run0 : Option (Grid 12) := box29675_12_gram23_run0Rows.map Grid.ofRows
private theorem box29675_12_gram23_run0_eq : (box29675_12_gram19_right.bind (run row29675Orientation.signs 10 0xb7a6ba4076808740b09440314381908132808310)) = box29675_12_gram23_run0 := by decide +kernel

private theorem box29675_12_gram23_run : box29675_12_gram19_right.bind (run row29675Orientation.signs 10 0xb7a6ba4076808740b09440314381908132808310) = box29675_12_gram23_run0 :=
  box29675_12_gram23_run0_eq

private def box29675_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram23_run0 0 0 1 8 (-86682043687349) false).map Grid.toRows)
private def box29675_12_gram23_left : Option (Grid 12) := box29675_12_gram23_leftRows.map Grid.ofRows
private theorem box29675_12_gram23_left_eq : splitChild? row29675Orientation.signs box29675_12_gram23_run0 0 0 1 8 (-86682043687349) false = box29675_12_gram23_left := by decide +kernel

private def box29675_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram23_run0 0 0 1 8 (-86682043687349) true).map Grid.toRows)
private def box29675_12_gram23_right : Option (Grid 12) := box29675_12_gram23_rightRows.map Grid.ofRows
private theorem box29675_12_gram23_right_eq : splitChild? row29675Orientation.signs box29675_12_gram23_run0 0 0 1 8 (-86682043687349) true = box29675_12_gram23_right := by decide +kernel

private def box29675_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram23_left.bind (run row29675Orientation.signs 32 0x21b6b27561846472648175b042b0b7a0b175b07575847184618421846472b052643250314280b470b7408740b7a6b485b094b052b7817681b8515341504142314031ba406187b485b185718461832183b8915481438190815081b85161808310))).map Grid.toRows)
private def box29675_12_gram24_run0 : Option (Grid 12) := box29675_12_gram24_run0Rows.map Grid.ofRows
private theorem box29675_12_gram24_run0_eq : (box29675_12_gram23_left.bind (run row29675Orientation.signs 32 0x21b6b27561846472648175b042b0b7a0b175b07575847184618421846472b052643250314280b470b7408740b7a6b485b094b052b7817681b8515341504142314031ba406187b485b185718461832183b8915481438190815081b85161808310)) = box29675_12_gram24_run0 := by decide +kernel

private def box29675_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram24_run0.bind (run row29675Orientation.signs 16 0x21b6b27561846472648175b042b0b7a0b175b07575847184618421846472b052))).map Grid.toRows)
private def box29675_12_gram24_run32 : Option (Grid 12) := box29675_12_gram24_run32Rows.map Grid.ofRows
private theorem box29675_12_gram24_run32_eq : (box29675_12_gram24_run0.bind (run row29675Orientation.signs 16 0x21b6b27561846472648175b042b0b7a0b175b07575847184618421846472b052)) = box29675_12_gram24_run32 := by decide +kernel

private theorem box29675_12_gram24_run : box29675_12_gram23_left.bind (run row29675Orientation.signs 48 0x21b6b27561846472648175b042b0b7a0b175b07575847184618421846472b052643250314280b470b7408740b7a6b485b094b052b7817681b8515341504142314031ba406187b485b185718461832183b8915481438190815081b85161808310) = box29675_12_gram24_run32 :=
  run_from_eq row29675Orientation.signs 32 16 0x21b6b27561846472648175b042b0b7a0b175b07575847184618421846472b052643250314280b470b7408740b7a6b485b094b052b7817681b8515341504142314031ba406187b485b185718461832183b8915481438190815081b85161808310 box29675_12_gram24_run0_eq (box29675_12_gram24_run32_eq)

def box29675_12_gram24 : Tree 12 := .close 48 0x21b6b27561846472648175b042b0b7a0b175b07575847184618421846472b052643250314280b470b7408740b7a6b485b094b052b7817681b8515341504142314031ba406187b485b185718461832183b8915481438190815081b85161808310
private theorem box29675_12_gram24_checked : box29675_12_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram24_run (by decide +kernel)

private def box29675_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram23_right.bind (run row29675Orientation.signs 18 0xba40b740b7a6b7817680a4708740b7a6b0944031ba40b48571844253948154814381b851))).map Grid.toRows)
private def box29675_12_gram25_run0 : Option (Grid 12) := box29675_12_gram25_run0Rows.map Grid.ofRows
private theorem box29675_12_gram25_run0_eq : (box29675_12_gram23_right.bind (run row29675Orientation.signs 18 0xba40b740b7a6b7817680a4708740b7a6b0944031ba40b48571844253948154814381b851)) = box29675_12_gram25_run0 := by decide +kernel

private theorem box29675_12_gram25_run : box29675_12_gram23_right.bind (run row29675Orientation.signs 18 0xba40b740b7a6b7817680a4708740b7a6b0944031ba40b48571844253948154814381b851) = box29675_12_gram25_run0 :=
  box29675_12_gram25_run0_eq

private def box29675_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram25_run0 0 0 0 8 (110432550390773) false).map Grid.toRows)
private def box29675_12_gram25_left : Option (Grid 12) := box29675_12_gram25_leftRows.map Grid.ofRows
private theorem box29675_12_gram25_left_eq : splitChild? row29675Orientation.signs box29675_12_gram25_run0 0 0 0 8 (110432550390773) false = box29675_12_gram25_left := by decide +kernel

private def box29675_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram25_run0 0 0 0 8 (110432550390773) true).map Grid.toRows)
private def box29675_12_gram25_right : Option (Grid 12) := box29675_12_gram25_rightRows.map Grid.ofRows
private theorem box29675_12_gram25_right_eq : splitChild? row29675Orientation.signs box29675_12_gram25_run0 0 0 0 8 (110432550390773) true = box29675_12_gram25_right := by decide +kernel

private def box29675_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram25_left.bind (run row29675Orientation.signs 24 0x507475b252815081b271b2802180b870b74087402130b7a6b175b075b094758471845084908340817680328087408310))).map Grid.toRows)
private def box29675_12_gram26_run0 : Option (Grid 12) := box29675_12_gram26_run0Rows.map Grid.ofRows
private theorem box29675_12_gram26_run0_eq : (box29675_12_gram25_left.bind (run row29675Orientation.signs 24 0x507475b252815081b271b2802180b870b74087402130b7a6b175b075b094758471845084908340817680328087408310)) = box29675_12_gram26_run0 := by decide +kernel

private theorem box29675_12_gram26_run : box29675_12_gram25_left.bind (run row29675Orientation.signs 24 0x507475b252815081b271b2802180b870b74087402130b7a6b175b075b094758471845084908340817680328087408310) = box29675_12_gram26_run0 :=
  box29675_12_gram26_run0_eq

def box29675_12_gram26 : Tree 12 := .close 24 0x507475b252815081b271b2802180b870b74087402130b7a6b175b075b094758471845084908340817680328087408310
private theorem box29675_12_gram26_checked : box29675_12_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram26_run (by decide +kernel)

private def box29675_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram25_right.bind (run row29675Orientation.signs 32 0x42b7b7a6b485b85176804280b250b840b7408740b485b175b07560b2b8514031b4a0b250b7a6b175b075b09475847184b1524381908150817680218087408310))).map Grid.toRows)
private def box29675_12_gram27_run0 : Option (Grid 12) := box29675_12_gram27_run0Rows.map Grid.ofRows
private theorem box29675_12_gram27_run0_eq : (box29675_12_gram25_right.bind (run row29675Orientation.signs 32 0x42b7b7a6b485b85176804280b250b840b7408740b485b175b07560b2b8514031b4a0b250b7a6b175b075b09475847184b1524381908150817680218087408310)) = box29675_12_gram27_run0 := by decide +kernel

private theorem box29675_12_gram27_run : box29675_12_gram25_right.bind (run row29675Orientation.signs 32 0x42b7b7a6b485b85176804280b250b840b7408740b485b175b07560b2b8514031b4a0b250b7a6b175b075b09475847184b1524381908150817680218087408310) = box29675_12_gram27_run0 :=
  box29675_12_gram27_run0_eq

def box29675_12_gram27 : Tree 12 := .close 32 0x42b7b7a6b485b85176804280b250b840b7408740b485b175b07560b2b8514031b4a0b250b7a6b175b075b09475847184b1524381908150817680218087408310
private theorem box29675_12_gram27_checked : box29675_12_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box29675_12_gram27_run (by decide +kernel)

def box29675_12_gram25 : Tree 12 := .split 18 0xba40b740b7a6b7817680a4708740b7a6b0944031ba40b48571844253948154814381b851 0 8 (110432550390773) box29675_12_gram26 box29675_12_gram27
private theorem box29675_12_gram25_checked : box29675_12_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box29675_12_gram25_run box29675_12_gram25_left_eq box29675_12_gram25_right_eq box29675_12_gram26_checked box29675_12_gram27_checked

def box29675_12_gram23 : Tree 12 := .split 10 0xb7a6ba4076808740b09440314381908132808310 1 8 (-86682043687349) box29675_12_gram24 box29675_12_gram25
private theorem box29675_12_gram23_checked : box29675_12_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box29675_12_gram23_run box29675_12_gram23_left_eq box29675_12_gram23_right_eq box29675_12_gram24_checked box29675_12_gram25_checked

def box29675_12_gram19 : Tree 12 := .split 7 0x95414350b485b185b89154815081 0 8 (105113888198439) box29675_12_gram20 box29675_12_gram23
private theorem box29675_12_gram19_checked : box29675_12_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box29675_12_gram19_run box29675_12_gram19_left_eq box29675_12_gram19_right_eq box29675_12_gram20_checked box29675_12_gram23_checked

private def box29675_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram18_right.bind (run row29675Orientation.signs 1 0x5481))).map Grid.toRows)
private def box29675_12_gram28_run0 : Option (Grid 12) := box29675_12_gram28_run0Rows.map Grid.ofRows
private theorem box29675_12_gram28_run0_eq : (box29675_12_gram18_right.bind (run row29675Orientation.signs 1 0x5481)) = box29675_12_gram28_run0 := by decide +kernel

private theorem box29675_12_gram28_run : box29675_12_gram18_right.bind (run row29675Orientation.signs 1 0x5481) = box29675_12_gram28_run0 :=
  box29675_12_gram28_run0_eq

private def box29675_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram28_run0 0 0 0 8 (105113888198439) false).map Grid.toRows)
private def box29675_12_gram28_left : Option (Grid 12) := box29675_12_gram28_leftRows.map Grid.ofRows
private theorem box29675_12_gram28_left_eq : splitChild? row29675Orientation.signs box29675_12_gram28_run0 0 0 0 8 (105113888198439) false = box29675_12_gram28_left := by decide +kernel

private def box29675_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram28_run0 0 0 0 8 (105113888198439) true).map Grid.toRows)
private def box29675_12_gram28_right : Option (Grid 12) := box29675_12_gram28_rightRows.map Grid.ofRows
private theorem box29675_12_gram28_right_eq : splitChild? row29675Orientation.signs box29675_12_gram28_run0 0 0 0 8 (105113888198439) true = box29675_12_gram28_right := by decide +kernel

private def box29675_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram28_left.bind (run row29675Orientation.signs 32 0x21b6b275b1657584618486726572648187217621b75064a7b7a6b0947584718471627680a4806480ba4087406187b4856084a874a893b792708264726432613292815281428150812180a4704350a940974087402130b094718450849083425397826532438140817680328087408310))).map Grid.toRows)
private def box29675_12_gram29_run0 : Option (Grid 12) := box29675_12_gram29_run0Rows.map Grid.ofRows
private theorem box29675_12_gram29_run0_eq : (box29675_12_gram28_left.bind (run row29675Orientation.signs 32 0x21b6b275b1657584618486726572648187217621b75064a7b7a6b0947584718471627680a4806480ba4087406187b4856084a874a893b792708264726432613292815281428150812180a4704350a940974087402130b094718450849083425397826532438140817680328087408310)) = box29675_12_gram29_run0 := by decide +kernel

private def box29675_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram29_run0.bind (run row29675Orientation.signs 24 0x21b6b275b1657584618486726572648187217621b75064a7b7a6b0947584718471627680a4806480ba4087406187b485))).map Grid.toRows)
private def box29675_12_gram29_run32 : Option (Grid 12) := box29675_12_gram29_run32Rows.map Grid.ofRows
private theorem box29675_12_gram29_run32_eq : (box29675_12_gram29_run0.bind (run row29675Orientation.signs 24 0x21b6b275b1657584618486726572648187217621b75064a7b7a6b0947584718471627680a4806480ba4087406187b485)) = box29675_12_gram29_run32 := by decide +kernel

private theorem box29675_12_gram29_run : box29675_12_gram28_left.bind (run row29675Orientation.signs 56 0x21b6b275b1657584618486726572648187217621b75064a7b7a6b0947584718471627680a4806480ba4087406187b4856084a874a893b792708264726432613292815281428150812180a4704350a940974087402130b094718450849083425397826532438140817680328087408310) = box29675_12_gram29_run32 :=
  run_from_eq row29675Orientation.signs 32 24 0x21b6b275b1657584618486726572648187217621b75064a7b7a6b0947584718471627680a4806480ba4087406187b4856084a874a893b792708264726432613292815281428150812180a4704350a940974087402130b094718450849083425397826532438140817680328087408310 box29675_12_gram29_run0_eq (box29675_12_gram29_run32_eq)

def box29675_12_gram29 : Tree 12 := .close 56 0x21b6b275b1657584618486726572648187217621b75064a7b7a6b0947584718471627680a4806480ba4087406187b4856084a874a893b792708264726432613292815281428150812180a4704350a940974087402130b094718450849083425397826532438140817680328087408310
private theorem box29675_12_gram29_checked : box29675_12_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram29_run (by decide +kernel)

private def box29675_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram28_right.bind (run row29675Orientation.signs 14 0xa853a540a541a143a470403143502130438190815081328087408310))).map Grid.toRows)
private def box29675_12_gram30_run0 : Option (Grid 12) := box29675_12_gram30_run0Rows.map Grid.ofRows
private theorem box29675_12_gram30_run0_eq : (box29675_12_gram28_right.bind (run row29675Orientation.signs 14 0xa853a540a541a143a470403143502130438190815081328087408310)) = box29675_12_gram30_run0 := by decide +kernel

private theorem box29675_12_gram30_run : box29675_12_gram28_right.bind (run row29675Orientation.signs 14 0xa853a540a541a143a470403143502130438190815081328087408310) = box29675_12_gram30_run0 :=
  box29675_12_gram30_run0_eq

private def box29675_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram30_run0 0 0 1 8 (-75755883286823) false).map Grid.toRows)
private def box29675_12_gram30_left : Option (Grid 12) := box29675_12_gram30_leftRows.map Grid.ofRows
private theorem box29675_12_gram30_left_eq : splitChild? row29675Orientation.signs box29675_12_gram30_run0 0 0 1 8 (-75755883286823) false = box29675_12_gram30_left := by decide +kernel

private def box29675_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_12_gram30_run0 0 0 1 8 (-75755883286823) true).map Grid.toRows)
private def box29675_12_gram30_right : Option (Grid 12) := box29675_12_gram30_rightRows.map Grid.ofRows
private theorem box29675_12_gram30_right_eq : splitChild? row29675Orientation.signs box29675_12_gram30_run0 0 0 1 8 (-75755883286823) true = box29675_12_gram30_right := by decide +kernel

private def box29675_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram30_left.bind (run row29675Orientation.signs 32 0xb472b74242b0b4a0b240b42042b7b7a6b485b07576a2b891b871b261b740b7a6a275b175618476a26481b470b740a5b6b7a6a275b0947584718461846572b7817680a280ba408740a5406187a5b6b7a6b485708265726472b0526432b85176804280a870a470ba40874075402130b485b185b094758471845084658361834253b89194815481438190815081408132808310))).map Grid.toRows)
private def box29675_12_gram31_run0 : Option (Grid 12) := box29675_12_gram31_run0Rows.map Grid.ofRows
private theorem box29675_12_gram31_run0_eq : (box29675_12_gram30_left.bind (run row29675Orientation.signs 32 0xb472b74242b0b4a0b240b42042b7b7a6b485b07576a2b891b871b261b740b7a6a275b175618476a26481b470b740a5b6b7a6a275b0947584718461846572b7817680a280ba408740a5406187a5b6b7a6b485708265726472b0526432b85176804280a870a470ba40874075402130b485b185b094758471845084658361834253b89194815481438190815081408132808310)) = box29675_12_gram31_run0 := by decide +kernel

private def box29675_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram31_run0.bind (run row29675Orientation.signs 32 0xb472b74242b0b4a0b240b42042b7b7a6b485b07576a2b891b871b261b740b7a6a275b175618476a26481b470b740a5b6b7a6a275b0947584718461846572b7817680a280ba408740a5406187a5b6b7a6b485))).map Grid.toRows)
private def box29675_12_gram31_run32 : Option (Grid 12) := box29675_12_gram31_run32Rows.map Grid.ofRows
private theorem box29675_12_gram31_run32_eq : (box29675_12_gram31_run0.bind (run row29675Orientation.signs 32 0xb472b74242b0b4a0b240b42042b7b7a6b485b07576a2b891b871b261b740b7a6a275b175618476a26481b470b740a5b6b7a6a275b0947584718461846572b7817680a280ba408740a5406187a5b6b7a6b485)) = box29675_12_gram31_run32 := by decide +kernel

private def box29675_12_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram31_run32.bind (run row29675Orientation.signs 9 0xb472b74242b0b4a0b240b42042b7b7a6b485))).map Grid.toRows)
private def box29675_12_gram31_run64 : Option (Grid 12) := box29675_12_gram31_run64Rows.map Grid.ofRows
private theorem box29675_12_gram31_run64_eq : (box29675_12_gram31_run32.bind (run row29675Orientation.signs 9 0xb472b74242b0b4a0b240b42042b7b7a6b485)) = box29675_12_gram31_run64 := by decide +kernel

private theorem box29675_12_gram31_run : box29675_12_gram30_left.bind (run row29675Orientation.signs 73 0xb472b74242b0b4a0b240b42042b7b7a6b485b07576a2b891b871b261b740b7a6a275b175618476a26481b470b740a5b6b7a6a275b0947584718461846572b7817680a280ba408740a5406187a5b6b7a6b485708265726472b0526432b85176804280a870a470ba40874075402130b485b185b094758471845084658361834253b89194815481438190815081408132808310) = box29675_12_gram31_run64 :=
  run_from_eq row29675Orientation.signs 32 41 0xb472b74242b0b4a0b240b42042b7b7a6b485b07576a2b891b871b261b740b7a6a275b175618476a26481b470b740a5b6b7a6a275b0947584718461846572b7817680a280ba408740a5406187a5b6b7a6b485708265726472b0526432b85176804280a870a470ba40874075402130b485b185b094758471845084658361834253b89194815481438190815081408132808310 box29675_12_gram31_run0_eq (run_from_eq row29675Orientation.signs 32 9 0xb472b74242b0b4a0b240b42042b7b7a6b485b07576a2b891b871b261b740b7a6a275b175618476a26481b470b740a5b6b7a6a275b0947584718461846572b7817680a280ba408740a5406187a5b6b7a6b485 box29675_12_gram31_run32_eq (box29675_12_gram31_run64_eq))

def box29675_12_gram31 : Tree 12 := .close 73 0xb472b74242b0b4a0b240b42042b7b7a6b485b07576a2b891b871b261b740b7a6a275b175618476a26481b470b740a5b6b7a6a275b0947584718461846572b7817680a280ba408740a5406187a5b6b7a6b485708265726472b0526432b85176804280a870a470ba40874075402130b485b185b094758471845084658361834253b89194815481438190815081408132808310
private theorem box29675_12_gram31_checked : box29675_12_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box29675_12_gram31_run (by decide +kernel)

private def box29675_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram30_right.bind (run row29675Orientation.signs 32 0x21b6b275b16575846184b7508740b7a6b094708265726472508176806480ba4087407540b485b09475845084658390836432613294815481528142814081425121808310))).map Grid.toRows)
private def box29675_12_gram32_run0 : Option (Grid 12) := box29675_12_gram32_run0Rows.map Grid.ofRows
private theorem box29675_12_gram32_run0_eq : (box29675_12_gram30_right.bind (run row29675Orientation.signs 32 0x21b6b275b16575846184b7508740b7a6b094708265726472508176806480ba4087407540b485b09475845084658390836432613294815481528142814081425121808310)) = box29675_12_gram32_run0 := by decide +kernel

private def box29675_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram32_run0.bind (run row29675Orientation.signs 2 0x21b6b275))).map Grid.toRows)
private def box29675_12_gram32_run32 : Option (Grid 12) := box29675_12_gram32_run32Rows.map Grid.ofRows
private theorem box29675_12_gram32_run32_eq : (box29675_12_gram32_run0.bind (run row29675Orientation.signs 2 0x21b6b275)) = box29675_12_gram32_run32 := by decide +kernel

private theorem box29675_12_gram32_run : box29675_12_gram30_right.bind (run row29675Orientation.signs 34 0x21b6b275b16575846184b7508740b7a6b094708265726472508176806480ba4087407540b485b09475845084658390836432613294815481528142814081425121808310) = box29675_12_gram32_run32 :=
  run_from_eq row29675Orientation.signs 32 2 0x21b6b275b16575846184b7508740b7a6b094708265726472508176806480ba4087407540b485b09475845084658390836432613294815481528142814081425121808310 box29675_12_gram32_run0_eq (box29675_12_gram32_run32_eq)

def box29675_12_gram32 : Tree 12 := .close 34 0x21b6b275b16575846184b7508740b7a6b094708265726472508176806480ba4087407540b485b09475845084658390836432613294815481528142814081425121808310
private theorem box29675_12_gram32_checked : box29675_12_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box29675_12_gram32_run (by decide +kernel)

def box29675_12_gram30 : Tree 12 := .split 14 0xa853a540a541a143a470403143502130438190815081328087408310 1 8 (-75755883286823) box29675_12_gram31 box29675_12_gram32
private theorem box29675_12_gram30_checked : box29675_12_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box29675_12_gram30_run box29675_12_gram30_left_eq box29675_12_gram30_right_eq box29675_12_gram31_checked box29675_12_gram32_checked

def box29675_12_gram28 : Tree 12 := .split 1 0x5481 0 8 (105113888198439) box29675_12_gram29 box29675_12_gram30
private theorem box29675_12_gram28_checked : box29675_12_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box29675_12_gram28_run box29675_12_gram28_left_eq box29675_12_gram28_right_eq box29675_12_gram29_checked box29675_12_gram30_checked

def box29675_12_gram18 : Tree 12 := .split 1 0x9081 1 8 (-81218963487086) box29675_12_gram19 box29675_12_gram28
private theorem box29675_12_gram18_checked : box29675_12_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box29675_12_gram18_run box29675_12_gram18_left_eq box29675_12_gram18_right_eq box29675_12_gram19_checked box29675_12_gram28_checked

def box29675_12_gram14 : Tree 12 := .split 2 0xb4855481 0 8 (94476563813772) box29675_12_gram15 box29675_12_gram18
private theorem box29675_12_gram14_checked : box29675_12_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_12_gram14_run box29675_12_gram14_left_eq box29675_12_gram14_right_eq box29675_12_gram15_checked box29675_12_gram18_checked

def box29675_12_gram6 : Tree 12 := .split 0 0x0 1 8 (-92145123887611) box29675_12_gram7 box29675_12_gram14
private theorem box29675_12_gram6_checked : box29675_12_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box29675_12_gram6_run box29675_12_gram6_left_eq box29675_12_gram6_right_eq box29675_12_gram7_checked box29675_12_gram14_checked

def box29675_12_gram4 : Tree 12 := .split 3 0x6182b8919281 0 8 (73201915044437) box29675_12_gram5 box29675_12_gram6
private theorem box29675_12_gram4_checked : box29675_12_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box29675_12_gram4_run box29675_12_gram4_left_eq box29675_12_gram4_right_eq box29675_12_gram5_checked box29675_12_gram6_checked

private def box29675_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_12_gram3_right.bind (run row29675Orientation.signs 4 0x8154548181545481))).map Grid.toRows)
private def box29675_12_gram33_run0 : Option (Grid 12) := box29675_12_gram33_run0Rows.map Grid.ofRows
private theorem box29675_12_gram33_run0_eq : (box29675_12_gram3_right.bind (run row29675Orientation.signs 4 0x8154548181545481)) = box29675_12_gram33_run0 := by decide +kernel

private theorem box29675_12_gram33_run : box29675_12_gram3_right.bind (run row29675Orientation.signs 4 0x8154548181545481) = box29675_12_gram33_run0 :=
  box29675_12_gram33_run0_eq

def box29675_12_gram33 : Tree 12 := .close 4 0x8154548181545481
private theorem box29675_12_gram33_checked : box29675_12_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box29675_12_gram33_run (by decide +kernel)

def box29675_12_gram3 : Tree 12 := .split 1 0x6082 1 8 (-70292803086560) box29675_12_gram4 box29675_12_gram33
theorem box29675_12_gram3_checked : box29675_12_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box29675_12_gram3_run box29675_12_gram3_left_eq box29675_12_gram3_right_eq box29675_12_gram4_checked box29675_12_gram33_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
