module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

/-! # Gram checks for row 5674 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram50_right.bind (run row5674Orientation.signs 8 0x937676939376769393767693937676939073))).map Grid.toRows)
private def box5674_14_gram92_run0 : Option (Grid 12) := box5674_14_gram92_run0Rows.map Grid.ofRows
private theorem box5674_14_gram92_run0_eq : (box5674_14_gram50_right.bind (run row5674Orientation.signs 8 0x937676939376769393767693937676939073)) = box5674_14_gram92_run0 := by decide +kernel

private def box5674_14_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram92_run0.bind (run row5674Orientation.signs 1 0x9376))).map Grid.toRows)
private def box5674_14_gram92_run8 : Option (Grid 12) := box5674_14_gram92_run8Rows.map Grid.ofRows
private theorem box5674_14_gram92_run8_eq : (box5674_14_gram92_run0.bind (run row5674Orientation.signs 1 0x9376)) = box5674_14_gram92_run8 := by decide +kernel

private theorem box5674_14_gram92_run : box5674_14_gram50_right.bind (run row5674Orientation.signs 9 0x937676939376769393767693937676939073) = box5674_14_gram92_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x937676939376769393767693937676939073 box5674_14_gram92_run0_eq (box5674_14_gram92_run8_eq)

private def box5674_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram92_run8 0 0 1 9 (69023356678470) false).map Grid.toRows)
private def box5674_14_gram92_left : Option (Grid 12) := box5674_14_gram92_leftRows.map Grid.ofRows
private theorem box5674_14_gram92_left_eq : splitChild? row5674Orientation.signs box5674_14_gram92_run8 0 0 1 9 (69023356678470) false = box5674_14_gram92_left := by decide +kernel

private def box5674_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram92_run8 0 0 1 9 (69023356678470) true).map Grid.toRows)
private def box5674_14_gram92_right : Option (Grid 12) := box5674_14_gram92_rightRows.map Grid.ofRows
private theorem box5674_14_gram92_right_eq : splitChild? row5674Orientation.signs box5674_14_gram92_run8 0 0 1 9 (69023356678470) true = box5674_14_gram92_right := by decide +kernel

private theorem box5674_14_gram93_run : box5674_14_gram92_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram92_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram92_left

private def box5674_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram92_left 0 0 3 9 (-163427755955483) false).map Grid.toRows)
private def box5674_14_gram93_left : Option (Grid 12) := box5674_14_gram93_leftRows.map Grid.ofRows
private theorem box5674_14_gram93_left_eq : splitChild? row5674Orientation.signs box5674_14_gram92_left 0 0 3 9 (-163427755955483) false = box5674_14_gram93_left := by decide +kernel

private def box5674_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram92_left 0 0 3 9 (-163427755955483) true).map Grid.toRows)
private def box5674_14_gram93_right : Option (Grid 12) := box5674_14_gram93_rightRows.map Grid.ofRows
private theorem box5674_14_gram93_right_eq : splitChild? row5674Orientation.signs box5674_14_gram92_left 0 0 3 9 (-163427755955483) true = box5674_14_gram93_right := by decide +kernel

private def box5674_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram93_left.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a1739763a063506243919261326140317290219091306130931065a7a697a397609790767693719360939073976390634391))).map Grid.toRows)
private def box5674_14_gram94_run0 : Option (Grid 12) := box5674_14_gram94_run0Rows.map Grid.ofRows
private theorem box5674_14_gram94_run0_eq : (box5674_14_gram93_left.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a1739763a063506243919261326140317290219091306130931065a7a697a397609790767693719360939073976390634391)) = box5674_14_gram94_run0 := by decide +kernel

private def box5674_14_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram94_run0.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a1739763a063506243919261326140317290219091306130931065a7a697a3976097))).map Grid.toRows)
private def box5674_14_gram94_run8 : Option (Grid 12) := box5674_14_gram94_run8Rows.map Grid.ofRows
private theorem box5674_14_gram94_run8_eq : (box5674_14_gram94_run0.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a1739763a063506243919261326140317290219091306130931065a7a697a3976097)) = box5674_14_gram94_run8 := by decide +kernel

private def box5674_14_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram94_run8.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a1739763a063506243919261326140317290))).map Grid.toRows)
private def box5674_14_gram94_run16 : Option (Grid 12) := box5674_14_gram94_run16Rows.map Grid.ofRows
private theorem box5674_14_gram94_run16_eq : (box5674_14_gram94_run8.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a1739763a063506243919261326140317290)) = box5674_14_gram94_run16 := by decide +kernel

private def box5674_14_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram94_run16.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a173))).map Grid.toRows)
private def box5674_14_gram94_run24 : Option (Grid 12) := box5674_14_gram94_run24Rows.map Grid.ofRows
private theorem box5674_14_gram94_run24_eq : (box5674_14_gram94_run16.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a173)) = box5674_14_gram94_run24 := by decide +kernel

private def box5674_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram94_run24.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096))).map Grid.toRows)
private def box5674_14_gram94_run32 : Option (Grid 12) := box5674_14_gram94_run32Rows.map Grid.ofRows
private theorem box5674_14_gram94_run32_eq : (box5674_14_gram94_run24.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096)) = box5674_14_gram94_run32 := by decide +kernel

private def box5674_14_gram94_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram94_run32.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230))).map Grid.toRows)
private def box5674_14_gram94_run40 : Option (Grid 12) := box5674_14_gram94_run40Rows.map Grid.ofRows
private theorem box5674_14_gram94_run40_eq : (box5674_14_gram94_run32.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230)) = box5674_14_gram94_run40 := by decide +kernel

private def box5674_14_gram94_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram94_run40.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432))).map Grid.toRows)
private def box5674_14_gram94_run48 : Option (Grid 12) := box5674_14_gram94_run48Rows.map Grid.ofRows
private theorem box5674_14_gram94_run48_eq : (box5674_14_gram94_run40.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432)) = box5674_14_gram94_run48 := by decide +kernel

private def box5674_14_gram94_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram94_run48.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293))).map Grid.toRows)
private def box5674_14_gram94_run56 : Option (Grid 12) := box5674_14_gram94_run56Rows.map Grid.ofRows
private theorem box5674_14_gram94_run56_eq : (box5674_14_gram94_run48.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293)) = box5674_14_gram94_run56 := by decide +kernel

private def box5674_14_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram94_run56.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8))).map Grid.toRows)
private def box5674_14_gram94_run64 : Option (Grid 12) := box5674_14_gram94_run64Rows.map Grid.ofRows
private theorem box5674_14_gram94_run64_eq : (box5674_14_gram94_run56.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8)) = box5674_14_gram94_run64 := by decide +kernel

private def box5674_14_gram94_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram94_run64.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490))).map Grid.toRows)
private def box5674_14_gram94_run72 : Option (Grid 12) := box5674_14_gram94_run72Rows.map Grid.ofRows
private theorem box5674_14_gram94_run72_eq : (box5674_14_gram94_run64.bind (run row5674Orientation.signs 8 0xb275b78475929572b4324391926195a075a075907490)) = box5674_14_gram94_run72 := by decide +kernel

private def box5674_14_gram94_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram94_run72.bind (run row5674Orientation.signs 3 0xb275b7847592))).map Grid.toRows)
private def box5674_14_gram94_run80 : Option (Grid 12) := box5674_14_gram94_run80Rows.map Grid.ofRows
private theorem box5674_14_gram94_run80_eq : (box5674_14_gram94_run72.bind (run row5674Orientation.signs 3 0xb275b7847592)) = box5674_14_gram94_run80 := by decide +kernel

private theorem box5674_14_gram94_run : box5674_14_gram93_left.bind (run row5674Orientation.signs 83 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a1739763a063506243919261326140317290219091306130931065a7a697a397609790767693719360939073976390634391) = box5674_14_gram94_run80 :=
  run_from_eq row5674Orientation.signs 8 75 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a1739763a063506243919261326140317290219091306130931065a7a697a397609790767693719360939073976390634391 box5674_14_gram94_run0_eq (run_from_eq row5674Orientation.signs 8 67 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a1739763a063506243919261326140317290219091306130931065a7a697a3976097 box5674_14_gram94_run8_eq (run_from_eq row5674Orientation.signs 8 59 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a1739763a063506243919261326140317290 box5674_14_gram94_run16_eq (run_from_eq row5674Orientation.signs 8 51 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a173 box5674_14_gram94_run24_eq (run_from_eq row5674Orientation.signs 8 43 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096 box5674_14_gram94_run32_eq (run_from_eq row5674Orientation.signs 8 35 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230 box5674_14_gram94_run40_eq (run_from_eq row5674Orientation.signs 8 27 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432 box5674_14_gram94_run48_eq (run_from_eq row5674Orientation.signs 8 19 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293 box5674_14_gram94_run56_eq (run_from_eq row5674Orientation.signs 8 11 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8 box5674_14_gram94_run64_eq (run_from_eq row5674Orientation.signs 8 3 0xb275b78475929572b4324391926195a075a075907490 box5674_14_gram94_run72_eq (box5674_14_gram94_run80_eq))))))))))

def box5674_14_gram94 : Tree 12 := .close 83 0xb275b78475929572b4324391926195a075a075907490b29072903290219042309130613074b8a09760975097b796b396907676934293709340939763b04350a2b062b932b432a29192613261403195a0329021904230913061309310a197a09760977196b096b2769076a2957693429370934093a1739763a063506243919261326140317290219091306130931065a7a697a397609790767693719360939073976390634391
private theorem box5674_14_gram94_checked : box5674_14_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram93_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram94_run (by decide +kernel)

private def box5674_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram93_right.bind (run row5674Orientation.signs 7 0xb9323210729021907693b2939063))).map Grid.toRows)
private def box5674_14_gram95_run0 : Option (Grid 12) := box5674_14_gram95_run0Rows.map Grid.ofRows
private theorem box5674_14_gram95_run0_eq : (box5674_14_gram93_right.bind (run row5674Orientation.signs 7 0xb9323210729021907693b2939063)) = box5674_14_gram95_run0 := by decide +kernel

private theorem box5674_14_gram95_run : box5674_14_gram93_right.bind (run row5674Orientation.signs 7 0xb9323210729021907693b2939063) = box5674_14_gram95_run0 :=
  box5674_14_gram95_run0_eq

private def box5674_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram95_run0 0 0 7 9 (-51347244694185) false).map Grid.toRows)
private def box5674_14_gram95_left : Option (Grid 12) := box5674_14_gram95_leftRows.map Grid.ofRows
private theorem box5674_14_gram95_left_eq : splitChild? row5674Orientation.signs box5674_14_gram95_run0 0 0 7 9 (-51347244694185) false = box5674_14_gram95_left := by decide +kernel

private def box5674_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram95_run0 0 0 7 9 (-51347244694185) true).map Grid.toRows)
private def box5674_14_gram95_right : Option (Grid 12) := box5674_14_gram95_rightRows.map Grid.ofRows
private theorem box5674_14_gram95_right_eq : splitChild? row5674Orientation.signs box5674_14_gram95_run0 0 0 7 9 (-51347244694185) true = box5674_14_gram95_right := by decide +kernel

private def box5674_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram95_left.bind (run row5674Orientation.signs 4 0xb073b796b0627693))).map Grid.toRows)
private def box5674_14_gram96_run0 : Option (Grid 12) := box5674_14_gram96_run0Rows.map Grid.ofRows
private theorem box5674_14_gram96_run0_eq : (box5674_14_gram95_left.bind (run row5674Orientation.signs 4 0xb073b796b0627693)) = box5674_14_gram96_run0 := by decide +kernel

private theorem box5674_14_gram96_run : box5674_14_gram95_left.bind (run row5674Orientation.signs 4 0xb073b796b0627693) = box5674_14_gram96_run0 :=
  box5674_14_gram96_run0_eq

private def box5674_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram96_run0 0 0 1 9 (48900859468590) false).map Grid.toRows)
private def box5674_14_gram96_left : Option (Grid 12) := box5674_14_gram96_leftRows.map Grid.ofRows
private theorem box5674_14_gram96_left_eq : splitChild? row5674Orientation.signs box5674_14_gram96_run0 0 0 1 9 (48900859468590) false = box5674_14_gram96_left := by decide +kernel

private def box5674_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram96_run0 0 0 1 9 (48900859468590) true).map Grid.toRows)
private def box5674_14_gram96_right : Option (Grid 12) := box5674_14_gram96_rightRows.map Grid.ofRows
private theorem box5674_14_gram96_right_eq : splitChild? row5674Orientation.signs box5674_14_gram96_run0 0 0 1 9 (48900859468590) true = box5674_14_gram96_right := by decide +kernel

private def box5674_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram96_left.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076b073b062b9324091926132617031403172902190321061976097b7967196b27690766073b93276914391926132612190))).map Grid.toRows)
private def box5674_14_gram97_run0 : Option (Grid 12) := box5674_14_gram97_run0Rows.map Grid.ofRows
private theorem box5674_14_gram97_run0_eq : (box5674_14_gram96_left.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076b073b062b9324091926132617031403172902190321061976097b7967196b27690766073b93276914391926132612190)) = box5674_14_gram97_run0 := by decide +kernel

private def box5674_14_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram97_run0.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076b073b062b9324091926132617031403172902190321061976097b7967196b276))).map Grid.toRows)
private def box5674_14_gram97_run8 : Option (Grid 12) := box5674_14_gram97_run8Rows.map Grid.ofRows
private theorem box5674_14_gram97_run8_eq : (box5674_14_gram97_run0.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076b073b062b9324091926132617031403172902190321061976097b7967196b276)) = box5674_14_gram97_run8 := by decide +kernel

private def box5674_14_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram97_run8.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076b073b062b93240919261326170314031))).map Grid.toRows)
private def box5674_14_gram97_run16 : Option (Grid 12) := box5674_14_gram97_run16Rows.map Grid.ofRows
private theorem box5674_14_gram97_run16_eq : (box5674_14_gram97_run8.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076b073b062b93240919261326170314031)) = box5674_14_gram97_run16 := by decide +kernel

private def box5674_14_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram97_run16.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076))).map Grid.toRows)
private def box5674_14_gram97_run24 : Option (Grid 12) := box5674_14_gram97_run24Rows.map Grid.ofRows
private theorem box5674_14_gram97_run24_eq : (box5674_14_gram97_run16.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076)) = box5674_14_gram97_run24 := by decide +kernel

private def box5674_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram97_run24.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430))).map Grid.toRows)
private def box5674_14_gram97_run32 : Option (Grid 12) := box5674_14_gram97_run32Rows.map Grid.ofRows
private theorem box5674_14_gram97_run32_eq : (box5674_14_gram97_run24.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430)) = box5674_14_gram97_run32 := by decide +kernel

private def box5674_14_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram97_run32.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062))).map Grid.toRows)
private def box5674_14_gram97_run40 : Option (Grid 12) := box5674_14_gram97_run40Rows.map Grid.ofRows
private theorem box5674_14_gram97_run40_eq : (box5674_14_gram97_run32.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062)) = box5674_14_gram97_run40 := by decide +kernel

private def box5674_14_gram97_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram97_run40.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430))).map Grid.toRows)
private def box5674_14_gram97_run48 : Option (Grid 12) := box5674_14_gram97_run48Rows.map Grid.ofRows
private theorem box5674_14_gram97_run48_eq : (box5674_14_gram97_run40.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430)) = box5674_14_gram97_run48 := by decide +kernel

private def box5674_14_gram97_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram97_run48.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196))).map Grid.toRows)
private def box5674_14_gram97_run56 : Option (Grid 12) := box5674_14_gram97_run56Rows.map Grid.ofRows
private theorem box5674_14_gram97_run56_eq : (box5674_14_gram97_run48.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196)) = box5674_14_gram97_run56 := by decide +kernel

private def box5674_14_gram97_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram97_run56.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431))).map Grid.toRows)
private def box5674_14_gram97_run64 : Option (Grid 12) := box5674_14_gram97_run64Rows.map Grid.ofRows
private theorem box5674_14_gram97_run64_eq : (box5674_14_gram97_run56.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431)) = box5674_14_gram97_run64 := by decide +kernel

private def box5674_14_gram97_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram97_run64.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8))).map Grid.toRows)
private def box5674_14_gram97_run72 : Option (Grid 12) := box5674_14_gram97_run72Rows.map Grid.ofRows
private theorem box5674_14_gram97_run72_eq : (box5674_14_gram97_run64.bind (run row5674Orientation.signs 8 0x6231213061203210619721b6b184817471432190b43074b8)) = box5674_14_gram97_run72 := by decide +kernel

private def box5674_14_gram97_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram97_run72.bind (run row5674Orientation.signs 4 0x6231213061203210))).map Grid.toRows)
private def box5674_14_gram97_run80 : Option (Grid 12) := box5674_14_gram97_run80Rows.map Grid.ofRows
private theorem box5674_14_gram97_run80_eq : (box5674_14_gram97_run72.bind (run row5674Orientation.signs 4 0x6231213061203210)) = box5674_14_gram97_run80 := by decide +kernel

private theorem box5674_14_gram97_run : box5674_14_gram96_left.bind (run row5674Orientation.signs 84 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076b073b062b9324091926132617031403172902190321061976097b7967196b27690766073b93276914391926132612190) = box5674_14_gram97_run80 :=
  run_from_eq row5674Orientation.signs 8 76 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076b073b062b9324091926132617031403172902190321061976097b7967196b27690766073b93276914391926132612190 box5674_14_gram97_run0_eq (run_from_eq row5674Orientation.signs 8 68 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076b073b062b9324091926132617031403172902190321061976097b7967196b276 box5674_14_gram97_run8_eq (run_from_eq row5674Orientation.signs 8 60 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076b073b062b93240919261326170314031 box5674_14_gram97_run16_eq (run_from_eq row5674Orientation.signs 8 52 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076 box5674_14_gram97_run24_eq (run_from_eq row5674Orientation.signs 8 44 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430 box5674_14_gram97_run32_eq (run_from_eq row5674Orientation.signs 8 36 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062 box5674_14_gram97_run40_eq (run_from_eq row5674Orientation.signs 8 28 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430 box5674_14_gram97_run48_eq (run_from_eq row5674Orientation.signs 8 20 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196 box5674_14_gram97_run56_eq (run_from_eq row5674Orientation.signs 8 12 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431 box5674_14_gram97_run64_eq (run_from_eq row5674Orientation.signs 8 4 0x6231213061203210619721b6b184817471432190b43074b8 box5674_14_gram97_run72_eq (box5674_14_gram97_run80_eq))))))))))

def box5674_14_gram97 : Tree 12 := .close 84 0x6231213061203210619721b6b184817471432190b43074b8b487b796b062b932b291926132617431b031b430321074b86197b796b3967196b1848174b073b162b062b9322190b430321074b8b796b396b2769076b073b062b932409192613261743172902190b430321061976097b796b3967196b2769076b073b062b9324091926132617031403172902190321061976097b7967196b27690766073b93276914391926132612190
private theorem box5674_14_gram97_checked : box5674_14_gram97.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram96_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram97_run (by decide +kernel)

private def box5674_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram96_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_14_gram98_run0 : Option (Grid 12) := box5674_14_gram98_run0Rows.map Grid.ofRows
private theorem box5674_14_gram98_run0_eq : (box5674_14_gram96_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_14_gram98_run0 := by decide +kernel

private theorem box5674_14_gram98_run : box5674_14_gram96_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_14_gram98_run0 :=
  box5674_14_gram98_run0_eq

private def box5674_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram98_run0 0 0 3 9 (-146785355814064) false).map Grid.toRows)
private def box5674_14_gram98_left : Option (Grid 12) := box5674_14_gram98_leftRows.map Grid.ofRows
private theorem box5674_14_gram98_left_eq : splitChild? row5674Orientation.signs box5674_14_gram98_run0 0 0 3 9 (-146785355814064) false = box5674_14_gram98_left := by decide +kernel

private def box5674_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram98_run0 0 0 3 9 (-146785355814064) true).map Grid.toRows)
private def box5674_14_gram98_right : Option (Grid 12) := box5674_14_gram98_rightRows.map Grid.ofRows
private theorem box5674_14_gram98_right_eq : splitChild? row5674Orientation.signs box5674_14_gram98_run0 0 0 3 9 (-146785355814064) true = box5674_14_gram98_right := by decide +kernel

private def box5674_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram98_left.bind (run row5674Orientation.signs 8 0xb430b0a7ba97a097b487b7967094b784b062b9327490b430321074b8b796b396b276b073b062b932409172902190b430b796b3967693b293709390739063439140919031))).map Grid.toRows)
private def box5674_14_gram99_run0 : Option (Grid 12) := box5674_14_gram99_run0Rows.map Grid.ofRows
private theorem box5674_14_gram99_run0_eq : (box5674_14_gram98_left.bind (run row5674Orientation.signs 8 0xb430b0a7ba97a097b487b7967094b784b062b9327490b430321074b8b796b396b276b073b062b932409172902190b430b796b3967693b293709390739063439140919031)) = box5674_14_gram99_run0 := by decide +kernel

private def box5674_14_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram99_run0.bind (run row5674Orientation.signs 8 0xb430b0a7ba97a097b487b7967094b784b062b9327490b430321074b8b796b396b276b073b062b932409172902190b430b796b396))).map Grid.toRows)
private def box5674_14_gram99_run8 : Option (Grid 12) := box5674_14_gram99_run8Rows.map Grid.ofRows
private theorem box5674_14_gram99_run8_eq : (box5674_14_gram99_run0.bind (run row5674Orientation.signs 8 0xb430b0a7ba97a097b487b7967094b784b062b9327490b430321074b8b796b396b276b073b062b932409172902190b430b796b396)) = box5674_14_gram99_run8 := by decide +kernel

private def box5674_14_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram99_run8.bind (run row5674Orientation.signs 8 0xb430b0a7ba97a097b487b7967094b784b062b9327490b430321074b8b796b396b276b073))).map Grid.toRows)
private def box5674_14_gram99_run16 : Option (Grid 12) := box5674_14_gram99_run16Rows.map Grid.ofRows
private theorem box5674_14_gram99_run16_eq : (box5674_14_gram99_run8.bind (run row5674Orientation.signs 8 0xb430b0a7ba97a097b487b7967094b784b062b9327490b430321074b8b796b396b276b073)) = box5674_14_gram99_run16 := by decide +kernel

private def box5674_14_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram99_run16.bind (run row5674Orientation.signs 8 0xb430b0a7ba97a097b487b7967094b784b062b932))).map Grid.toRows)
private def box5674_14_gram99_run24 : Option (Grid 12) := box5674_14_gram99_run24Rows.map Grid.ofRows
private theorem box5674_14_gram99_run24_eq : (box5674_14_gram99_run16.bind (run row5674Orientation.signs 8 0xb430b0a7ba97a097b487b7967094b784b062b932)) = box5674_14_gram99_run24 := by decide +kernel

private def box5674_14_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram99_run24.bind (run row5674Orientation.signs 2 0xb430b0a7))).map Grid.toRows)
private def box5674_14_gram99_run32 : Option (Grid 12) := box5674_14_gram99_run32Rows.map Grid.ofRows
private theorem box5674_14_gram99_run32_eq : (box5674_14_gram99_run24.bind (run row5674Orientation.signs 2 0xb430b0a7)) = box5674_14_gram99_run32 := by decide +kernel

private theorem box5674_14_gram99_run : box5674_14_gram98_left.bind (run row5674Orientation.signs 34 0xb430b0a7ba97a097b487b7967094b784b062b9327490b430321074b8b796b396b276b073b062b932409172902190b430b796b3967693b293709390739063439140919031) = box5674_14_gram99_run32 :=
  run_from_eq row5674Orientation.signs 8 26 0xb430b0a7ba97a097b487b7967094b784b062b9327490b430321074b8b796b396b276b073b062b932409172902190b430b796b3967693b293709390739063439140919031 box5674_14_gram99_run0_eq (run_from_eq row5674Orientation.signs 8 18 0xb430b0a7ba97a097b487b7967094b784b062b9327490b430321074b8b796b396b276b073b062b932409172902190b430b796b396 box5674_14_gram99_run8_eq (run_from_eq row5674Orientation.signs 8 10 0xb430b0a7ba97a097b487b7967094b784b062b9327490b430321074b8b796b396b276b073 box5674_14_gram99_run16_eq (run_from_eq row5674Orientation.signs 8 2 0xb430b0a7ba97a097b487b7967094b784b062b932 box5674_14_gram99_run24_eq (box5674_14_gram99_run32_eq))))

def box5674_14_gram99 : Tree 12 := .close 34 0xb430b0a7ba97a097b487b7967094b784b062b9327490b430321074b8b796b396b276b073b062b932409172902190b430b796b3967693b293709390739063439140919031
private theorem box5674_14_gram99_checked : box5674_14_gram99.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram98_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram99_run (by decide +kernel)

private def box5674_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram98_right.bind (run row5674Orientation.signs 8 0x904140977094907474b8b796b430b396b073b062b9324091b7967693b29370939063b932))).map Grid.toRows)
private def box5674_14_gram100_run0 : Option (Grid 12) := box5674_14_gram100_run0Rows.map Grid.ofRows
private theorem box5674_14_gram100_run0_eq : (box5674_14_gram98_right.bind (run row5674Orientation.signs 8 0x904140977094907474b8b796b430b396b073b062b9324091b7967693b29370939063b932)) = box5674_14_gram100_run0 := by decide +kernel

private def box5674_14_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram100_run0.bind (run row5674Orientation.signs 8 0x904140977094907474b8b796b430b396b073b062))).map Grid.toRows)
private def box5674_14_gram100_run8 : Option (Grid 12) := box5674_14_gram100_run8Rows.map Grid.ofRows
private theorem box5674_14_gram100_run8_eq : (box5674_14_gram100_run0.bind (run row5674Orientation.signs 8 0x904140977094907474b8b796b430b396b073b062)) = box5674_14_gram100_run8 := by decide +kernel

private def box5674_14_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram100_run8.bind (run row5674Orientation.signs 2 0x90414097))).map Grid.toRows)
private def box5674_14_gram100_run16 : Option (Grid 12) := box5674_14_gram100_run16Rows.map Grid.ofRows
private theorem box5674_14_gram100_run16_eq : (box5674_14_gram100_run8.bind (run row5674Orientation.signs 2 0x90414097)) = box5674_14_gram100_run16 := by decide +kernel

private theorem box5674_14_gram100_run : box5674_14_gram98_right.bind (run row5674Orientation.signs 18 0x904140977094907474b8b796b430b396b073b062b9324091b7967693b29370939063b932) = box5674_14_gram100_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x904140977094907474b8b796b430b396b073b062b9324091b7967693b29370939063b932 box5674_14_gram100_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x904140977094907474b8b796b430b396b073b062 box5674_14_gram100_run8_eq (box5674_14_gram100_run16_eq))

def box5674_14_gram100 : Tree 12 := .close 18 0x904140977094907474b8b796b430b396b073b062b9324091b7967693b29370939063b932
private theorem box5674_14_gram100_checked : box5674_14_gram100.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram98_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram100_run (by decide +kernel)

def box5674_14_gram98 : Tree 12 := .split 1 0x4391 3 9 (-146785355814064) box5674_14_gram99 box5674_14_gram100
private theorem box5674_14_gram98_checked : box5674_14_gram98.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram96_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram98_run box5674_14_gram98_left_eq box5674_14_gram98_right_eq box5674_14_gram99_checked box5674_14_gram100_checked

def box5674_14_gram96 : Tree 12 := .split 4 0xb073b796b0627693 1 9 (48900859468590) box5674_14_gram97 box5674_14_gram98
private theorem box5674_14_gram96_checked : box5674_14_gram96.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram95_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram96_run box5674_14_gram96_left_eq box5674_14_gram96_right_eq box5674_14_gram97_checked box5674_14_gram98_checked

private def box5674_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram95_right.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031729021903210b796b27691769076b9324391326172902190a697a39761976097b7967196917690769073607371637691))).map Grid.toRows)
private def box5674_14_gram101_run0 : Option (Grid 12) := box5674_14_gram101_run0Rows.map Grid.ofRows
private theorem box5674_14_gram101_run0_eq : (box5674_14_gram95_right.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031729021903210b796b27691769076b9324391326172902190a697a39761976097b7967196917690769073607371637691)) = box5674_14_gram101_run0 := by decide +kernel

private def box5674_14_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram101_run0.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031729021903210b796b27691769076b9324391326172902190a697a39761976097))).map Grid.toRows)
private def box5674_14_gram101_run8 : Option (Grid 12) := box5674_14_gram101_run8Rows.map Grid.ofRows
private theorem box5674_14_gram101_run8_eq : (box5674_14_gram101_run0.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031729021903210b796b27691769076b9324391326172902190a697a39761976097)) = box5674_14_gram101_run8 := by decide +kernel

private def box5674_14_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram101_run8.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031729021903210b796b27691769076b932))).map Grid.toRows)
private def box5674_14_gram101_run16 : Option (Grid 12) := box5674_14_gram101_run16Rows.map Grid.ofRows
private theorem box5674_14_gram101_run16_eq : (box5674_14_gram101_run8.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031729021903210b796b27691769076b932)) = box5674_14_gram101_run16 := by decide +kernel

private def box5674_14_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram101_run16.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031))).map Grid.toRows)
private def box5674_14_gram101_run24 : Option (Grid 12) := box5674_14_gram101_run24Rows.map Grid.ofRows
private theorem box5674_14_gram101_run24_eq : (box5674_14_gram101_run16.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031)) = box5674_14_gram101_run24 := by decide +kernel

private def box5674_14_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram101_run24.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196))).map Grid.toRows)
private def box5674_14_gram101_run32 : Option (Grid 12) := box5674_14_gram101_run32Rows.map Grid.ofRows
private theorem box5674_14_gram101_run32_eq : (box5674_14_gram101_run24.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196)) = box5674_14_gram101_run32 := by decide +kernel

private def box5674_14_gram101_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram101_run32.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031))).map Grid.toRows)
private def box5674_14_gram101_run40 : Option (Grid 12) := box5674_14_gram101_run40Rows.map Grid.ofRows
private theorem box5674_14_gram101_run40_eq : (box5674_14_gram101_run32.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031)) = box5674_14_gram101_run40 := by decide +kernel

private def box5674_14_gram101_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram101_run40.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174))).map Grid.toRows)
private def box5674_14_gram101_run48 : Option (Grid 12) := box5674_14_gram101_run48Rows.map Grid.ofRows
private theorem box5674_14_gram101_run48_eq : (box5674_14_gram101_run40.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174)) = box5674_14_gram101_run48 := by decide +kernel

private def box5674_14_gram101_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram101_run48.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490))).map Grid.toRows)
private def box5674_14_gram101_run56 : Option (Grid 12) := box5674_14_gram101_run56Rows.map Grid.ofRows
private theorem box5674_14_gram101_run56_eq : (box5674_14_gram101_run48.bind (run row5674Orientation.signs 8 0x9764749074b864b8649740979074864140317490)) = box5674_14_gram101_run56 := by decide +kernel

private def box5674_14_gram101_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram101_run56.bind (run row5674Orientation.signs 2 0x97647490))).map Grid.toRows)
private def box5674_14_gram101_run64 : Option (Grid 12) := box5674_14_gram101_run64Rows.map Grid.ofRows
private theorem box5674_14_gram101_run64_eq : (box5674_14_gram101_run56.bind (run row5674Orientation.signs 2 0x97647490)) = box5674_14_gram101_run64 := by decide +kernel

private theorem box5674_14_gram101_run : box5674_14_gram95_right.bind (run row5674Orientation.signs 66 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031729021903210b796b27691769076b9324391326172902190a697a39761976097b7967196917690769073607371637691) = box5674_14_gram101_run64 :=
  run_from_eq row5674Orientation.signs 8 58 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031729021903210b796b27691769076b9324391326172902190a697a39761976097b7967196917690769073607371637691 box5674_14_gram101_run0_eq (run_from_eq row5674Orientation.signs 8 50 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031729021903210b796b27691769076b9324391326172902190a697a39761976097 box5674_14_gram101_run8_eq (run_from_eq row5674Orientation.signs 8 42 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031729021903210b796b27691769076b932 box5674_14_gram101_run16_eq (run_from_eq row5674Orientation.signs 8 34 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031 box5674_14_gram101_run24_eq (run_from_eq row5674Orientation.signs 8 26 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196 box5674_14_gram101_run32_eq (run_from_eq row5674Orientation.signs 8 18 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031 box5674_14_gram101_run40_eq (run_from_eq row5674Orientation.signs 8 10 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174 box5674_14_gram101_run48_eq (run_from_eq row5674Orientation.signs 8 2 0x9764749074b864b8649740979074864140317490 box5674_14_gram101_run56_eq (box5674_14_gram101_run64_eq))))))))

def box5674_14_gram101 : Tree 12 := .close 66 0x9764749074b864b8649740979074864140317490b430431074b864974097b79690768174b062b932b430321074b8743170314031b430b0a761976097ba96b796b3967196b276a063b062b9326491439132614031729021903210b796b27691769076b9324391326172902190a697a39761976097b7967196917690769073607371637691
private theorem box5674_14_gram101_checked : box5674_14_gram101.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram101_run (by decide +kernel)

def box5674_14_gram95 : Tree 12 := .split 7 0xb9323210729021907693b2939063 7 9 (-51347244694185) box5674_14_gram96 box5674_14_gram101
private theorem box5674_14_gram95_checked : box5674_14_gram95.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram93_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram95_run box5674_14_gram95_left_eq box5674_14_gram95_right_eq box5674_14_gram96_checked box5674_14_gram101_checked

def box5674_14_gram93 : Tree 12 := .split 0 0x0 3 9 (-163427755955483) box5674_14_gram94 box5674_14_gram95
private theorem box5674_14_gram93_checked : box5674_14_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram93_run box5674_14_gram93_left_eq box5674_14_gram93_right_eq box5674_14_gram94_checked box5674_14_gram95_checked

private theorem box5674_14_gram102_run : box5674_14_gram92_right.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram92_right :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram92_right

private def box5674_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram92_right 0 0 3 9 (-158288782473775) false).map Grid.toRows)
private def box5674_14_gram102_left : Option (Grid 12) := box5674_14_gram102_leftRows.map Grid.ofRows
private theorem box5674_14_gram102_left_eq : splitChild? row5674Orientation.signs box5674_14_gram92_right 0 0 3 9 (-158288782473775) false = box5674_14_gram102_left := by decide +kernel

private def box5674_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram92_right 0 0 3 9 (-158288782473775) true).map Grid.toRows)
private def box5674_14_gram102_right : Option (Grid 12) := box5674_14_gram102_rightRows.map Grid.ofRows
private theorem box5674_14_gram102_right_eq : splitChild? row5674Orientation.signs box5674_14_gram92_right 0 0 3 9 (-158288782473775) true = box5674_14_gram102_right := by decide +kernel

private def box5674_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram102_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram103_run0 : Option (Grid 12) := box5674_14_gram103_run0Rows.map Grid.ofRows
private theorem box5674_14_gram103_run0_eq : (box5674_14_gram102_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram103_run0 := by decide +kernel

private theorem box5674_14_gram103_run : box5674_14_gram102_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram103_run0 :=
  box5674_14_gram103_run0_eq

def box5674_14_gram103 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram103_checked : box5674_14_gram103.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram103_run (by decide +kernel)

private def box5674_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram102_right.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b43021303210b796b396b293b073b062b93221303210b796b293b93274902130321043914091213032967693b293719391739063))).map Grid.toRows)
private def box5674_14_gram104_run0 : Option (Grid 12) := box5674_14_gram104_run0Rows.map Grid.ofRows
private theorem box5674_14_gram104_run0_eq : (box5674_14_gram102_right.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b43021303210b796b396b293b073b062b93221303210b796b293b93274902130321043914091213032967693b293719391739063)) = box5674_14_gram104_run0 := by decide +kernel

private def box5674_14_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_run0.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b43021303210b796b396b293b073b062b93221303210b796b293b9327490213032104391))).map Grid.toRows)
private def box5674_14_gram104_run8 : Option (Grid 12) := box5674_14_gram104_run8Rows.map Grid.ofRows
private theorem box5674_14_gram104_run8_eq : (box5674_14_gram104_run0.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b43021303210b796b396b293b073b062b93221303210b796b293b9327490213032104391)) = box5674_14_gram104_run8 := by decide +kernel

private def box5674_14_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_run8.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b43021303210b796b396b293b073b062b9322130))).map Grid.toRows)
private def box5674_14_gram104_run16 : Option (Grid 12) := box5674_14_gram104_run16Rows.map Grid.ofRows
private theorem box5674_14_gram104_run16_eq : (box5674_14_gram104_run8.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b43021303210b796b396b293b073b062b9322130)) = box5674_14_gram104_run16 := by decide +kernel

private def box5674_14_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_run16.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b4302130))).map Grid.toRows)
private def box5674_14_gram104_run24 : Option (Grid 12) := box5674_14_gram104_run24Rows.map Grid.ofRows
private theorem box5674_14_gram104_run24_eq : (box5674_14_gram104_run16.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b4302130)) = box5674_14_gram104_run24 := by decide +kernel

private def box5674_14_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_run24.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073))).map Grid.toRows)
private def box5674_14_gram104_run32 : Option (Grid 12) := box5674_14_gram104_run32Rows.map Grid.ofRows
private theorem box5674_14_gram104_run32_eq : (box5674_14_gram104_run24.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073)) = box5674_14_gram104_run32 := by decide +kernel

private def box5674_14_gram104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_run32.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b430))).map Grid.toRows)
private def box5674_14_gram104_run40 : Option (Grid 12) := box5674_14_gram104_run40Rows.map Grid.ofRows
private theorem box5674_14_gram104_run40_eq : (box5674_14_gram104_run32.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b430)) = box5674_14_gram104_run40 := by decide +kernel

private def box5674_14_gram104_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_run40.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796))).map Grid.toRows)
private def box5674_14_gram104_run48 : Option (Grid 12) := box5674_14_gram104_run48Rows.map Grid.ofRows
private theorem box5674_14_gram104_run48_eq : (box5674_14_gram104_run40.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796)) = box5674_14_gram104_run48 := by decide +kernel

private def box5674_14_gram104_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_run48.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174))).map Grid.toRows)
private def box5674_14_gram104_run56 : Option (Grid 12) := box5674_14_gram104_run56Rows.map Grid.ofRows
private theorem box5674_14_gram104_run56_eq : (box5674_14_gram104_run48.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174)) = box5674_14_gram104_run56 := by decide +kernel

private def box5674_14_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_run56.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062))).map Grid.toRows)
private def box5674_14_gram104_run64 : Option (Grid 12) := box5674_14_gram104_run64Rows.map Grid.ofRows
private theorem box5674_14_gram104_run64_eq : (box5674_14_gram104_run56.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062)) = box5674_14_gram104_run64 := by decide +kernel

private def box5674_14_gram104_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_run64.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291))).map Grid.toRows)
private def box5674_14_gram104_run72 : Option (Grid 12) := box5674_14_gram104_run72Rows.map Grid.ofRows
private theorem box5674_14_gram104_run72_eq : (box5674_14_gram104_run64.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291)) = box5674_14_gram104_run72 := by decide +kernel

private def box5674_14_gram104_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_run72.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8))).map Grid.toRows)
private def box5674_14_gram104_run80 : Option (Grid 12) := box5674_14_gram104_run80Rows.map Grid.ofRows
private theorem box5674_14_gram104_run80_eq : (box5674_14_gram104_run72.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8)) = box5674_14_gram104_run80 := by decide +kernel

private def box5674_14_gram104_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_run80.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396))).map Grid.toRows)
private def box5674_14_gram104_run88 : Option (Grid 12) := box5674_14_gram104_run88Rows.map Grid.ofRows
private theorem box5674_14_gram104_run88_eq : (box5674_14_gram104_run80.bind (run row5674Orientation.signs 8 0xb396b1848174b073b162b932b291b43074b8b796b396)) = box5674_14_gram104_run88 := by decide +kernel

private def box5674_14_gram104_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_run88.bind (run row5674Orientation.signs 3 0xb396b1848174))).map Grid.toRows)
private def box5674_14_gram104_run96 : Option (Grid 12) := box5674_14_gram104_run96Rows.map Grid.ofRows
private theorem box5674_14_gram104_run96_eq : (box5674_14_gram104_run88.bind (run row5674Orientation.signs 3 0xb396b1848174)) = box5674_14_gram104_run96 := by decide +kernel

private theorem box5674_14_gram104_run : box5674_14_gram102_right.bind (run row5674Orientation.signs 99 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b43021303210b796b396b293b073b062b93221303210b796b293b93274902130321043914091213032967693b293719391739063) = box5674_14_gram104_run96 :=
  run_from_eq row5674Orientation.signs 8 91 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b43021303210b796b396b293b073b062b93221303210b796b293b93274902130321043914091213032967693b293719391739063 box5674_14_gram104_run0_eq (run_from_eq row5674Orientation.signs 8 83 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b43021303210b796b396b293b073b062b93221303210b796b293b9327490213032104391 box5674_14_gram104_run8_eq (run_from_eq row5674Orientation.signs 8 75 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b43021303210b796b396b293b073b062b9322130 box5674_14_gram104_run16_eq (run_from_eq row5674Orientation.signs 8 67 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b4302130 box5674_14_gram104_run24_eq (run_from_eq row5674Orientation.signs 8 59 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073 box5674_14_gram104_run32_eq (run_from_eq row5674Orientation.signs 8 51 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b430 box5674_14_gram104_run40_eq (run_from_eq row5674Orientation.signs 8 43 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796 box5674_14_gram104_run48_eq (run_from_eq row5674Orientation.signs 8 35 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174 box5674_14_gram104_run56_eq (run_from_eq row5674Orientation.signs 8 27 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062 box5674_14_gram104_run64_eq (run_from_eq row5674Orientation.signs 8 19 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291 box5674_14_gram104_run72_eq (run_from_eq row5674Orientation.signs 8 11 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8 box5674_14_gram104_run80_eq (run_from_eq row5674Orientation.signs 8 3 0xb396b1848174b073b162b932b291b43074b8b796b396 box5674_14_gram104_run88_eq (box5674_14_gram104_run96_eq))))))))))))

private def box5674_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram104_run96 0 0 7 9 (-51347244694185) false).map Grid.toRows)
private def box5674_14_gram104_left : Option (Grid 12) := box5674_14_gram104_leftRows.map Grid.ofRows
private theorem box5674_14_gram104_left_eq : splitChild? row5674Orientation.signs box5674_14_gram104_run96 0 0 7 9 (-51347244694185) false = box5674_14_gram104_left := by decide +kernel

private def box5674_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram104_run96 0 0 7 9 (-51347244694185) true).map Grid.toRows)
private def box5674_14_gram104_right : Option (Grid 12) := box5674_14_gram104_rightRows.map Grid.ofRows
private theorem box5674_14_gram104_right_eq : splitChild? row5674Orientation.signs box5674_14_gram104_run96 0 0 7 9 (-51347244694185) true = box5674_14_gram104_right := by decide +kernel

private def box5674_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_left.bind (run row5674Orientation.signs 8 0x632121306120321021b6b1848174b291b43074b84097b79676939173b062b291b031))).map Grid.toRows)
private def box5674_14_gram105_run0 : Option (Grid 12) := box5674_14_gram105_run0Rows.map Grid.ofRows
private theorem box5674_14_gram105_run0_eq : (box5674_14_gram104_left.bind (run row5674Orientation.signs 8 0x632121306120321021b6b1848174b291b43074b84097b79676939173b062b291b031)) = box5674_14_gram105_run0 := by decide +kernel

private def box5674_14_gram105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram105_run0.bind (run row5674Orientation.signs 8 0x632121306120321021b6b1848174b291b430))).map Grid.toRows)
private def box5674_14_gram105_run8 : Option (Grid 12) := box5674_14_gram105_run8Rows.map Grid.ofRows
private theorem box5674_14_gram105_run8_eq : (box5674_14_gram105_run0.bind (run row5674Orientation.signs 8 0x632121306120321021b6b1848174b291b430)) = box5674_14_gram105_run8 := by decide +kernel

private def box5674_14_gram105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram105_run8.bind (run row5674Orientation.signs 1 0x6321))).map Grid.toRows)
private def box5674_14_gram105_run16 : Option (Grid 12) := box5674_14_gram105_run16Rows.map Grid.ofRows
private theorem box5674_14_gram105_run16_eq : (box5674_14_gram105_run8.bind (run row5674Orientation.signs 1 0x6321)) = box5674_14_gram105_run16 := by decide +kernel

private theorem box5674_14_gram105_run : box5674_14_gram104_left.bind (run row5674Orientation.signs 17 0x632121306120321021b6b1848174b291b43074b84097b79676939173b062b291b031) = box5674_14_gram105_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x632121306120321021b6b1848174b291b43074b84097b79676939173b062b291b031 box5674_14_gram105_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x632121306120321021b6b1848174b291b430 box5674_14_gram105_run8_eq (box5674_14_gram105_run16_eq))

def box5674_14_gram105 : Tree 12 := .close 17 0x632121306120321021b6b1848174b291b43074b84097b79676939173b062b291b031
private theorem box5674_14_gram105_checked : box5674_14_gram105.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram104_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram105_run (by decide +kernel)

private def box5674_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram104_right.bind (run row5674Orientation.signs 4 0x9041409790769074))).map Grid.toRows)
private def box5674_14_gram106_run0 : Option (Grid 12) := box5674_14_gram106_run0Rows.map Grid.ofRows
private theorem box5674_14_gram106_run0_eq : (box5674_14_gram104_right.bind (run row5674Orientation.signs 4 0x9041409790769074)) = box5674_14_gram106_run0 := by decide +kernel

private theorem box5674_14_gram106_run : box5674_14_gram104_right.bind (run row5674Orientation.signs 4 0x9041409790769074) = box5674_14_gram106_run0 :=
  box5674_14_gram106_run0_eq

def box5674_14_gram106 : Tree 12 := .close 4 0x9041409790769074
private theorem box5674_14_gram106_checked : box5674_14_gram106.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram104_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram106_run (by decide +kernel)

def box5674_14_gram104 : Tree 12 := .split 99 0xb396b1848174b073b162b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b43074b8b796b396b1848174b073b062b932b291b430321074b8b796b396b1848174b073b062b932b291b4302130321074b8b796b396b1848174b073b162b062b9322130321074b8b43021303210b796b396b293b073b062b93221303210b796b293b93274902130321043914091213032967693b293719391739063 7 9 (-51347244694185) box5674_14_gram105 box5674_14_gram106
private theorem box5674_14_gram104_checked : box5674_14_gram104.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram102_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram104_run box5674_14_gram104_left_eq box5674_14_gram104_right_eq box5674_14_gram105_checked box5674_14_gram106_checked

def box5674_14_gram102 : Tree 12 := .split 0 0x0 3 9 (-158288782473775) box5674_14_gram103 box5674_14_gram104
private theorem box5674_14_gram102_checked : box5674_14_gram102.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram102_run box5674_14_gram102_left_eq box5674_14_gram102_right_eq box5674_14_gram103_checked box5674_14_gram104_checked

def box5674_14_gram92 : Tree 12 := .split 9 0x937676939376769393767693937676939073 1 9 (69023356678470) box5674_14_gram93 box5674_14_gram102
theorem box5674_14_gram92_checked : box5674_14_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram92_run box5674_14_gram92_left_eq box5674_14_gram92_right_eq box5674_14_gram93_checked box5674_14_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
