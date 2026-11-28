module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box14.Bounds

/-! # Gram checks for row 29675 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram2_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_14_gram3_run0 : Option (Grid 12) := box29675_14_gram3_run0Rows.map Grid.ofRows
private theorem box29675_14_gram3_run0_eq : (box29675_14_gram2_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_14_gram3_run0 := by decide +kernel

private theorem box29675_14_gram3_run : box29675_14_gram2_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_14_gram3_run0 :=
  box29675_14_gram3_run0_eq

private def box29675_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram3_run0 0 0 1 8 (-70997261690285) false).map Grid.toRows)
private def box29675_14_gram3_left : Option (Grid 12) := box29675_14_gram3_leftRows.map Grid.ofRows
private theorem box29675_14_gram3_left_eq : splitChild? row29675Orientation.signs box29675_14_gram3_run0 0 0 1 8 (-70997261690285) false = box29675_14_gram3_left := by decide +kernel

private def box29675_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram3_run0 0 0 1 8 (-70997261690285) true).map Grid.toRows)
private def box29675_14_gram3_right : Option (Grid 12) := box29675_14_gram3_rightRows.map Grid.ofRows
private theorem box29675_14_gram3_right_eq : splitChild? row29675Orientation.signs box29675_14_gram3_run0 0 0 1 8 (-70997261690285) true = box29675_14_gram3_right := by decide +kernel

private def box29675_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram3_left.bind (run row29675Orientation.signs 3 0xb1856182b891))).map Grid.toRows)
private def box29675_14_gram4_run0 : Option (Grid 12) := box29675_14_gram4_run0Rows.map Grid.ofRows
private theorem box29675_14_gram4_run0_eq : (box29675_14_gram3_left.bind (run row29675Orientation.signs 3 0xb1856182b891)) = box29675_14_gram4_run0 := by decide +kernel

private theorem box29675_14_gram4_run : box29675_14_gram3_left.bind (run row29675Orientation.signs 3 0xb1856182b891) = box29675_14_gram4_run0 :=
  box29675_14_gram4_run0_eq

private def box29675_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram4_run0 0 0 0 8 (74288966524605) false).map Grid.toRows)
private def box29675_14_gram4_left : Option (Grid 12) := box29675_14_gram4_leftRows.map Grid.ofRows
private theorem box29675_14_gram4_left_eq : splitChild? row29675Orientation.signs box29675_14_gram4_run0 0 0 0 8 (74288966524605) false = box29675_14_gram4_left := by decide +kernel

private def box29675_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram4_run0 0 0 0 8 (74288966524605) true).map Grid.toRows)
private def box29675_14_gram4_right : Option (Grid 12) := box29675_14_gram4_rightRows.map Grid.ofRows
private theorem box29675_14_gram4_right_eq : splitChild? row29675Orientation.signs box29675_14_gram4_run0 0 0 0 8 (74288966524605) true = box29675_14_gram4_right := by decide +kernel

private def box29675_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740))).map Grid.toRows)
private def box29675_14_gram5_run0 : Option (Grid 12) := box29675_14_gram5_run0Rows.map Grid.ofRows
private theorem box29675_14_gram5_run0_eq : (box29675_14_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740)) = box29675_14_gram5_run0 := by decide +kernel

private theorem box29675_14_gram5_run : box29675_14_gram4_left.bind (run row29675Orientation.signs 6 0x106360727082608276808740) = box29675_14_gram5_run0 :=
  box29675_14_gram5_run0_eq

def box29675_14_gram5 : Tree 12 := .close 6 0x106360727082608276808740
private theorem box29675_14_gram5_checked : box29675_14_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram5_run (by decide +kernel)

private theorem box29675_14_gram6_run : box29675_14_gram4_right.bind (run row29675Orientation.signs 0 0x0) = box29675_14_gram4_right :=
  run_from_zero row29675Orientation.signs 0 box29675_14_gram4_right

private def box29675_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram4_right 0 0 1 8 (-92106711406073) false).map Grid.toRows)
private def box29675_14_gram6_left : Option (Grid 12) := box29675_14_gram6_leftRows.map Grid.ofRows
private theorem box29675_14_gram6_left_eq : splitChild? row29675Orientation.signs box29675_14_gram4_right 0 0 1 8 (-92106711406073) false = box29675_14_gram6_left := by decide +kernel

private def box29675_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram4_right 0 0 1 8 (-92106711406073) true).map Grid.toRows)
private def box29675_14_gram6_right : Option (Grid 12) := box29675_14_gram6_rightRows.map Grid.ofRows
private theorem box29675_14_gram6_right_eq : splitChild? row29675Orientation.signs box29675_14_gram4_right 0 0 1 8 (-92106711406073) true = box29675_14_gram6_right := by decide +kernel

private def box29675_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram6_left.bind (run row29675Orientation.signs 11 0xb451b298b098b485b1856182b8915481438192819081))).map Grid.toRows)
private def box29675_14_gram7_run0 : Option (Grid 12) := box29675_14_gram7_run0Rows.map Grid.ofRows
private theorem box29675_14_gram7_run0_eq : (box29675_14_gram6_left.bind (run row29675Orientation.signs 11 0xb451b298b098b485b1856182b8915481438192819081)) = box29675_14_gram7_run0 := by decide +kernel

private theorem box29675_14_gram7_run : box29675_14_gram6_left.bind (run row29675Orientation.signs 11 0xb451b298b098b485b1856182b8915481438192819081) = box29675_14_gram7_run0 :=
  box29675_14_gram7_run0_eq

private def box29675_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram7_run0 0 0 0 8 (95074690371571) false).map Grid.toRows)
private def box29675_14_gram7_left : Option (Grid 12) := box29675_14_gram7_leftRows.map Grid.ofRows
private theorem box29675_14_gram7_left_eq : splitChild? row29675Orientation.signs box29675_14_gram7_run0 0 0 0 8 (95074690371571) false = box29675_14_gram7_left := by decide +kernel

private def box29675_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram7_run0 0 0 0 8 (95074690371571) true).map Grid.toRows)
private def box29675_14_gram7_right : Option (Grid 12) := box29675_14_gram7_rightRows.map Grid.ofRows
private theorem box29675_14_gram7_right_eq : splitChild? row29675Orientation.signs box29675_14_gram7_run0 0 0 0 8 (95074690371571) true = box29675_14_gram7_right := by decide +kernel

private def box29675_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram7_left.bind (run row29675Orientation.signs 7 0xb7a6ba4071846082768087408720))).map Grid.toRows)
private def box29675_14_gram8_run0 : Option (Grid 12) := box29675_14_gram8_run0Rows.map Grid.ofRows
private theorem box29675_14_gram8_run0_eq : (box29675_14_gram7_left.bind (run row29675Orientation.signs 7 0xb7a6ba4071846082768087408720)) = box29675_14_gram8_run0 := by decide +kernel

private theorem box29675_14_gram8_run : box29675_14_gram7_left.bind (run row29675Orientation.signs 7 0xb7a6ba4071846082768087408720) = box29675_14_gram8_run0 :=
  box29675_14_gram8_run0_eq

private def box29675_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram8_run0 0 0 1 8 (-102661436263967) false).map Grid.toRows)
private def box29675_14_gram8_left : Option (Grid 12) := box29675_14_gram8_leftRows.map Grid.ofRows
private theorem box29675_14_gram8_left_eq : splitChild? row29675Orientation.signs box29675_14_gram8_run0 0 0 1 8 (-102661436263967) false = box29675_14_gram8_left := by decide +kernel

private def box29675_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram8_run0 0 0 1 8 (-102661436263967) true).map Grid.toRows)
private def box29675_14_gram8_right : Option (Grid 12) := box29675_14_gram8_rightRows.map Grid.ofRows
private theorem box29675_14_gram8_right_eq : splitChild? row29675Orientation.signs box29675_14_gram8_run0 0 0 1 8 (-102661436263967) true = box29675_14_gram8_right := by decide +kernel

private def box29675_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram8_left.bind (run row29675Orientation.signs 31 0x432142802130321042b721b7b7a6b4857681b8514350ba40b7402130b298b485b185b094718461836182b082b891b7815481928190815081b85132808310))).map Grid.toRows)
private def box29675_14_gram9_run0 : Option (Grid 12) := box29675_14_gram9_run0Rows.map Grid.ofRows
private theorem box29675_14_gram9_run0_eq : (box29675_14_gram8_left.bind (run row29675Orientation.signs 31 0x432142802130321042b721b7b7a6b4857681b8514350ba40b7402130b298b485b185b094718461836182b082b891b7815481928190815081b85132808310)) = box29675_14_gram9_run0 := by decide +kernel

private theorem box29675_14_gram9_run : box29675_14_gram8_left.bind (run row29675Orientation.signs 31 0x432142802130321042b721b7b7a6b4857681b8514350ba40b7402130b298b485b185b094718461836182b082b891b7815481928190815081b85132808310) = box29675_14_gram9_run0 :=
  box29675_14_gram9_run0_eq

def box29675_14_gram9 : Tree 12 := .close 31 0x432142802130321042b721b7b7a6b4857681b8514350ba40b7402130b298b485b185b094718461836182b082b891b7815481928190815081b85132808310
private theorem box29675_14_gram9_checked : box29675_14_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram9_run (by decide +kernel)

private def box29675_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram8_right.bind (run row29675Orientation.signs 6 0xba40b094b48554814381b851))).map Grid.toRows)
private def box29675_14_gram10_run0 : Option (Grid 12) := box29675_14_gram10_run0Rows.map Grid.ofRows
private theorem box29675_14_gram10_run0_eq : (box29675_14_gram8_right.bind (run row29675Orientation.signs 6 0xba40b094b48554814381b851)) = box29675_14_gram10_run0 := by decide +kernel

private theorem box29675_14_gram10_run : box29675_14_gram8_right.bind (run row29675Orientation.signs 6 0xba40b094b48554814381b851) = box29675_14_gram10_run0 :=
  box29675_14_gram10_run0_eq

private def box29675_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram10_run0 0 0 0 8 (84681828448088) false).map Grid.toRows)
private def box29675_14_gram10_left : Option (Grid 12) := box29675_14_gram10_leftRows.map Grid.ofRows
private theorem box29675_14_gram10_left_eq : splitChild? row29675Orientation.signs box29675_14_gram10_run0 0 0 0 8 (84681828448088) false = box29675_14_gram10_left := by decide +kernel

private def box29675_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram10_run0 0 0 0 8 (84681828448088) true).map Grid.toRows)
private def box29675_14_gram10_right : Option (Grid 12) := box29675_14_gram10_rightRows.map Grid.ofRows
private theorem box29675_14_gram10_right_eq : splitChild? row29675Orientation.signs box29675_14_gram10_run0 0 0 0 8 (84681828448088) true = box29675_14_gram10_right := by decide +kernel

private def box29675_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram10_left.bind (run row29675Orientation.signs 11 0xb27121802130b7a67184b78176803280874087208310))).map Grid.toRows)
private def box29675_14_gram11_run0 : Option (Grid 12) := box29675_14_gram11_run0Rows.map Grid.ofRows
private theorem box29675_14_gram11_run0_eq : (box29675_14_gram10_left.bind (run row29675Orientation.signs 11 0xb27121802130b7a67184b78176803280874087208310)) = box29675_14_gram11_run0 := by decide +kernel

private theorem box29675_14_gram11_run : box29675_14_gram10_left.bind (run row29675Orientation.signs 11 0xb27121802130b7a67184b78176803280874087208310) = box29675_14_gram11_run0 :=
  box29675_14_gram11_run0_eq

def box29675_14_gram11 : Tree 12 := .close 11 0xb27121802130b7a67184b78176803280874087208310
private theorem box29675_14_gram11_checked : box29675_14_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram11_run (by decide +kernel)

private def box29675_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram10_right.bind (run row29675Orientation.signs 30 0xb274b472b271b2804280b7a6b074408142314031b7217680b470ba40b7408740b7a6b781438140314350ba402130b7a6b09490815081768032808310))).map Grid.toRows)
private def box29675_14_gram12_run0 : Option (Grid 12) := box29675_14_gram12_run0Rows.map Grid.ofRows
private theorem box29675_14_gram12_run0_eq : (box29675_14_gram10_right.bind (run row29675Orientation.signs 30 0xb274b472b271b2804280b7a6b074408142314031b7217680b470ba40b7408740b7a6b781438140314350ba402130b7a6b09490815081768032808310)) = box29675_14_gram12_run0 := by decide +kernel

private theorem box29675_14_gram12_run : box29675_14_gram10_right.bind (run row29675Orientation.signs 30 0xb274b472b271b2804280b7a6b074408142314031b7217680b470ba40b7408740b7a6b781438140314350ba402130b7a6b09490815081768032808310) = box29675_14_gram12_run0 :=
  box29675_14_gram12_run0_eq

def box29675_14_gram12 : Tree 12 := .close 30 0xb274b472b271b2804280b7a6b074408142314031b7217680b470ba40b7408740b7a6b781438140314350ba402130b7a6b09490815081768032808310
private theorem box29675_14_gram12_checked : box29675_14_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box29675_14_gram12_run (by decide +kernel)

def box29675_14_gram10 : Tree 12 := .split 6 0xba40b094b48554814381b851 0 8 (84681828448088) box29675_14_gram11 box29675_14_gram12
private theorem box29675_14_gram10_checked : box29675_14_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box29675_14_gram10_run box29675_14_gram10_left_eq box29675_14_gram10_right_eq box29675_14_gram11_checked box29675_14_gram12_checked

def box29675_14_gram8 : Tree 12 := .split 7 0xb7a6ba4071846082768087408720 1 8 (-102661436263967) box29675_14_gram9 box29675_14_gram10
private theorem box29675_14_gram8_checked : box29675_14_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box29675_14_gram8_run box29675_14_gram8_left_eq box29675_14_gram8_right_eq box29675_14_gram9_checked box29675_14_gram10_checked

private def box29675_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram7_right.bind (run row29675Orientation.signs 16 0xba404031b7a0a4704350ba40b094403143507184658361839081508187408310))).map Grid.toRows)
private def box29675_14_gram13_run0 : Option (Grid 12) := box29675_14_gram13_run0Rows.map Grid.ofRows
private theorem box29675_14_gram13_run0_eq : (box29675_14_gram7_right.bind (run row29675Orientation.signs 16 0xba404031b7a0a4704350ba40b094403143507184658361839081508187408310)) = box29675_14_gram13_run0 := by decide +kernel

private theorem box29675_14_gram13_run : box29675_14_gram7_right.bind (run row29675Orientation.signs 16 0xba404031b7a0a4704350ba40b094403143507184658361839081508187408310) = box29675_14_gram13_run0 :=
  box29675_14_gram13_run0_eq

private def box29675_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram13_run0 0 0 1 8 (-102661436263967) false).map Grid.toRows)
private def box29675_14_gram13_left : Option (Grid 12) := box29675_14_gram13_leftRows.map Grid.ofRows
private theorem box29675_14_gram13_left_eq : splitChild? row29675Orientation.signs box29675_14_gram13_run0 0 0 1 8 (-102661436263967) false = box29675_14_gram13_left := by decide +kernel

private def box29675_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram13_run0 0 0 1 8 (-102661436263967) true).map Grid.toRows)
private def box29675_14_gram13_right : Option (Grid 12) := box29675_14_gram13_rightRows.map Grid.ofRows
private theorem box29675_14_gram13_right_eq : splitChild? row29675Orientation.signs box29675_14_gram13_run0 0 0 1 8 (-102661436263967) true = box29675_14_gram13_right := by decide +kernel

private def box29675_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram13_left.bind (run row29675Orientation.signs 32 0x5074508375b2706276b15481b271534180314031b72175b0b74081308310b7a6b485b185b094758471845283218360836082b891b7817681548153814381328190815081b851803187216380328061808310))).map Grid.toRows)
private def box29675_14_gram14_run0 : Option (Grid 12) := box29675_14_gram14_run0Rows.map Grid.ofRows
private theorem box29675_14_gram14_run0_eq : (box29675_14_gram13_left.bind (run row29675Orientation.signs 32 0x5074508375b2706276b15481b271534180314031b72175b0b74081308310b7a6b485b185b094758471845283218360836082b891b7817681548153814381328190815081b851803187216380328061808310)) = box29675_14_gram14_run0 := by decide +kernel

private def box29675_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram14_run0.bind (run row29675Orientation.signs 9 0x5074508375b2706276b15481b27153418031))).map Grid.toRows)
private def box29675_14_gram14_run32 : Option (Grid 12) := box29675_14_gram14_run32Rows.map Grid.ofRows
private theorem box29675_14_gram14_run32_eq : (box29675_14_gram14_run0.bind (run row29675Orientation.signs 9 0x5074508375b2706276b15481b27153418031)) = box29675_14_gram14_run32 := by decide +kernel

private theorem box29675_14_gram14_run : box29675_14_gram13_left.bind (run row29675Orientation.signs 41 0x5074508375b2706276b15481b271534180314031b72175b0b74081308310b7a6b485b185b094758471845283218360836082b891b7817681548153814381328190815081b851803187216380328061808310) = box29675_14_gram14_run32 :=
  run_from_eq row29675Orientation.signs 32 9 0x5074508375b2706276b15481b271534180314031b72175b0b74081308310b7a6b485b185b094758471845283218360836082b891b7817681548153814381328190815081b851803187216380328061808310 box29675_14_gram14_run0_eq (box29675_14_gram14_run32_eq)

def box29675_14_gram14 : Tree 12 := .close 41 0x5074508375b2706276b15481b271534180314031b72175b0b74081308310b7a6b485b185b094758471845283218360836082b891b7817681548153814381328190815081b851803187216380328061808310
private theorem box29675_14_gram14_checked : box29675_14_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram14_run (by decide +kernel)

private def box29675_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram13_right.bind (run row29675Orientation.signs 32 0x21b621b5b275b175758471846184867287426450654042b764a7b7a660b2a4b042b07680b470b74064a8b7a6b07460b27680a840b7a6b07460b27681a4b0b7a671b4b074a8537681b470a470b7408740a540b7a6b094b78176814031a5b04350ba408740534140314350b485548143815081b851))).map Grid.toRows)
private def box29675_14_gram15_run0 : Option (Grid 12) := box29675_14_gram15_run0Rows.map Grid.ofRows
private theorem box29675_14_gram15_run0_eq : (box29675_14_gram13_right.bind (run row29675Orientation.signs 32 0x21b621b5b275b175758471846184867287426450654042b764a7b7a660b2a4b042b07680b470b74064a8b7a6b07460b27680a840b7a6b07460b27681a4b0b7a671b4b074a8537681b470a470b7408740a540b7a6b094b78176814031a5b04350ba408740534140314350b485548143815081b851)) = box29675_14_gram15_run0 := by decide +kernel

private def box29675_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram15_run0.bind (run row29675Orientation.signs 26 0x21b621b5b275b175758471846184867287426450654042b764a7b7a660b2a4b042b07680b470b74064a8b7a6b07460b27680a840))).map Grid.toRows)
private def box29675_14_gram15_run32 : Option (Grid 12) := box29675_14_gram15_run32Rows.map Grid.ofRows
private theorem box29675_14_gram15_run32_eq : (box29675_14_gram15_run0.bind (run row29675Orientation.signs 26 0x21b621b5b275b175758471846184867287426450654042b764a7b7a660b2a4b042b07680b470b74064a8b7a6b07460b27680a840)) = box29675_14_gram15_run32 := by decide +kernel

private theorem box29675_14_gram15_run : box29675_14_gram13_right.bind (run row29675Orientation.signs 58 0x21b621b5b275b175758471846184867287426450654042b764a7b7a660b2a4b042b07680b470b74064a8b7a6b07460b27680a840b7a6b07460b27681a4b0b7a671b4b074a8537681b470a470b7408740a540b7a6b094b78176814031a5b04350ba408740534140314350b485548143815081b851) = box29675_14_gram15_run32 :=
  run_from_eq row29675Orientation.signs 32 26 0x21b621b5b275b175758471846184867287426450654042b764a7b7a660b2a4b042b07680b470b74064a8b7a6b07460b27680a840b7a6b07460b27681a4b0b7a671b4b074a8537681b470a470b7408740a540b7a6b094b78176814031a5b04350ba408740534140314350b485548143815081b851 box29675_14_gram15_run0_eq (box29675_14_gram15_run32_eq)

def box29675_14_gram15 : Tree 12 := .close 58 0x21b621b5b275b175758471846184867287426450654042b764a7b7a660b2a4b042b07680b470b74064a8b7a6b07460b27680a840b7a6b07460b27681a4b0b7a671b4b074a8537681b470a470b7408740a540b7a6b094b78176814031a5b04350ba408740534140314350b485548143815081b851
private theorem box29675_14_gram15_checked : box29675_14_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box29675_14_gram15_run (by decide +kernel)

def box29675_14_gram13 : Tree 12 := .split 16 0xba404031b7a0a4704350ba40b094403143507184658361839081508187408310 1 8 (-102661436263967) box29675_14_gram14 box29675_14_gram15
private theorem box29675_14_gram13_checked : box29675_14_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box29675_14_gram13_run box29675_14_gram13_left_eq box29675_14_gram13_right_eq box29675_14_gram14_checked box29675_14_gram15_checked

def box29675_14_gram7 : Tree 12 := .split 11 0xb451b298b098b485b1856182b8915481438192819081 0 8 (95074690371571) box29675_14_gram8 box29675_14_gram13
private theorem box29675_14_gram7_checked : box29675_14_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box29675_14_gram7_run box29675_14_gram7_left_eq box29675_14_gram7_right_eq box29675_14_gram8_checked box29675_14_gram13_checked

private def box29675_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram6_right.bind (run row29675Orientation.signs 1 0x5481))).map Grid.toRows)
private def box29675_14_gram16_run0 : Option (Grid 12) := box29675_14_gram16_run0Rows.map Grid.ofRows
private theorem box29675_14_gram16_run0_eq : (box29675_14_gram6_right.bind (run row29675Orientation.signs 1 0x5481)) = box29675_14_gram16_run0 := by decide +kernel

private theorem box29675_14_gram16_run : box29675_14_gram6_right.bind (run row29675Orientation.signs 1 0x5481) = box29675_14_gram16_run0 :=
  box29675_14_gram16_run0_eq

private def box29675_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram16_run0 0 0 0 8 (95074690371571) false).map Grid.toRows)
private def box29675_14_gram16_left : Option (Grid 12) := box29675_14_gram16_leftRows.map Grid.ofRows
private theorem box29675_14_gram16_left_eq : splitChild? row29675Orientation.signs box29675_14_gram16_run0 0 0 0 8 (95074690371571) false = box29675_14_gram16_left := by decide +kernel

private def box29675_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram16_run0 0 0 0 8 (95074690371571) true).map Grid.toRows)
private def box29675_14_gram16_right : Option (Grid 12) := box29675_14_gram16_rightRows.map Grid.ofRows
private theorem box29675_14_gram16_right_eq : splitChild? row29675Orientation.signs box29675_14_gram16_run0 0 0 0 8 (95074690371571) true = box29675_14_gram16_right := by decide +kernel

private def box29675_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram16_left.bind (run row29675Orientation.signs 11 0x213087203210708287402130a8744081328087408310))).map Grid.toRows)
private def box29675_14_gram17_run0 : Option (Grid 12) := box29675_14_gram17_run0Rows.map Grid.ofRows
private theorem box29675_14_gram17_run0_eq : (box29675_14_gram16_left.bind (run row29675Orientation.signs 11 0x213087203210708287402130a8744081328087408310)) = box29675_14_gram17_run0 := by decide +kernel

private theorem box29675_14_gram17_run : box29675_14_gram16_left.bind (run row29675Orientation.signs 11 0x213087203210708287402130a8744081328087408310) = box29675_14_gram17_run0 :=
  box29675_14_gram17_run0_eq

private def box29675_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram17_run0 0 0 1 8 (-81551986548179) false).map Grid.toRows)
private def box29675_14_gram17_left : Option (Grid 12) := box29675_14_gram17_leftRows.map Grid.ofRows
private theorem box29675_14_gram17_left_eq : splitChild? row29675Orientation.signs box29675_14_gram17_run0 0 0 1 8 (-81551986548179) false = box29675_14_gram17_left := by decide +kernel

private def box29675_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram17_run0 0 0 1 8 (-81551986548179) true).map Grid.toRows)
private def box29675_14_gram17_right : Option (Grid 12) := box29675_14_gram17_rightRows.map Grid.ofRows
private theorem box29675_14_gram17_right_eq : splitChild? row29675Orientation.signs box29675_14_gram17_run0 0 0 1 8 (-81551986548179) true = box29675_14_gram17_right := by decide +kernel

private def box29675_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram17_left.bind (run row29675Orientation.signs 32 0x42b7b7a6b485b261ba21b72176a0a280613060a7a1866184867260726481b2617621a8407082608286726472617271626132b781b85176217680a870a470874032106187b1857184b79297826132b891548192814281408142512180))).map Grid.toRows)
private def box29675_14_gram18_run0 : Option (Grid 12) := box29675_14_gram18_run0Rows.map Grid.ofRows
private theorem box29675_14_gram18_run0_eq : (box29675_14_gram17_left.bind (run row29675Orientation.signs 32 0x42b7b7a6b485b261ba21b72176a0a280613060a7a1866184867260726481b2617621a8407082608286726472617271626132b781b85176217680a870a470874032106187b1857184b79297826132b891548192814281408142512180)) = box29675_14_gram18_run0 := by decide +kernel

private def box29675_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram18_run0.bind (run row29675Orientation.signs 14 0x42b7b7a6b485b261ba21b72176a0a280613060a7a186618486726072))).map Grid.toRows)
private def box29675_14_gram18_run32 : Option (Grid 12) := box29675_14_gram18_run32Rows.map Grid.ofRows
private theorem box29675_14_gram18_run32_eq : (box29675_14_gram18_run0.bind (run row29675Orientation.signs 14 0x42b7b7a6b485b261ba21b72176a0a280613060a7a186618486726072)) = box29675_14_gram18_run32 := by decide +kernel

private theorem box29675_14_gram18_run : box29675_14_gram17_left.bind (run row29675Orientation.signs 46 0x42b7b7a6b485b261ba21b72176a0a280613060a7a1866184867260726481b2617621a8407082608286726472617271626132b781b85176217680a870a470874032106187b1857184b79297826132b891548192814281408142512180) = box29675_14_gram18_run32 :=
  run_from_eq row29675Orientation.signs 32 14 0x42b7b7a6b485b261ba21b72176a0a280613060a7a1866184867260726481b2617621a8407082608286726472617271626132b781b85176217680a870a470874032106187b1857184b79297826132b891548192814281408142512180 box29675_14_gram18_run0_eq (box29675_14_gram18_run32_eq)

def box29675_14_gram18 : Tree 12 := .close 46 0x42b7b7a6b485b261ba21b72176a0a280613060a7a1866184867260726481b2617621a8407082608286726472617271626132b781b85176217680a870a470874032106187b1857184b79297826132b891548192814281408142512180
private theorem box29675_14_gram18_checked : box29675_14_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram18_run (by decide +kernel)

private def box29675_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram17_right.bind (run row29675Orientation.signs 8 0x10636072768060a77082608287404081))).map Grid.toRows)
private def box29675_14_gram19_run0 : Option (Grid 12) := box29675_14_gram19_run0Rows.map Grid.ofRows
private theorem box29675_14_gram19_run0_eq : (box29675_14_gram17_right.bind (run row29675Orientation.signs 8 0x10636072768060a77082608287404081)) = box29675_14_gram19_run0 := by decide +kernel

private theorem box29675_14_gram19_run : box29675_14_gram17_right.bind (run row29675Orientation.signs 8 0x10636072768060a77082608287404081) = box29675_14_gram19_run0 :=
  box29675_14_gram19_run0_eq

def box29675_14_gram19 : Tree 12 := .close 8 0x10636072768060a77082608287404081
private theorem box29675_14_gram19_checked : box29675_14_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box29675_14_gram19_run (by decide +kernel)

def box29675_14_gram17 : Tree 12 := .split 11 0x213087203210708287402130a8744081328087408310 1 8 (-81551986548179) box29675_14_gram18 box29675_14_gram19
private theorem box29675_14_gram17_checked : box29675_14_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box29675_14_gram17_run box29675_14_gram17_left_eq box29675_14_gram17_right_eq box29675_14_gram18_checked box29675_14_gram19_checked

private def box29675_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram16_right.bind (run row29675Orientation.signs 1 0x9081))).map Grid.toRows)
private def box29675_14_gram20_run0 : Option (Grid 12) := box29675_14_gram20_run0Rows.map Grid.ofRows
private theorem box29675_14_gram20_run0_eq : (box29675_14_gram16_right.bind (run row29675Orientation.signs 1 0x9081)) = box29675_14_gram20_run0 := by decide +kernel

private theorem box29675_14_gram20_run : box29675_14_gram16_right.bind (run row29675Orientation.signs 1 0x9081) = box29675_14_gram20_run0 :=
  box29675_14_gram20_run0_eq

private def box29675_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram20_run0 0 0 1 8 (-81551986548179) false).map Grid.toRows)
private def box29675_14_gram20_left : Option (Grid 12) := box29675_14_gram20_leftRows.map Grid.ofRows
private theorem box29675_14_gram20_left_eq : splitChild? row29675Orientation.signs box29675_14_gram20_run0 0 0 1 8 (-81551986548179) false = box29675_14_gram20_left := by decide +kernel

private def box29675_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram20_run0 0 0 1 8 (-81551986548179) true).map Grid.toRows)
private def box29675_14_gram20_right : Option (Grid 12) := box29675_14_gram20_rightRows.map Grid.ofRows
private theorem box29675_14_gram20_right_eq : splitChild? row29675Orientation.signs box29675_14_gram20_run0 0 0 1 8 (-81551986548179) true = box29675_14_gram20_right := by decide +kernel

private def box29675_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram20_left.bind (run row29675Orientation.signs 11 0x4350b485b85140314350b185b8915481438190815081))).map Grid.toRows)
private def box29675_14_gram21_run0 : Option (Grid 12) := box29675_14_gram21_run0Rows.map Grid.ofRows
private theorem box29675_14_gram21_run0_eq : (box29675_14_gram20_left.bind (run row29675Orientation.signs 11 0x4350b485b85140314350b185b8915481438190815081)) = box29675_14_gram21_run0 := by decide +kernel

private theorem box29675_14_gram21_run : box29675_14_gram20_left.bind (run row29675Orientation.signs 11 0x4350b485b85140314350b185b8915481438190815081) = box29675_14_gram21_run0 :=
  box29675_14_gram21_run0_eq

private def box29675_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram21_run0 0 0 0 8 (105467552295054) false).map Grid.toRows)
private def box29675_14_gram21_left : Option (Grid 12) := box29675_14_gram21_leftRows.map Grid.ofRows
private theorem box29675_14_gram21_left_eq : splitChild? row29675Orientation.signs box29675_14_gram21_run0 0 0 0 8 (105467552295054) false = box29675_14_gram21_left := by decide +kernel

private def box29675_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram21_run0 0 0 0 8 (105467552295054) true).map Grid.toRows)
private def box29675_14_gram21_right : Option (Grid 12) := box29675_14_gram21_rightRows.map Grid.ofRows
private theorem box29675_14_gram21_right_eq : splitChild? row29675Orientation.signs box29675_14_gram21_run0 0 0 0 8 (105467552295054) true = box29675_14_gram21_right := by decide +kernel

private def box29675_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram21_left.bind (run row29675Orientation.signs 8 0x75847680a47087404031608243818310))).map Grid.toRows)
private def box29675_14_gram22_run0 : Option (Grid 12) := box29675_14_gram22_run0Rows.map Grid.ofRows
private theorem box29675_14_gram22_run0_eq : (box29675_14_gram21_left.bind (run row29675Orientation.signs 8 0x75847680a47087404031608243818310)) = box29675_14_gram22_run0 := by decide +kernel

private theorem box29675_14_gram22_run : box29675_14_gram21_left.bind (run row29675Orientation.signs 8 0x75847680a47087404031608243818310) = box29675_14_gram22_run0 :=
  box29675_14_gram22_run0_eq

private def box29675_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram22_run0 0 0 1 8 (-86829348977126) false).map Grid.toRows)
private def box29675_14_gram22_left : Option (Grid 12) := box29675_14_gram22_leftRows.map Grid.ofRows
private theorem box29675_14_gram22_left_eq : splitChild? row29675Orientation.signs box29675_14_gram22_run0 0 0 1 8 (-86829348977126) false = box29675_14_gram22_left := by decide +kernel

private def box29675_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram22_run0 0 0 1 8 (-86829348977126) true).map Grid.toRows)
private def box29675_14_gram22_right : Option (Grid 12) := box29675_14_gram22_rightRows.map Grid.ofRows
private theorem box29675_14_gram22_right_eq : splitChild? row29675Orientation.signs box29675_14_gram22_run0 0 0 1 8 (-86829348977126) true = box29675_14_gram22_right := by decide +kernel

private def box29675_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram22_left.bind (run row29675Orientation.signs 32 0xb275b274b26142b0b470b740b7a6b075b09475846184218470826472b052643276804280ba40b7408740b7a6b4855084b7814081b8514031ba40b485b185b0947184b754618342536182b89194815481438190815081b85132808310))).map Grid.toRows)
private def box29675_14_gram23_run0 : Option (Grid 12) := box29675_14_gram23_run0Rows.map Grid.ofRows
private theorem box29675_14_gram23_run0_eq : (box29675_14_gram22_left.bind (run row29675Orientation.signs 32 0xb275b274b26142b0b470b740b7a6b075b09475846184218470826472b052643276804280ba40b7408740b7a6b4855084b7814081b8514031ba40b485b185b0947184b754618342536182b89194815481438190815081b85132808310)) = box29675_14_gram23_run0 := by decide +kernel

private def box29675_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram23_run0.bind (run row29675Orientation.signs 14 0xb275b274b26142b0b470b740b7a6b075b09475846184218470826472))).map Grid.toRows)
private def box29675_14_gram23_run32 : Option (Grid 12) := box29675_14_gram23_run32Rows.map Grid.ofRows
private theorem box29675_14_gram23_run32_eq : (box29675_14_gram23_run0.bind (run row29675Orientation.signs 14 0xb275b274b26142b0b470b740b7a6b075b09475846184218470826472)) = box29675_14_gram23_run32 := by decide +kernel

private theorem box29675_14_gram23_run : box29675_14_gram22_left.bind (run row29675Orientation.signs 46 0xb275b274b26142b0b470b740b7a6b075b09475846184218470826472b052643276804280ba40b7408740b7a6b4855084b7814081b8514031ba40b485b185b0947184b754618342536182b89194815481438190815081b85132808310) = box29675_14_gram23_run32 :=
  run_from_eq row29675Orientation.signs 32 14 0xb275b274b26142b0b470b740b7a6b075b09475846184218470826472b052643276804280ba40b7408740b7a6b4855084b7814081b8514031ba40b485b185b0947184b754618342536182b89194815481438190815081b85132808310 box29675_14_gram23_run0_eq (box29675_14_gram23_run32_eq)

def box29675_14_gram23 : Tree 12 := .close 46 0xb275b274b26142b0b470b740b7a6b075b09475846184218470826472b052643276804280ba40b7408740b7a6b4855084b7814081b8514031ba40b485b185b0947184b754618342536182b89194815481438190815081b85132808310
private theorem box29675_14_gram23_checked : box29675_14_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram23_run (by decide +kernel)

private def box29675_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram22_right.bind (run row29675Orientation.signs 32 0x507475b27062b2616031b750b7a67584618460846472b0526432613252814281508176802180ba4087402130b485b0945084908342536032948154814381408132808310))).map Grid.toRows)
private def box29675_14_gram24_run0 : Option (Grid 12) := box29675_14_gram24_run0Rows.map Grid.ofRows
private theorem box29675_14_gram24_run0_eq : (box29675_14_gram22_right.bind (run row29675Orientation.signs 32 0x507475b27062b2616031b750b7a67584618460846472b0526432613252814281508176802180ba4087402130b485b0945084908342536032948154814381408132808310)) = box29675_14_gram24_run0 := by decide +kernel

private def box29675_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram24_run0.bind (run row29675Orientation.signs 2 0x507475b2))).map Grid.toRows)
private def box29675_14_gram24_run32 : Option (Grid 12) := box29675_14_gram24_run32Rows.map Grid.ofRows
private theorem box29675_14_gram24_run32_eq : (box29675_14_gram24_run0.bind (run row29675Orientation.signs 2 0x507475b2)) = box29675_14_gram24_run32 := by decide +kernel

private theorem box29675_14_gram24_run : box29675_14_gram22_right.bind (run row29675Orientation.signs 34 0x507475b27062b2616031b750b7a67584618460846472b0526432613252814281508176802180ba4087402130b485b0945084908342536032948154814381408132808310) = box29675_14_gram24_run32 :=
  run_from_eq row29675Orientation.signs 32 2 0x507475b27062b2616031b750b7a67584618460846472b0526432613252814281508176802180ba4087402130b485b0945084908342536032948154814381408132808310 box29675_14_gram24_run0_eq (box29675_14_gram24_run32_eq)

def box29675_14_gram24 : Tree 12 := .close 34 0x507475b27062b2616031b750b7a67584618460846472b0526432613252814281508176802180ba4087402130b485b0945084908342536032948154814381408132808310
private theorem box29675_14_gram24_checked : box29675_14_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box29675_14_gram24_run (by decide +kernel)

def box29675_14_gram22 : Tree 12 := .split 8 0x75847680a47087404031608243818310 1 8 (-86829348977126) box29675_14_gram23 box29675_14_gram24
private theorem box29675_14_gram22_checked : box29675_14_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box29675_14_gram22_run box29675_14_gram22_left_eq box29675_14_gram22_right_eq box29675_14_gram23_checked box29675_14_gram24_checked

private def box29675_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram21_right.bind (run row29675Orientation.signs 14 0xb7a6ba407680a4708740403171844381b08190816380328087408310))).map Grid.toRows)
private def box29675_14_gram25_run0 : Option (Grid 12) := box29675_14_gram25_run0Rows.map Grid.ofRows
private theorem box29675_14_gram25_run0_eq : (box29675_14_gram21_right.bind (run row29675Orientation.signs 14 0xb7a6ba407680a4708740403171844381b08190816380328087408310)) = box29675_14_gram25_run0 := by decide +kernel

private theorem box29675_14_gram25_run : box29675_14_gram21_right.bind (run row29675Orientation.signs 14 0xb7a6ba407680a4708740403171844381b08190816380328087408310) = box29675_14_gram25_run0 :=
  box29675_14_gram25_run0_eq

private def box29675_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram25_run0 0 0 1 8 (-86829348977126) false).map Grid.toRows)
private def box29675_14_gram25_left : Option (Grid 12) := box29675_14_gram25_leftRows.map Grid.ofRows
private theorem box29675_14_gram25_left_eq : splitChild? row29675Orientation.signs box29675_14_gram25_run0 0 0 1 8 (-86829348977126) false = box29675_14_gram25_left := by decide +kernel

private def box29675_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram25_run0 0 0 1 8 (-86829348977126) true).map Grid.toRows)
private def box29675_14_gram25_right : Option (Grid 12) := box29675_14_gram25_rightRows.map Grid.ofRows
private theorem box29675_14_gram25_right_eq : splitChild? row29675Orientation.signs box29675_14_gram25_run0 0 0 1 8 (-86829348977126) true = box29675_14_gram25_right := by decide +kernel

private def box29675_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram25_left.bind (run row29675Orientation.signs 32 0xb275b27475b042b0b470b250b740b7a6b0757584b0525031768042808740b7a6b4855341423140317680ba40b0946093b891b78196815481438190815081b85121808310))).map Grid.toRows)
private def box29675_14_gram26_run0 : Option (Grid 12) := box29675_14_gram26_run0Rows.map Grid.ofRows
private theorem box29675_14_gram26_run0_eq : (box29675_14_gram25_left.bind (run row29675Orientation.signs 32 0xb275b27475b042b0b470b250b740b7a6b0757584b0525031768042808740b7a6b4855341423140317680ba40b0946093b891b78196815481438190815081b85121808310)) = box29675_14_gram26_run0 := by decide +kernel

private def box29675_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram26_run0.bind (run row29675Orientation.signs 2 0xb275b274))).map Grid.toRows)
private def box29675_14_gram26_run32 : Option (Grid 12) := box29675_14_gram26_run32Rows.map Grid.ofRows
private theorem box29675_14_gram26_run32_eq : (box29675_14_gram26_run0.bind (run row29675Orientation.signs 2 0xb275b274)) = box29675_14_gram26_run32 := by decide +kernel

private theorem box29675_14_gram26_run : box29675_14_gram25_left.bind (run row29675Orientation.signs 34 0xb275b27475b042b0b470b250b740b7a6b0757584b0525031768042808740b7a6b4855341423140317680ba40b0946093b891b78196815481438190815081b85121808310) = box29675_14_gram26_run32 :=
  run_from_eq row29675Orientation.signs 32 2 0xb275b27475b042b0b470b250b740b7a6b0757584b0525031768042808740b7a6b4855341423140317680ba40b0946093b891b78196815481438190815081b85121808310 box29675_14_gram26_run0_eq (box29675_14_gram26_run32_eq)

def box29675_14_gram26 : Tree 12 := .close 34 0xb275b27475b042b0b470b250b740b7a6b0757584b0525031768042808740b7a6b4855341423140317680ba40b0946093b891b78196815481438190815081b85121808310
private theorem box29675_14_gram26_checked : box29675_14_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram26_run (by decide +kernel)

private def box29675_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram25_right.bind (run row29675Orientation.signs 25 0x6187b7a67680609396b46472643276804280b470b7408740b7a6425353414031ba40b485b094b7819681948154814381b851))).map Grid.toRows)
private def box29675_14_gram27_run0 : Option (Grid 12) := box29675_14_gram27_run0Rows.map Grid.ofRows
private theorem box29675_14_gram27_run0_eq : (box29675_14_gram25_right.bind (run row29675Orientation.signs 25 0x6187b7a67680609396b46472643276804280b470b7408740b7a6425353414031ba40b485b094b7819681948154814381b851)) = box29675_14_gram27_run0 := by decide +kernel

private theorem box29675_14_gram27_run : box29675_14_gram25_right.bind (run row29675Orientation.signs 25 0x6187b7a67680609396b46472643276804280b470b7408740b7a6425353414031ba40b485b094b7819681948154814381b851) = box29675_14_gram27_run0 :=
  box29675_14_gram27_run0_eq

private def box29675_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram27_run0 0 0 0 8 (110663983256795) false).map Grid.toRows)
private def box29675_14_gram27_left : Option (Grid 12) := box29675_14_gram27_leftRows.map Grid.ofRows
private theorem box29675_14_gram27_left_eq : splitChild? row29675Orientation.signs box29675_14_gram27_run0 0 0 0 8 (110663983256795) false = box29675_14_gram27_left := by decide +kernel

private def box29675_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram27_run0 0 0 0 8 (110663983256795) true).map Grid.toRows)
private def box29675_14_gram27_right : Option (Grid 12) := box29675_14_gram27_rightRows.map Grid.ofRows
private theorem box29675_14_gram27_right_eq : splitChild? row29675Orientation.signs box29675_14_gram27_run0 0 0 0 8 (110663983256795) true = box29675_14_gram27_right := by decide +kernel

private def box29675_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram27_left.bind (run row29675Orientation.signs 21 0x5174715475b271b2b7525281b271b26121802130b7a6b175758471846184618364327680328087408310))).map Grid.toRows)
private def box29675_14_gram28_run0 : Option (Grid 12) := box29675_14_gram28_run0Rows.map Grid.ofRows
private theorem box29675_14_gram28_run0_eq : (box29675_14_gram27_left.bind (run row29675Orientation.signs 21 0x5174715475b271b2b7525281b271b26121802130b7a6b175758471846184618364327680328087408310)) = box29675_14_gram28_run0 := by decide +kernel

private theorem box29675_14_gram28_run : box29675_14_gram27_left.bind (run row29675Orientation.signs 21 0x5174715475b271b2b7525281b271b26121802130b7a6b175758471846184618364327680328087408310) = box29675_14_gram28_run0 :=
  box29675_14_gram28_run0_eq

def box29675_14_gram28 : Tree 12 := .close 21 0x5174715475b271b2b7525281b271b26121802130b7a6b175758471846184618364327680328087408310
private theorem box29675_14_gram28_checked : box29675_14_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram28_run (by decide +kernel)

private def box29675_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram27_right.bind (run row29675Orientation.signs 32 0x21b6b275b1757584718461842184867275b076804280b740874064a7b7a6b4857684528360b2b0526481b851534150414031a4b0b175b075b0947584718461845283618364726432438150814280328087408310))).map Grid.toRows)
private def box29675_14_gram29_run0 : Option (Grid 12) := box29675_14_gram29_run0Rows.map Grid.ofRows
private theorem box29675_14_gram29_run0_eq : (box29675_14_gram27_right.bind (run row29675Orientation.signs 32 0x21b6b275b1757584718461842184867275b076804280b740874064a7b7a6b4857684528360b2b0526481b851534150414031a4b0b175b075b0947584718461845283618364726432438150814280328087408310)) = box29675_14_gram29_run0 := by decide +kernel

private def box29675_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram29_run0.bind (run row29675Orientation.signs 10 0x21b6b275b1757584718461842184867275b07680))).map Grid.toRows)
private def box29675_14_gram29_run32 : Option (Grid 12) := box29675_14_gram29_run32Rows.map Grid.ofRows
private theorem box29675_14_gram29_run32_eq : (box29675_14_gram29_run0.bind (run row29675Orientation.signs 10 0x21b6b275b1757584718461842184867275b07680)) = box29675_14_gram29_run32 := by decide +kernel

private theorem box29675_14_gram29_run : box29675_14_gram27_right.bind (run row29675Orientation.signs 42 0x21b6b275b1757584718461842184867275b076804280b740874064a7b7a6b4857684528360b2b0526481b851534150414031a4b0b175b075b0947584718461845283618364726432438150814280328087408310) = box29675_14_gram29_run32 :=
  run_from_eq row29675Orientation.signs 32 10 0x21b6b275b1757584718461842184867275b076804280b740874064a7b7a6b4857684528360b2b0526481b851534150414031a4b0b175b075b0947584718461845283618364726432438150814280328087408310 box29675_14_gram29_run0_eq (box29675_14_gram29_run32_eq)

def box29675_14_gram29 : Tree 12 := .close 42 0x21b6b275b1757584718461842184867275b076804280b740874064a7b7a6b4857684528360b2b0526481b851534150414031a4b0b175b075b0947584718461845283618364726432438150814280328087408310
private theorem box29675_14_gram29_checked : box29675_14_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box29675_14_gram29_run (by decide +kernel)

def box29675_14_gram27 : Tree 12 := .split 25 0x6187b7a67680609396b46472643276804280b470b7408740b7a6425353414031ba40b485b094b7819681948154814381b851 0 8 (110663983256795) box29675_14_gram28 box29675_14_gram29
private theorem box29675_14_gram27_checked : box29675_14_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box29675_14_gram27_run box29675_14_gram27_left_eq box29675_14_gram27_right_eq box29675_14_gram28_checked box29675_14_gram29_checked

def box29675_14_gram25 : Tree 12 := .split 14 0xb7a6ba407680a4708740403171844381b08190816380328087408310 1 8 (-86829348977126) box29675_14_gram26 box29675_14_gram27
private theorem box29675_14_gram25_checked : box29675_14_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box29675_14_gram25_run box29675_14_gram25_left_eq box29675_14_gram25_right_eq box29675_14_gram26_checked box29675_14_gram27_checked

def box29675_14_gram21 : Tree 12 := .split 11 0x4350b485b85140314350b185b8915481438190815081 0 8 (105467552295054) box29675_14_gram22 box29675_14_gram25
private theorem box29675_14_gram21_checked : box29675_14_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box29675_14_gram21_run box29675_14_gram21_left_eq box29675_14_gram21_right_eq box29675_14_gram22_checked box29675_14_gram25_checked

private def box29675_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram20_right.bind (run row29675Orientation.signs 2 0xb4855481))).map Grid.toRows)
private def box29675_14_gram30_run0 : Option (Grid 12) := box29675_14_gram30_run0Rows.map Grid.ofRows
private theorem box29675_14_gram30_run0_eq : (box29675_14_gram20_right.bind (run row29675Orientation.signs 2 0xb4855481)) = box29675_14_gram30_run0 := by decide +kernel

private theorem box29675_14_gram30_run : box29675_14_gram20_right.bind (run row29675Orientation.signs 2 0xb4855481) = box29675_14_gram30_run0 :=
  box29675_14_gram30_run0_eq

private def box29675_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram30_run0 0 0 0 8 (105467552295054) false).map Grid.toRows)
private def box29675_14_gram30_left : Option (Grid 12) := box29675_14_gram30_leftRows.map Grid.ofRows
private theorem box29675_14_gram30_left_eq : splitChild? row29675Orientation.signs box29675_14_gram30_run0 0 0 0 8 (105467552295054) false = box29675_14_gram30_left := by decide +kernel

private def box29675_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram30_run0 0 0 0 8 (105467552295054) true).map Grid.toRows)
private def box29675_14_gram30_right : Option (Grid 12) := box29675_14_gram30_rightRows.map Grid.ofRows
private theorem box29675_14_gram30_right_eq : splitChild? row29675Orientation.signs box29675_14_gram30_run0 0 0 0 8 (105467552295054) true = box29675_14_gram30_right := by decide +kernel

private def box29675_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram30_left.bind (run row29675Orientation.signs 32 0x21b6b275b17561848672b750b7a67621ba40b09475847184618464808740b485708264727162b052643261325081b821768042802180a470435087402130508442534381408132808310))).map Grid.toRows)
private def box29675_14_gram31_run0 : Option (Grid 12) := box29675_14_gram31_run0Rows.map Grid.ofRows
private theorem box29675_14_gram31_run0_eq : (box29675_14_gram30_left.bind (run row29675Orientation.signs 32 0x21b6b275b17561848672b750b7a67621ba40b09475847184618464808740b485708264727162b052643261325081b821768042802180a470435087402130508442534381408132808310)) = box29675_14_gram31_run0 := by decide +kernel

private def box29675_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram31_run0.bind (run row29675Orientation.signs 5 0x21b6b275b17561848672))).map Grid.toRows)
private def box29675_14_gram31_run32 : Option (Grid 12) := box29675_14_gram31_run32Rows.map Grid.ofRows
private theorem box29675_14_gram31_run32_eq : (box29675_14_gram31_run0.bind (run row29675Orientation.signs 5 0x21b6b275b17561848672)) = box29675_14_gram31_run32 := by decide +kernel

private theorem box29675_14_gram31_run : box29675_14_gram30_left.bind (run row29675Orientation.signs 37 0x21b6b275b17561848672b750b7a67621ba40b09475847184618464808740b485708264727162b052643261325081b821768042802180a470435087402130508442534381408132808310) = box29675_14_gram31_run32 :=
  run_from_eq row29675Orientation.signs 32 5 0x21b6b275b17561848672b750b7a67621ba40b09475847184618464808740b485708264727162b052643261325081b821768042802180a470435087402130508442534381408132808310 box29675_14_gram31_run0_eq (box29675_14_gram31_run32_eq)

def box29675_14_gram31 : Tree 12 := .close 37 0x21b6b275b17561848672b750b7a67621ba40b09475847184618464808740b485708264727162b052643261325081b821768042802180a470435087402130508442534381408132808310
private theorem box29675_14_gram31_checked : box29675_14_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram31_run (by decide +kernel)

private def box29675_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram30_right.bind (run row29675Orientation.signs 11 0x7584a470403143504031435043819081508187408310))).map Grid.toRows)
private def box29675_14_gram32_run0 : Option (Grid 12) := box29675_14_gram32_run0Rows.map Grid.ofRows
private theorem box29675_14_gram32_run0_eq : (box29675_14_gram30_right.bind (run row29675Orientation.signs 11 0x7584a470403143504031435043819081508187408310)) = box29675_14_gram32_run0 := by decide +kernel

private theorem box29675_14_gram32_run : box29675_14_gram30_right.bind (run row29675Orientation.signs 11 0x7584a470403143504031435043819081508187408310) = box29675_14_gram32_run0 :=
  box29675_14_gram32_run0_eq

private def box29675_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram32_run0 0 0 1 8 (-76274624119232) false).map Grid.toRows)
private def box29675_14_gram32_left : Option (Grid 12) := box29675_14_gram32_leftRows.map Grid.ofRows
private theorem box29675_14_gram32_left_eq : splitChild? row29675Orientation.signs box29675_14_gram32_run0 0 0 1 8 (-76274624119232) false = box29675_14_gram32_left := by decide +kernel

private def box29675_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_14_gram32_run0 0 0 1 8 (-76274624119232) true).map Grid.toRows)
private def box29675_14_gram32_right : Option (Grid 12) := box29675_14_gram32_rightRows.map Grid.ofRows
private theorem box29675_14_gram32_right_eq : splitChild? row29675Orientation.signs box29675_14_gram32_run0 0 0 1 8 (-76274624119232) true = box29675_14_gram32_right := by decide +kernel

private def box29675_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram32_left.bind (run row29675Orientation.signs 32 0x42b7b7a6b48542b07680b250b840b740b48560b2b870b470b075b851b051b7a6b17576a2b740b7a6a27576a2a5b6a275b29475847184657292817680a280b470ba40b7408740a540a5b6b7a6a87470826572b052b78176804280a470ba4087407540b094508440814031b485b18575847184b75465834253b89194815481438190815081b85132808310))).map Grid.toRows)
private def box29675_14_gram33_run0 : Option (Grid 12) := box29675_14_gram33_run0Rows.map Grid.ofRows
private theorem box29675_14_gram33_run0_eq : (box29675_14_gram32_left.bind (run row29675Orientation.signs 32 0x42b7b7a6b48542b07680b250b840b740b48560b2b870b470b075b851b051b7a6b17576a2b740b7a6a27576a2a5b6a275b29475847184657292817680a280b470ba40b7408740a540a5b6b7a6a87470826572b052b78176804280a470ba4087407540b094508440814031b485b18575847184b75465834253b89194815481438190815081b85132808310)) = box29675_14_gram33_run0 := by decide +kernel

private def box29675_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram33_run0.bind (run row29675Orientation.signs 32 0x42b7b7a6b48542b07680b250b840b740b48560b2b870b470b075b851b051b7a6b17576a2b740b7a6a27576a2a5b6a275b29475847184657292817680a280b470ba40b7408740a540a5b6))).map Grid.toRows)
private def box29675_14_gram33_run32 : Option (Grid 12) := box29675_14_gram33_run32Rows.map Grid.ofRows
private theorem box29675_14_gram33_run32_eq : (box29675_14_gram33_run0.bind (run row29675Orientation.signs 32 0x42b7b7a6b48542b07680b250b840b740b48560b2b870b470b075b851b051b7a6b17576a2b740b7a6a27576a2a5b6a275b29475847184657292817680a280b470ba40b7408740a540a5b6)) = box29675_14_gram33_run32 := by decide +kernel

private def box29675_14_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram33_run32.bind (run row29675Orientation.signs 5 0x42b7b7a6b48542b07680))).map Grid.toRows)
private def box29675_14_gram33_run64 : Option (Grid 12) := box29675_14_gram33_run64Rows.map Grid.ofRows
private theorem box29675_14_gram33_run64_eq : (box29675_14_gram33_run32.bind (run row29675Orientation.signs 5 0x42b7b7a6b48542b07680)) = box29675_14_gram33_run64 := by decide +kernel

private theorem box29675_14_gram33_run : box29675_14_gram32_left.bind (run row29675Orientation.signs 69 0x42b7b7a6b48542b07680b250b840b740b48560b2b870b470b075b851b051b7a6b17576a2b740b7a6a27576a2a5b6a275b29475847184657292817680a280b470ba40b7408740a540a5b6b7a6a87470826572b052b78176804280a470ba4087407540b094508440814031b485b18575847184b75465834253b89194815481438190815081b85132808310) = box29675_14_gram33_run64 :=
  run_from_eq row29675Orientation.signs 32 37 0x42b7b7a6b48542b07680b250b840b740b48560b2b870b470b075b851b051b7a6b17576a2b740b7a6a27576a2a5b6a275b29475847184657292817680a280b470ba40b7408740a540a5b6b7a6a87470826572b052b78176804280a470ba4087407540b094508440814031b485b18575847184b75465834253b89194815481438190815081b85132808310 box29675_14_gram33_run0_eq (run_from_eq row29675Orientation.signs 32 5 0x42b7b7a6b48542b07680b250b840b740b48560b2b870b470b075b851b051b7a6b17576a2b740b7a6a27576a2a5b6a275b29475847184657292817680a280b470ba40b7408740a540a5b6 box29675_14_gram33_run32_eq (box29675_14_gram33_run64_eq))

def box29675_14_gram33 : Tree 12 := .close 69 0x42b7b7a6b48542b07680b250b840b740b48560b2b870b470b075b851b051b7a6b17576a2b740b7a6a27576a2a5b6a275b29475847184657292817680a280b470ba40b7408740a540a5b6b7a6a87470826572b052b78176804280a470ba4087407540b094508440814031b485b18575847184b75465834253b89194815481438190815081b85132808310
private theorem box29675_14_gram33_checked : box29675_14_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box29675_14_gram33_run (by decide +kernel)

private def box29675_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram32_right.bind (run row29675Orientation.signs 32 0x715475b271b2b2a0b250ba40529895b7b7a676a5a275b175b0757584718497a3a0537062735253417680ba50b75073504350a2508740a540a5b6b7a6b48575846084708265726472b052643295819281528142815081b82176802180a470ba40a9409740874075402130b485b0947584508465839083425397826032948154814381928150814081b85132808310))).map Grid.toRows)
private def box29675_14_gram34_run0 : Option (Grid 12) := box29675_14_gram34_run0Rows.map Grid.ofRows
private theorem box29675_14_gram34_run0_eq : (box29675_14_gram32_right.bind (run row29675Orientation.signs 32 0x715475b271b2b2a0b250ba40529895b7b7a676a5a275b175b0757584718497a3a0537062735253417680ba50b75073504350a2508740a540a5b6b7a6b48575846084708265726472b052643295819281528142815081b82176802180a470ba40a9409740874075402130b485b0947584508465839083425397826032948154814381928150814081b85132808310)) = box29675_14_gram34_run0 := by decide +kernel

private def box29675_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram34_run0.bind (run row29675Orientation.signs 32 0x715475b271b2b2a0b250ba40529895b7b7a676a5a275b175b0757584718497a3a0537062735253417680ba50b75073504350a2508740a540a5b6b7a6b48575846084708265726472b05264329581))).map Grid.toRows)
private def box29675_14_gram34_run32 : Option (Grid 12) := box29675_14_gram34_run32Rows.map Grid.ofRows
private theorem box29675_14_gram34_run32_eq : (box29675_14_gram34_run0.bind (run row29675Orientation.signs 32 0x715475b271b2b2a0b250ba40529895b7b7a676a5a275b175b0757584718497a3a0537062735253417680ba50b75073504350a2508740a540a5b6b7a6b48575846084708265726472b05264329581)) = box29675_14_gram34_run32 := by decide +kernel

private def box29675_14_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram34_run32.bind (run row29675Orientation.signs 7 0x715475b271b2b2a0b250ba405298))).map Grid.toRows)
private def box29675_14_gram34_run64 : Option (Grid 12) := box29675_14_gram34_run64Rows.map Grid.ofRows
private theorem box29675_14_gram34_run64_eq : (box29675_14_gram34_run32.bind (run row29675Orientation.signs 7 0x715475b271b2b2a0b250ba405298)) = box29675_14_gram34_run64 := by decide +kernel

private theorem box29675_14_gram34_run : box29675_14_gram32_right.bind (run row29675Orientation.signs 71 0x715475b271b2b2a0b250ba40529895b7b7a676a5a275b175b0757584718497a3a0537062735253417680ba50b75073504350a2508740a540a5b6b7a6b48575846084708265726472b052643295819281528142815081b82176802180a470ba40a9409740874075402130b485b0947584508465839083425397826032948154814381928150814081b85132808310) = box29675_14_gram34_run64 :=
  run_from_eq row29675Orientation.signs 32 39 0x715475b271b2b2a0b250ba40529895b7b7a676a5a275b175b0757584718497a3a0537062735253417680ba50b75073504350a2508740a540a5b6b7a6b48575846084708265726472b052643295819281528142815081b82176802180a470ba40a9409740874075402130b485b0947584508465839083425397826032948154814381928150814081b85132808310 box29675_14_gram34_run0_eq (run_from_eq row29675Orientation.signs 32 7 0x715475b271b2b2a0b250ba40529895b7b7a676a5a275b175b0757584718497a3a0537062735253417680ba50b75073504350a2508740a540a5b6b7a6b48575846084708265726472b05264329581 box29675_14_gram34_run32_eq (box29675_14_gram34_run64_eq))

def box29675_14_gram34 : Tree 12 := .close 71 0x715475b271b2b2a0b250ba40529895b7b7a676a5a275b175b0757584718497a3a0537062735253417680ba50b75073504350a2508740a540a5b6b7a6b48575846084708265726472b052643295819281528142815081b82176802180a470ba40a9409740874075402130b485b0947584508465839083425397826032948154814381928150814081b85132808310
private theorem box29675_14_gram34_checked : box29675_14_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box29675_14_gram34_run (by decide +kernel)

def box29675_14_gram32 : Tree 12 := .split 11 0x7584a470403143504031435043819081508187408310 1 8 (-76274624119232) box29675_14_gram33 box29675_14_gram34
private theorem box29675_14_gram32_checked : box29675_14_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box29675_14_gram32_run box29675_14_gram32_left_eq box29675_14_gram32_right_eq box29675_14_gram33_checked box29675_14_gram34_checked

def box29675_14_gram30 : Tree 12 := .split 2 0xb4855481 0 8 (105467552295054) box29675_14_gram31 box29675_14_gram32
private theorem box29675_14_gram30_checked : box29675_14_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box29675_14_gram30_run box29675_14_gram30_left_eq box29675_14_gram30_right_eq box29675_14_gram31_checked box29675_14_gram32_checked

def box29675_14_gram20 : Tree 12 := .split 1 0x9081 1 8 (-81551986548179) box29675_14_gram21 box29675_14_gram30
private theorem box29675_14_gram20_checked : box29675_14_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_14_gram20_run box29675_14_gram20_left_eq box29675_14_gram20_right_eq box29675_14_gram21_checked box29675_14_gram30_checked

def box29675_14_gram16 : Tree 12 := .split 1 0x5481 0 8 (95074690371571) box29675_14_gram17 box29675_14_gram20
private theorem box29675_14_gram16_checked : box29675_14_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_14_gram16_run box29675_14_gram16_left_eq box29675_14_gram16_right_eq box29675_14_gram17_checked box29675_14_gram20_checked

def box29675_14_gram6 : Tree 12 := .split 0 0x0 1 8 (-92106711406073) box29675_14_gram7 box29675_14_gram16
private theorem box29675_14_gram6_checked : box29675_14_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box29675_14_gram6_run box29675_14_gram6_left_eq box29675_14_gram6_right_eq box29675_14_gram7_checked box29675_14_gram16_checked

def box29675_14_gram4 : Tree 12 := .split 3 0xb1856182b891 0 8 (74288966524605) box29675_14_gram5 box29675_14_gram6
private theorem box29675_14_gram4_checked : box29675_14_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box29675_14_gram4_run box29675_14_gram4_left_eq box29675_14_gram4_right_eq box29675_14_gram5_checked box29675_14_gram6_checked

private def box29675_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_14_gram3_right.bind (run row29675Orientation.signs 2 0x51845481))).map Grid.toRows)
private def box29675_14_gram35_run0 : Option (Grid 12) := box29675_14_gram35_run0Rows.map Grid.ofRows
private theorem box29675_14_gram35_run0_eq : (box29675_14_gram3_right.bind (run row29675Orientation.signs 2 0x51845481)) = box29675_14_gram35_run0 := by decide +kernel

private theorem box29675_14_gram35_run : box29675_14_gram3_right.bind (run row29675Orientation.signs 2 0x51845481) = box29675_14_gram35_run0 :=
  box29675_14_gram35_run0_eq

def box29675_14_gram35 : Tree 12 := .close 2 0x51845481
private theorem box29675_14_gram35_checked : box29675_14_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box29675_14_gram35_run (by decide +kernel)

def box29675_14_gram3 : Tree 12 := .split 1 0x6082 1 8 (-70997261690285) box29675_14_gram4 box29675_14_gram35
theorem box29675_14_gram3_checked : box29675_14_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box29675_14_gram3_run box29675_14_gram3_left_eq box29675_14_gram3_right_eq box29675_14_gram4_checked box29675_14_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
