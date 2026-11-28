module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box07.Bounds

/-! # Gram checks for row 29675 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram4_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_7_gram5_run0 : Option (Grid 12) := box29675_7_gram5_run0Rows.map Grid.ofRows
private theorem box29675_7_gram5_run0_eq : (box29675_7_gram4_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_7_gram5_run0 := by decide +kernel

private theorem box29675_7_gram5_run : box29675_7_gram4_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_7_gram5_run0 :=
  box29675_7_gram5_run0_eq

private def box29675_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram5_run0 0 0 1 8 (-67545793703079) false).map Grid.toRows)
private def box29675_7_gram5_left : Option (Grid 12) := box29675_7_gram5_leftRows.map Grid.ofRows
private theorem box29675_7_gram5_left_eq : splitChild? row29675Orientation.signs box29675_7_gram5_run0 0 0 1 8 (-67545793703079) false = box29675_7_gram5_left := by decide +kernel

private def box29675_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram5_run0 0 0 1 8 (-67545793703079) true).map Grid.toRows)
private def box29675_7_gram5_right : Option (Grid 12) := box29675_7_gram5_rightRows.map Grid.ofRows
private theorem box29675_7_gram5_right_eq : splitChild? row29675Orientation.signs box29675_7_gram5_run0 0 0 1 8 (-67545793703079) true = box29675_7_gram5_right := by decide +kernel

private def box29675_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram5_left.bind (run row29675Orientation.signs 2 0xb185b891))).map Grid.toRows)
private def box29675_7_gram6_run0 : Option (Grid 12) := box29675_7_gram6_run0Rows.map Grid.ofRows
private theorem box29675_7_gram6_run0_eq : (box29675_7_gram5_left.bind (run row29675Orientation.signs 2 0xb185b891)) = box29675_7_gram6_run0 := by decide +kernel

private theorem box29675_7_gram6_run : box29675_7_gram5_left.bind (run row29675Orientation.signs 2 0xb185b891) = box29675_7_gram6_run0 :=
  box29675_7_gram6_run0_eq

private def box29675_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram6_run0 0 0 0 8 (70459653446028) false).map Grid.toRows)
private def box29675_7_gram6_left : Option (Grid 12) := box29675_7_gram6_leftRows.map Grid.ofRows
private theorem box29675_7_gram6_left_eq : splitChild? row29675Orientation.signs box29675_7_gram6_run0 0 0 0 8 (70459653446028) false = box29675_7_gram6_left := by decide +kernel

private def box29675_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram6_run0 0 0 0 8 (70459653446028) true).map Grid.toRows)
private def box29675_7_gram6_right : Option (Grid 12) := box29675_7_gram6_rightRows.map Grid.ofRows
private theorem box29675_7_gram6_right_eq : splitChild? row29675Orientation.signs box29675_7_gram6_run0 0 0 0 8 (70459653446028) true = box29675_7_gram6_right := by decide +kernel

private def box29675_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram6_left.bind (run row29675Orientation.signs 7 0x8720871071847082807287408720))).map Grid.toRows)
private def box29675_7_gram7_run0 : Option (Grid 12) := box29675_7_gram7_run0Rows.map Grid.ofRows
private theorem box29675_7_gram7_run0_eq : (box29675_7_gram6_left.bind (run row29675Orientation.signs 7 0x8720871071847082807287408720)) = box29675_7_gram7_run0 := by decide +kernel

private theorem box29675_7_gram7_run : box29675_7_gram6_left.bind (run row29675Orientation.signs 7 0x8720871071847082807287408720) = box29675_7_gram7_run0 :=
  box29675_7_gram7_run0_eq

def box29675_7_gram7 : Tree 12 := .close 7 0x8720871071847082807287408720
private theorem box29675_7_gram7_checked : box29675_7_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram7_run (by decide +kernel)

private theorem box29675_7_gram8_run : box29675_7_gram6_right.bind (run row29675Orientation.signs 0 0x0) = box29675_7_gram6_right :=
  run_from_zero row29675Orientation.signs 0 box29675_7_gram6_right

private def box29675_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram6_right 0 0 1 8 (-90745389818229) false).map Grid.toRows)
private def box29675_7_gram8_left : Option (Grid 12) := box29675_7_gram8_leftRows.map Grid.ofRows
private theorem box29675_7_gram8_left_eq : splitChild? row29675Orientation.signs box29675_7_gram6_right 0 0 1 8 (-90745389818229) false = box29675_7_gram8_left := by decide +kernel

private def box29675_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram6_right 0 0 1 8 (-90745389818229) true).map Grid.toRows)
private def box29675_7_gram8_right : Option (Grid 12) := box29675_7_gram8_rightRows.map Grid.ofRows
private theorem box29675_7_gram8_right_eq : splitChild? row29675Orientation.signs box29675_7_gram6_right 0 0 1 8 (-90745389818229) true = box29675_7_gram8_right := by decide +kernel

private def box29675_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram8_left.bind (run row29675Orientation.signs 8 0xb485b851a940b185b891548192819081))).map Grid.toRows)
private def box29675_7_gram9_run0 : Option (Grid 12) := box29675_7_gram9_run0Rows.map Grid.ofRows
private theorem box29675_7_gram9_run0_eq : (box29675_7_gram8_left.bind (run row29675Orientation.signs 8 0xb485b851a940b185b891548192819081)) = box29675_7_gram9_run0 := by decide +kernel

private theorem box29675_7_gram9_run : box29675_7_gram8_left.bind (run row29675Orientation.signs 8 0xb485b851a940b185b891548192819081) = box29675_7_gram9_run0 :=
  box29675_7_gram9_run0_eq

private def box29675_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram9_run0 0 0 0 8 (92921372487036) false).map Grid.toRows)
private def box29675_7_gram9_left : Option (Grid 12) := box29675_7_gram9_leftRows.map Grid.ofRows
private theorem box29675_7_gram9_left_eq : splitChild? row29675Orientation.signs box29675_7_gram9_run0 0 0 0 8 (92921372487036) false = box29675_7_gram9_left := by decide +kernel

private def box29675_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram9_run0 0 0 0 8 (92921372487036) true).map Grid.toRows)
private def box29675_7_gram9_right : Option (Grid 12) := box29675_7_gram9_rightRows.map Grid.ofRows
private theorem box29675_7_gram9_right_eq : splitChild? row29675Orientation.signs box29675_7_gram9_run0 0 0 0 8 (92921372487036) true = box29675_7_gram9_right := by decide +kernel

private def box29675_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram9_left.bind (run row29675Orientation.signs 32 0xa0b4b0a4b074b082b841b470b7a6b485b094907497b1b891b781b871b851ba40b7a6b485b185b871b851b051ba40b7a6b485b185b871b851b0515021ba4021303210b7a6b485b185b094b062b8719071b8517680ba40b7a6b485b185b09497a360828672b8719071b8517680ba40a9402130b7a6b485b185b09497a3b062b8719071ba40a940b7a6b09497a36082867290717680ba40a940b09497a3b06273529071731032107584718497a397826082867273527680a47021308720731075847184708260823280874087208310))).map Grid.toRows)
private def box29675_7_gram10_run0 : Option (Grid 12) := box29675_7_gram10_run0Rows.map Grid.ofRows
private theorem box29675_7_gram10_run0_eq : (box29675_7_gram9_left.bind (run row29675Orientation.signs 32 0xa0b4b0a4b074b082b841b470b7a6b485b094907497b1b891b781b871b851ba40b7a6b485b185b871b851b051ba40b7a6b485b185b871b851b0515021ba4021303210b7a6b485b185b094b062b8719071b8517680ba40b7a6b485b185b09497a360828672b8719071b8517680ba40a9402130b7a6b485b185b09497a3b062b8719071ba40a940b7a6b09497a36082867290717680ba40a940b09497a3b06273529071731032107584718497a397826082867273527680a47021308720731075847184708260823280874087208310)) = box29675_7_gram10_run0 := by decide +kernel

private def box29675_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram10_run0.bind (run row29675Orientation.signs 32 0xa0b4b0a4b074b082b841b470b7a6b485b094907497b1b891b781b871b851ba40b7a6b485b185b871b851b051ba40b7a6b485b185b871b851b0515021ba4021303210b7a6b485b185b094b062b8719071b8517680ba40b7a6b485b185b09497a360828672b8719071b8517680ba40a9402130b7a6b485b185b09497a3b062b8719071ba40a940b7a6b09497a36082))).map Grid.toRows)
private def box29675_7_gram10_run32 : Option (Grid 12) := box29675_7_gram10_run32Rows.map Grid.ofRows
private theorem box29675_7_gram10_run32_eq : (box29675_7_gram10_run0.bind (run row29675Orientation.signs 32 0xa0b4b0a4b074b082b841b470b7a6b485b094907497b1b891b781b871b851ba40b7a6b485b185b871b851b051ba40b7a6b485b185b871b851b0515021ba4021303210b7a6b485b185b094b062b8719071b8517680ba40b7a6b485b185b09497a360828672b8719071b8517680ba40a9402130b7a6b485b185b09497a3b062b8719071ba40a940b7a6b09497a36082)) = box29675_7_gram10_run32 := by decide +kernel

private def box29675_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram10_run32.bind (run row29675Orientation.signs 32 0xa0b4b0a4b074b082b841b470b7a6b485b094907497b1b891b781b871b851ba40b7a6b485b185b871b851b051ba40b7a6b485b185b871b851b0515021ba4021303210b7a6b485b185b094b062b871))).map Grid.toRows)
private def box29675_7_gram10_run64 : Option (Grid 12) := box29675_7_gram10_run64Rows.map Grid.ofRows
private theorem box29675_7_gram10_run64_eq : (box29675_7_gram10_run32.bind (run row29675Orientation.signs 32 0xa0b4b0a4b074b082b841b470b7a6b485b094907497b1b891b781b871b851ba40b7a6b485b185b871b851b051ba40b7a6b485b185b871b851b0515021ba4021303210b7a6b485b185b094b062b871)) = box29675_7_gram10_run64 := by decide +kernel

private def box29675_7_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram10_run64.bind (run row29675Orientation.signs 7 0xa0b4b0a4b074b082b841b470b7a6))).map Grid.toRows)
private def box29675_7_gram10_run96 : Option (Grid 12) := box29675_7_gram10_run96Rows.map Grid.ofRows
private theorem box29675_7_gram10_run96_eq : (box29675_7_gram10_run64.bind (run row29675Orientation.signs 7 0xa0b4b0a4b074b082b841b470b7a6)) = box29675_7_gram10_run96 := by decide +kernel

private theorem box29675_7_gram10_run : box29675_7_gram9_left.bind (run row29675Orientation.signs 103 0xa0b4b0a4b074b082b841b470b7a6b485b094907497b1b891b781b871b851ba40b7a6b485b185b871b851b051ba40b7a6b485b185b871b851b0515021ba4021303210b7a6b485b185b094b062b8719071b8517680ba40b7a6b485b185b09497a360828672b8719071b8517680ba40a9402130b7a6b485b185b09497a3b062b8719071ba40a940b7a6b09497a36082867290717680ba40a940b09497a3b06273529071731032107584718497a397826082867273527680a47021308720731075847184708260823280874087208310) = box29675_7_gram10_run96 :=
  run_from_eq row29675Orientation.signs 32 71 0xa0b4b0a4b074b082b841b470b7a6b485b094907497b1b891b781b871b851ba40b7a6b485b185b871b851b051ba40b7a6b485b185b871b851b0515021ba4021303210b7a6b485b185b094b062b8719071b8517680ba40b7a6b485b185b09497a360828672b8719071b8517680ba40a9402130b7a6b485b185b09497a3b062b8719071ba40a940b7a6b09497a36082867290717680ba40a940b09497a3b06273529071731032107584718497a397826082867273527680a47021308720731075847184708260823280874087208310 box29675_7_gram10_run0_eq (run_from_eq row29675Orientation.signs 32 39 0xa0b4b0a4b074b082b841b470b7a6b485b094907497b1b891b781b871b851ba40b7a6b485b185b871b851b051ba40b7a6b485b185b871b851b0515021ba4021303210b7a6b485b185b094b062b8719071b8517680ba40b7a6b485b185b09497a360828672b8719071b8517680ba40a9402130b7a6b485b185b09497a3b062b8719071ba40a940b7a6b09497a36082 box29675_7_gram10_run32_eq (run_from_eq row29675Orientation.signs 32 7 0xa0b4b0a4b074b082b841b470b7a6b485b094907497b1b891b781b871b851ba40b7a6b485b185b871b851b051ba40b7a6b485b185b871b851b0515021ba4021303210b7a6b485b185b094b062b871 box29675_7_gram10_run64_eq (box29675_7_gram10_run96_eq)))

def box29675_7_gram10 : Tree 12 := .close 103 0xa0b4b0a4b074b082b841b470b7a6b485b094907497b1b891b781b871b851ba40b7a6b485b185b871b851b051ba40b7a6b485b185b871b851b0515021ba4021303210b7a6b485b185b094b062b8719071b8517680ba40b7a6b485b185b09497a360828672b8719071b8517680ba40a9402130b7a6b485b185b09497a3b062b8719071ba40a940b7a6b09497a36082867290717680ba40a940b09497a3b06273529071731032107584718497a397826082867273527680a47021308720731075847184708260823280874087208310
private theorem box29675_7_gram10_checked : box29675_7_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram10_run (by decide +kernel)

private def box29675_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram9_right.bind (run row29675Orientation.signs 8 0xb7a64350ba40b0949081508176808740))).map Grid.toRows)
private def box29675_7_gram11_run0 : Option (Grid 12) := box29675_7_gram11_run0Rows.map Grid.ofRows
private theorem box29675_7_gram11_run0_eq : (box29675_7_gram9_right.bind (run row29675Orientation.signs 8 0xb7a64350ba40b0949081508176808740)) = box29675_7_gram11_run0 := by decide +kernel

private theorem box29675_7_gram11_run : box29675_7_gram9_right.bind (run row29675Orientation.signs 8 0xb7a64350ba40b0949081508176808740) = box29675_7_gram11_run0 :=
  box29675_7_gram11_run0_eq

private def box29675_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram11_run0 0 0 1 8 (-102345187875804) false).map Grid.toRows)
private def box29675_7_gram11_left : Option (Grid 12) := box29675_7_gram11_leftRows.map Grid.ofRows
private theorem box29675_7_gram11_left_eq : splitChild? row29675Orientation.signs box29675_7_gram11_run0 0 0 1 8 (-102345187875804) false = box29675_7_gram11_left := by decide +kernel

private def box29675_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram11_run0 0 0 1 8 (-102345187875804) true).map Grid.toRows)
private def box29675_7_gram11_right : Option (Grid 12) := box29675_7_gram11_rightRows.map Grid.ofRows
private theorem box29675_7_gram11_right_eq : splitChild? row29675Orientation.signs box29675_7_gram11_run0 0 0 1 8 (-102345187875804) true = box29675_7_gram11_right := by decide +kernel

private def box29675_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram11_left.bind (run row29675Orientation.signs 21 0x70b5b0a4b052b781b851b45150414031b7a0ba407540b185b09475847184b89154814381908150818310))).map Grid.toRows)
private def box29675_7_gram12_run0 : Option (Grid 12) := box29675_7_gram12_run0Rows.map Grid.ofRows
private theorem box29675_7_gram12_run0_eq : (box29675_7_gram11_left.bind (run row29675Orientation.signs 21 0x70b5b0a4b052b781b851b45150414031b7a0ba407540b185b09475847184b89154814381908150818310)) = box29675_7_gram12_run0 := by decide +kernel

private theorem box29675_7_gram12_run : box29675_7_gram11_left.bind (run row29675Orientation.signs 21 0x70b5b0a4b052b781b851b45150414031b7a0ba407540b185b09475847184b89154814381908150818310) = box29675_7_gram12_run0 :=
  box29675_7_gram12_run0_eq

def box29675_7_gram12 : Tree 12 := .close 21 0x70b5b0a4b052b781b851b45150414031b7a0ba407540b185b09475847184b89154814381908150818310
private theorem box29675_7_gram12_checked : box29675_7_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram12_run (by decide +kernel)

private def box29675_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram11_right.bind (run row29675Orientation.signs 8 0xba4040314350b485548143815081b851))).map Grid.toRows)
private def box29675_7_gram13_run0 : Option (Grid 12) := box29675_7_gram13_run0Rows.map Grid.ofRows
private theorem box29675_7_gram13_run0_eq : (box29675_7_gram11_right.bind (run row29675Orientation.signs 8 0xba4040314350b485548143815081b851)) = box29675_7_gram13_run0 := by decide +kernel

private theorem box29675_7_gram13_run : box29675_7_gram11_right.bind (run row29675Orientation.signs 8 0xba4040314350b485548143815081b851) = box29675_7_gram13_run0 :=
  box29675_7_gram13_run0_eq

private def box29675_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram13_run0 0 0 0 8 (104152232007540) false).map Grid.toRows)
private def box29675_7_gram13_left : Option (Grid 12) := box29675_7_gram13_leftRows.map Grid.ofRows
private theorem box29675_7_gram13_left_eq : splitChild? row29675Orientation.signs box29675_7_gram13_run0 0 0 0 8 (104152232007540) false = box29675_7_gram13_left := by decide +kernel

private def box29675_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram13_run0 0 0 0 8 (104152232007540) true).map Grid.toRows)
private def box29675_7_gram13_right : Option (Grid 12) := box29675_7_gram13_rightRows.map Grid.ofRows
private theorem box29675_7_gram13_right_eq : splitChild? row29675Orientation.signs box29675_7_gram13_run0 0 0 0 8 (104152232007540) true = box29675_7_gram13_right := by decide +kernel

private def box29675_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram13_left.bind (run row29675Orientation.signs 32 0xa0b4b094b074b470b740b7a6b485b891b781b081b8717680a470b7a6b18571847082b871ba408740b7a6b1857184b062b871403176808720b7a671847082608243817680874087208310))).map Grid.toRows)
private def box29675_7_gram14_run0 : Option (Grid 12) := box29675_7_gram14_run0Rows.map Grid.ofRows
private theorem box29675_7_gram14_run0_eq : (box29675_7_gram13_left.bind (run row29675Orientation.signs 32 0xa0b4b094b074b470b740b7a6b485b891b781b081b8717680a470b7a6b18571847082b871ba408740b7a6b1857184b062b871403176808720b7a671847082608243817680874087208310)) = box29675_7_gram14_run0 := by decide +kernel

private def box29675_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram14_run0.bind (run row29675Orientation.signs 5 0xa0b4b094b074b470b740))).map Grid.toRows)
private def box29675_7_gram14_run32 : Option (Grid 12) := box29675_7_gram14_run32Rows.map Grid.ofRows
private theorem box29675_7_gram14_run32_eq : (box29675_7_gram14_run0.bind (run row29675Orientation.signs 5 0xa0b4b094b074b470b740)) = box29675_7_gram14_run32 := by decide +kernel

private theorem box29675_7_gram14_run : box29675_7_gram13_left.bind (run row29675Orientation.signs 37 0xa0b4b094b074b470b740b7a6b485b891b781b081b8717680a470b7a6b18571847082b871ba408740b7a6b1857184b062b871403176808720b7a671847082608243817680874087208310) = box29675_7_gram14_run32 :=
  run_from_eq row29675Orientation.signs 32 5 0xa0b4b094b074b470b740b7a6b485b891b781b081b8717680a470b7a6b18571847082b871ba408740b7a6b1857184b062b871403176808720b7a671847082608243817680874087208310 box29675_7_gram14_run0_eq (box29675_7_gram14_run32_eq)

def box29675_7_gram14 : Tree 12 := .close 37 0xa0b4b094b074b470b740b7a6b485b891b781b081b8717680a470b7a6b18571847082b871ba408740b7a6b1857184b062b871403176808720b7a671847082608243817680874087208310
private theorem box29675_7_gram14_checked : box29675_7_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram14_run (by decide +kernel)

private def box29675_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram13_right.bind (run row29675Orientation.signs 27 0xb572b75275b0b7a0b280b870b740b075b052b781503187407540b094528353414031b7a6758471844381908150817680328087408310))).map Grid.toRows)
private def box29675_7_gram15_run0 : Option (Grid 12) := box29675_7_gram15_run0Rows.map Grid.ofRows
private theorem box29675_7_gram15_run0_eq : (box29675_7_gram13_right.bind (run row29675Orientation.signs 27 0xb572b75275b0b7a0b280b870b740b075b052b781503187407540b094528353414031b7a6758471844381908150817680328087408310)) = box29675_7_gram15_run0 := by decide +kernel

private theorem box29675_7_gram15_run : box29675_7_gram13_right.bind (run row29675Orientation.signs 27 0xb572b75275b0b7a0b280b870b740b075b052b781503187407540b094528353414031b7a6758471844381908150817680328087408310) = box29675_7_gram15_run0 :=
  box29675_7_gram15_run0_eq

def box29675_7_gram15 : Tree 12 := .close 27 0xb572b75275b0b7a0b280b870b740b075b052b781503187407540b094528353414031b7a6758471844381908150817680328087408310
private theorem box29675_7_gram15_checked : box29675_7_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram15_run (by decide +kernel)

def box29675_7_gram13 : Tree 12 := .split 8 0xba4040314350b485548143815081b851 0 8 (104152232007540) box29675_7_gram14 box29675_7_gram15
private theorem box29675_7_gram13_checked : box29675_7_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram13_run box29675_7_gram13_left_eq box29675_7_gram13_right_eq box29675_7_gram14_checked box29675_7_gram15_checked

def box29675_7_gram11 : Tree 12 := .split 8 0xb7a64350ba40b0949081508176808740 1 8 (-102345187875804) box29675_7_gram12 box29675_7_gram13
private theorem box29675_7_gram11_checked : box29675_7_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram11_run box29675_7_gram11_left_eq box29675_7_gram11_right_eq box29675_7_gram12_checked box29675_7_gram13_checked

def box29675_7_gram9 : Tree 12 := .split 8 0xb485b851a940b185b891548192819081 0 8 (92921372487036) box29675_7_gram10 box29675_7_gram11
private theorem box29675_7_gram9_checked : box29675_7_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram9_run box29675_7_gram9_left_eq box29675_7_gram9_right_eq box29675_7_gram10_checked box29675_7_gram11_checked

private def box29675_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram8_right.bind (run row29675Orientation.signs 3 0x9541b4855481))).map Grid.toRows)
private def box29675_7_gram16_run0 : Option (Grid 12) := box29675_7_gram16_run0Rows.map Grid.ofRows
private theorem box29675_7_gram16_run0_eq : (box29675_7_gram8_right.bind (run row29675Orientation.signs 3 0x9541b4855481)) = box29675_7_gram16_run0 := by decide +kernel

private theorem box29675_7_gram16_run : box29675_7_gram8_right.bind (run row29675Orientation.signs 3 0x9541b4855481) = box29675_7_gram16_run0 :=
  box29675_7_gram16_run0_eq

private def box29675_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram16_run0 0 0 0 8 (92921372487036) false).map Grid.toRows)
private def box29675_7_gram16_left : Option (Grid 12) := box29675_7_gram16_leftRows.map Grid.ofRows
private theorem box29675_7_gram16_left_eq : splitChild? row29675Orientation.signs box29675_7_gram16_run0 0 0 0 8 (92921372487036) false = box29675_7_gram16_left := by decide +kernel

private def box29675_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram16_run0 0 0 0 8 (92921372487036) true).map Grid.toRows)
private def box29675_7_gram16_right : Option (Grid 12) := box29675_7_gram16_rightRows.map Grid.ofRows
private theorem box29675_7_gram16_right_eq : splitChild? row29675Orientation.signs box29675_7_gram16_run0 0 0 0 8 (92921372487036) true = box29675_7_gram16_right := by decide +kernel

private def box29675_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram16_left.bind (run row29675Orientation.signs 32 0xa5b6b7a6a186618465b2ba2164a7a186a275618497a3b261a980a48064a7a5b66184a893908365b2b261ba21a480a8408320321064a7a1866184a893b261a480a57021308320321064a76184a8938672657250217680a480a280618021308320321064a775847184a89360726132a4806480a840a54021308720832032106087a586a89370828672647242814251502176802180a870a470a94087402130a87490837082608240813280874087208310))).map Grid.toRows)
private def box29675_7_gram17_run0 : Option (Grid 12) := box29675_7_gram17_run0Rows.map Grid.ofRows
private theorem box29675_7_gram17_run0_eq : (box29675_7_gram16_left.bind (run row29675Orientation.signs 32 0xa5b6b7a6a186618465b2ba2164a7a186a275618497a3b261a980a48064a7a5b66184a893908365b2b261ba21a480a8408320321064a7a1866184a893b261a480a57021308320321064a76184a8938672657250217680a480a280618021308320321064a775847184a89360726132a4806480a840a54021308720832032106087a586a89370828672647242814251502176802180a870a470a94087402130a87490837082608240813280874087208310)) = box29675_7_gram17_run0 := by decide +kernel

private def box29675_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram17_run0.bind (run row29675Orientation.signs 32 0xa5b6b7a6a186618465b2ba2164a7a186a275618497a3b261a980a48064a7a5b66184a893908365b2b261ba21a480a8408320321064a7a1866184a893b261a480a57021308320321064a76184a8938672657250217680a480a280618021308320321064a775847184a89360726132a480))).map Grid.toRows)
private def box29675_7_gram17_run32 : Option (Grid 12) := box29675_7_gram17_run32Rows.map Grid.ofRows
private theorem box29675_7_gram17_run32_eq : (box29675_7_gram17_run0.bind (run row29675Orientation.signs 32 0xa5b6b7a6a186618465b2ba2164a7a186a275618497a3b261a980a48064a7a5b66184a893908365b2b261ba21a480a8408320321064a7a1866184a893b261a480a57021308320321064a76184a8938672657250217680a480a280618021308320321064a775847184a89360726132a480)) = box29675_7_gram17_run32 := by decide +kernel

private def box29675_7_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram17_run32.bind (run row29675Orientation.signs 24 0xa5b6b7a6a186618465b2ba2164a7a186a275618497a3b261a980a48064a7a5b66184a893908365b2b261ba21a480a840))).map Grid.toRows)
private def box29675_7_gram17_run64 : Option (Grid 12) := box29675_7_gram17_run64Rows.map Grid.ofRows
private theorem box29675_7_gram17_run64_eq : (box29675_7_gram17_run32.bind (run row29675Orientation.signs 24 0xa5b6b7a6a186618465b2ba2164a7a186a275618497a3b261a980a48064a7a5b66184a893908365b2b261ba21a480a840)) = box29675_7_gram17_run64 := by decide +kernel

private theorem box29675_7_gram17_run : box29675_7_gram16_left.bind (run row29675Orientation.signs 88 0xa5b6b7a6a186618465b2ba2164a7a186a275618497a3b261a980a48064a7a5b66184a893908365b2b261ba21a480a8408320321064a7a1866184a893b261a480a57021308320321064a76184a8938672657250217680a480a280618021308320321064a775847184a89360726132a4806480a840a54021308720832032106087a586a89370828672647242814251502176802180a870a470a94087402130a87490837082608240813280874087208310) = box29675_7_gram17_run64 :=
  run_from_eq row29675Orientation.signs 32 56 0xa5b6b7a6a186618465b2ba2164a7a186a275618497a3b261a980a48064a7a5b66184a893908365b2b261ba21a480a8408320321064a7a1866184a893b261a480a57021308320321064a76184a8938672657250217680a480a280618021308320321064a775847184a89360726132a4806480a840a54021308720832032106087a586a89370828672647242814251502176802180a870a470a94087402130a87490837082608240813280874087208310 box29675_7_gram17_run0_eq (run_from_eq row29675Orientation.signs 32 24 0xa5b6b7a6a186618465b2ba2164a7a186a275618497a3b261a980a48064a7a5b66184a893908365b2b261ba21a480a8408320321064a7a1866184a893b261a480a57021308320321064a76184a8938672657250217680a480a280618021308320321064a775847184a89360726132a480 box29675_7_gram17_run32_eq (box29675_7_gram17_run64_eq))

private def box29675_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram17_run64 0 0 1 8 (-79145591760654) false).map Grid.toRows)
private def box29675_7_gram17_left : Option (Grid 12) := box29675_7_gram17_leftRows.map Grid.ofRows
private theorem box29675_7_gram17_left_eq : splitChild? row29675Orientation.signs box29675_7_gram17_run64 0 0 1 8 (-79145591760654) false = box29675_7_gram17_left := by decide +kernel

private def box29675_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram17_run64 0 0 1 8 (-79145591760654) true).map Grid.toRows)
private def box29675_7_gram17_right : Option (Grid 12) := box29675_7_gram17_rightRows.map Grid.ofRows
private theorem box29675_7_gram17_right_eq : splitChild? row29675Orientation.signs box29675_7_gram17_run64 0 0 1 8 (-79145591760654) true = box29675_7_gram17_right := by decide +kernel

private def box29675_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram17_left.bind (run row29675Orientation.signs 20 0x50b750b6b7a6ba85b075b094758465845084a893b06290a1b891b78154818361b261502171802180))).map Grid.toRows)
private def box29675_7_gram18_run0 : Option (Grid 12) := box29675_7_gram18_run0Rows.map Grid.ofRows
private theorem box29675_7_gram18_run0_eq : (box29675_7_gram17_left.bind (run row29675Orientation.signs 20 0x50b750b6b7a6ba85b075b094758465845084a893b06290a1b891b78154818361b261502171802180)) = box29675_7_gram18_run0 := by decide +kernel

private theorem box29675_7_gram18_run : box29675_7_gram17_left.bind (run row29675Orientation.signs 20 0x50b750b6b7a6ba85b075b094758465845084a893b06290a1b891b78154818361b261502171802180) = box29675_7_gram18_run0 :=
  box29675_7_gram18_run0_eq

def box29675_7_gram18 : Tree 12 := .close 20 0x50b750b6b7a6ba85b075b094758465845084a893b06290a1b891b78154818361b261502171802180
private theorem box29675_7_gram18_checked : box29675_7_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram18_run (by decide +kernel)

private def box29675_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram17_right.bind (run row29675Orientation.signs 20 0x519895b7b7a6ba857584a89397a195815481b861836176219780a180718061802180a87087108310))).map Grid.toRows)
private def box29675_7_gram19_run0 : Option (Grid 12) := box29675_7_gram19_run0Rows.map Grid.ofRows
private theorem box29675_7_gram19_run0_eq : (box29675_7_gram17_right.bind (run row29675Orientation.signs 20 0x519895b7b7a6ba857584a89397a195815481b861836176219780a180718061802180a87087108310)) = box29675_7_gram19_run0 := by decide +kernel

private theorem box29675_7_gram19_run : box29675_7_gram17_right.bind (run row29675Orientation.signs 20 0x519895b7b7a6ba857584a89397a195815481b861836176219780a180718061802180a87087108310) = box29675_7_gram19_run0 :=
  box29675_7_gram19_run0_eq

def box29675_7_gram19 : Tree 12 := .close 20 0x519895b7b7a6ba857584a89397a195815481b861836176219780a180718061802180a87087108310
private theorem box29675_7_gram19_checked : box29675_7_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram19_run (by decide +kernel)

def box29675_7_gram17 : Tree 12 := .split 88 0xa5b6b7a6a186618465b2ba2164a7a186a275618497a3b261a980a48064a7a5b66184a893908365b2b261ba21a480a8408320321064a7a1866184a893b261a480a57021308320321064a76184a8938672657250217680a480a280618021308320321064a775847184a89360726132a4806480a840a54021308720832032106087a586a89370828672647242814251502176802180a870a470a94087402130a87490837082608240813280874087208310 1 8 (-79145591760654) box29675_7_gram18 box29675_7_gram19
private theorem box29675_7_gram17_checked : box29675_7_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram17_run box29675_7_gram17_left_eq box29675_7_gram17_right_eq box29675_7_gram18_checked box29675_7_gram19_checked

private theorem box29675_7_gram20_run : box29675_7_gram16_right.bind (run row29675Orientation.signs 0 0x0) = box29675_7_gram16_right :=
  run_from_zero row29675Orientation.signs 0 box29675_7_gram16_right

private def box29675_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram16_right 0 0 1 8 (-79145591760654) false).map Grid.toRows)
private def box29675_7_gram20_left : Option (Grid 12) := box29675_7_gram20_leftRows.map Grid.ofRows
private theorem box29675_7_gram20_left_eq : splitChild? row29675Orientation.signs box29675_7_gram16_right 0 0 1 8 (-79145591760654) false = box29675_7_gram20_left := by decide +kernel

private def box29675_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram16_right 0 0 1 8 (-79145591760654) true).map Grid.toRows)
private def box29675_7_gram20_right : Option (Grid 12) := box29675_7_gram20_rightRows.map Grid.ofRows
private theorem box29675_7_gram20_right_eq : splitChild? row29675Orientation.signs box29675_7_gram16_right 0 0 1 8 (-79145591760654) true = box29675_7_gram20_right := by decide +kernel

private def box29675_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram20_left.bind (run row29675Orientation.signs 7 0xb485b185b8919581548190815081))).map Grid.toRows)
private def box29675_7_gram21_run0 : Option (Grid 12) := box29675_7_gram21_run0Rows.map Grid.ofRows
private theorem box29675_7_gram21_run0_eq : (box29675_7_gram20_left.bind (run row29675Orientation.signs 7 0xb485b185b8919581548190815081)) = box29675_7_gram21_run0 := by decide +kernel

private theorem box29675_7_gram21_run : box29675_7_gram20_left.bind (run row29675Orientation.signs 7 0xb485b185b8919581548190815081) = box29675_7_gram21_run0 :=
  box29675_7_gram21_run0_eq

private def box29675_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram21_run0 0 0 0 8 (104152232007540) false).map Grid.toRows)
private def box29675_7_gram21_left : Option (Grid 12) := box29675_7_gram21_leftRows.map Grid.ofRows
private theorem box29675_7_gram21_left_eq : splitChild? row29675Orientation.signs box29675_7_gram21_run0 0 0 0 8 (104152232007540) false = box29675_7_gram21_left := by decide +kernel

private def box29675_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram21_run0 0 0 0 8 (104152232007540) true).map Grid.toRows)
private def box29675_7_gram21_right : Option (Grid 12) := box29675_7_gram21_rightRows.map Grid.ofRows
private theorem box29675_7_gram21_right_eq : splitChild? row29675Orientation.signs box29675_7_gram21_run0 0 0 0 8 (104152232007540) true = box29675_7_gram21_right := by decide +kernel

private def box29675_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram21_left.bind (run row29675Orientation.signs 32 0x519895b7b7a6758497a3b781b87175a0978076807380ba40a54087206087a5b6b7a6718497a370826572528176802180a470ba40a940874075402130b0947584908365324081328087208310))).map Grid.toRows)
private def box29675_7_gram22_run0 : Option (Grid 12) := box29675_7_gram22_run0Rows.map Grid.ofRows
private theorem box29675_7_gram22_run0_eq : (box29675_7_gram21_left.bind (run row29675Orientation.signs 32 0x519895b7b7a6758497a3b781b87175a0978076807380ba40a54087206087a5b6b7a6718497a370826572528176802180a470ba40a940874075402130b0947584908365324081328087208310)) = box29675_7_gram22_run0 := by decide +kernel

private def box29675_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram22_run0.bind (run row29675Orientation.signs 6 0x519895b7b7a6758497a3b781))).map Grid.toRows)
private def box29675_7_gram22_run32 : Option (Grid 12) := box29675_7_gram22_run32Rows.map Grid.ofRows
private theorem box29675_7_gram22_run32_eq : (box29675_7_gram22_run0.bind (run row29675Orientation.signs 6 0x519895b7b7a6758497a3b781)) = box29675_7_gram22_run32 := by decide +kernel

private theorem box29675_7_gram22_run : box29675_7_gram21_left.bind (run row29675Orientation.signs 38 0x519895b7b7a6758497a3b781b87175a0978076807380ba40a54087206087a5b6b7a6718497a370826572528176802180a470ba40a940874075402130b0947584908365324081328087208310) = box29675_7_gram22_run32 :=
  run_from_eq row29675Orientation.signs 32 6 0x519895b7b7a6758497a3b781b87175a0978076807380ba40a54087206087a5b6b7a6718497a370826572528176802180a470ba40a940874075402130b0947584908365324081328087208310 box29675_7_gram22_run0_eq (box29675_7_gram22_run32_eq)

def box29675_7_gram22 : Tree 12 := .close 38 0x519895b7b7a6758497a3b781b87175a0978076807380ba40a54087206087a5b6b7a6718497a370826572528176802180a470ba40a940874075402130b0947584908365324081328087208310
private theorem box29675_7_gram22_checked : box29675_7_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram22_run (by decide +kernel)

private def box29675_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram21_right.bind (run row29675Orientation.signs 2 0x43508740))).map Grid.toRows)
private def box29675_7_gram23_run0 : Option (Grid 12) := box29675_7_gram23_run0Rows.map Grid.ofRows
private theorem box29675_7_gram23_run0_eq : (box29675_7_gram21_right.bind (run row29675Orientation.signs 2 0x43508740)) = box29675_7_gram23_run0 := by decide +kernel

private theorem box29675_7_gram23_run : box29675_7_gram21_right.bind (run row29675Orientation.signs 2 0x43508740) = box29675_7_gram23_run0 :=
  box29675_7_gram23_run0_eq

private def box29675_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram23_run0 0 0 1 8 (-84945490789442) false).map Grid.toRows)
private def box29675_7_gram23_left : Option (Grid 12) := box29675_7_gram23_leftRows.map Grid.ofRows
private theorem box29675_7_gram23_left_eq : splitChild? row29675Orientation.signs box29675_7_gram23_run0 0 0 1 8 (-84945490789442) false = box29675_7_gram23_left := by decide +kernel

private def box29675_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram23_run0 0 0 1 8 (-84945490789442) true).map Grid.toRows)
private def box29675_7_gram23_right : Option (Grid 12) := box29675_7_gram23_rightRows.map Grid.ofRows
private theorem box29675_7_gram23_right_eq : splitChild? row29675Orientation.signs box29675_7_gram23_run0 0 0 1 8 (-84945490789442) true = box29675_7_gram23_right := by decide +kernel

private def box29675_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram23_left.bind (run row29675Orientation.signs 32 0xb752b7a075a0b250ba40b740754050a7a5b652b6b075b094b781b85175a065a7a5b6b485b1756572b781b87175a0a5b6b7a67184657275a07680ba408740a5407540a5b670826572b05250317680a470ba40874053414031b185b09475846532b8919481548143819081508132808310))).map Grid.toRows)
private def box29675_7_gram24_run0 : Option (Grid 12) := box29675_7_gram24_run0Rows.map Grid.ofRows
private theorem box29675_7_gram24_run0_eq : (box29675_7_gram23_left.bind (run row29675Orientation.signs 32 0xb752b7a075a0b250ba40b740754050a7a5b652b6b075b094b781b85175a065a7a5b6b485b1756572b781b87175a0a5b6b7a67184657275a07680ba408740a5407540a5b670826572b05250317680a470ba40874053414031b185b09475846532b8919481548143819081508132808310)) = box29675_7_gram24_run0 := by decide +kernel

private def box29675_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram24_run0.bind (run row29675Orientation.signs 24 0xb752b7a075a0b250ba40b740754050a7a5b652b6b075b094b781b85175a065a7a5b6b485b1756572b781b87175a0a5b6))).map Grid.toRows)
private def box29675_7_gram24_run32 : Option (Grid 12) := box29675_7_gram24_run32Rows.map Grid.ofRows
private theorem box29675_7_gram24_run32_eq : (box29675_7_gram24_run0.bind (run row29675Orientation.signs 24 0xb752b7a075a0b250ba40b740754050a7a5b652b6b075b094b781b85175a065a7a5b6b485b1756572b781b87175a0a5b6)) = box29675_7_gram24_run32 := by decide +kernel

private theorem box29675_7_gram24_run : box29675_7_gram23_left.bind (run row29675Orientation.signs 56 0xb752b7a075a0b250ba40b740754050a7a5b652b6b075b094b781b85175a065a7a5b6b485b1756572b781b87175a0a5b6b7a67184657275a07680ba408740a5407540a5b670826572b05250317680a470ba40874053414031b185b09475846532b8919481548143819081508132808310) = box29675_7_gram24_run32 :=
  run_from_eq row29675Orientation.signs 32 24 0xb752b7a075a0b250ba40b740754050a7a5b652b6b075b094b781b85175a065a7a5b6b485b1756572b781b87175a0a5b6b7a67184657275a07680ba408740a5407540a5b670826572b05250317680a470ba40874053414031b185b09475846532b8919481548143819081508132808310 box29675_7_gram24_run0_eq (box29675_7_gram24_run32_eq)

def box29675_7_gram24 : Tree 12 := .close 56 0xb752b7a075a0b250ba40b740754050a7a5b652b6b075b094b781b85175a065a7a5b6b485b1756572b781b87175a0a5b6b7a67184657275a07680ba408740a5407540a5b670826572b05250317680a470ba40874053414031b185b09475846532b8919481548143819081508132808310
private theorem box29675_7_gram24_checked : box29675_7_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram24_run (by decide +kernel)

private def box29675_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram23_right.bind (run row29675Orientation.signs 32 0x97b5978175a0b740a5b6b7a6b4a67584718497a36572b78175a0768064807380ba40a9408740a5406087a5b6b7a67584708265726472643276804280a470ba408740b09440814031758471849083425365329581948154814381508132808310))).map Grid.toRows)
private def box29675_7_gram25_run0 : Option (Grid 12) := box29675_7_gram25_run0Rows.map Grid.ofRows
private theorem box29675_7_gram25_run0_eq : (box29675_7_gram23_right.bind (run row29675Orientation.signs 32 0x97b5978175a0b740a5b6b7a6b4a67584718497a36572b78175a0768064807380ba40a9408740a5406087a5b6b7a67584708265726472643276804280a470ba408740b09440814031758471849083425365329581948154814381508132808310)) = box29675_7_gram25_run0 := by decide +kernel

private def box29675_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram25_run0.bind (run row29675Orientation.signs 16 0x97b5978175a0b740a5b6b7a6b4a67584718497a36572b78175a0768064807380))).map Grid.toRows)
private def box29675_7_gram25_run32 : Option (Grid 12) := box29675_7_gram25_run32Rows.map Grid.ofRows
private theorem box29675_7_gram25_run32_eq : (box29675_7_gram25_run0.bind (run row29675Orientation.signs 16 0x97b5978175a0b740a5b6b7a6b4a67584718497a36572b78175a0768064807380)) = box29675_7_gram25_run32 := by decide +kernel

private theorem box29675_7_gram25_run : box29675_7_gram23_right.bind (run row29675Orientation.signs 48 0x97b5978175a0b740a5b6b7a6b4a67584718497a36572b78175a0768064807380ba40a9408740a5406087a5b6b7a67584708265726472643276804280a470ba408740b09440814031758471849083425365329581948154814381508132808310) = box29675_7_gram25_run32 :=
  run_from_eq row29675Orientation.signs 32 16 0x97b5978175a0b740a5b6b7a6b4a67584718497a36572b78175a0768064807380ba40a9408740a5406087a5b6b7a67584708265726472643276804280a470ba408740b09440814031758471849083425365329581948154814381508132808310 box29675_7_gram25_run0_eq (box29675_7_gram25_run32_eq)

def box29675_7_gram25 : Tree 12 := .close 48 0x97b5978175a0b740a5b6b7a6b4a67584718497a36572b78175a0768064807380ba40a9408740a5406087a5b6b7a67584708265726472643276804280a470ba408740b09440814031758471849083425365329581948154814381508132808310
private theorem box29675_7_gram25_checked : box29675_7_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram25_run (by decide +kernel)

def box29675_7_gram23 : Tree 12 := .split 2 0x43508740 1 8 (-84945490789442) box29675_7_gram24 box29675_7_gram25
private theorem box29675_7_gram23_checked : box29675_7_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram23_run box29675_7_gram23_left_eq box29675_7_gram23_right_eq box29675_7_gram24_checked box29675_7_gram25_checked

def box29675_7_gram21 : Tree 12 := .split 7 0xb485b185b8919581548190815081 0 8 (104152232007540) box29675_7_gram22 box29675_7_gram23
private theorem box29675_7_gram21_checked : box29675_7_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram21_run box29675_7_gram21_left_eq box29675_7_gram21_right_eq box29675_7_gram22_checked box29675_7_gram23_checked

private def box29675_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram20_right.bind (run row29675Orientation.signs 3 0xb48595815481))).map Grid.toRows)
private def box29675_7_gram26_run0 : Option (Grid 12) := box29675_7_gram26_run0Rows.map Grid.ofRows
private theorem box29675_7_gram26_run0_eq : (box29675_7_gram20_right.bind (run row29675Orientation.signs 3 0xb48595815481)) = box29675_7_gram26_run0 := by decide +kernel

private theorem box29675_7_gram26_run : box29675_7_gram20_right.bind (run row29675Orientation.signs 3 0xb48595815481) = box29675_7_gram26_run0 :=
  box29675_7_gram26_run0_eq

private def box29675_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram26_run0 0 0 0 8 (104152232007540) false).map Grid.toRows)
private def box29675_7_gram26_left : Option (Grid 12) := box29675_7_gram26_leftRows.map Grid.ofRows
private theorem box29675_7_gram26_left_eq : splitChild? row29675Orientation.signs box29675_7_gram26_run0 0 0 0 8 (104152232007540) false = box29675_7_gram26_left := by decide +kernel

private def box29675_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram26_run0 0 0 0 8 (104152232007540) true).map Grid.toRows)
private def box29675_7_gram26_right : Option (Grid 12) := box29675_7_gram26_rightRows.map Grid.ofRows
private theorem box29675_7_gram26_right_eq : splitChild? row29675Orientation.signs box29675_7_gram26_run0 0 0 0 8 (104152232007540) true = box29675_7_gram26_right := by decide +kernel

private def box29675_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram26_left.bind (run row29675Orientation.signs 9 0x80a7a893a940a8408740a874408187408310))).map Grid.toRows)
private def box29675_7_gram27_run0 : Option (Grid 12) := box29675_7_gram27_run0Rows.map Grid.ofRows
private theorem box29675_7_gram27_run0_eq : (box29675_7_gram26_left.bind (run row29675Orientation.signs 9 0x80a7a893a940a8408740a874408187408310)) = box29675_7_gram27_run0 := by decide +kernel

private theorem box29675_7_gram27_run : box29675_7_gram26_left.bind (run row29675Orientation.signs 9 0x80a7a893a940a8408740a874408187408310) = box29675_7_gram27_run0 :=
  box29675_7_gram27_run0_eq

def box29675_7_gram27 : Tree 12 := .close 9 0x80a7a893a940a8408740a874408187408310
private theorem box29675_7_gram27_checked : box29675_7_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram27_run (by decide +kernel)

private def box29675_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram26_right.bind (run row29675Orientation.signs 32 0x97b5758497a387a075a0b740a5b6b7a6b4a6ba85b094a093657273527621768064807380a940a840a54064a761876087a5b6a586618590a475847184a093b7927082657287a0a9807680a480a870a470ba40974087405084a87497a3a89364326132928152814281408142514031218073504350a9402130b094758465839083438190815081328087408310))).map Grid.toRows)
private def box29675_7_gram28_run0 : Option (Grid 12) := box29675_7_gram28_run0Rows.map Grid.ofRows
private theorem box29675_7_gram28_run0_eq : (box29675_7_gram26_right.bind (run row29675Orientation.signs 32 0x97b5758497a387a075a0b740a5b6b7a6b4a6ba85b094a093657273527621768064807380a940a840a54064a761876087a5b6a586618590a475847184a093b7927082657287a0a9807680a480a870a470ba40974087405084a87497a3a89364326132928152814281408142514031218073504350a9402130b094758465839083438190815081328087408310)) = box29675_7_gram28_run0 := by decide +kernel

private def box29675_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram28_run0.bind (run row29675Orientation.signs 32 0x97b5758497a387a075a0b740a5b6b7a6b4a6ba85b094a093657273527621768064807380a940a840a54064a761876087a5b6a586618590a475847184a093b7927082657287a0a9807680a480))).map Grid.toRows)
private def box29675_7_gram28_run32 : Option (Grid 12) := box29675_7_gram28_run32Rows.map Grid.ofRows
private theorem box29675_7_gram28_run32_eq : (box29675_7_gram28_run0.bind (run row29675Orientation.signs 32 0x97b5758497a387a075a0b740a5b6b7a6b4a6ba85b094a093657273527621768064807380a940a840a54064a761876087a5b6a586618590a475847184a093b7927082657287a0a9807680a480)) = box29675_7_gram28_run32 := by decide +kernel

private def box29675_7_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram28_run32.bind (run row29675Orientation.signs 6 0x97b5758497a387a075a0b740))).map Grid.toRows)
private def box29675_7_gram28_run64 : Option (Grid 12) := box29675_7_gram28_run64Rows.map Grid.ofRows
private theorem box29675_7_gram28_run64_eq : (box29675_7_gram28_run32.bind (run row29675Orientation.signs 6 0x97b5758497a387a075a0b740)) = box29675_7_gram28_run64 := by decide +kernel

private theorem box29675_7_gram28_run : box29675_7_gram26_right.bind (run row29675Orientation.signs 70 0x97b5758497a387a075a0b740a5b6b7a6b4a6ba85b094a093657273527621768064807380a940a840a54064a761876087a5b6a586618590a475847184a093b7927082657287a0a9807680a480a870a470ba40974087405084a87497a3a89364326132928152814281408142514031218073504350a9402130b094758465839083438190815081328087408310) = box29675_7_gram28_run64 :=
  run_from_eq row29675Orientation.signs 32 38 0x97b5758497a387a075a0b740a5b6b7a6b4a6ba85b094a093657273527621768064807380a940a840a54064a761876087a5b6a586618590a475847184a093b7927082657287a0a9807680a480a870a470ba40974087405084a87497a3a89364326132928152814281408142514031218073504350a9402130b094758465839083438190815081328087408310 box29675_7_gram28_run0_eq (run_from_eq row29675Orientation.signs 32 6 0x97b5758497a387a075a0b740a5b6b7a6b4a6ba85b094a093657273527621768064807380a940a840a54064a761876087a5b6a586618590a475847184a093b7927082657287a0a9807680a480 box29675_7_gram28_run32_eq (box29675_7_gram28_run64_eq))

def box29675_7_gram28 : Tree 12 := .close 70 0x97b5758497a387a075a0b740a5b6b7a6b4a6ba85b094a093657273527621768064807380a940a840a54064a761876087a5b6a586618590a475847184a093b7927082657287a0a9807680a480a870a470ba40974087405084a87497a3a89364326132928152814281408142514031218073504350a9402130b094758465839083438190815081328087408310
private theorem box29675_7_gram28_checked : box29675_7_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram28_run (by decide +kernel)

def box29675_7_gram26 : Tree 12 := .split 3 0xb48595815481 0 8 (104152232007540) box29675_7_gram27 box29675_7_gram28
private theorem box29675_7_gram26_checked : box29675_7_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram26_run box29675_7_gram26_left_eq box29675_7_gram26_right_eq box29675_7_gram27_checked box29675_7_gram28_checked

def box29675_7_gram20 : Tree 12 := .split 0 0x0 1 8 (-79145591760654) box29675_7_gram21 box29675_7_gram26
private theorem box29675_7_gram20_checked : box29675_7_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram20_run box29675_7_gram20_left_eq box29675_7_gram20_right_eq box29675_7_gram21_checked box29675_7_gram26_checked

def box29675_7_gram16 : Tree 12 := .split 3 0x9541b4855481 0 8 (92921372487036) box29675_7_gram17 box29675_7_gram20
private theorem box29675_7_gram16_checked : box29675_7_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram16_run box29675_7_gram16_left_eq box29675_7_gram16_right_eq box29675_7_gram17_checked box29675_7_gram20_checked

def box29675_7_gram8 : Tree 12 := .split 0 0x0 1 8 (-90745389818229) box29675_7_gram9 box29675_7_gram16
private theorem box29675_7_gram8_checked : box29675_7_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram8_run box29675_7_gram8_left_eq box29675_7_gram8_right_eq box29675_7_gram9_checked box29675_7_gram16_checked

def box29675_7_gram6 : Tree 12 := .split 2 0xb185b891 0 8 (70459653446028) box29675_7_gram7 box29675_7_gram8
private theorem box29675_7_gram6_checked : box29675_7_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram6_run box29675_7_gram6_left_eq box29675_7_gram6_right_eq box29675_7_gram7_checked box29675_7_gram8_checked

private def box29675_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram5_right.bind (run row29675Orientation.signs 13 0x7184815454818720815454818154548181545481954181545481))).map Grid.toRows)
private def box29675_7_gram29_run0 : Option (Grid 12) := box29675_7_gram29_run0Rows.map Grid.ofRows
private theorem box29675_7_gram29_run0_eq : (box29675_7_gram5_right.bind (run row29675Orientation.signs 13 0x7184815454818720815454818154548181545481954181545481)) = box29675_7_gram29_run0 := by decide +kernel

private theorem box29675_7_gram29_run : box29675_7_gram5_right.bind (run row29675Orientation.signs 13 0x7184815454818720815454818154548181545481954181545481) = box29675_7_gram29_run0 :=
  box29675_7_gram29_run0_eq

private def box29675_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram29_run0 0 0 0 8 (71448823271718) false).map Grid.toRows)
private def box29675_7_gram29_left : Option (Grid 12) := box29675_7_gram29_leftRows.map Grid.ofRows
private theorem box29675_7_gram29_left_eq : splitChild? row29675Orientation.signs box29675_7_gram29_run0 0 0 0 8 (71448823271718) false = box29675_7_gram29_left := by decide +kernel

private def box29675_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram29_run0 0 0 0 8 (71448823271718) true).map Grid.toRows)
private def box29675_7_gram29_right : Option (Grid 12) := box29675_7_gram29_rightRows.map Grid.ofRows
private theorem box29675_7_gram29_right_eq : splitChild? row29675Orientation.signs box29675_7_gram29_run0 0 0 0 8 (71448823271718) true = box29675_7_gram29_right := by decide +kernel

private def box29675_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram29_left.bind (run row29675Orientation.signs 5 0x80728741718087408720))).map Grid.toRows)
private def box29675_7_gram30_run0 : Option (Grid 12) := box29675_7_gram30_run0Rows.map Grid.ofRows
private theorem box29675_7_gram30_run0_eq : (box29675_7_gram29_left.bind (run row29675Orientation.signs 5 0x80728741718087408720)) = box29675_7_gram30_run0 := by decide +kernel

private theorem box29675_7_gram30_run : box29675_7_gram29_left.bind (run row29675Orientation.signs 5 0x80728741718087408720) = box29675_7_gram30_run0 :=
  box29675_7_gram30_run0_eq

def box29675_7_gram30 : Tree 12 := .close 5 0x80728741718087408720
private theorem box29675_7_gram30_checked : box29675_7_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram30_run (by decide +kernel)

private def box29675_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram29_right.bind (run row29675Orientation.signs 28 0xb7a6ba40a940b895b485b09490a47184a874b754958194817680a47087407540b895b485b185758450848154b89195815481508140818720))).map Grid.toRows)
private def box29675_7_gram31_run0 : Option (Grid 12) := box29675_7_gram31_run0Rows.map Grid.ofRows
private theorem box29675_7_gram31_run0_eq : (box29675_7_gram29_right.bind (run row29675Orientation.signs 28 0xb7a6ba40a940b895b485b09490a47184a874b754958194817680a47087407540b895b485b185758450848154b89195815481508140818720)) = box29675_7_gram31_run0 := by decide +kernel

private theorem box29675_7_gram31_run : box29675_7_gram29_right.bind (run row29675Orientation.signs 28 0xb7a6ba40a940b895b485b09490a47184a874b754958194817680a47087407540b895b485b185758450848154b89195815481508140818720) = box29675_7_gram31_run0 :=
  box29675_7_gram31_run0_eq

private def box29675_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram31_run0 0 0 0 8 (93415957399881) false).map Grid.toRows)
private def box29675_7_gram31_left : Option (Grid 12) := box29675_7_gram31_leftRows.map Grid.ofRows
private theorem box29675_7_gram31_left_eq : splitChild? row29675Orientation.signs box29675_7_gram31_run0 0 0 0 8 (93415957399881) false = box29675_7_gram31_left := by decide +kernel

private def box29675_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_7_gram31_run0 0 0 0 8 (93415957399881) true).map Grid.toRows)
private def box29675_7_gram31_right : Option (Grid 12) := box29675_7_gram31_rightRows.map Grid.ofRows
private theorem box29675_7_gram31_right_eq : splitChild? row29675Orientation.signs box29675_7_gram31_run0 0 0 0 8 (93415957399881) true = box29675_7_gram31_right := by decide +kernel

private def box29675_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram31_left.bind (run row29675Orientation.signs 10 0xb075b09475849083b78150814081874087208310))).map Grid.toRows)
private def box29675_7_gram32_run0 : Option (Grid 12) := box29675_7_gram32_run0Rows.map Grid.ofRows
private theorem box29675_7_gram32_run0_eq : (box29675_7_gram31_left.bind (run row29675Orientation.signs 10 0xb075b09475849083b78150814081874087208310)) = box29675_7_gram32_run0 := by decide +kernel

private theorem box29675_7_gram32_run : box29675_7_gram31_left.bind (run row29675Orientation.signs 10 0xb075b09475849083b78150814081874087208310) = box29675_7_gram32_run0 :=
  box29675_7_gram32_run0_eq

def box29675_7_gram32 : Tree 12 := .close 10 0xb075b09475849083b78150814081874087208310
private theorem box29675_7_gram32_checked : box29675_7_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box29675_7_gram32_run (by decide +kernel)

private def box29675_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_7_gram31_right.bind (run row29675Orientation.signs 14 0xb075758487a0b750a8408740b094a8939083b7815081408187408310))).map Grid.toRows)
private def box29675_7_gram33_run0 : Option (Grid 12) := box29675_7_gram33_run0Rows.map Grid.ofRows
private theorem box29675_7_gram33_run0_eq : (box29675_7_gram31_right.bind (run row29675Orientation.signs 14 0xb075758487a0b750a8408740b094a8939083b7815081408187408310)) = box29675_7_gram33_run0 := by decide +kernel

private theorem box29675_7_gram33_run : box29675_7_gram31_right.bind (run row29675Orientation.signs 14 0xb075758487a0b750a8408740b094a8939083b7815081408187408310) = box29675_7_gram33_run0 :=
  box29675_7_gram33_run0_eq

def box29675_7_gram33 : Tree 12 := .close 14 0xb075758487a0b750a8408740b094a8939083b7815081408187408310
private theorem box29675_7_gram33_checked : box29675_7_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box29675_7_gram33_run (by decide +kernel)

def box29675_7_gram31 : Tree 12 := .split 28 0xb7a6ba40a940b895b485b09490a47184a874b754958194817680a47087407540b895b485b185758450848154b89195815481508140818720 0 8 (93415957399881) box29675_7_gram32 box29675_7_gram33
private theorem box29675_7_gram31_checked : box29675_7_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram31_run box29675_7_gram31_left_eq box29675_7_gram31_right_eq box29675_7_gram32_checked box29675_7_gram33_checked

def box29675_7_gram29 : Tree 12 := .split 13 0x7184815454818720815454818154548181545481954181545481 0 8 (71448823271718) box29675_7_gram30 box29675_7_gram31
private theorem box29675_7_gram29_checked : box29675_7_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box29675_7_gram29_run box29675_7_gram29_left_eq box29675_7_gram29_right_eq box29675_7_gram30_checked box29675_7_gram31_checked

def box29675_7_gram5 : Tree 12 := .split 1 0x6082 1 8 (-67545793703079) box29675_7_gram6 box29675_7_gram29
theorem box29675_7_gram5_checked : box29675_7_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box29675_7_gram5_run box29675_7_gram5_left_eq box29675_7_gram5_right_eq box29675_7_gram6_checked box29675_7_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
