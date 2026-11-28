module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29675Box15.Bounds

/-! # Gram checks for row 29675 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29675_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram2_left.bind (run row29675Orientation.signs 1 0x6082))).map Grid.toRows)
private def box29675_15_gram3_run0 : Option (Grid 12) := box29675_15_gram3_run0Rows.map Grid.ofRows
private theorem box29675_15_gram3_run0_eq : (box29675_15_gram2_left.bind (run row29675Orientation.signs 1 0x6082)) = box29675_15_gram3_run0 := by decide +kernel

private theorem box29675_15_gram3_run : box29675_15_gram2_left.bind (run row29675Orientation.signs 1 0x6082) = box29675_15_gram3_run0 :=
  box29675_15_gram3_run0_eq

private def box29675_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram3_run0 0 0 1 8 (-71345667117230) false).map Grid.toRows)
private def box29675_15_gram3_left : Option (Grid 12) := box29675_15_gram3_leftRows.map Grid.ofRows
private theorem box29675_15_gram3_left_eq : splitChild? row29675Orientation.signs box29675_15_gram3_run0 0 0 1 8 (-71345667117230) false = box29675_15_gram3_left := by decide +kernel

private def box29675_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram3_run0 0 0 1 8 (-71345667117230) true).map Grid.toRows)
private def box29675_15_gram3_right : Option (Grid 12) := box29675_15_gram3_rightRows.map Grid.ofRows
private theorem box29675_15_gram3_right_eq : splitChild? row29675Orientation.signs box29675_15_gram3_run0 0 0 1 8 (-71345667117230) true = box29675_15_gram3_right := by decide +kernel

private def box29675_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram3_left.bind (run row29675Orientation.signs 2 0xb185b891))).map Grid.toRows)
private def box29675_15_gram4_run0 : Option (Grid 12) := box29675_15_gram4_run0Rows.map Grid.ofRows
private theorem box29675_15_gram4_run0_eq : (box29675_15_gram3_left.bind (run row29675Orientation.signs 2 0xb185b891)) = box29675_15_gram4_run0 := by decide +kernel

private theorem box29675_15_gram4_run : box29675_15_gram3_left.bind (run row29675Orientation.signs 2 0xb185b891) = box29675_15_gram4_run0 :=
  box29675_15_gram4_run0_eq

private def box29675_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram4_run0 0 0 0 8 (74830063046596) false).map Grid.toRows)
private def box29675_15_gram4_left : Option (Grid 12) := box29675_15_gram4_leftRows.map Grid.ofRows
private theorem box29675_15_gram4_left_eq : splitChild? row29675Orientation.signs box29675_15_gram4_run0 0 0 0 8 (74830063046596) false = box29675_15_gram4_left := by decide +kernel

private def box29675_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram4_run0 0 0 0 8 (74830063046596) true).map Grid.toRows)
private def box29675_15_gram4_right : Option (Grid 12) := box29675_15_gram4_rightRows.map Grid.ofRows
private theorem box29675_15_gram4_right_eq : splitChild? row29675Orientation.signs box29675_15_gram4_run0 0 0 0 8 (74830063046596) true = box29675_15_gram4_right := by decide +kernel

private def box29675_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram4_left.bind (run row29675Orientation.signs 6 0x1063607276a0708260828740))).map Grid.toRows)
private def box29675_15_gram5_run0 : Option (Grid 12) := box29675_15_gram5_run0Rows.map Grid.ofRows
private theorem box29675_15_gram5_run0_eq : (box29675_15_gram4_left.bind (run row29675Orientation.signs 6 0x1063607276a0708260828740)) = box29675_15_gram5_run0 := by decide +kernel

private theorem box29675_15_gram5_run : box29675_15_gram4_left.bind (run row29675Orientation.signs 6 0x1063607276a0708260828740) = box29675_15_gram5_run0 :=
  box29675_15_gram5_run0_eq

def box29675_15_gram5 : Tree 12 := .close 6 0x1063607276a0708260828740
private theorem box29675_15_gram5_checked : box29675_15_gram5.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram5_run (by decide +kernel)

private theorem box29675_15_gram6_run : box29675_15_gram4_right.bind (run row29675Orientation.signs 0 0x0) = box29675_15_gram4_right :=
  run_from_zero row29675Orientation.signs 0 box29675_15_gram4_right

private def box29675_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram4_right 0 0 1 8 (-92080314699044) false).map Grid.toRows)
private def box29675_15_gram6_left : Option (Grid 12) := box29675_15_gram6_leftRows.map Grid.ofRows
private theorem box29675_15_gram6_left_eq : splitChild? row29675Orientation.signs box29675_15_gram4_right 0 0 1 8 (-92080314699044) false = box29675_15_gram6_left := by decide +kernel

private def box29675_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram4_right 0 0 1 8 (-92080314699044) true).map Grid.toRows)
private def box29675_15_gram6_right : Option (Grid 12) := box29675_15_gram6_rightRows.map Grid.ofRows
private theorem box29675_15_gram6_right_eq : splitChild? row29675Orientation.signs box29675_15_gram4_right 0 0 1 8 (-92080314699044) true = box29675_15_gram6_right := by decide +kernel

private def box29675_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram6_left.bind (run row29675Orientation.signs 12 0xb485b094b851b451b298b1856182b8915481438192819081))).map Grid.toRows)
private def box29675_15_gram7_run0 : Option (Grid 12) := box29675_15_gram7_run0Rows.map Grid.ofRows
private theorem box29675_15_gram7_run0_eq : (box29675_15_gram6_left.bind (run row29675Orientation.signs 12 0xb485b094b851b451b298b1856182b8915481438192819081)) = box29675_15_gram7_run0 := by decide +kernel

private theorem box29675_15_gram7_run : box29675_15_gram6_left.bind (run row29675Orientation.signs 12 0xb485b094b851b451b298b1856182b8915481438192819081) = box29675_15_gram7_run0 :=
  box29675_15_gram7_run0_eq

private def box29675_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram7_run0 0 0 0 8 (95368152781448) false).map Grid.toRows)
private def box29675_15_gram7_left : Option (Grid 12) := box29675_15_gram7_leftRows.map Grid.ofRows
private theorem box29675_15_gram7_left_eq : splitChild? row29675Orientation.signs box29675_15_gram7_run0 0 0 0 8 (95368152781448) false = box29675_15_gram7_left := by decide +kernel

private def box29675_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram7_run0 0 0 0 8 (95368152781448) true).map Grid.toRows)
private def box29675_15_gram7_right : Option (Grid 12) := box29675_15_gram7_rightRows.map Grid.ofRows
private theorem box29675_15_gram7_right_eq : splitChild? row29675Orientation.signs box29675_15_gram7_run0 0 0 0 8 (95368152781448) true = box29675_15_gram7_right := by decide +kernel

private def box29675_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram7_left.bind (run row29675Orientation.signs 8 0xb7a67680ba407184b082608287408720))).map Grid.toRows)
private def box29675_15_gram8_run0 : Option (Grid 12) := box29675_15_gram8_run0Rows.map Grid.ofRows
private theorem box29675_15_gram8_run0_eq : (box29675_15_gram7_left.bind (run row29675Orientation.signs 8 0xb7a67680ba407184b082608287408720)) = box29675_15_gram8_run0 := by decide +kernel

private theorem box29675_15_gram8_run : box29675_15_gram7_left.bind (run row29675Orientation.signs 8 0xb7a67680ba407184b082608287408720) = box29675_15_gram8_run0 :=
  box29675_15_gram8_run0_eq

private def box29675_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram8_run0 0 0 1 8 (-102447638489951) false).map Grid.toRows)
private def box29675_15_gram8_left : Option (Grid 12) := box29675_15_gram8_leftRows.map Grid.ofRows
private theorem box29675_15_gram8_left_eq : splitChild? row29675Orientation.signs box29675_15_gram8_run0 0 0 1 8 (-102447638489951) false = box29675_15_gram8_left := by decide +kernel

private def box29675_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram8_run0 0 0 1 8 (-102447638489951) true).map Grid.toRows)
private def box29675_15_gram8_right : Option (Grid 12) := box29675_15_gram8_rightRows.map Grid.ofRows
private theorem box29675_15_gram8_right_eq : splitChild? row29675Orientation.signs box29675_15_gram8_run0 0 0 1 8 (-102447638489951) true = box29675_15_gram8_right := by decide +kernel

private def box29675_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram8_left.bind (run row29675Orientation.signs 32 0x4280423043204310321043b942b721b740b7b7a6b4857062b35276b142b1b071b8514031b321b4704350ba40b740b29821b5b485b185b09471846093618396826182b082b891b781b48154814381928190815081b851638032808310))).map Grid.toRows)
private def box29675_15_gram9_run0 : Option (Grid 12) := box29675_15_gram9_run0Rows.map Grid.ofRows
private theorem box29675_15_gram9_run0_eq : (box29675_15_gram8_left.bind (run row29675Orientation.signs 32 0x4280423043204310321043b942b721b740b7b7a6b4857062b35276b142b1b071b8514031b321b4704350ba40b740b29821b5b485b185b09471846093618396826182b082b891b781b48154814381928190815081b851638032808310)) = box29675_15_gram9_run0 := by decide +kernel

private def box29675_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram9_run0.bind (run row29675Orientation.signs 14 0x4280423043204310321043b942b721b740b7b7a6b4857062b35276b1))).map Grid.toRows)
private def box29675_15_gram9_run32 : Option (Grid 12) := box29675_15_gram9_run32Rows.map Grid.ofRows
private theorem box29675_15_gram9_run32_eq : (box29675_15_gram9_run0.bind (run row29675Orientation.signs 14 0x4280423043204310321043b942b721b740b7b7a6b4857062b35276b1)) = box29675_15_gram9_run32 := by decide +kernel

private theorem box29675_15_gram9_run : box29675_15_gram8_left.bind (run row29675Orientation.signs 46 0x4280423043204310321043b942b721b740b7b7a6b4857062b35276b142b1b071b8514031b321b4704350ba40b740b29821b5b485b185b09471846093618396826182b082b891b781b48154814381928190815081b851638032808310) = box29675_15_gram9_run32 :=
  run_from_eq row29675Orientation.signs 32 14 0x4280423043204310321043b942b721b740b7b7a6b4857062b35276b142b1b071b8514031b321b4704350ba40b740b29821b5b485b185b09471846093618396826182b082b891b781b48154814381928190815081b851638032808310 box29675_15_gram9_run0_eq (box29675_15_gram9_run32_eq)

def box29675_15_gram9 : Tree 12 := .close 46 0x4280423043204310321043b942b721b740b7b7a6b4857062b35276b142b1b071b8514031b321b4704350ba40b740b29821b5b485b185b09471846093618396826182b082b891b781b48154814381928190815081b851638032808310
private theorem box29675_15_gram9_checked : box29675_15_gram9.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram9_run (by decide +kernel)

private def box29675_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram8_right.bind (run row29675Orientation.signs 6 0xba40b094b48554814381b851))).map Grid.toRows)
private def box29675_15_gram10_run0 : Option (Grid 12) := box29675_15_gram10_run0Rows.map Grid.ofRows
private theorem box29675_15_gram10_run0_eq : (box29675_15_gram8_right.bind (run row29675Orientation.signs 6 0xba40b094b48554814381b851)) = box29675_15_gram10_run0 := by decide +kernel

private theorem box29675_15_gram10_run : box29675_15_gram8_right.bind (run row29675Orientation.signs 6 0xba40b094b48554814381b851) = box29675_15_gram10_run0 :=
  box29675_15_gram10_run0_eq

private def box29675_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram10_run0 0 0 0 8 (85099107914022) false).map Grid.toRows)
private def box29675_15_gram10_left : Option (Grid 12) := box29675_15_gram10_leftRows.map Grid.ofRows
private theorem box29675_15_gram10_left_eq : splitChild? row29675Orientation.signs box29675_15_gram10_run0 0 0 0 8 (85099107914022) false = box29675_15_gram10_left := by decide +kernel

private def box29675_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram10_run0 0 0 0 8 (85099107914022) true).map Grid.toRows)
private def box29675_15_gram10_right : Option (Grid 12) := box29675_15_gram10_rightRows.map Grid.ofRows
private theorem box29675_15_gram10_right_eq : splitChild? row29675Orientation.signs box29675_15_gram10_run0 0 0 0 8 (85099107914022) true = box29675_15_gram10_right := by decide +kernel

private def box29675_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram10_left.bind (run row29675Orientation.signs 18 0xb762b75275815281b271218087402130b7a675847184b781408176803280874087208310))).map Grid.toRows)
private def box29675_15_gram11_run0 : Option (Grid 12) := box29675_15_gram11_run0Rows.map Grid.ofRows
private theorem box29675_15_gram11_run0_eq : (box29675_15_gram10_left.bind (run row29675Orientation.signs 18 0xb762b75275815281b271218087402130b7a675847184b781408176803280874087208310)) = box29675_15_gram11_run0 := by decide +kernel

private theorem box29675_15_gram11_run : box29675_15_gram10_left.bind (run row29675Orientation.signs 18 0xb762b75275815281b271218087402130b7a675847184b781408176803280874087208310) = box29675_15_gram11_run0 :=
  box29675_15_gram11_run0_eq

def box29675_15_gram11 : Tree 12 := .close 18 0xb762b75275815281b271218087402130b7a675847184b781408176803280874087208310
private theorem box29675_15_gram11_checked : box29675_15_gram11.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram11_run (by decide +kernel)

private def box29675_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram10_right.bind (run row29675Orientation.signs 28 0x428042b7b7a64081b27142314031b721768042808740b7a67162438140314350ba40b7402130b09471846183b78190815081328087208310))).map Grid.toRows)
private def box29675_15_gram12_run0 : Option (Grid 12) := box29675_15_gram12_run0Rows.map Grid.ofRows
private theorem box29675_15_gram12_run0_eq : (box29675_15_gram10_right.bind (run row29675Orientation.signs 28 0x428042b7b7a64081b27142314031b721768042808740b7a67162438140314350ba40b7402130b09471846183b78190815081328087208310)) = box29675_15_gram12_run0 := by decide +kernel

private theorem box29675_15_gram12_run : box29675_15_gram10_right.bind (run row29675Orientation.signs 28 0x428042b7b7a64081b27142314031b721768042808740b7a67162438140314350ba40b7402130b09471846183b78190815081328087208310) = box29675_15_gram12_run0 :=
  box29675_15_gram12_run0_eq

def box29675_15_gram12 : Tree 12 := .close 28 0x428042b7b7a64081b27142314031b721768042808740b7a67162438140314350ba40b7402130b09471846183b78190815081328087208310
private theorem box29675_15_gram12_checked : box29675_15_gram12.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram12_run (by decide +kernel)

def box29675_15_gram10 : Tree 12 := .split 6 0xba40b094b48554814381b851 0 8 (85099107914022) box29675_15_gram11 box29675_15_gram12
private theorem box29675_15_gram10_checked : box29675_15_gram10.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box29675_15_gram10_run box29675_15_gram10_left_eq box29675_15_gram10_right_eq box29675_15_gram11_checked box29675_15_gram12_checked

def box29675_15_gram8 : Tree 12 := .split 8 0xb7a67680ba407184b082608287408720 1 8 (-102447638489951) box29675_15_gram9 box29675_15_gram10
private theorem box29675_15_gram8_checked : box29675_15_gram8.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box29675_15_gram8_run box29675_15_gram8_left_eq box29675_15_gram8_right_eq box29675_15_gram9_checked box29675_15_gram10_checked

private def box29675_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram7_right.bind (run row29675Orientation.signs 14 0x5341b7a04350ba40b094718465836183218390815081328087408310))).map Grid.toRows)
private def box29675_15_gram13_run0 : Option (Grid 12) := box29675_15_gram13_run0Rows.map Grid.ofRows
private theorem box29675_15_gram13_run0_eq : (box29675_15_gram7_right.bind (run row29675Orientation.signs 14 0x5341b7a04350ba40b094718465836183218390815081328087408310)) = box29675_15_gram13_run0 := by decide +kernel

private theorem box29675_15_gram13_run : box29675_15_gram7_right.bind (run row29675Orientation.signs 14 0x5341b7a04350ba40b094718465836183218390815081328087408310) = box29675_15_gram13_run0 :=
  box29675_15_gram13_run0_eq

private def box29675_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram13_run0 0 0 1 8 (-102447638489951) false).map Grid.toRows)
private def box29675_15_gram13_left : Option (Grid 12) := box29675_15_gram13_leftRows.map Grid.ofRows
private theorem box29675_15_gram13_left_eq : splitChild? row29675Orientation.signs box29675_15_gram13_run0 0 0 1 8 (-102447638489951) false = box29675_15_gram13_left := by decide +kernel

private def box29675_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram13_run0 0 0 1 8 (-102447638489951) true).map Grid.toRows)
private def box29675_15_gram13_right : Option (Grid 12) := box29675_15_gram13_rightRows.map Grid.ofRows
private theorem box29675_15_gram13_right_eq : splitChild? row29675Orientation.signs box29675_15_gram13_run0 0 0 1 8 (-102447638489951) true = box29675_15_gram13_right := by decide +kernel

private def box29675_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram13_left.bind (run row29675Orientation.signs 32 0x70545083754375b27382b7625481438150814081b271534180314031b72187217350b740754081308310b7a6b185b0947584718452832183b891b781768154815381438190815081308180318721328061808310))).map Grid.toRows)
private def box29675_15_gram14_run0 : Option (Grid 12) := box29675_15_gram14_run0Rows.map Grid.ofRows
private theorem box29675_15_gram14_run0_eq : (box29675_15_gram13_left.bind (run row29675Orientation.signs 32 0x70545083754375b27382b7625481438150814081b271534180314031b72187217350b740754081308310b7a6b185b0947584718452832183b891b781768154815381438190815081308180318721328061808310)) = box29675_15_gram14_run0 := by decide +kernel

private def box29675_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram14_run0.bind (run row29675Orientation.signs 10 0x70545083754375b27382b7625481438150814081))).map Grid.toRows)
private def box29675_15_gram14_run32 : Option (Grid 12) := box29675_15_gram14_run32Rows.map Grid.ofRows
private theorem box29675_15_gram14_run32_eq : (box29675_15_gram14_run0.bind (run row29675Orientation.signs 10 0x70545083754375b27382b7625481438150814081)) = box29675_15_gram14_run32 := by decide +kernel

private theorem box29675_15_gram14_run : box29675_15_gram13_left.bind (run row29675Orientation.signs 42 0x70545083754375b27382b7625481438150814081b271534180314031b72187217350b740754081308310b7a6b185b0947584718452832183b891b781768154815381438190815081308180318721328061808310) = box29675_15_gram14_run32 :=
  run_from_eq row29675Orientation.signs 32 10 0x70545083754375b27382b7625481438150814081b271534180314031b72187217350b740754081308310b7a6b185b0947584718452832183b891b781768154815381438190815081308180318721328061808310 box29675_15_gram14_run0_eq (box29675_15_gram14_run32_eq)

def box29675_15_gram14 : Tree 12 := .close 42 0x70545083754375b27382b7625481438150814081b271534180314031b72187217350b740754081308310b7a6b185b0947584718452832183b891b781768154815381438190815081308180318721328061808310
private theorem box29675_15_gram14_checked : box29675_15_gram14.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram14_run (by decide +kernel)

private def box29675_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram13_right.bind (run row29675Orientation.signs 32 0x8320321021b6b275b175758471846184867287426450b7408740654042b764a7b7a6425360b2768153414031a4b042b0a4704350b740874071b4b074b470b7a6768140314350ba40b7408740b09440314350b485b781548143815081b851))).map Grid.toRows)
private def box29675_15_gram15_run0 : Option (Grid 12) := box29675_15_gram15_run0Rows.map Grid.ofRows
private theorem box29675_15_gram15_run0_eq : (box29675_15_gram13_right.bind (run row29675Orientation.signs 32 0x8320321021b6b275b175758471846184867287426450b7408740654042b764a7b7a6425360b2768153414031a4b042b0a4704350b740874071b4b074b470b7a6768140314350ba40b7408740b09440314350b485b781548143815081b851)) = box29675_15_gram15_run0 := by decide +kernel

private def box29675_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram15_run0.bind (run row29675Orientation.signs 15 0x8320321021b6b275b175758471846184867287426450b7408740654042b7))).map Grid.toRows)
private def box29675_15_gram15_run32 : Option (Grid 12) := box29675_15_gram15_run32Rows.map Grid.ofRows
private theorem box29675_15_gram15_run32_eq : (box29675_15_gram15_run0.bind (run row29675Orientation.signs 15 0x8320321021b6b275b175758471846184867287426450b7408740654042b7)) = box29675_15_gram15_run32 := by decide +kernel

private theorem box29675_15_gram15_run : box29675_15_gram13_right.bind (run row29675Orientation.signs 47 0x8320321021b6b275b175758471846184867287426450b7408740654042b764a7b7a6425360b2768153414031a4b042b0a4704350b740874071b4b074b470b7a6768140314350ba40b7408740b09440314350b485b781548143815081b851) = box29675_15_gram15_run32 :=
  run_from_eq row29675Orientation.signs 32 15 0x8320321021b6b275b175758471846184867287426450b7408740654042b764a7b7a6425360b2768153414031a4b042b0a4704350b740874071b4b074b470b7a6768140314350ba40b7408740b09440314350b485b781548143815081b851 box29675_15_gram15_run0_eq (box29675_15_gram15_run32_eq)

def box29675_15_gram15 : Tree 12 := .close 47 0x8320321021b6b275b175758471846184867287426450b7408740654042b764a7b7a6425360b2768153414031a4b042b0a4704350b740874071b4b074b470b7a6768140314350ba40b7408740b09440314350b485b781548143815081b851
private theorem box29675_15_gram15_checked : box29675_15_gram15.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram15_run (by decide +kernel)

def box29675_15_gram13 : Tree 12 := .split 14 0x5341b7a04350ba40b094718465836183218390815081328087408310 1 8 (-102447638489951) box29675_15_gram14 box29675_15_gram15
private theorem box29675_15_gram13_checked : box29675_15_gram13.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box29675_15_gram13_run box29675_15_gram13_left_eq box29675_15_gram13_right_eq box29675_15_gram14_checked box29675_15_gram15_checked

def box29675_15_gram7 : Tree 12 := .split 12 0xb485b094b851b451b298b1856182b8915481438192819081 0 8 (95368152781448) box29675_15_gram8 box29675_15_gram13
private theorem box29675_15_gram7_checked : box29675_15_gram7.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box29675_15_gram7_run box29675_15_gram7_left_eq box29675_15_gram7_right_eq box29675_15_gram8_checked box29675_15_gram13_checked

private theorem box29675_15_gram16_run : box29675_15_gram6_right.bind (run row29675Orientation.signs 0 0x0) = box29675_15_gram6_right :=
  run_from_zero row29675Orientation.signs 0 box29675_15_gram6_right

private def box29675_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram6_right 0 0 0 8 (95368152781448) false).map Grid.toRows)
private def box29675_15_gram16_left : Option (Grid 12) := box29675_15_gram16_leftRows.map Grid.ofRows
private theorem box29675_15_gram16_left_eq : splitChild? row29675Orientation.signs box29675_15_gram6_right 0 0 0 8 (95368152781448) false = box29675_15_gram16_left := by decide +kernel

private def box29675_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram6_right 0 0 0 8 (95368152781448) true).map Grid.toRows)
private def box29675_15_gram16_right : Option (Grid 12) := box29675_15_gram16_rightRows.map Grid.ofRows
private theorem box29675_15_gram16_right_eq : splitChild? row29675Orientation.signs box29675_15_gram6_right 0 0 0 8 (95368152781448) true = box29675_15_gram16_right := by decide +kernel

private def box29675_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram16_left.bind (run row29675Orientation.signs 7 0x2130321021306082328087208310))).map Grid.toRows)
private def box29675_15_gram17_run0 : Option (Grid 12) := box29675_15_gram17_run0Rows.map Grid.ofRows
private theorem box29675_15_gram17_run0_eq : (box29675_15_gram16_left.bind (run row29675Orientation.signs 7 0x2130321021306082328087208310)) = box29675_15_gram17_run0 := by decide +kernel

private theorem box29675_15_gram17_run : box29675_15_gram16_left.bind (run row29675Orientation.signs 7 0x2130321021306082328087208310) = box29675_15_gram17_run0 :=
  box29675_15_gram17_run0_eq

private def box29675_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram17_run0 0 0 1 8 (-81712990908137) false).map Grid.toRows)
private def box29675_15_gram17_left : Option (Grid 12) := box29675_15_gram17_leftRows.map Grid.ofRows
private theorem box29675_15_gram17_left_eq : splitChild? row29675Orientation.signs box29675_15_gram17_run0 0 0 1 8 (-81712990908137) false = box29675_15_gram17_left := by decide +kernel

private def box29675_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram17_run0 0 0 1 8 (-81712990908137) true).map Grid.toRows)
private def box29675_15_gram17_right : Option (Grid 12) := box29675_15_gram17_rightRows.map Grid.ofRows
private theorem box29675_15_gram17_right_eq : splitChild? row29675Orientation.signs box29675_15_gram17_run0 0 0 1 8 (-81712990908137) true = box29675_15_gram17_right := by decide +kernel

private def box29675_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram17_left.bind (run row29675Orientation.signs 32 0xb275758475b2b752b271b261b72187408720b7a6b1757584718470627621ba40b7408740872060a7b7a6b094718471627062b781b26176217680a470ba40872060a76187b485b094b78270826152b0526132b851a47087403210b485b18571845084b8915481528190814081b8512180))).map Grid.toRows)
private def box29675_15_gram18_run0 : Option (Grid 12) := box29675_15_gram18_run0Rows.map Grid.ofRows
private theorem box29675_15_gram18_run0_eq : (box29675_15_gram17_left.bind (run row29675Orientation.signs 32 0xb275758475b2b752b271b261b72187408720b7a6b1757584718470627621ba40b7408740872060a7b7a6b094718471627062b781b26176217680a470ba40872060a76187b485b094b78270826152b0526132b851a47087403210b485b18571845084b8915481528190814081b8512180)) = box29675_15_gram18_run0 := by decide +kernel

private def box29675_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram18_run0.bind (run row29675Orientation.signs 24 0xb275758475b2b752b271b261b72187408720b7a6b1757584718470627621ba40b7408740872060a7b7a6b09471847162))).map Grid.toRows)
private def box29675_15_gram18_run32 : Option (Grid 12) := box29675_15_gram18_run32Rows.map Grid.ofRows
private theorem box29675_15_gram18_run32_eq : (box29675_15_gram18_run0.bind (run row29675Orientation.signs 24 0xb275758475b2b752b271b261b72187408720b7a6b1757584718470627621ba40b7408740872060a7b7a6b09471847162)) = box29675_15_gram18_run32 := by decide +kernel

private theorem box29675_15_gram18_run : box29675_15_gram17_left.bind (run row29675Orientation.signs 56 0xb275758475b2b752b271b261b72187408720b7a6b1757584718470627621ba40b7408740872060a7b7a6b094718471627062b781b26176217680a470ba40872060a76187b485b094b78270826152b0526132b851a47087403210b485b18571845084b8915481528190814081b8512180) = box29675_15_gram18_run32 :=
  run_from_eq row29675Orientation.signs 32 24 0xb275758475b2b752b271b261b72187408720b7a6b1757584718470627621ba40b7408740872060a7b7a6b094718471627062b781b26176217680a470ba40872060a76187b485b094b78270826152b0526132b851a47087403210b485b18571845084b8915481528190814081b8512180 box29675_15_gram18_run0_eq (box29675_15_gram18_run32_eq)

def box29675_15_gram18 : Tree 12 := .close 56 0xb275758475b2b752b271b261b72187408720b7a6b1757584718470627621ba40b7408740872060a7b7a6b094718471627062b781b26176217680a470ba40872060a76187b485b094b78270826152b0526132b851a47087403210b485b18571845084b8915481528190814081b8512180
private theorem box29675_15_gram18_checked : box29675_15_gram18.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram18_run (by decide +kernel)

private def box29675_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram17_right.bind (run row29675Orientation.signs 10 0x10636072768060a7708260828672768087404081))).map Grid.toRows)
private def box29675_15_gram19_run0 : Option (Grid 12) := box29675_15_gram19_run0Rows.map Grid.ofRows
private theorem box29675_15_gram19_run0_eq : (box29675_15_gram17_right.bind (run row29675Orientation.signs 10 0x10636072768060a7708260828672768087404081)) = box29675_15_gram19_run0 := by decide +kernel

private theorem box29675_15_gram19_run : box29675_15_gram17_right.bind (run row29675Orientation.signs 10 0x10636072768060a7708260828672768087404081) = box29675_15_gram19_run0 :=
  box29675_15_gram19_run0_eq

def box29675_15_gram19 : Tree 12 := .close 10 0x10636072768060a7708260828672768087404081
private theorem box29675_15_gram19_checked : box29675_15_gram19.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram19_run (by decide +kernel)

def box29675_15_gram17 : Tree 12 := .split 7 0x2130321021306082328087208310 1 8 (-81712990908137) box29675_15_gram18 box29675_15_gram19
private theorem box29675_15_gram17_checked : box29675_15_gram17.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box29675_15_gram17_run box29675_15_gram17_left_eq box29675_15_gram17_right_eq box29675_15_gram18_checked box29675_15_gram19_checked

private def box29675_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram16_right.bind (run row29675Orientation.signs 1 0x9081))).map Grid.toRows)
private def box29675_15_gram20_run0 : Option (Grid 12) := box29675_15_gram20_run0Rows.map Grid.ofRows
private theorem box29675_15_gram20_run0_eq : (box29675_15_gram16_right.bind (run row29675Orientation.signs 1 0x9081)) = box29675_15_gram20_run0 := by decide +kernel

private theorem box29675_15_gram20_run : box29675_15_gram16_right.bind (run row29675Orientation.signs 1 0x9081) = box29675_15_gram20_run0 :=
  box29675_15_gram20_run0_eq

private def box29675_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram20_run0 0 0 1 8 (-81712990908137) false).map Grid.toRows)
private def box29675_15_gram20_left : Option (Grid 12) := box29675_15_gram20_leftRows.map Grid.ofRows
private theorem box29675_15_gram20_left_eq : splitChild? row29675Orientation.signs box29675_15_gram20_run0 0 0 1 8 (-81712990908137) false = box29675_15_gram20_left := by decide +kernel

private def box29675_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram20_run0 0 0 1 8 (-81712990908137) true).map Grid.toRows)
private def box29675_15_gram20_right : Option (Grid 12) := box29675_15_gram20_rightRows.map Grid.ofRows
private theorem box29675_15_gram20_right_eq : splitChild? row29675Orientation.signs box29675_15_gram20_run0 0 0 1 8 (-81712990908137) true = box29675_15_gram20_right := by decide +kernel

private def box29675_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram20_left.bind (run row29675Orientation.signs 10 0x4350b4859681b851b1856182b891548190815081))).map Grid.toRows)
private def box29675_15_gram21_run0 : Option (Grid 12) := box29675_15_gram21_run0Rows.map Grid.ofRows
private theorem box29675_15_gram21_run0_eq : (box29675_15_gram20_left.bind (run row29675Orientation.signs 10 0x4350b4859681b851b1856182b891548190815081)) = box29675_15_gram21_run0 := by decide +kernel

private theorem box29675_15_gram21_run : box29675_15_gram20_left.bind (run row29675Orientation.signs 10 0x4350b4859681b851b1856182b891548190815081) = box29675_15_gram21_run0 :=
  box29675_15_gram21_run0_eq

private def box29675_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram21_run0 0 0 0 8 (105637197648874) false).map Grid.toRows)
private def box29675_15_gram21_left : Option (Grid 12) := box29675_15_gram21_leftRows.map Grid.ofRows
private theorem box29675_15_gram21_left_eq : splitChild? row29675Orientation.signs box29675_15_gram21_run0 0 0 0 8 (105637197648874) false = box29675_15_gram21_left := by decide +kernel

private def box29675_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram21_run0 0 0 0 8 (105637197648874) true).map Grid.toRows)
private def box29675_15_gram21_right : Option (Grid 12) := box29675_15_gram21_rightRows.map Grid.ofRows
private theorem box29675_15_gram21_right_eq : splitChild? row29675Orientation.signs box29675_15_gram21_run0 0 0 0 8 (105637197648874) true = box29675_15_gram21_right := by decide +kernel

private def box29675_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram21_left.bind (run row29675Orientation.signs 9 0x7680a4708740403175846082438187408310))).map Grid.toRows)
private def box29675_15_gram22_run0 : Option (Grid 12) := box29675_15_gram22_run0Rows.map Grid.ofRows
private theorem box29675_15_gram22_run0_eq : (box29675_15_gram21_left.bind (run row29675Orientation.signs 9 0x7680a4708740403175846082438187408310)) = box29675_15_gram22_run0 := by decide +kernel

private theorem box29675_15_gram22_run : box29675_15_gram21_left.bind (run row29675Orientation.signs 9 0x7680a4708740403175846082438187408310) = box29675_15_gram22_run0 :=
  box29675_15_gram22_run0_eq

private def box29675_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram22_run0 0 0 1 8 (-86896652803591) false).map Grid.toRows)
private def box29675_15_gram22_left : Option (Grid 12) := box29675_15_gram22_leftRows.map Grid.ofRows
private theorem box29675_15_gram22_left_eq : splitChild? row29675Orientation.signs box29675_15_gram22_run0 0 0 1 8 (-86896652803591) false = box29675_15_gram22_left := by decide +kernel

private def box29675_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram22_run0 0 0 1 8 (-86896652803591) true).map Grid.toRows)
private def box29675_15_gram22_right : Option (Grid 12) := box29675_15_gram22_rightRows.map Grid.ofRows
private theorem box29675_15_gram22_right_eq : splitChild? row29675Orientation.signs box29675_15_gram22_run0 0 0 1 8 (-86896652803591) true = box29675_15_gram22_right := by decide +kernel

private def box29675_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram22_left.bind (run row29675Orientation.signs 32 0x42b7b485b275b26175b042b0b870b470b740b7a6b07575846184218470826472b052643276804280ba40b7408740b7a6b0945084b78140814031ba40b485b0947184b75461834253948154815381438190815081b85132808310))).map Grid.toRows)
private def box29675_15_gram23_run0 : Option (Grid 12) := box29675_15_gram23_run0Rows.map Grid.ofRows
private theorem box29675_15_gram23_run0_eq : (box29675_15_gram22_left.bind (run row29675Orientation.signs 32 0x42b7b485b275b26175b042b0b870b470b740b7a6b07575846184218470826472b052643276804280ba40b7408740b7a6b0945084b78140814031ba40b485b0947184b75461834253948154815381438190815081b85132808310)) = box29675_15_gram23_run0 := by decide +kernel

private def box29675_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram23_run0.bind (run row29675Orientation.signs 13 0x42b7b485b275b26175b042b0b870b470b740b7a6b07575846184))).map Grid.toRows)
private def box29675_15_gram23_run32 : Option (Grid 12) := box29675_15_gram23_run32Rows.map Grid.ofRows
private theorem box29675_15_gram23_run32_eq : (box29675_15_gram23_run0.bind (run row29675Orientation.signs 13 0x42b7b485b275b26175b042b0b870b470b740b7a6b07575846184)) = box29675_15_gram23_run32 := by decide +kernel

private theorem box29675_15_gram23_run : box29675_15_gram22_left.bind (run row29675Orientation.signs 45 0x42b7b485b275b26175b042b0b870b470b740b7a6b07575846184218470826472b052643276804280ba40b7408740b7a6b0945084b78140814031ba40b485b0947184b75461834253948154815381438190815081b85132808310) = box29675_15_gram23_run32 :=
  run_from_eq row29675Orientation.signs 32 13 0x42b7b485b275b26175b042b0b870b470b740b7a6b07575846184218470826472b052643276804280ba40b7408740b7a6b0945084b78140814031ba40b485b0947184b75461834253948154815381438190815081b85132808310 box29675_15_gram23_run0_eq (box29675_15_gram23_run32_eq)

def box29675_15_gram23 : Tree 12 := .close 45 0x42b7b485b275b26175b042b0b870b470b740b7a6b07575846184218470826472b052643276804280ba40b7408740b7a6b0945084b78140814031ba40b485b0947184b75461834253948154815381438190815081b85132808310
private theorem box29675_15_gram23_checked : box29675_15_gram23.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram23_run (by decide +kernel)

private def box29675_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram22_right.bind (run row29675Orientation.signs 32 0xb0757584507475b2b0727062b752b2616031b7408740b7a675846184608470826472b05264326132b78152814281508176802180ba40874071402130b485b0945084b754425360329481548143814081b85132808310))).map Grid.toRows)
private def box29675_15_gram24_run0 : Option (Grid 12) := box29675_15_gram24_run0Rows.map Grid.ofRows
private theorem box29675_15_gram24_run0_eq : (box29675_15_gram22_right.bind (run row29675Orientation.signs 32 0xb0757584507475b2b0727062b752b2616031b7408740b7a675846184608470826472b05264326132b78152814281508176802180ba40874071402130b485b0945084b754425360329481548143814081b85132808310)) = box29675_15_gram24_run0 := by decide +kernel

private def box29675_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram24_run0.bind (run row29675Orientation.signs 11 0xb0757584507475b2b0727062b752b2616031b7408740))).map Grid.toRows)
private def box29675_15_gram24_run32 : Option (Grid 12) := box29675_15_gram24_run32Rows.map Grid.ofRows
private theorem box29675_15_gram24_run32_eq : (box29675_15_gram24_run0.bind (run row29675Orientation.signs 11 0xb0757584507475b2b0727062b752b2616031b7408740)) = box29675_15_gram24_run32 := by decide +kernel

private theorem box29675_15_gram24_run : box29675_15_gram22_right.bind (run row29675Orientation.signs 43 0xb0757584507475b2b0727062b752b2616031b7408740b7a675846184608470826472b05264326132b78152814281508176802180ba40874071402130b485b0945084b754425360329481548143814081b85132808310) = box29675_15_gram24_run32 :=
  run_from_eq row29675Orientation.signs 32 11 0xb0757584507475b2b0727062b752b2616031b7408740b7a675846184608470826472b05264326132b78152814281508176802180ba40874071402130b485b0945084b754425360329481548143814081b85132808310 box29675_15_gram24_run0_eq (box29675_15_gram24_run32_eq)

def box29675_15_gram24 : Tree 12 := .close 43 0xb0757584507475b2b0727062b752b2616031b7408740b7a675846184608470826472b05264326132b78152814281508176802180ba40874071402130b485b0945084b754425360329481548143814081b85132808310
private theorem box29675_15_gram24_checked : box29675_15_gram24.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram24_run (by decide +kernel)

def box29675_15_gram22 : Tree 12 := .split 9 0x7680a4708740403175846082438187408310 1 8 (-86896652803591) box29675_15_gram23 box29675_15_gram24
private theorem box29675_15_gram22_checked : box29675_15_gram22.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box29675_15_gram22_run box29675_15_gram22_left_eq box29675_15_gram22_right_eq box29675_15_gram23_checked box29675_15_gram24_checked

private def box29675_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram21_right.bind (run row29675Orientation.signs 22 0xb740b7a6b750ba407584b781b7a07680a470ba408740b0944031718460934381908150816380328087408310))).map Grid.toRows)
private def box29675_15_gram25_run0 : Option (Grid 12) := box29675_15_gram25_run0Rows.map Grid.ofRows
private theorem box29675_15_gram25_run0_eq : (box29675_15_gram21_right.bind (run row29675Orientation.signs 22 0xb740b7a6b750ba407584b781b7a07680a470ba408740b0944031718460934381908150816380328087408310)) = box29675_15_gram25_run0 := by decide +kernel

private theorem box29675_15_gram25_run : box29675_15_gram21_right.bind (run row29675Orientation.signs 22 0xb740b7a6b750ba407584b781b7a07680a470ba408740b0944031718460934381908150816380328087408310) = box29675_15_gram25_run0 :=
  box29675_15_gram25_run0_eq

private def box29675_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram25_run0 0 0 1 8 (-86896652803591) false).map Grid.toRows)
private def box29675_15_gram25_left : Option (Grid 12) := box29675_15_gram25_leftRows.map Grid.ofRows
private theorem box29675_15_gram25_left_eq : splitChild? row29675Orientation.signs box29675_15_gram25_run0 0 0 1 8 (-86896652803591) false = box29675_15_gram25_left := by decide +kernel

private def box29675_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram25_run0 0 0 1 8 (-86896652803591) true).map Grid.toRows)
private def box29675_15_gram25_right : Option (Grid 12) := box29675_15_gram25_rightRows.map Grid.ofRows
private theorem box29675_15_gram25_right_eq : splitChild? row29675Orientation.signs box29675_15_gram25_run0 0 0 1 8 (-86896652803591) true = box29675_15_gram25_right := by decide +kernel

private def box29675_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram25_left.bind (run row29675Orientation.signs 28 0x42b7b7a642b076804280b470b250b7408740b48560b2b851504142314031b298b185b075b0947584b8915481438192819081508121808310))).map Grid.toRows)
private def box29675_15_gram26_run0 : Option (Grid 12) := box29675_15_gram26_run0Rows.map Grid.ofRows
private theorem box29675_15_gram26_run0_eq : (box29675_15_gram25_left.bind (run row29675Orientation.signs 28 0x42b7b7a642b076804280b470b250b7408740b48560b2b851504142314031b298b185b075b0947584b8915481438192819081508121808310)) = box29675_15_gram26_run0 := by decide +kernel

private theorem box29675_15_gram26_run : box29675_15_gram25_left.bind (run row29675Orientation.signs 28 0x42b7b7a642b076804280b470b250b7408740b48560b2b851504142314031b298b185b075b0947584b8915481438192819081508121808310) = box29675_15_gram26_run0 :=
  box29675_15_gram26_run0_eq

def box29675_15_gram26 : Tree 12 := .close 28 0x42b7b7a642b076804280b470b250b7408740b48560b2b851504142314031b298b185b075b0947584b8915481438192819081508121808310
private theorem box29675_15_gram26_checked : box29675_15_gram26.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram26_run (by decide +kernel)

private def box29675_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram25_right.bind (run row29675Orientation.signs 32 0x824042b7b7a6b48542b07680b870b470b250b7408740b7a6b0757584706276808740b7a6608286727062768060b2b250b075b740b7a67680609396b475846472643276804280b4708740b094425353414031b485548143815081b851))).map Grid.toRows)
private def box29675_15_gram27_run0 : Option (Grid 12) := box29675_15_gram27_run0Rows.map Grid.ofRows
private theorem box29675_15_gram27_run0_eq : (box29675_15_gram25_right.bind (run row29675Orientation.signs 32 0x824042b7b7a6b48542b07680b870b470b250b7408740b7a6b0757584706276808740b7a6608286727062768060b2b250b075b740b7a67680609396b475846472643276804280b4708740b094425353414031b485548143815081b851)) = box29675_15_gram27_run0 := by decide +kernel

private def box29675_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram27_run0.bind (run row29675Orientation.signs 14 0x824042b7b7a6b48542b07680b870b470b250b7408740b7a6b0757584))).map Grid.toRows)
private def box29675_15_gram27_run32 : Option (Grid 12) := box29675_15_gram27_run32Rows.map Grid.ofRows
private theorem box29675_15_gram27_run32_eq : (box29675_15_gram27_run0.bind (run row29675Orientation.signs 14 0x824042b7b7a6b48542b07680b870b470b250b7408740b7a6b0757584)) = box29675_15_gram27_run32 := by decide +kernel

private theorem box29675_15_gram27_run : box29675_15_gram25_right.bind (run row29675Orientation.signs 46 0x824042b7b7a6b48542b07680b870b470b250b7408740b7a6b0757584706276808740b7a6608286727062768060b2b250b075b740b7a67680609396b475846472643276804280b4708740b094425353414031b485548143815081b851) = box29675_15_gram27_run32 :=
  run_from_eq row29675Orientation.signs 32 14 0x824042b7b7a6b48542b07680b870b470b250b7408740b7a6b0757584706276808740b7a6608286727062768060b2b250b075b740b7a67680609396b475846472643276804280b4708740b094425353414031b485548143815081b851 box29675_15_gram27_run0_eq (box29675_15_gram27_run32_eq)

def box29675_15_gram27 : Tree 12 := .close 46 0x824042b7b7a6b48542b07680b870b470b250b7408740b7a6b0757584706276808740b7a6608286727062768060b2b250b075b740b7a67680609396b475846472643276804280b4708740b094425353414031b485548143815081b851
private theorem box29675_15_gram27_checked : box29675_15_gram27.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram27_run (by decide +kernel)

def box29675_15_gram25 : Tree 12 := .split 22 0xb740b7a6b750ba407584b781b7a07680a470ba408740b0944031718460934381908150816380328087408310 1 8 (-86896652803591) box29675_15_gram26 box29675_15_gram27
private theorem box29675_15_gram25_checked : box29675_15_gram25.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box29675_15_gram25_run box29675_15_gram25_left_eq box29675_15_gram25_right_eq box29675_15_gram26_checked box29675_15_gram27_checked

def box29675_15_gram21 : Tree 12 := .split 10 0x4350b4859681b851b1856182b891548190815081 0 8 (105637197648874) box29675_15_gram22 box29675_15_gram25
private theorem box29675_15_gram21_checked : box29675_15_gram21.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box29675_15_gram21_run box29675_15_gram21_left_eq box29675_15_gram21_right_eq box29675_15_gram22_checked box29675_15_gram25_checked

private def box29675_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram20_right.bind (run row29675Orientation.signs 3 0xb48554815081))).map Grid.toRows)
private def box29675_15_gram28_run0 : Option (Grid 12) := box29675_15_gram28_run0Rows.map Grid.ofRows
private theorem box29675_15_gram28_run0_eq : (box29675_15_gram20_right.bind (run row29675Orientation.signs 3 0xb48554815081)) = box29675_15_gram28_run0 := by decide +kernel

private theorem box29675_15_gram28_run : box29675_15_gram20_right.bind (run row29675Orientation.signs 3 0xb48554815081) = box29675_15_gram28_run0 :=
  box29675_15_gram28_run0_eq

private def box29675_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram28_run0 0 0 0 8 (105637197648874) false).map Grid.toRows)
private def box29675_15_gram28_left : Option (Grid 12) := box29675_15_gram28_leftRows.map Grid.ofRows
private theorem box29675_15_gram28_left_eq : splitChild? row29675Orientation.signs box29675_15_gram28_run0 0 0 0 8 (105637197648874) false = box29675_15_gram28_left := by decide +kernel

private def box29675_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram28_run0 0 0 0 8 (105637197648874) true).map Grid.toRows)
private def box29675_15_gram28_right : Option (Grid 12) := box29675_15_gram28_rightRows.map Grid.ofRows
private theorem box29675_15_gram28_right_eq : splitChild? row29675Orientation.signs box29675_15_gram28_run0 0 0 0 8 (105637197648874) true = box29675_15_gram28_right := by decide +kernel

private def box29675_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram28_left.bind (run row29675Orientation.signs 32 0xb27575b2b752b26175b0b7a6b175b07575847184618464818721b750ba40b7a6b0947162615276806480ba40874060a7b48575846084708265726472b05264326132528142815081b82176802180a4704350874075402130b09475845084425343814081328087408310))).map Grid.toRows)
private def box29675_15_gram29_run0 : Option (Grid 12) := box29675_15_gram29_run0Rows.map Grid.ofRows
private theorem box29675_15_gram29_run0_eq : (box29675_15_gram28_left.bind (run row29675Orientation.signs 32 0xb27575b2b752b26175b0b7a6b175b07575847184618464818721b750ba40b7a6b0947162615276806480ba40874060a7b48575846084708265726472b05264326132528142815081b82176802180a4704350874075402130b09475845084425343814081328087408310)) = box29675_15_gram29_run0 := by decide +kernel

private def box29675_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram29_run0.bind (run row29675Orientation.signs 21 0xb27575b2b752b26175b0b7a6b175b07575847184618464818721b750ba40b7a6b0947162615276806480))).map Grid.toRows)
private def box29675_15_gram29_run32 : Option (Grid 12) := box29675_15_gram29_run32Rows.map Grid.ofRows
private theorem box29675_15_gram29_run32_eq : (box29675_15_gram29_run0.bind (run row29675Orientation.signs 21 0xb27575b2b752b26175b0b7a6b175b07575847184618464818721b750ba40b7a6b0947162615276806480)) = box29675_15_gram29_run32 := by decide +kernel

private theorem box29675_15_gram29_run : box29675_15_gram28_left.bind (run row29675Orientation.signs 53 0xb27575b2b752b26175b0b7a6b175b07575847184618464818721b750ba40b7a6b0947162615276806480ba40874060a7b48575846084708265726472b05264326132528142815081b82176802180a4704350874075402130b09475845084425343814081328087408310) = box29675_15_gram29_run32 :=
  run_from_eq row29675Orientation.signs 32 21 0xb27575b2b752b26175b0b7a6b175b07575847184618464818721b750ba40b7a6b0947162615276806480ba40874060a7b48575846084708265726472b05264326132528142815081b82176802180a4704350874075402130b09475845084425343814081328087408310 box29675_15_gram29_run0_eq (box29675_15_gram29_run32_eq)

def box29675_15_gram29 : Tree 12 := .close 53 0xb27575b2b752b26175b0b7a6b175b07575847184618464818721b750ba40b7a6b0947162615276806480ba40874060a7b48575846084708265726472b05264326132528142815081b82176802180a4704350874075402130b09475845084425343814081328087408310
private theorem box29675_15_gram29_checked : box29675_15_gram29.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram29_run (by decide +kernel)

private def box29675_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram28_right.bind (run row29675Orientation.signs 11 0xa4704031435053414350758443819081508187408310))).map Grid.toRows)
private def box29675_15_gram30_run0 : Option (Grid 12) := box29675_15_gram30_run0Rows.map Grid.ofRows
private theorem box29675_15_gram30_run0_eq : (box29675_15_gram28_right.bind (run row29675Orientation.signs 11 0xa4704031435053414350758443819081508187408310)) = box29675_15_gram30_run0 := by decide +kernel

private theorem box29675_15_gram30_run : box29675_15_gram28_right.bind (run row29675Orientation.signs 11 0xa4704031435053414350758443819081508187408310) = box29675_15_gram30_run0 :=
  box29675_15_gram30_run0_eq

private def box29675_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram30_run0 0 0 1 8 (-76529329012684) false).map Grid.toRows)
private def box29675_15_gram30_left : Option (Grid 12) := box29675_15_gram30_leftRows.map Grid.ofRows
private theorem box29675_15_gram30_left_eq : splitChild? row29675Orientation.signs box29675_15_gram30_run0 0 0 1 8 (-76529329012684) false = box29675_15_gram30_left := by decide +kernel

private def box29675_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram30_run0 0 0 1 8 (-76529329012684) true).map Grid.toRows)
private def box29675_15_gram30_right : Option (Grid 12) := box29675_15_gram30_rightRows.map Grid.ofRows
private theorem box29675_15_gram30_right_eq : splitChild? row29675Orientation.signs box29675_15_gram30_run0 0 0 1 8 (-76529329012684) true = box29675_15_gram30_right := by decide +kernel

private def box29675_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram30_left.bind (run row29675Orientation.signs 32 0xb485609396816381b8516451b175618460828672b740b7a676a2a275a5b66572ba4076a2a275758471848740a5406187a5b66185a253708265726472b0526432b78176804280a470ba408740a5407540b485b09450844081b851a5414031b485b18575847184b754658361834253a143b89194815481438190815081b85132808310))).map Grid.toRows)
private def box29675_15_gram31_run0 : Option (Grid 12) := box29675_15_gram31_run0Rows.map Grid.ofRows
private theorem box29675_15_gram31_run0_eq : (box29675_15_gram30_left.bind (run row29675Orientation.signs 32 0xb485609396816381b8516451b175618460828672b740b7a676a2a275a5b66572ba4076a2a275758471848740a5406187a5b66185a253708265726472b0526432b78176804280a470ba408740a5407540b485b09450844081b851a5414031b485b18575847184b754658361834253a143b89194815481438190815081b85132808310)) = box29675_15_gram31_run0 := by decide +kernel

private def box29675_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram31_run0.bind (run row29675Orientation.signs 32 0xb485609396816381b8516451b175618460828672b740b7a676a2a275a5b66572ba4076a2a275758471848740a5406187a5b66185a253708265726472b0526432b781))).map Grid.toRows)
private def box29675_15_gram31_run32 : Option (Grid 12) := box29675_15_gram31_run32Rows.map Grid.ofRows
private theorem box29675_15_gram31_run32_eq : (box29675_15_gram31_run0.bind (run row29675Orientation.signs 32 0xb485609396816381b8516451b175618460828672b740b7a676a2a275a5b66572ba4076a2a275758471848740a5406187a5b66185a253708265726472b0526432b781)) = box29675_15_gram31_run32 := by decide +kernel

private def box29675_15_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram31_run32.bind (run row29675Orientation.signs 1 0xb485))).map Grid.toRows)
private def box29675_15_gram31_run64 : Option (Grid 12) := box29675_15_gram31_run64Rows.map Grid.ofRows
private theorem box29675_15_gram31_run64_eq : (box29675_15_gram31_run32.bind (run row29675Orientation.signs 1 0xb485)) = box29675_15_gram31_run64 := by decide +kernel

private theorem box29675_15_gram31_run : box29675_15_gram30_left.bind (run row29675Orientation.signs 65 0xb485609396816381b8516451b175618460828672b740b7a676a2a275a5b66572ba4076a2a275758471848740a5406187a5b66185a253708265726472b0526432b78176804280a470ba408740a5407540b485b09450844081b851a5414031b485b18575847184b754658361834253a143b89194815481438190815081b85132808310) = box29675_15_gram31_run64 :=
  run_from_eq row29675Orientation.signs 32 33 0xb485609396816381b8516451b175618460828672b740b7a676a2a275a5b66572ba4076a2a275758471848740a5406187a5b66185a253708265726472b0526432b78176804280a470ba408740a5407540b485b09450844081b851a5414031b485b18575847184b754658361834253a143b89194815481438190815081b85132808310 box29675_15_gram31_run0_eq (run_from_eq row29675Orientation.signs 32 1 0xb485609396816381b8516451b175618460828672b740b7a676a2a275a5b66572ba4076a2a275758471848740a5406187a5b66185a253708265726472b0526432b781 box29675_15_gram31_run32_eq (box29675_15_gram31_run64_eq))

private def box29675_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram31_run64 0 0 0 8 (110771720082587) false).map Grid.toRows)
private def box29675_15_gram31_left : Option (Grid 12) := box29675_15_gram31_leftRows.map Grid.ofRows
private theorem box29675_15_gram31_left_eq : splitChild? row29675Orientation.signs box29675_15_gram31_run64 0 0 0 8 (110771720082587) false = box29675_15_gram31_left := by decide +kernel

private def box29675_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29675Orientation.signs box29675_15_gram31_run64 0 0 0 8 (110771720082587) true).map Grid.toRows)
private def box29675_15_gram31_right : Option (Grid 12) := box29675_15_gram31_rightRows.map Grid.ofRows
private theorem box29675_15_gram31_right_eq : splitChild? row29675Orientation.signs box29675_15_gram31_run64 0 0 0 8 (110771720082587) true = box29675_15_gram31_right := by decide +kernel

private def box29675_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram31_left.bind (run row29675Orientation.signs 22 0x507475b270b2b75252815081b271b2612180b175b075b094758471845084218390834081b470b74087408310))).map Grid.toRows)
private def box29675_15_gram32_run0 : Option (Grid 12) := box29675_15_gram32_run0Rows.map Grid.ofRows
private theorem box29675_15_gram32_run0_eq : (box29675_15_gram31_left.bind (run row29675Orientation.signs 22 0x507475b270b2b75252815081b271b2612180b175b075b094758471845084218390834081b470b74087408310)) = box29675_15_gram32_run0 := by decide +kernel

private theorem box29675_15_gram32_run : box29675_15_gram31_left.bind (run row29675Orientation.signs 22 0x507475b270b2b75252815081b271b2612180b175b075b094758471845084218390834081b470b74087408310) = box29675_15_gram32_run0 :=
  box29675_15_gram32_run0_eq

def box29675_15_gram32 : Tree 12 := .close 22 0x507475b270b2b75252815081b271b2612180b175b075b094758471845084218390834081b470b74087408310
private theorem box29675_15_gram32_checked : box29675_15_gram32.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box29675_15_gram32_run (by decide +kernel)

private def box29675_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram31_right.bind (run row29675Orientation.signs 32 0x42b7b7a6b485b275758476a2b261b85142b04280b870b470b74087402130a275b175b075758471846184618370828672647264815081408164804280328087408310))).map Grid.toRows)
private def box29675_15_gram33_run0 : Option (Grid 12) := box29675_15_gram33_run0Rows.map Grid.ofRows
private theorem box29675_15_gram33_run0_eq : (box29675_15_gram31_right.bind (run row29675Orientation.signs 32 0x42b7b7a6b485b275758476a2b261b85142b04280b870b470b74087402130a275b175b075758471846184618370828672647264815081408164804280328087408310)) = box29675_15_gram33_run0 := by decide +kernel

private def box29675_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram33_run0.bind (run row29675Orientation.signs 1 0x42b7))).map Grid.toRows)
private def box29675_15_gram33_run32 : Option (Grid 12) := box29675_15_gram33_run32Rows.map Grid.ofRows
private theorem box29675_15_gram33_run32_eq : (box29675_15_gram33_run0.bind (run row29675Orientation.signs 1 0x42b7)) = box29675_15_gram33_run32 := by decide +kernel

private theorem box29675_15_gram33_run : box29675_15_gram31_right.bind (run row29675Orientation.signs 33 0x42b7b7a6b485b275758476a2b261b85142b04280b870b470b74087402130a275b175b075758471846184618370828672647264815081408164804280328087408310) = box29675_15_gram33_run32 :=
  run_from_eq row29675Orientation.signs 32 1 0x42b7b7a6b485b275758476a2b261b85142b04280b870b470b74087402130a275b175b075758471846184618370828672647264815081408164804280328087408310 box29675_15_gram33_run0_eq (box29675_15_gram33_run32_eq)

def box29675_15_gram33 : Tree 12 := .close 33 0x42b7b7a6b485b275758476a2b261b85142b04280b870b470b74087402130a275b175b075758471846184618370828672647264815081408164804280328087408310
private theorem box29675_15_gram33_checked : box29675_15_gram33.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram33_run (by decide +kernel)

def box29675_15_gram31 : Tree 12 := .split 65 0xb485609396816381b8516451b175618460828672b740b7a676a2a275a5b66572ba4076a2a275758471848740a5406187a5b66185a253708265726472b0526432b78176804280a470ba408740a5407540b485b09450844081b851a5414031b485b18575847184b754658361834253a143b89194815481438190815081b85132808310 0 8 (110771720082587) box29675_15_gram32 box29675_15_gram33
private theorem box29675_15_gram31_checked : box29675_15_gram31.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box29675_15_gram31_run box29675_15_gram31_left_eq box29675_15_gram31_right_eq box29675_15_gram32_checked box29675_15_gram33_checked

private def box29675_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram30_right.bind (run row29675Orientation.signs 32 0xb275b274b752b26142b0b470b450b7a6b175b0757584718461848672648176806480b750ba408740b7a661856084708265726472b0526432613252814281508176802180a470ba40874075402130b485b09475845084425360329481548143814081b85132808310))).map Grid.toRows)
private def box29675_15_gram34_run0 : Option (Grid 12) := box29675_15_gram34_run0Rows.map Grid.ofRows
private theorem box29675_15_gram34_run0_eq : (box29675_15_gram30_right.bind (run row29675Orientation.signs 32 0xb275b274b752b26142b0b470b450b7a6b175b0757584718461848672648176806480b750ba408740b7a661856084708265726472b0526432613252814281508176802180a470ba40874075402130b485b09475845084425360329481548143814081b85132808310)) = box29675_15_gram34_run0 := by decide +kernel

private def box29675_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram34_run0.bind (run row29675Orientation.signs 20 0xb275b274b752b26142b0b470b450b7a6b175b0757584718461848672648176806480b750ba408740))).map Grid.toRows)
private def box29675_15_gram34_run32 : Option (Grid 12) := box29675_15_gram34_run32Rows.map Grid.ofRows
private theorem box29675_15_gram34_run32_eq : (box29675_15_gram34_run0.bind (run row29675Orientation.signs 20 0xb275b274b752b26142b0b470b450b7a6b175b0757584718461848672648176806480b750ba408740)) = box29675_15_gram34_run32 := by decide +kernel

private theorem box29675_15_gram34_run : box29675_15_gram30_right.bind (run row29675Orientation.signs 52 0xb275b274b752b26142b0b470b450b7a6b175b0757584718461848672648176806480b750ba408740b7a661856084708265726472b0526432613252814281508176802180a470ba40874075402130b485b09475845084425360329481548143814081b85132808310) = box29675_15_gram34_run32 :=
  run_from_eq row29675Orientation.signs 32 20 0xb275b274b752b26142b0b470b450b7a6b175b0757584718461848672648176806480b750ba408740b7a661856084708265726472b0526432613252814281508176802180a470ba40874075402130b485b09475845084425360329481548143814081b85132808310 box29675_15_gram34_run0_eq (box29675_15_gram34_run32_eq)

def box29675_15_gram34 : Tree 12 := .close 52 0xb275b274b752b26142b0b470b450b7a6b175b0757584718461848672648176806480b750ba408740b7a661856084708265726472b0526432613252814281508176802180a470ba40874075402130b485b09475845084425360329481548143814081b85132808310
private theorem box29675_15_gram34_checked : box29675_15_gram34.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram34_run (by decide +kernel)

def box29675_15_gram30 : Tree 12 := .split 11 0xa4704031435053414350758443819081508187408310 1 8 (-76529329012684) box29675_15_gram31 box29675_15_gram34
private theorem box29675_15_gram30_checked : box29675_15_gram30.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram28_right = true :=
  Tree.checkToFrom_split_eq box29675_15_gram30_run box29675_15_gram30_left_eq box29675_15_gram30_right_eq box29675_15_gram31_checked box29675_15_gram34_checked

def box29675_15_gram28 : Tree 12 := .split 3 0xb48554815081 0 8 (105637197648874) box29675_15_gram29 box29675_15_gram30
private theorem box29675_15_gram28_checked : box29675_15_gram28.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box29675_15_gram28_run box29675_15_gram28_left_eq box29675_15_gram28_right_eq box29675_15_gram29_checked box29675_15_gram30_checked

def box29675_15_gram20 : Tree 12 := .split 1 0x9081 1 8 (-81712990908137) box29675_15_gram21 box29675_15_gram28
private theorem box29675_15_gram20_checked : box29675_15_gram20.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box29675_15_gram20_run box29675_15_gram20_left_eq box29675_15_gram20_right_eq box29675_15_gram21_checked box29675_15_gram28_checked

def box29675_15_gram16 : Tree 12 := .split 0 0x0 0 8 (95368152781448) box29675_15_gram17 box29675_15_gram20
private theorem box29675_15_gram16_checked : box29675_15_gram16.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box29675_15_gram16_run box29675_15_gram16_left_eq box29675_15_gram16_right_eq box29675_15_gram17_checked box29675_15_gram20_checked

def box29675_15_gram6 : Tree 12 := .split 0 0x0 1 8 (-92080314699044) box29675_15_gram7 box29675_15_gram16
private theorem box29675_15_gram6_checked : box29675_15_gram6.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box29675_15_gram6_run box29675_15_gram6_left_eq box29675_15_gram6_right_eq box29675_15_gram7_checked box29675_15_gram16_checked

def box29675_15_gram4 : Tree 12 := .split 2 0xb185b891 0 8 (74830063046596) box29675_15_gram5 box29675_15_gram6
private theorem box29675_15_gram4_checked : box29675_15_gram4.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box29675_15_gram4_run box29675_15_gram4_left_eq box29675_15_gram4_right_eq box29675_15_gram5_checked box29675_15_gram6_checked

private def box29675_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29675_15_gram3_right.bind (run row29675Orientation.signs 2 0x51845481))).map Grid.toRows)
private def box29675_15_gram35_run0 : Option (Grid 12) := box29675_15_gram35_run0Rows.map Grid.ofRows
private theorem box29675_15_gram35_run0_eq : (box29675_15_gram3_right.bind (run row29675Orientation.signs 2 0x51845481)) = box29675_15_gram35_run0 := by decide +kernel

private theorem box29675_15_gram35_run : box29675_15_gram3_right.bind (run row29675Orientation.signs 2 0x51845481) = box29675_15_gram35_run0 :=
  box29675_15_gram35_run0_eq

def box29675_15_gram35 : Tree 12 := .close 2 0x51845481
private theorem box29675_15_gram35_checked : box29675_15_gram35.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box29675_15_gram35_run (by decide +kernel)

def box29675_15_gram3 : Tree 12 := .split 1 0x6082 1 8 (-71345667117230) box29675_15_gram4 box29675_15_gram35
theorem box29675_15_gram3_checked : box29675_15_gram3.checkToFrom row29675Orientation.signs (fun _ => false) box29675_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box29675_15_gram3_run box29675_15_gram3_left_eq box29675_15_gram3_right_eq box29675_15_gram4_checked box29675_15_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
