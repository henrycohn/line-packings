module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1169_right.bind (run row12112Orientation.signs 6 0x756372637683653261326032))).map Grid.toRows)
private def box12112_31_gram1205_run0 : Option (Grid 12) := box12112_31_gram1205_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1205_run0_eq : (box12112_31_gram1169_right.bind (run row12112Orientation.signs 6 0x756372637683653261326032)) = box12112_31_gram1205_run0 := by decide +kernel

private theorem box12112_31_gram1205_run : box12112_31_gram1169_right.bind (run row12112Orientation.signs 6 0x756372637683653261326032) = box12112_31_gram1205_run0 :=
  box12112_31_gram1205_run0_eq

private def box12112_31_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1205_run0 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram1205_left : Option (Grid 12) := box12112_31_gram1205_leftRows.map Grid.ofRows
private theorem box12112_31_gram1205_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1205_run0 0 0 2 8 (-97653386698534) false = box12112_31_gram1205_left := by decide +kernel

private def box12112_31_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1205_run0 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram1205_right : Option (Grid 12) := box12112_31_gram1205_rightRows.map Grid.ofRows
private theorem box12112_31_gram1205_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1205_run0 0 0 2 8 (-97653386698534) true = box12112_31_gram1205_right := by decide +kernel

private theorem box12112_31_gram1206_run : box12112_31_gram1205_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1205_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1205_left

private def box12112_31_gram1206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1205_left 0 0 2 3 (77678484929731) false).map Grid.toRows)
private def box12112_31_gram1206_left : Option (Grid 12) := box12112_31_gram1206_leftRows.map Grid.ofRows
private theorem box12112_31_gram1206_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1205_left 0 0 2 3 (77678484929731) false = box12112_31_gram1206_left := by decide +kernel

private def box12112_31_gram1206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1205_left 0 0 2 3 (77678484929731) true).map Grid.toRows)
private def box12112_31_gram1206_right : Option (Grid 12) := box12112_31_gram1206_rightRows.map Grid.ofRows
private theorem box12112_31_gram1206_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1205_left 0 0 2 3 (77678484929731) true = box12112_31_gram1206_right := by decide +kernel

private def box12112_31_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1206_left.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b263b372b263b372b362b263b37251329271b12072857563b2637263b063516265322130))).map Grid.toRows)
private def box12112_31_gram1207_run0 : Option (Grid 12) := box12112_31_gram1207_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1207_run0_eq : (box12112_31_gram1206_left.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b263b372b263b372b362b263b37251329271b12072857563b2637263b063516265322130)) = box12112_31_gram1207_run0 := by decide +kernel

private theorem box12112_31_gram1207_run : box12112_31_gram1206_left.bind (run row12112Orientation.signs 23 0xb263b372b362b263b372b263b372b263b372b362b263b37251329271b12072857563b2637263b063516265322130) = box12112_31_gram1207_run0 :=
  box12112_31_gram1207_run0_eq

private def box12112_31_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1207_run0 0 0 3 6 (104251351509759) false).map Grid.toRows)
private def box12112_31_gram1207_left : Option (Grid 12) := box12112_31_gram1207_leftRows.map Grid.ofRows
private theorem box12112_31_gram1207_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1207_run0 0 0 3 6 (104251351509759) false = box12112_31_gram1207_left := by decide +kernel

private def box12112_31_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1207_run0 0 0 3 6 (104251351509759) true).map Grid.toRows)
private def box12112_31_gram1207_right : Option (Grid 12) := box12112_31_gram1207_rightRows.map Grid.ofRows
private theorem box12112_31_gram1207_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1207_run0 0 0 3 6 (104251351509759) true = box12112_31_gram1207_right := by decide +kernel

private def box12112_31_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1207_left.bind (run row12112Orientation.signs 19 0xb873b263b372b362b263b372b362b2637263b372b3627285a19476837563b263916265326132))).map Grid.toRows)
private def box12112_31_gram1208_run0 : Option (Grid 12) := box12112_31_gram1208_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1208_run0_eq : (box12112_31_gram1207_left.bind (run row12112Orientation.signs 19 0xb873b263b372b362b263b372b362b2637263b372b3627285a19476837563b263916265326132)) = box12112_31_gram1208_run0 := by decide +kernel

private theorem box12112_31_gram1208_run : box12112_31_gram1207_left.bind (run row12112Orientation.signs 19 0xb873b263b372b362b263b372b362b2637263b372b3627285a19476837563b263916265326132) = box12112_31_gram1208_run0 :=
  box12112_31_gram1208_run0_eq

private def box12112_31_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1208_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1208_left : Option (Grid 12) := box12112_31_gram1208_leftRows.map Grid.ofRows
private theorem box12112_31_gram1208_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1208_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1208_left := by decide +kernel

private def box12112_31_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1208_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1208_right : Option (Grid 12) := box12112_31_gram1208_rightRows.map Grid.ofRows
private theorem box12112_31_gram1208_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1208_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1208_right := by decide +kernel

private def box12112_31_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1208_left.bind (run row12112Orientation.signs 32 0xb154b583b483b1835183b8738173814343b271b2b4825482b872b3728462845272b142b1b451645143514251b32154ba51ba42a5b1a4a152b432b132713243214210a2b8a8b542a5b873b563b263b582b372b36243914031a2b893b6a8b5b873b563b263b982b582b372b36243919271b873b263b372b36293627285))).map Grid.toRows)
private def box12112_31_gram1209_run0 : Option (Grid 12) := box12112_31_gram1209_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1209_run0_eq : (box12112_31_gram1208_left.bind (run row12112Orientation.signs 32 0xb154b583b483b1835183b8738173814343b271b2b4825482b872b3728462845272b142b1b451645143514251b32154ba51ba42a5b1a4a152b432b132713243214210a2b8a8b542a5b873b563b263b582b372b36243914031a2b893b6a8b5b873b563b263b982b582b372b36243919271b873b263b372b36293627285)) = box12112_31_gram1209_run0 := by decide +kernel

private def box12112_31_gram1209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1209_run0.bind (run row12112Orientation.signs 30 0xb154b583b483b1835183b8738173814343b271b2b4825482b872b3728462845272b142b1b451645143514251b32154ba51ba42a5b1a4a152b432b132))).map Grid.toRows)
private def box12112_31_gram1209_run32 : Option (Grid 12) := box12112_31_gram1209_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1209_run32_eq : (box12112_31_gram1209_run0.bind (run row12112Orientation.signs 30 0xb154b583b483b1835183b8738173814343b271b2b4825482b872b3728462845272b142b1b451645143514251b32154ba51ba42a5b1a4a152b432b132)) = box12112_31_gram1209_run32 := by decide +kernel

private theorem box12112_31_gram1209_run : box12112_31_gram1208_left.bind (run row12112Orientation.signs 62 0xb154b583b483b1835183b8738173814343b271b2b4825482b872b3728462845272b142b1b451645143514251b32154ba51ba42a5b1a4a152b432b132713243214210a2b8a8b542a5b873b563b263b582b372b36243914031a2b893b6a8b5b873b563b263b982b582b372b36243919271b873b263b372b36293627285) = box12112_31_gram1209_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0xb154b583b483b1835183b8738173814343b271b2b4825482b872b3728462845272b142b1b451645143514251b32154ba51ba42a5b1a4a152b432b132713243214210a2b8a8b542a5b873b563b263b582b372b36243914031a2b893b6a8b5b873b563b263b982b582b372b36243919271b873b263b372b36293627285 box12112_31_gram1209_run0_eq (box12112_31_gram1209_run32_eq)

def box12112_31_gram1209 : Tree 12 := .close 62 0xb154b583b483b1835183b8738173814343b271b2b4825482b872b3728462845272b142b1b451645143514251b32154ba51ba42a5b1a4a152b432b132713243214210a2b8a8b542a5b873b563b263b582b372b36243914031a2b893b6a8b5b873b563b263b982b582b372b36243919271b873b263b372b36293627285
private theorem box12112_31_gram1209_checked : box12112_31_gram1209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1208_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1209_run (by decide +kernel)

private def box12112_31_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1208_right.bind (run row12112Orientation.signs 2 0xb382b362))).map Grid.toRows)
private def box12112_31_gram1210_run0 : Option (Grid 12) := box12112_31_gram1210_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1210_run0_eq : (box12112_31_gram1208_right.bind (run row12112Orientation.signs 2 0xb382b362)) = box12112_31_gram1210_run0 := by decide +kernel

private theorem box12112_31_gram1210_run : box12112_31_gram1208_right.bind (run row12112Orientation.signs 2 0xb382b362) = box12112_31_gram1210_run0 :=
  box12112_31_gram1210_run0_eq

def box12112_31_gram1210 : Tree 12 := .close 2 0xb382b362
private theorem box12112_31_gram1210_checked : box12112_31_gram1210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1208_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1210_run (by decide +kernel)

def box12112_31_gram1208 : Tree 12 := .split 19 0xb873b263b372b362b263b372b362b2637263b372b3627285a19476837563b263916265326132 2 8 (-108857933793625) box12112_31_gram1209 box12112_31_gram1210
private theorem box12112_31_gram1208_checked : box12112_31_gram1208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1207_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1208_run box12112_31_gram1208_left_eq box12112_31_gram1208_right_eq box12112_31_gram1209_checked box12112_31_gram1210_checked

private def box12112_31_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1207_right.bind (run row12112Orientation.signs 32 0x21b77285b1a4a19482b3b283b382b3729172a152b432713243214210a2b8a8b542a5728582b372b3b873b563b263b5825182b372b362653243914031a2b893b65386a8b5728582b3b8738673b563b263b372b362763265324391b98081307285b8737563b2637263b063b372b362936291628162b06290628062865261326032))).map Grid.toRows)
private def box12112_31_gram1211_run0 : Option (Grid 12) := box12112_31_gram1211_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1211_run0_eq : (box12112_31_gram1207_right.bind (run row12112Orientation.signs 32 0x21b77285b1a4a19482b3b283b382b3729172a152b432713243214210a2b8a8b542a5728582b372b3b873b563b263b5825182b372b362653243914031a2b893b65386a8b5728582b3b8738673b563b263b372b362763265324391b98081307285b8737563b2637263b063b372b362936291628162b06290628062865261326032)) = box12112_31_gram1211_run0 := by decide +kernel

private def box12112_31_gram1211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1211_run0.bind (run row12112Orientation.signs 32 0x21b77285b1a4a19482b3b283b382b3729172a152b432713243214210a2b8a8b542a5728582b372b3b873b563b263b5825182b372b362653243914031a2b893b6))).map Grid.toRows)
private def box12112_31_gram1211_run32 : Option (Grid 12) := box12112_31_gram1211_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1211_run32_eq : (box12112_31_gram1211_run0.bind (run row12112Orientation.signs 32 0x21b77285b1a4a19482b3b283b382b3729172a152b432713243214210a2b8a8b542a5728582b372b3b873b563b263b5825182b372b362653243914031a2b893b6)) = box12112_31_gram1211_run32 := by decide +kernel

private theorem box12112_31_gram1211_run : box12112_31_gram1207_right.bind (run row12112Orientation.signs 64 0x21b77285b1a4a19482b3b283b382b3729172a152b432713243214210a2b8a8b542a5728582b372b3b873b563b263b5825182b372b362653243914031a2b893b65386a8b5728582b3b8738673b563b263b372b362763265324391b98081307285b8737563b2637263b063b372b362936291628162b06290628062865261326032) = box12112_31_gram1211_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0x21b77285b1a4a19482b3b283b382b3729172a152b432713243214210a2b8a8b542a5728582b372b3b873b563b263b5825182b372b362653243914031a2b893b65386a8b5728582b3b8738673b563b263b372b362763265324391b98081307285b8737563b2637263b063b372b362936291628162b06290628062865261326032 box12112_31_gram1211_run0_eq (box12112_31_gram1211_run32_eq)

def box12112_31_gram1211 : Tree 12 := .close 64 0x21b77285b1a4a19482b3b283b382b3729172a152b432713243214210a2b8a8b542a5728582b372b3b873b563b263b5825182b372b362653243914031a2b893b65386a8b5728582b3b8738673b563b263b372b362763265324391b98081307285b8737563b2637263b063b372b362936291628162b06290628062865261326032
private theorem box12112_31_gram1211_checked : box12112_31_gram1211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1207_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1211_run (by decide +kernel)

def box12112_31_gram1207 : Tree 12 := .split 23 0xb263b372b362b263b372b263b372b263b372b362b263b37251329271b12072857563b2637263b063516265322130 3 6 (104251351509759) box12112_31_gram1208 box12112_31_gram1211
private theorem box12112_31_gram1207_checked : box12112_31_gram1207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1206_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1207_run box12112_31_gram1207_left_eq box12112_31_gram1207_right_eq box12112_31_gram1208_checked box12112_31_gram1211_checked

private def box12112_31_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1206_right.bind (run row12112Orientation.signs 10 0x51329271b12051207285b0635063425360322130))).map Grid.toRows)
private def box12112_31_gram1212_run0 : Option (Grid 12) := box12112_31_gram1212_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1212_run0_eq : (box12112_31_gram1206_right.bind (run row12112Orientation.signs 10 0x51329271b12051207285b0635063425360322130)) = box12112_31_gram1212_run0 := by decide +kernel

private theorem box12112_31_gram1212_run : box12112_31_gram1206_right.bind (run row12112Orientation.signs 10 0x51329271b12051207285b0635063425360322130) = box12112_31_gram1212_run0 :=
  box12112_31_gram1212_run0_eq

private def box12112_31_gram1212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1212_run0 0 0 3 6 (104251351509759) false).map Grid.toRows)
private def box12112_31_gram1212_left : Option (Grid 12) := box12112_31_gram1212_leftRows.map Grid.ofRows
private theorem box12112_31_gram1212_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1212_run0 0 0 3 6 (104251351509759) false = box12112_31_gram1212_left := by decide +kernel

private def box12112_31_gram1212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1212_run0 0 0 3 6 (104251351509759) true).map Grid.toRows)
private def box12112_31_gram1212_right : Option (Grid 12) := box12112_31_gram1212_rightRows.map Grid.ofRows
private theorem box12112_31_gram1212_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1212_run0 0 0 3 6 (104251351509759) true = box12112_31_gram1212_right := by decide +kernel

private def box12112_31_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1212_left.bind (run row12112Orientation.signs 19 0x43914210b263b37293629271403172857563b26372634391b3877683b8639362916261326032))).map Grid.toRows)
private def box12112_31_gram1213_run0 : Option (Grid 12) := box12112_31_gram1213_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1213_run0_eq : (box12112_31_gram1212_left.bind (run row12112Orientation.signs 19 0x43914210b263b37293629271403172857563b26372634391b3877683b8639362916261326032)) = box12112_31_gram1213_run0 := by decide +kernel

private theorem box12112_31_gram1213_run : box12112_31_gram1212_left.bind (run row12112Orientation.signs 19 0x43914210b263b37293629271403172857563b26372634391b3877683b8639362916261326032) = box12112_31_gram1213_run0 :=
  box12112_31_gram1213_run0_eq

private def box12112_31_gram1213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1213_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1213_left : Option (Grid 12) := box12112_31_gram1213_leftRows.map Grid.ofRows
private theorem box12112_31_gram1213_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1213_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram1213_left := by decide +kernel

private def box12112_31_gram1213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1213_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1213_right : Option (Grid 12) := box12112_31_gram1213_rightRows.map Grid.ofRows
private theorem box12112_31_gram1213_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1213_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram1213_right := by decide +kernel

private def box12112_31_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1213_left.bind (run row12112Orientation.signs 10 0xb263b372b3624210b263b3724031b263b3727285))).map Grid.toRows)
private def box12112_31_gram1214_run0 : Option (Grid 12) := box12112_31_gram1214_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1214_run0_eq : (box12112_31_gram1213_left.bind (run row12112Orientation.signs 10 0xb263b372b3624210b263b3724031b263b3727285)) = box12112_31_gram1214_run0 := by decide +kernel

private theorem box12112_31_gram1214_run : box12112_31_gram1213_left.bind (run row12112Orientation.signs 10 0xb263b372b3624210b263b3724031b263b3727285) = box12112_31_gram1214_run0 :=
  box12112_31_gram1214_run0_eq

private def box12112_31_gram1214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1214_run0 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1214_left : Option (Grid 12) := box12112_31_gram1214_leftRows.map Grid.ofRows
private theorem box12112_31_gram1214_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1214_run0 0 0 2 3 (85553881730021) false = box12112_31_gram1214_left := by decide +kernel

private def box12112_31_gram1214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1214_run0 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1214_right : Option (Grid 12) := box12112_31_gram1214_rightRows.map Grid.ofRows
private theorem box12112_31_gram1214_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1214_run0 0 0 2 3 (85553881730021) true = box12112_31_gram1214_right := by decide +kernel

private def box12112_31_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1214_left.bind (run row12112Orientation.signs 32 0xb142b1324271b241429674b2b372b17264514251b42154ba42967483b563b263b372b172b362b4324321643042304210b2637263b372b3626532613251326032403143212130))).map Grid.toRows)
private def box12112_31_gram1215_run0 : Option (Grid 12) := box12112_31_gram1215_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1215_run0_eq : (box12112_31_gram1214_left.bind (run row12112Orientation.signs 32 0xb142b1324271b241429674b2b372b17264514251b42154ba42967483b563b263b372b172b362b4324321643042304210b2637263b372b3626532613251326032403143212130)) = box12112_31_gram1215_run0 := by decide +kernel

private def box12112_31_gram1215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1215_run0.bind (run row12112Orientation.signs 3 0xb142b1324271))).map Grid.toRows)
private def box12112_31_gram1215_run32 : Option (Grid 12) := box12112_31_gram1215_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1215_run32_eq : (box12112_31_gram1215_run0.bind (run row12112Orientation.signs 3 0xb142b1324271)) = box12112_31_gram1215_run32 := by decide +kernel

private theorem box12112_31_gram1215_run : box12112_31_gram1214_left.bind (run row12112Orientation.signs 35 0xb142b1324271b241429674b2b372b17264514251b42154ba42967483b563b263b372b172b362b4324321643042304210b2637263b372b3626532613251326032403143212130) = box12112_31_gram1215_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb142b1324271b241429674b2b372b17264514251b42154ba42967483b563b263b372b172b362b4324321643042304210b2637263b372b3626532613251326032403143212130 box12112_31_gram1215_run0_eq (box12112_31_gram1215_run32_eq)

def box12112_31_gram1215 : Tree 12 := .close 35 0xb142b1324271b241429674b2b372b17264514251b42154ba42967483b563b263b372b172b362b4324321643042304210b2637263b372b3626532613251326032403143212130
private theorem box12112_31_gram1215_checked : box12112_31_gram1215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1214_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1215_run (by decide +kernel)

private def box12112_31_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1214_right.bind (run row12112Orientation.signs 30 0xb172b1424271b241429674b2b241b4216430423042967483b172b4324031432164304230421072837183b2634253b372b36281326032403143212130))).map Grid.toRows)
private def box12112_31_gram1216_run0 : Option (Grid 12) := box12112_31_gram1216_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1216_run0_eq : (box12112_31_gram1214_right.bind (run row12112Orientation.signs 30 0xb172b1424271b241429674b2b241b4216430423042967483b172b4324031432164304230421072837183b2634253b372b36281326032403143212130)) = box12112_31_gram1216_run0 := by decide +kernel

private theorem box12112_31_gram1216_run : box12112_31_gram1214_right.bind (run row12112Orientation.signs 30 0xb172b1424271b241429674b2b241b4216430423042967483b172b4324031432164304230421072837183b2634253b372b36281326032403143212130) = box12112_31_gram1216_run0 :=
  box12112_31_gram1216_run0_eq

def box12112_31_gram1216 : Tree 12 := .close 30 0xb172b1424271b241429674b2b241b4216430423042967483b172b4324031432164304230421072837183b2634253b372b36281326032403143212130
private theorem box12112_31_gram1216_checked : box12112_31_gram1216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1214_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1216_run (by decide +kernel)

def box12112_31_gram1214 : Tree 12 := .split 10 0xb263b372b3624210b263b3724031b263b3727285 2 3 (85553881730021) box12112_31_gram1215 box12112_31_gram1216
private theorem box12112_31_gram1214_checked : box12112_31_gram1214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1213_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1214_run box12112_31_gram1214_left_eq box12112_31_gram1214_right_eq box12112_31_gram1215_checked box12112_31_gram1216_checked

private def box12112_31_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1213_right.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1545183817371b2b582b872b172b142b4324271b2414321423054ba4296b56374b2b372b172b342b432403143216430423042967483b263b372b34240314321643042304296b263b372b36240314321643042304296b263b372b36240314321643042304210b263b3724031432172854285b2636582b372b3628162))).map Grid.toRows)
private def box12112_31_gram1217_run0 : Option (Grid 12) := box12112_31_gram1217_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1217_run0_eq : (box12112_31_gram1213_right.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1545183817371b2b582b872b172b142b4324271b2414321423054ba4296b56374b2b372b172b342b432403143216430423042967483b263b372b34240314321643042304296b263b372b36240314321643042304296b263b372b36240314321643042304210b263b3724031432172854285b2636582b372b3628162)) = box12112_31_gram1217_run0 := by decide +kernel

private def box12112_31_gram1217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1217_run0.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1545183817371b2b582b872b172b142b4324271b2414321423054ba4296b56374b2b372b172b342b432403143216430423042967483b263b372b342))).map Grid.toRows)
private def box12112_31_gram1217_run32 : Option (Grid 12) := box12112_31_gram1217_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1217_run32_eq : (box12112_31_gram1217_run0.bind (run row12112Orientation.signs 32 0xb1a5a1b4a1545183817371b2b582b872b172b142b4324271b2414321423054ba4296b56374b2b372b172b342b432403143216430423042967483b263b372b342)) = box12112_31_gram1217_run32 := by decide +kernel

private theorem box12112_31_gram1217_run : box12112_31_gram1213_right.bind (run row12112Orientation.signs 64 0xb1a5a1b4a1545183817371b2b582b872b172b142b4324271b2414321423054ba4296b56374b2b372b172b342b432403143216430423042967483b263b372b34240314321643042304296b263b372b36240314321643042304296b263b372b36240314321643042304210b263b3724031432172854285b2636582b372b3628162) = box12112_31_gram1217_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0xb1a5a1b4a1545183817371b2b582b872b172b142b4324271b2414321423054ba4296b56374b2b372b172b342b432403143216430423042967483b263b372b34240314321643042304296b263b372b36240314321643042304296b263b372b36240314321643042304210b263b3724031432172854285b2636582b372b3628162 box12112_31_gram1217_run0_eq (box12112_31_gram1217_run32_eq)

def box12112_31_gram1217 : Tree 12 := .close 64 0xb1a5a1b4a1545183817371b2b582b872b172b142b4324271b2414321423054ba4296b56374b2b372b172b342b432403143216430423042967483b263b372b34240314321643042304296b263b372b36240314321643042304296b263b372b36240314321643042304210b263b3724031432172854285b2636582b372b3628162
private theorem box12112_31_gram1217_checked : box12112_31_gram1217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1213_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1217_run (by decide +kernel)

def box12112_31_gram1213 : Tree 12 := .split 19 0x43914210b263b37293629271403172857563b26372634391b3877683b8639362916261326032 2 8 (-108857933793625) box12112_31_gram1214 box12112_31_gram1217
private theorem box12112_31_gram1213_checked : box12112_31_gram1213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1212_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1213_run box12112_31_gram1213_left_eq box12112_31_gram1213_right_eq box12112_31_gram1214_checked box12112_31_gram1217_checked

private def box12112_31_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1212_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b362b263b372b263b372b3624210b263b37290714031b26372637063b372b3624391728576838673b8637563b2637263936291629062653261326032))).map Grid.toRows)
private def box12112_31_gram1218_run0 : Option (Grid 12) := box12112_31_gram1218_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1218_run0_eq : (box12112_31_gram1212_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b362b263b372b263b372b3624210b263b37290714031b26372637063b372b3624391728576838673b8637563b2637263936291629062653261326032)) = box12112_31_gram1218_run0 := by decide +kernel

private def box12112_31_gram1218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1218_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_31_gram1218_run32 : Option (Grid 12) := box12112_31_gram1218_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1218_run32_eq : (box12112_31_gram1218_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_31_gram1218_run32 := by decide +kernel

private theorem box12112_31_gram1218_run : box12112_31_gram1212_right.bind (run row12112Orientation.signs 34 0xb263b372b263b372b362b263b372b263b372b3624210b263b37290714031b26372637063b372b3624391728576838673b8637563b2637263936291629062653261326032) = box12112_31_gram1218_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b263b372b362b263b372b263b372b3624210b263b37290714031b26372637063b372b3624391728576838673b8637563b2637263936291629062653261326032 box12112_31_gram1218_run0_eq (box12112_31_gram1218_run32_eq)

private def box12112_31_gram1218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1218_run32 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram1218_left : Option (Grid 12) := box12112_31_gram1218_leftRows.map Grid.ofRows
private theorem box12112_31_gram1218_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1218_run32 0 0 2 8 (-108857933793625) false = box12112_31_gram1218_left := by decide +kernel

private def box12112_31_gram1218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1218_run32 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram1218_right : Option (Grid 12) := box12112_31_gram1218_rightRows.map Grid.ofRows
private theorem box12112_31_gram1218_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1218_run32 0 0 2 8 (-108857933793625) true = box12112_31_gram1218_right := by decide +kernel

private def box12112_31_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1218_left.bind (run row12112Orientation.signs 17 0xb263b372b3624210b263b3724031b263b372b3624391b263b3729362927172857582))).map Grid.toRows)
private def box12112_31_gram1219_run0 : Option (Grid 12) := box12112_31_gram1219_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1219_run0_eq : (box12112_31_gram1218_left.bind (run row12112Orientation.signs 17 0xb263b372b3624210b263b3724031b263b372b3624391b263b3729362927172857582)) = box12112_31_gram1219_run0 := by decide +kernel

private theorem box12112_31_gram1219_run : box12112_31_gram1218_left.bind (run row12112Orientation.signs 17 0xb263b372b3624210b263b3724031b263b372b3624391b263b3729362927172857582) = box12112_31_gram1219_run0 :=
  box12112_31_gram1219_run0_eq

private def box12112_31_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1219_run0 0 0 2 3 (85553881730021) false).map Grid.toRows)
private def box12112_31_gram1219_left : Option (Grid 12) := box12112_31_gram1219_leftRows.map Grid.ofRows
private theorem box12112_31_gram1219_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1219_run0 0 0 2 3 (85553881730021) false = box12112_31_gram1219_left := by decide +kernel

private def box12112_31_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1219_run0 0 0 2 3 (85553881730021) true).map Grid.toRows)
private def box12112_31_gram1219_right : Option (Grid 12) := box12112_31_gram1219_rightRows.map Grid.ofRows
private theorem box12112_31_gram1219_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1219_run0 0 0 2 3 (85553881730021) true = box12112_31_gram1219_right := by decide +kernel

private def box12112_31_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1219_left.bind (run row12112Orientation.signs 32 0xb142b13242b1b241b421b32142b04296b194b263b063b372b172b4327132645143514251403165214321b980421054bab873b563b2637263b0635182b372b3628162b062906280626532b432613251326032403143212130))).map Grid.toRows)
private def box12112_31_gram1220_run0 : Option (Grid 12) := box12112_31_gram1220_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1220_run0_eq : (box12112_31_gram1219_left.bind (run row12112Orientation.signs 32 0xb142b13242b1b241b421b32142b04296b194b263b063b372b172b4327132645143514251403165214321b980421054bab873b563b2637263b0635182b372b3628162b062906280626532b432613251326032403143212130)) = box12112_31_gram1220_run0 := by decide +kernel

private def box12112_31_gram1220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1220_run0.bind (run row12112Orientation.signs 12 0xb142b13242b1b241b421b32142b04296b194b263b063b372))).map Grid.toRows)
private def box12112_31_gram1220_run32 : Option (Grid 12) := box12112_31_gram1220_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1220_run32_eq : (box12112_31_gram1220_run0.bind (run row12112Orientation.signs 12 0xb142b13242b1b241b421b32142b04296b194b263b063b372)) = box12112_31_gram1220_run32 := by decide +kernel

private theorem box12112_31_gram1220_run : box12112_31_gram1219_left.bind (run row12112Orientation.signs 44 0xb142b13242b1b241b421b32142b04296b194b263b063b372b172b4327132645143514251403165214321b980421054bab873b563b2637263b0635182b372b3628162b062906280626532b432613251326032403143212130) = box12112_31_gram1220_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb142b13242b1b241b421b32142b04296b194b263b063b372b172b4327132645143514251403165214321b980421054bab873b563b2637263b0635182b372b3628162b062906280626532b432613251326032403143212130 box12112_31_gram1220_run0_eq (box12112_31_gram1220_run32_eq)

def box12112_31_gram1220 : Tree 12 := .close 44 0xb142b13242b1b241b421b32142b04296b194b263b063b372b172b4327132645143514251403165214321b980421054bab873b563b2637263b0635182b372b3628162b062906280626532b432613251326032403143212130
private theorem box12112_31_gram1220_checked : box12112_31_gram1220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1219_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1220_run (by decide +kernel)

private def box12112_31_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1219_right.bind (run row12112Orientation.signs 32 0x21b7b1a4a194a954a142a2b142b1b421423054bab194b263b5829582b372b172b362b4214321b980b970b87042304210a194b263b06370634253b372b172b3629162b0629062b432b13261326032403143212130))).map Grid.toRows)
private def box12112_31_gram1221_run0 : Option (Grid 12) := box12112_31_gram1221_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1221_run0_eq : (box12112_31_gram1219_right.bind (run row12112Orientation.signs 32 0x21b7b1a4a194a954a142a2b142b1b421423054bab194b263b5829582b372b172b362b4214321b980b970b87042304210a194b263b06370634253b372b172b3629162b0629062b432b13261326032403143212130)) = box12112_31_gram1221_run0 := by decide +kernel

private def box12112_31_gram1221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1221_run0.bind (run row12112Orientation.signs 10 0x21b7b1a4a194a954a142a2b142b1b421423054ba))).map Grid.toRows)
private def box12112_31_gram1221_run32 : Option (Grid 12) := box12112_31_gram1221_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1221_run32_eq : (box12112_31_gram1221_run0.bind (run row12112Orientation.signs 10 0x21b7b1a4a194a954a142a2b142b1b421423054ba)) = box12112_31_gram1221_run32 := by decide +kernel

private theorem box12112_31_gram1221_run : box12112_31_gram1219_right.bind (run row12112Orientation.signs 42 0x21b7b1a4a194a954a142a2b142b1b421423054bab194b263b5829582b372b172b362b4214321b980b970b87042304210a194b263b06370634253b372b172b3629162b0629062b432b13261326032403143212130) = box12112_31_gram1221_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x21b7b1a4a194a954a142a2b142b1b421423054bab194b263b5829582b372b172b362b4214321b980b970b87042304210a194b263b06370634253b372b172b3629162b0629062b432b13261326032403143212130 box12112_31_gram1221_run0_eq (box12112_31_gram1221_run32_eq)

def box12112_31_gram1221 : Tree 12 := .close 42 0x21b7b1a4a194a954a142a2b142b1b421423054bab194b263b5829582b372b172b362b4214321b980b970b87042304210a194b263b06370634253b372b172b3629162b0629062b432b13261326032403143212130
private theorem box12112_31_gram1221_checked : box12112_31_gram1221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1219_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1221_run (by decide +kernel)

def box12112_31_gram1219 : Tree 12 := .split 17 0xb263b372b3624210b263b3724031b263b372b3624391b263b3729362927172857582 2 3 (85553881730021) box12112_31_gram1220 box12112_31_gram1221
private theorem box12112_31_gram1219_checked : box12112_31_gram1219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1218_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1219_run box12112_31_gram1219_left_eq box12112_31_gram1219_right_eq box12112_31_gram1220_checked box12112_31_gram1221_checked

private def box12112_31_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1218_right.bind (run row12112Orientation.signs 32 0xb15451838173b54371b2b582b872b372b172b342b142b4324271b241432154ba4296517442b374b2b582b872b372b17264514251b541b42174214321423054ba42967483b263b372b172b362b5414031b42143216430423054bab263b582b872b372b172b362b432b1324031432142304210b263b372b362425174314031432172854285b26375825182b372b3628162))).map Grid.toRows)
private def box12112_31_gram1222_run0 : Option (Grid 12) := box12112_31_gram1222_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1222_run0_eq : (box12112_31_gram1218_right.bind (run row12112Orientation.signs 32 0xb15451838173b54371b2b582b872b372b172b342b142b4324271b241432154ba4296517442b374b2b582b872b372b17264514251b541b42174214321423054ba42967483b263b372b172b362b5414031b42143216430423054bab263b582b872b372b172b362b432b1324031432142304210b263b372b362425174314031432172854285b26375825182b372b3628162)) = box12112_31_gram1222_run0 := by decide +kernel

private def box12112_31_gram1222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1222_run0.bind (run row12112Orientation.signs 32 0xb15451838173b54371b2b582b872b372b172b342b142b4324271b241432154ba4296517442b374b2b582b872b372b17264514251b541b42174214321423054ba42967483b263b372b172b362b5414031))).map Grid.toRows)
private def box12112_31_gram1222_run32 : Option (Grid 12) := box12112_31_gram1222_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1222_run32_eq : (box12112_31_gram1222_run0.bind (run row12112Orientation.signs 32 0xb15451838173b54371b2b582b872b372b172b342b142b4324271b241432154ba4296517442b374b2b582b872b372b17264514251b541b42174214321423054ba42967483b263b372b172b362b5414031)) = box12112_31_gram1222_run32 := by decide +kernel

private def box12112_31_gram1222_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1222_run32.bind (run row12112Orientation.signs 8 0xb15451838173b54371b2b582b872b372))).map Grid.toRows)
private def box12112_31_gram1222_run64 : Option (Grid 12) := box12112_31_gram1222_run64Rows.map Grid.ofRows
private theorem box12112_31_gram1222_run64_eq : (box12112_31_gram1222_run32.bind (run row12112Orientation.signs 8 0xb15451838173b54371b2b582b872b372)) = box12112_31_gram1222_run64 := by decide +kernel

private theorem box12112_31_gram1222_run : box12112_31_gram1218_right.bind (run row12112Orientation.signs 72 0xb15451838173b54371b2b582b872b372b172b342b142b4324271b241432154ba4296517442b374b2b582b872b372b17264514251b541b42174214321423054ba42967483b263b372b172b362b5414031b42143216430423054bab263b582b872b372b172b362b432b1324031432142304210b263b372b362425174314031432172854285b26375825182b372b3628162) = box12112_31_gram1222_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0xb15451838173b54371b2b582b872b372b172b342b142b4324271b241432154ba4296517442b374b2b582b872b372b17264514251b541b42174214321423054ba42967483b263b372b172b362b5414031b42143216430423054bab263b582b872b372b172b362b432b1324031432142304210b263b372b362425174314031432172854285b26375825182b372b3628162 box12112_31_gram1222_run0_eq (run_from_eq row12112Orientation.signs 32 8 0xb15451838173b54371b2b582b872b372b172b342b142b4324271b241432154ba4296517442b374b2b582b872b372b17264514251b541b42174214321423054ba42967483b263b372b172b362b5414031 box12112_31_gram1222_run32_eq (box12112_31_gram1222_run64_eq))

def box12112_31_gram1222 : Tree 12 := .close 72 0xb15451838173b54371b2b582b872b372b172b342b142b4324271b241432154ba4296517442b374b2b582b872b372b17264514251b541b42174214321423054ba42967483b263b372b172b362b5414031b42143216430423054bab263b582b872b372b172b362b432b1324031432142304210b263b372b362425174314031432172854285b26375825182b372b3628162
private theorem box12112_31_gram1222_checked : box12112_31_gram1222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1218_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1222_run (by decide +kernel)

def box12112_31_gram1218 : Tree 12 := .split 34 0xb263b372b263b372b362b263b372b263b372b3624210b263b37290714031b26372637063b372b3624391728576838673b8637563b2637263936291629062653261326032 2 8 (-108857933793625) box12112_31_gram1219 box12112_31_gram1222
private theorem box12112_31_gram1218_checked : box12112_31_gram1218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1212_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1218_run box12112_31_gram1218_left_eq box12112_31_gram1218_right_eq box12112_31_gram1219_checked box12112_31_gram1222_checked

def box12112_31_gram1212 : Tree 12 := .split 10 0x51329271b12051207285b0635063425360322130 3 6 (104251351509759) box12112_31_gram1213 box12112_31_gram1218
private theorem box12112_31_gram1212_checked : box12112_31_gram1212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1206_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1212_run box12112_31_gram1212_left_eq box12112_31_gram1212_right_eq box12112_31_gram1213_checked box12112_31_gram1218_checked

def box12112_31_gram1206 : Tree 12 := .split 0 0x0 2 3 (77678484929731) box12112_31_gram1207 box12112_31_gram1212
private theorem box12112_31_gram1206_checked : box12112_31_gram1206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1205_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1206_run box12112_31_gram1206_left_eq box12112_31_gram1206_right_eq box12112_31_gram1207_checked box12112_31_gram1212_checked

private def box12112_31_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1205_right.bind (run row12112Orientation.signs 18 0x216361828632813282313210218381737132728372808130728570837063816280628652))).map Grid.toRows)
private def box12112_31_gram1223_run0 : Option (Grid 12) := box12112_31_gram1223_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1223_run0_eq : (box12112_31_gram1205_right.bind (run row12112Orientation.signs 18 0x216361828632813282313210218381737132728372808130728570837063816280628652)) = box12112_31_gram1223_run0 := by decide +kernel

private theorem box12112_31_gram1223_run : box12112_31_gram1205_right.bind (run row12112Orientation.signs 18 0x216361828632813282313210218381737132728372808130728570837063816280628652) = box12112_31_gram1223_run0 :=
  box12112_31_gram1223_run0_eq

def box12112_31_gram1223 : Tree 12 := .close 18 0x216361828632813282313210218381737132728372808130728570837063816280628652
private theorem box12112_31_gram1223_checked : box12112_31_gram1223.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1205_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1223_run (by decide +kernel)

def box12112_31_gram1205 : Tree 12 := .split 6 0x756372637683653261326032 2 8 (-97653386698534) box12112_31_gram1206 box12112_31_gram1223
theorem box12112_31_gram1205_checked : box12112_31_gram1205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1169_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1205_run box12112_31_gram1205_left_eq box12112_31_gram1205_right_eq box12112_31_gram1206_checked box12112_31_gram1223_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
