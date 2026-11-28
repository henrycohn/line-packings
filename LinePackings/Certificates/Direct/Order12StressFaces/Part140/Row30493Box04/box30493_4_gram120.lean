module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box04.Bounds

/-! # Gram checks for row 30493 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram0_right.bind (run row30493Orientation.signs 3 0x983221305320))).map Grid.toRows)
private def box30493_4_gram120_run0 : Option (Grid 12) := box30493_4_gram120_run0Rows.map Grid.ofRows
private theorem box30493_4_gram120_run0_eq : (box30493_4_gram0_right.bind (run row30493Orientation.signs 3 0x983221305320)) = box30493_4_gram120_run0 := by decide +kernel

private theorem box30493_4_gram120_run : box30493_4_gram0_right.bind (run row30493Orientation.signs 3 0x983221305320) = box30493_4_gram120_run0 :=
  box30493_4_gram120_run0_eq

private def box30493_4_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram120_run0 0 0 3 5 (-81782999132097) false).map Grid.toRows)
private def box30493_4_gram120_left : Option (Grid 12) := box30493_4_gram120_leftRows.map Grid.ofRows
private theorem box30493_4_gram120_left_eq : splitChild? row30493Orientation.signs box30493_4_gram120_run0 0 0 3 5 (-81782999132097) false = box30493_4_gram120_left := by decide +kernel

private def box30493_4_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram120_run0 0 0 3 5 (-81782999132097) true).map Grid.toRows)
private def box30493_4_gram120_right : Option (Grid 12) := box30493_4_gram120_rightRows.map Grid.ofRows
private theorem box30493_4_gram120_right_eq : splitChild? row30493Orientation.signs box30493_4_gram120_run0 0 0 3 5 (-81782999132097) true = box30493_4_gram120_right := by decide +kernel

private def box30493_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram120_left.bind (run row30493Orientation.signs 32 0x543140317421b360431042105496b075536263525061312064104392b07253626352615260527132703250323251423140318120712031203265215370539532))).map Grid.toRows)
private def box30493_4_gram121_run0 : Option (Grid 12) := box30493_4_gram121_run0Rows.map Grid.ofRows
private theorem box30493_4_gram121_run0_eq : (box30493_4_gram120_left.bind (run row30493Orientation.signs 32 0x543140317421b360431042105496b075536263525061312064104392b07253626352615260527132703250323251423140318120712031203265215370539532)) = box30493_4_gram121_run0 := by decide +kernel

private theorem box30493_4_gram121_run : box30493_4_gram120_left.bind (run row30493Orientation.signs 32 0x543140317421b360431042105496b075536263525061312064104392b07253626352615260527132703250323251423140318120712031203265215370539532) = box30493_4_gram121_run0 :=
  box30493_4_gram121_run0_eq

private def box30493_4_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram121_run0 0 0 3 5 (-105284490357857) false).map Grid.toRows)
private def box30493_4_gram121_left : Option (Grid 12) := box30493_4_gram121_leftRows.map Grid.ofRows
private theorem box30493_4_gram121_left_eq : splitChild? row30493Orientation.signs box30493_4_gram121_run0 0 0 3 5 (-105284490357857) false = box30493_4_gram121_left := by decide +kernel

private def box30493_4_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram121_run0 0 0 3 5 (-105284490357857) true).map Grid.toRows)
private def box30493_4_gram121_right : Option (Grid 12) := box30493_4_gram121_rightRows.map Grid.ofRows
private theorem box30493_4_gram121_right_eq : splitChild? row30493Orientation.signs box30493_4_gram121_run0 0 0 3 5 (-105284490357857) true = box30493_4_gram121_right := by decide +kernel

private def box30493_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram121_left.bind (run row30493Orientation.signs 1 0x3251))).map Grid.toRows)
private def box30493_4_gram122_run0 : Option (Grid 12) := box30493_4_gram122_run0Rows.map Grid.ofRows
private theorem box30493_4_gram122_run0_eq : (box30493_4_gram121_left.bind (run row30493Orientation.signs 1 0x3251)) = box30493_4_gram122_run0 := by decide +kernel

private theorem box30493_4_gram122_run : box30493_4_gram121_left.bind (run row30493Orientation.signs 1 0x3251) = box30493_4_gram122_run0 :=
  box30493_4_gram122_run0_eq

def box30493_4_gram122 : Tree 12 := .close 1 0x3251
private theorem box30493_4_gram122_checked : box30493_4_gram122.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram121_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram122_run (by decide +kernel)

private def box30493_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram121_right.bind (run row30493Orientation.signs 30 0x653263b1b37171b5b1a4a184b163712084bab475b375b85381537562703254717631b8607450312074b5b475b3753265715374926352543142317450))).map Grid.toRows)
private def box30493_4_gram123_run0 : Option (Grid 12) := box30493_4_gram123_run0Rows.map Grid.ofRows
private theorem box30493_4_gram123_run0_eq : (box30493_4_gram121_right.bind (run row30493Orientation.signs 30 0x653263b1b37171b5b1a4a184b163712084bab475b375b85381537562703254717631b8607450312074b5b475b3753265715374926352543142317450)) = box30493_4_gram123_run0 := by decide +kernel

private theorem box30493_4_gram123_run : box30493_4_gram121_right.bind (run row30493Orientation.signs 30 0x653263b1b37171b5b1a4a184b163712084bab475b375b85381537562703254717631b8607450312074b5b475b3753265715374926352543142317450) = box30493_4_gram123_run0 :=
  box30493_4_gram123_run0_eq

def box30493_4_gram123 : Tree 12 := .close 30 0x653263b1b37171b5b1a4a184b163712084bab475b375b85381537562703254717631b8607450312074b5b475b3753265715374926352543142317450
private theorem box30493_4_gram123_checked : box30493_4_gram123.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram121_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram123_run (by decide +kernel)

def box30493_4_gram121 : Tree 12 := .split 32 0x543140317421b360431042105496b075536263525061312064104392b07253626352615260527132703250323251423140318120712031203265215370539532 3 5 (-105284490357857) box30493_4_gram122 box30493_4_gram123
private theorem box30493_4_gram121_checked : box30493_4_gram121.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram120_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram121_run box30493_4_gram121_left_eq box30493_4_gram121_right_eq box30493_4_gram122_checked box30493_4_gram123_checked

private def box30493_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram120_right.bind (run row30493Orientation.signs 3 0xb37532657153))).map Grid.toRows)
private def box30493_4_gram124_run0 : Option (Grid 12) := box30493_4_gram124_run0Rows.map Grid.ofRows
private theorem box30493_4_gram124_run0_eq : (box30493_4_gram120_right.bind (run row30493Orientation.signs 3 0xb37532657153)) = box30493_4_gram124_run0 := by decide +kernel

private theorem box30493_4_gram124_run : box30493_4_gram120_right.bind (run row30493Orientation.signs 3 0xb37532657153) = box30493_4_gram124_run0 :=
  box30493_4_gram124_run0_eq

private def box30493_4_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram124_run0 0 0 2 3 (145955495361107) false).map Grid.toRows)
private def box30493_4_gram124_left : Option (Grid 12) := box30493_4_gram124_leftRows.map Grid.ofRows
private theorem box30493_4_gram124_left_eq : splitChild? row30493Orientation.signs box30493_4_gram124_run0 0 0 2 3 (145955495361107) false = box30493_4_gram124_left := by decide +kernel

private def box30493_4_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram124_run0 0 0 2 3 (145955495361107) true).map Grid.toRows)
private def box30493_4_gram124_right : Option (Grid 12) := box30493_4_gram124_rightRows.map Grid.ofRows
private theorem box30493_4_gram124_right_eq : splitChild? row30493Orientation.signs box30493_4_gram124_run0 0 0 2 3 (145955495361107) true = box30493_4_gram124_right := by decide +kernel

private theorem box30493_4_gram125_run : box30493_4_gram124_left.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram124_left :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram124_left

private def box30493_4_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram124_left 0 0 3 5 (-49843969530004) false).map Grid.toRows)
private def box30493_4_gram125_left : Option (Grid 12) := box30493_4_gram125_leftRows.map Grid.ofRows
private theorem box30493_4_gram125_left_eq : splitChild? row30493Orientation.signs box30493_4_gram124_left 0 0 3 5 (-49843969530004) false = box30493_4_gram125_left := by decide +kernel

private def box30493_4_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram124_left 0 0 3 5 (-49843969530004) true).map Grid.toRows)
private def box30493_4_gram125_right : Option (Grid 12) := box30493_4_gram125_rightRows.map Grid.ofRows
private theorem box30493_4_gram125_right_eq : splitChild? row30493Orientation.signs box30493_4_gram124_left 0 0 3 5 (-49843969530004) true = box30493_4_gram125_right := by decide +kernel

private def box30493_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram125_left.bind (run row30493Orientation.signs 5 0x40313120715321539532))).map Grid.toRows)
private def box30493_4_gram126_run0 : Option (Grid 12) := box30493_4_gram126_run0Rows.map Grid.ofRows
private theorem box30493_4_gram126_run0_eq : (box30493_4_gram125_left.bind (run row30493Orientation.signs 5 0x40313120715321539532)) = box30493_4_gram126_run0 := by decide +kernel

private theorem box30493_4_gram126_run : box30493_4_gram125_left.bind (run row30493Orientation.signs 5 0x40313120715321539532) = box30493_4_gram126_run0 :=
  box30493_4_gram126_run0_eq

private def box30493_4_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram126_run0 0 0 2 3 (128862748330825) false).map Grid.toRows)
private def box30493_4_gram126_left : Option (Grid 12) := box30493_4_gram126_leftRows.map Grid.ofRows
private theorem box30493_4_gram126_left_eq : splitChild? row30493Orientation.signs box30493_4_gram126_run0 0 0 2 3 (128862748330825) false = box30493_4_gram126_left := by decide +kernel

private def box30493_4_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram126_run0 0 0 2 3 (128862748330825) true).map Grid.toRows)
private def box30493_4_gram126_right : Option (Grid 12) := box30493_4_gram126_rightRows.map Grid.ofRows
private theorem box30493_4_gram126_right_eq : splitChild? row30493Orientation.signs box30493_4_gram126_run0 0 0 2 3 (128862748330825) true = box30493_4_gram126_right := by decide +kernel

private def box30493_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram126_left.bind (run row30493Orientation.signs 2 0xb0727032))).map Grid.toRows)
private def box30493_4_gram127_run0 : Option (Grid 12) := box30493_4_gram127_run0Rows.map Grid.ofRows
private theorem box30493_4_gram127_run0_eq : (box30493_4_gram126_left.bind (run row30493Orientation.signs 2 0xb0727032)) = box30493_4_gram127_run0 := by decide +kernel

private theorem box30493_4_gram127_run : box30493_4_gram126_left.bind (run row30493Orientation.signs 2 0xb0727032) = box30493_4_gram127_run0 :=
  box30493_4_gram127_run0_eq

private def box30493_4_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram127_run0 0 0 3 5 (-65813484331051) false).map Grid.toRows)
private def box30493_4_gram127_left : Option (Grid 12) := box30493_4_gram127_leftRows.map Grid.ofRows
private theorem box30493_4_gram127_left_eq : splitChild? row30493Orientation.signs box30493_4_gram127_run0 0 0 3 5 (-65813484331051) false = box30493_4_gram127_left := by decide +kernel

private def box30493_4_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram127_run0 0 0 3 5 (-65813484331051) true).map Grid.toRows)
private def box30493_4_gram127_right : Option (Grid 12) := box30493_4_gram127_rightRows.map Grid.ofRows
private theorem box30493_4_gram127_right_eq : splitChild? row30493Orientation.signs box30493_4_gram127_run0 0 0 3 5 (-65813484331051) true = box30493_4_gram127_right := by decide +kernel

private def box30493_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram127_left.bind (run row30493Orientation.signs 13 0x903164106153403171203120b375816386537153215363529532))).map Grid.toRows)
private def box30493_4_gram128_run0 : Option (Grid 12) := box30493_4_gram128_run0Rows.map Grid.ofRows
private theorem box30493_4_gram128_run0_eq : (box30493_4_gram127_left.bind (run row30493Orientation.signs 13 0x903164106153403171203120b375816386537153215363529532)) = box30493_4_gram128_run0 := by decide +kernel

private theorem box30493_4_gram128_run : box30493_4_gram127_left.bind (run row30493Orientation.signs 13 0x903164106153403171203120b375816386537153215363529532) = box30493_4_gram128_run0 :=
  box30493_4_gram128_run0_eq

private def box30493_4_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram128_run0 0 0 2 3 (120316374815684) false).map Grid.toRows)
private def box30493_4_gram128_left : Option (Grid 12) := box30493_4_gram128_leftRows.map Grid.ofRows
private theorem box30493_4_gram128_left_eq : splitChild? row30493Orientation.signs box30493_4_gram128_run0 0 0 2 3 (120316374815684) false = box30493_4_gram128_left := by decide +kernel

private def box30493_4_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram128_run0 0 0 2 3 (120316374815684) true).map Grid.toRows)
private def box30493_4_gram128_right : Option (Grid 12) := box30493_4_gram128_rightRows.map Grid.ofRows
private theorem box30493_4_gram128_right_eq : splitChild? row30493Orientation.signs box30493_4_gram128_run0 0 0 2 3 (120316374815684) true = box30493_4_gram128_right := by decide +kernel

private def box30493_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram128_left.bind (run row30493Orientation.signs 17 0x87208073872080739571641087536052503287207120b37580935073753290327032))).map Grid.toRows)
private def box30493_4_gram129_run0 : Option (Grid 12) := box30493_4_gram129_run0Rows.map Grid.ofRows
private theorem box30493_4_gram129_run0_eq : (box30493_4_gram128_left.bind (run row30493Orientation.signs 17 0x87208073872080739571641087536052503287207120b37580935073753290327032)) = box30493_4_gram129_run0 := by decide +kernel

private theorem box30493_4_gram129_run : box30493_4_gram128_left.bind (run row30493Orientation.signs 17 0x87208073872080739571641087536052503287207120b37580935073753290327032) = box30493_4_gram129_run0 :=
  box30493_4_gram129_run0_eq

private def box30493_4_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram129_run0 0 0 3 5 (-73798241731574) false).map Grid.toRows)
private def box30493_4_gram129_left : Option (Grid 12) := box30493_4_gram129_leftRows.map Grid.ofRows
private theorem box30493_4_gram129_left_eq : splitChild? row30493Orientation.signs box30493_4_gram129_run0 0 0 3 5 (-73798241731574) false = box30493_4_gram129_left := by decide +kernel

private def box30493_4_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram129_run0 0 0 3 5 (-73798241731574) true).map Grid.toRows)
private def box30493_4_gram129_right : Option (Grid 12) := box30493_4_gram129_rightRows.map Grid.ofRows
private theorem box30493_4_gram129_right_eq : splitChild? row30493Orientation.signs box30493_4_gram129_run0 0 0 3 5 (-73798241731574) true = box30493_4_gram129_right := by decide +kernel

private def box30493_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram129_left.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a1b3a783b163b853a3b1b410a3b8b1a4a184b15381536153b480312084bab496b975b375b0759783b8539853875321536352953275325032))).map Grid.toRows)
private def box30493_4_gram130_run0 : Option (Grid 12) := box30493_4_gram130_run0Rows.map Grid.ofRows
private theorem box30493_4_gram130_run0_eq : (box30493_4_gram129_left.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a1b3a783b163b853a3b1b410a3b8b1a4a184b15381536153b480312084bab496b975b375b0759783b8539853875321536352953275325032)) = box30493_4_gram130_run0 := by decide +kernel

private theorem box30493_4_gram130_run : box30493_4_gram129_left.bind (run row30493Orientation.signs 32 0x81baa1b771b5b1a4a1b3a783b163b853a3b1b410a3b8b1a4a184b15381536153b480312084bab496b975b375b0759783b8539853875321536352953275325032) = box30493_4_gram130_run0 :=
  box30493_4_gram130_run0_eq

def box30493_4_gram130 : Tree 12 := .close 32 0x81baa1b771b5b1a4a1b3a783b163b853a3b1b410a3b8b1a4a184b15381536153b480312084bab496b975b375b0759783b8539853875321536352953275325032
private theorem box30493_4_gram130_checked : box30493_4_gram130.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram129_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram130_run (by decide +kernel)

private def box30493_4_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram129_right.bind (run row30493Orientation.signs 32 0xb163615363b1b371712071b6b1a4a184b163815361532153b480312084bab496b975b375b0759783807350739563b85398538753765321536352753250329531))).map Grid.toRows)
private def box30493_4_gram131_run0 : Option (Grid 12) := box30493_4_gram131_run0Rows.map Grid.ofRows
private theorem box30493_4_gram131_run0_eq : (box30493_4_gram129_right.bind (run row30493Orientation.signs 32 0xb163615363b1b371712071b6b1a4a184b163815361532153b480312084bab496b975b375b0759783807350739563b85398538753765321536352753250329531)) = box30493_4_gram131_run0 := by decide +kernel

private theorem box30493_4_gram131_run : box30493_4_gram129_right.bind (run row30493Orientation.signs 32 0xb163615363b1b371712071b6b1a4a184b163815361532153b480312084bab496b975b375b0759783807350739563b85398538753765321536352753250329531) = box30493_4_gram131_run0 :=
  box30493_4_gram131_run0_eq

def box30493_4_gram131 : Tree 12 := .close 32 0xb163615363b1b371712071b6b1a4a184b163815361532153b480312084bab496b975b375b0759783807350739563b85398538753765321536352753250329531
private theorem box30493_4_gram131_checked : box30493_4_gram131.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram129_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram131_run (by decide +kernel)

def box30493_4_gram129 : Tree 12 := .split 17 0x87208073872080739571641087536052503287207120b37580935073753290327032 3 5 (-73798241731574) box30493_4_gram130 box30493_4_gram131
private theorem box30493_4_gram129_checked : box30493_4_gram129.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram128_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram129_run box30493_4_gram129_left_eq box30493_4_gram129_right_eq box30493_4_gram130_checked box30493_4_gram131_checked

private def box30493_4_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram128_right.bind (run row30493Orientation.signs 32 0x31b6b1a4a1b3b410a3b8b375b075b1a4a184b85381536153849275627631b43142314031b4503120431042105496b375b075b163b063b153615321537562635298327632953270325032763121303120))).map Grid.toRows)
private def box30493_4_gram132_run0 : Option (Grid 12) := box30493_4_gram132_run0Rows.map Grid.ofRows
private theorem box30493_4_gram132_run0_eq : (box30493_4_gram128_right.bind (run row30493Orientation.signs 32 0x31b6b1a4a1b3b410a3b8b375b075b1a4a184b85381536153849275627631b43142314031b4503120431042105496b375b075b163b063b153615321537562635298327632953270325032763121303120)) = box30493_4_gram132_run0 := by decide +kernel

private def box30493_4_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram132_run0.bind (run row30493Orientation.signs 8 0x31b6b1a4a1b3b410a3b8b375b075b1a4))).map Grid.toRows)
private def box30493_4_gram132_run32 : Option (Grid 12) := box30493_4_gram132_run32Rows.map Grid.ofRows
private theorem box30493_4_gram132_run32_eq : (box30493_4_gram132_run0.bind (run row30493Orientation.signs 8 0x31b6b1a4a1b3b410a3b8b375b075b1a4)) = box30493_4_gram132_run32 := by decide +kernel

private theorem box30493_4_gram132_run : box30493_4_gram128_right.bind (run row30493Orientation.signs 40 0x31b6b1a4a1b3b410a3b8b375b075b1a4a184b85381536153849275627631b43142314031b4503120431042105496b375b075b163b063b153615321537562635298327632953270325032763121303120) = box30493_4_gram132_run32 :=
  run_from_eq row30493Orientation.signs 32 8 0x31b6b1a4a1b3b410a3b8b375b075b1a4a184b85381536153849275627631b43142314031b4503120431042105496b375b075b163b063b153615321537562635298327632953270325032763121303120 box30493_4_gram132_run0_eq (box30493_4_gram132_run32_eq)

def box30493_4_gram132 : Tree 12 := .close 40 0x31b6b1a4a1b3b410a3b8b375b075b1a4a184b85381536153849275627631b43142314031b4503120431042105496b375b075b163b063b153615321537562635298327632953270325032763121303120
private theorem box30493_4_gram132_checked : box30493_4_gram132.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram128_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram132_run (by decide +kernel)

def box30493_4_gram128 : Tree 12 := .split 13 0x903164106153403171203120b375816386537153215363529532 2 3 (120316374815684) box30493_4_gram129 box30493_4_gram132
private theorem box30493_4_gram128_checked : box30493_4_gram128.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram127_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram128_run box30493_4_gram128_left_eq box30493_4_gram128_right_eq box30493_4_gram129_checked box30493_4_gram132_checked

private def box30493_4_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram127_right.bind (run row30493Orientation.signs 9 0x81538160b85360525032b375507386536352))).map Grid.toRows)
private def box30493_4_gram133_run0 : Option (Grid 12) := box30493_4_gram133_run0Rows.map Grid.ofRows
private theorem box30493_4_gram133_run0_eq : (box30493_4_gram127_right.bind (run row30493Orientation.signs 9 0x81538160b85360525032b375507386536352)) = box30493_4_gram133_run0 := by decide +kernel

private theorem box30493_4_gram133_run : box30493_4_gram127_right.bind (run row30493Orientation.signs 9 0x81538160b85360525032b375507386536352) = box30493_4_gram133_run0 :=
  box30493_4_gram133_run0_eq

private def box30493_4_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram133_run0 0 0 2 3 (120316374815684) false).map Grid.toRows)
private def box30493_4_gram133_left : Option (Grid 12) := box30493_4_gram133_leftRows.map Grid.ofRows
private theorem box30493_4_gram133_left_eq : splitChild? row30493Orientation.signs box30493_4_gram133_run0 0 0 2 3 (120316374815684) false = box30493_4_gram133_left := by decide +kernel

private def box30493_4_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram133_run0 0 0 2 3 (120316374815684) true).map Grid.toRows)
private def box30493_4_gram133_right : Option (Grid 12) := box30493_4_gram133_rightRows.map Grid.ofRows
private theorem box30493_4_gram133_right_eq : splitChild? row30493Orientation.signs box30493_4_gram133_run0 0 0 2 3 (120316374815684) true = box30493_4_gram133_right := by decide +kernel

private def box30493_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram133_left.bind (run row30493Orientation.signs 32 0x207170517130213071b531b5b1a4a1b3b48084bab496a185a5b38073b953b8538753b1538732405187206410a3b8b375b0758265507395638653615363526052753270325032))).map Grid.toRows)
private def box30493_4_gram134_run0 : Option (Grid 12) := box30493_4_gram134_run0Rows.map Grid.ofRows
private theorem box30493_4_gram134_run0_eq : (box30493_4_gram133_left.bind (run row30493Orientation.signs 32 0x207170517130213071b531b5b1a4a1b3b48084bab496a185a5b38073b953b8538753b1538732405187206410a3b8b375b0758265507395638653615363526052753270325032)) = box30493_4_gram134_run0 := by decide +kernel

private def box30493_4_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram134_run0.bind (run row30493Orientation.signs 3 0x207170517130))).map Grid.toRows)
private def box30493_4_gram134_run32 : Option (Grid 12) := box30493_4_gram134_run32Rows.map Grid.ofRows
private theorem box30493_4_gram134_run32_eq : (box30493_4_gram134_run0.bind (run row30493Orientation.signs 3 0x207170517130)) = box30493_4_gram134_run32 := by decide +kernel

private theorem box30493_4_gram134_run : box30493_4_gram133_left.bind (run row30493Orientation.signs 35 0x207170517130213071b531b5b1a4a1b3b48084bab496a185a5b38073b953b8538753b1538732405187206410a3b8b375b0758265507395638653615363526052753270325032) = box30493_4_gram134_run32 :=
  run_from_eq row30493Orientation.signs 32 3 0x207170517130213071b531b5b1a4a1b3b48084bab496a185a5b38073b953b8538753b1538732405187206410a3b8b375b0758265507395638653615363526052753270325032 box30493_4_gram134_run0_eq (box30493_4_gram134_run32_eq)

def box30493_4_gram134 : Tree 12 := .close 35 0x207170517130213071b531b5b1a4a1b3b48084bab496a185a5b38073b953b8538753b1538732405187206410a3b8b375b0758265507395638653615363526052753270325032
private theorem box30493_4_gram134_checked : box30493_4_gram134.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram133_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram134_run (by decide +kernel)

private def box30493_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram133_right.bind (run row30493Orientation.signs 32 0xb071b061b051b5315021217071b5b1a4a1b3b43171204310b496a185a5b3b953b1538153615321534051953131206410a3b8b3756153215375327032503240313120))).map Grid.toRows)
private def box30493_4_gram135_run0 : Option (Grid 12) := box30493_4_gram135_run0Rows.map Grid.ofRows
private theorem box30493_4_gram135_run0_eq : (box30493_4_gram133_right.bind (run row30493Orientation.signs 32 0xb071b061b051b5315021217071b5b1a4a1b3b43171204310b496a185a5b3b953b1538153615321534051953131206410a3b8b3756153215375327032503240313120)) = box30493_4_gram135_run0 := by decide +kernel

private def box30493_4_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram135_run0.bind (run row30493Orientation.signs 1 0xb071))).map Grid.toRows)
private def box30493_4_gram135_run32 : Option (Grid 12) := box30493_4_gram135_run32Rows.map Grid.ofRows
private theorem box30493_4_gram135_run32_eq : (box30493_4_gram135_run0.bind (run row30493Orientation.signs 1 0xb071)) = box30493_4_gram135_run32 := by decide +kernel

private theorem box30493_4_gram135_run : box30493_4_gram133_right.bind (run row30493Orientation.signs 33 0xb071b061b051b5315021217071b5b1a4a1b3b43171204310b496a185a5b3b953b1538153615321534051953131206410a3b8b3756153215375327032503240313120) = box30493_4_gram135_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xb071b061b051b5315021217071b5b1a4a1b3b43171204310b496a185a5b3b953b1538153615321534051953131206410a3b8b3756153215375327032503240313120 box30493_4_gram135_run0_eq (box30493_4_gram135_run32_eq)

def box30493_4_gram135 : Tree 12 := .close 33 0xb071b061b051b5315021217071b5b1a4a1b3b43171204310b496a185a5b3b953b1538153615321534051953131206410a3b8b3756153215375327032503240313120
private theorem box30493_4_gram135_checked : box30493_4_gram135.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram133_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram135_run (by decide +kernel)

def box30493_4_gram133 : Tree 12 := .split 9 0x81538160b85360525032b375507386536352 2 3 (120316374815684) box30493_4_gram134 box30493_4_gram135
private theorem box30493_4_gram133_checked : box30493_4_gram133.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram127_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram133_run box30493_4_gram133_left_eq box30493_4_gram133_right_eq box30493_4_gram134_checked box30493_4_gram135_checked

def box30493_4_gram127 : Tree 12 := .split 2 0xb0727032 3 5 (-65813484331051) box30493_4_gram128 box30493_4_gram133
private theorem box30493_4_gram127_checked : box30493_4_gram127.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram126_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram127_run box30493_4_gram127_left_eq box30493_4_gram127_right_eq box30493_4_gram128_checked box30493_4_gram133_checked

private def box30493_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram126_right.bind (run row30493Orientation.signs 32 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375b075b1a4a184b163b4538492756276315431423140314310b375815361535492712031204210b07350738163b063865321536352983295327032403121303120))).map Grid.toRows)
private def box30493_4_gram136_run0 : Option (Grid 12) := box30493_4_gram136_run0Rows.map Grid.ofRows
private theorem box30493_4_gram136_run0_eq : (box30493_4_gram126_right.bind (run row30493Orientation.signs 32 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375b075b1a4a184b163b4538492756276315431423140314310b375815361535492712031204210b07350738163b063865321536352983295327032403121303120)) = box30493_4_gram136_run0 := by decide +kernel

private def box30493_4_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram136_run0.bind (run row30493Orientation.signs 11 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375))).map Grid.toRows)
private def box30493_4_gram136_run32 : Option (Grid 12) := box30493_4_gram136_run32Rows.map Grid.ofRows
private theorem box30493_4_gram136_run32_eq : (box30493_4_gram136_run0.bind (run row30493Orientation.signs 11 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375)) = box30493_4_gram136_run32 := by decide +kernel

private theorem box30493_4_gram136_run : box30493_4_gram126_right.bind (run row30493Orientation.signs 43 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375b075b1a4a184b163b4538492756276315431423140314310b375815361535492712031204210b07350738163b063865321536352983295327032403121303120) = box30493_4_gram136_run32 :=
  run_from_eq row30493Orientation.signs 32 11 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375b075b1a4a184b163b4538492756276315431423140314310b375815361535492712031204210b07350738163b063865321536352983295327032403121303120 box30493_4_gram136_run0_eq (box30493_4_gram136_run32_eq)

def box30493_4_gram136 : Tree 12 := .close 43 0x653263b1b37171b5b1a4a1b3b163a341b41043b5b375b075b1a4a184b163b4538492756276315431423140314310b375815361535492712031204210b07350738163b063865321536352983295327032403121303120
private theorem box30493_4_gram136_checked : box30493_4_gram136.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram126_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram136_run (by decide +kernel)

def box30493_4_gram126 : Tree 12 := .split 5 0x40313120715321539532 2 3 (128862748330825) box30493_4_gram127 box30493_4_gram136
private theorem box30493_4_gram126_checked : box30493_4_gram126.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram125_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram126_run box30493_4_gram126_left_eq box30493_4_gram126_right_eq box30493_4_gram127_checked box30493_4_gram136_checked

private theorem box30493_4_gram137_run : box30493_4_gram125_right.bind (run row30493Orientation.signs 0 0x0) = box30493_4_gram125_right :=
  run_from_zero row30493Orientation.signs 0 box30493_4_gram125_right

private def box30493_4_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram125_right 0 0 2 3 (128862748330825) false).map Grid.toRows)
private def box30493_4_gram137_left : Option (Grid 12) := box30493_4_gram137_leftRows.map Grid.ofRows
private theorem box30493_4_gram137_left_eq : splitChild? row30493Orientation.signs box30493_4_gram125_right 0 0 2 3 (128862748330825) false = box30493_4_gram137_left := by decide +kernel

private def box30493_4_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram125_right 0 0 2 3 (128862748330825) true).map Grid.toRows)
private def box30493_4_gram137_right : Option (Grid 12) := box30493_4_gram137_rightRows.map Grid.ofRows
private theorem box30493_4_gram137_right_eq : splitChild? row30493Orientation.signs box30493_4_gram125_right 0 0 2 3 (128862748330825) true = box30493_4_gram137_right := by decide +kernel

private def box30493_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram137_left.bind (run row30493Orientation.signs 14 0x403186b03120a073b072a3b8b853b2534051b3755073215375327032))).map Grid.toRows)
private def box30493_4_gram138_run0 : Option (Grid 12) := box30493_4_gram138_run0Rows.map Grid.ofRows
private theorem box30493_4_gram138_run0_eq : (box30493_4_gram137_left.bind (run row30493Orientation.signs 14 0x403186b03120a073b072a3b8b853b2534051b3755073215375327032)) = box30493_4_gram138_run0 := by decide +kernel

private theorem box30493_4_gram138_run : box30493_4_gram137_left.bind (run row30493Orientation.signs 14 0x403186b03120a073b072a3b8b853b2534051b3755073215375327032) = box30493_4_gram138_run0 :=
  box30493_4_gram138_run0_eq

private def box30493_4_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram138_run0 0 0 3 5 (-33874454728957) false).map Grid.toRows)
private def box30493_4_gram138_left : Option (Grid 12) := box30493_4_gram138_leftRows.map Grid.ofRows
private theorem box30493_4_gram138_left_eq : splitChild? row30493Orientation.signs box30493_4_gram138_run0 0 0 3 5 (-33874454728957) false = box30493_4_gram138_left := by decide +kernel

private def box30493_4_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram138_run0 0 0 3 5 (-33874454728957) true).map Grid.toRows)
private def box30493_4_gram138_right : Option (Grid 12) := box30493_4_gram138_rightRows.map Grid.ofRows
private theorem box30493_4_gram138_right_eq : splitChild? row30493Orientation.signs box30493_4_gram138_run0 0 0 3 5 (-33874454728957) true = box30493_4_gram138_right := by decide +kernel

private def box30493_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram138_left.bind (run row30493Orientation.signs 10 0x216087b36052b375826550738653635275325032))).map Grid.toRows)
private def box30493_4_gram139_run0 : Option (Grid 12) := box30493_4_gram139_run0Rows.map Grid.ofRows
private theorem box30493_4_gram139_run0_eq : (box30493_4_gram138_left.bind (run row30493Orientation.signs 10 0x216087b36052b375826550738653635275325032)) = box30493_4_gram139_run0 := by decide +kernel

private theorem box30493_4_gram139_run : box30493_4_gram138_left.bind (run row30493Orientation.signs 10 0x216087b36052b375826550738653635275325032) = box30493_4_gram139_run0 :=
  box30493_4_gram139_run0_eq

private def box30493_4_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram139_run0 0 0 2 3 (120316374815684) false).map Grid.toRows)
private def box30493_4_gram139_left : Option (Grid 12) := box30493_4_gram139_leftRows.map Grid.ofRows
private theorem box30493_4_gram139_left_eq : splitChild? row30493Orientation.signs box30493_4_gram139_run0 0 0 2 3 (120316374815684) false = box30493_4_gram139_left := by decide +kernel

private def box30493_4_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram139_run0 0 0 2 3 (120316374815684) true).map Grid.toRows)
private def box30493_4_gram139_right : Option (Grid 12) := box30493_4_gram139_rightRows.map Grid.ofRows
private theorem box30493_4_gram139_right_eq : splitChild? row30493Orientation.signs box30493_4_gram139_run0 0 0 2 3 (120316374815684) true = box30493_4_gram139_right := by decide +kernel

private def box30493_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram139_left.bind (run row30493Orientation.signs 27 0xb1a4a1b3b453b153543143803120a185a5b340518160216081205410a3b8b37580735073875321536052873275327032503240313120))).map Grid.toRows)
private def box30493_4_gram140_run0 : Option (Grid 12) := box30493_4_gram140_run0Rows.map Grid.ofRows
private theorem box30493_4_gram140_run0_eq : (box30493_4_gram139_left.bind (run row30493Orientation.signs 27 0xb1a4a1b3b453b153543143803120a185a5b340518160216081205410a3b8b37580735073875321536052873275327032503240313120)) = box30493_4_gram140_run0 := by decide +kernel

private theorem box30493_4_gram140_run : box30493_4_gram139_left.bind (run row30493Orientation.signs 27 0xb1a4a1b3b453b153543143803120a185a5b340518160216081205410a3b8b37580735073875321536052873275327032503240313120) = box30493_4_gram140_run0 :=
  box30493_4_gram140_run0_eq

def box30493_4_gram140 : Tree 12 := .close 27 0xb1a4a1b3b453b153543143803120a185a5b340518160216081205410a3b8b37580735073875321536052873275327032503240313120
private theorem box30493_4_gram140_checked : box30493_4_gram140.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram139_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram140_run (by decide +kernel)

private def box30493_4_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram139_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b153b4803120a3b8a185b375a5b3b563b853215384924051816081204210a3b8b375b0758265807387538653635260529832873275327032503240313120))).map Grid.toRows)
private def box30493_4_gram141_run0 : Option (Grid 12) := box30493_4_gram141_run0Rows.map Grid.ofRows
private theorem box30493_4_gram141_run0_eq : (box30493_4_gram139_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b153b4803120a3b8a185b375a5b3b563b853215384924051816081204210a3b8b375b0758265807387538653635260529832873275327032503240313120)) = box30493_4_gram141_run0 := by decide +kernel

private def box30493_4_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram141_run0.bind (run row30493Orientation.signs 1 0xb1a4))).map Grid.toRows)
private def box30493_4_gram141_run32 : Option (Grid 12) := box30493_4_gram141_run32Rows.map Grid.ofRows
private theorem box30493_4_gram141_run32_eq : (box30493_4_gram141_run0.bind (run row30493Orientation.signs 1 0xb1a4)) = box30493_4_gram141_run32 := by decide +kernel

private theorem box30493_4_gram141_run : box30493_4_gram139_right.bind (run row30493Orientation.signs 33 0xb1a4a1b3b153b4803120a3b8a185b375a5b3b563b853215384924051816081204210a3b8b375b0758265807387538653635260529832873275327032503240313120) = box30493_4_gram141_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xb1a4a1b3b153b4803120a3b8a185b375a5b3b563b853215384924051816081204210a3b8b375b0758265807387538653635260529832873275327032503240313120 box30493_4_gram141_run0_eq (box30493_4_gram141_run32_eq)

def box30493_4_gram141 : Tree 12 := .close 33 0xb1a4a1b3b153b4803120a3b8a185b375a5b3b563b853215384924051816081204210a3b8b375b0758265807387538653635260529832873275327032503240313120
private theorem box30493_4_gram141_checked : box30493_4_gram141.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram139_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram141_run (by decide +kernel)

def box30493_4_gram139 : Tree 12 := .split 10 0x216087b36052b375826550738653635275325032 2 3 (120316374815684) box30493_4_gram140 box30493_4_gram141
private theorem box30493_4_gram139_checked : box30493_4_gram139.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram138_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram139_run box30493_4_gram139_left_eq box30493_4_gram139_right_eq box30493_4_gram140_checked box30493_4_gram141_checked

private def box30493_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram138_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b1534382543131205410421040b8b1a48073215384924382b0728732b480216031204210a3b840b892b6a1768265a7b387b380b3b983b273b073b853715361538492b0726052405186b0a6802160712031204210b375826554935073b063985386537653b253425321536352605275325032))).map Grid.toRows)
private def box30493_4_gram142_run0 : Option (Grid 12) := box30493_4_gram142_run0Rows.map Grid.ofRows
private theorem box30493_4_gram142_run0_eq : (box30493_4_gram138_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453b1534382543131205410421040b8b1a48073215384924382b0728732b480216031204210a3b840b892b6a1768265a7b387b380b3b983b273b073b853715361538492b0726052405186b0a6802160712031204210b375826554935073b063985386537653b253425321536352605275325032)) = box30493_4_gram142_run0 := by decide +kernel

private def box30493_4_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram142_run0.bind (run row30493Orientation.signs 28 0xb1a4a1b3b453b1534382543131205410421040b8b1a48073215384924382b0728732b480216031204210a3b840b892b6a1768265a7b387b3))).map Grid.toRows)
private def box30493_4_gram142_run32 : Option (Grid 12) := box30493_4_gram142_run32Rows.map Grid.ofRows
private theorem box30493_4_gram142_run32_eq : (box30493_4_gram142_run0.bind (run row30493Orientation.signs 28 0xb1a4a1b3b453b1534382543131205410421040b8b1a48073215384924382b0728732b480216031204210a3b840b892b6a1768265a7b387b3)) = box30493_4_gram142_run32 := by decide +kernel

private theorem box30493_4_gram142_run : box30493_4_gram138_right.bind (run row30493Orientation.signs 60 0xb1a4a1b3b453b1534382543131205410421040b8b1a48073215384924382b0728732b480216031204210a3b840b892b6a1768265a7b387b380b3b983b273b073b853715361538492b0726052405186b0a6802160712031204210b375826554935073b063985386537653b253425321536352605275325032) = box30493_4_gram142_run32 :=
  run_from_eq row30493Orientation.signs 32 28 0xb1a4a1b3b453b1534382543131205410421040b8b1a48073215384924382b0728732b480216031204210a3b840b892b6a1768265a7b387b380b3b983b273b073b853715361538492b0726052405186b0a6802160712031204210b375826554935073b063985386537653b253425321536352605275325032 box30493_4_gram142_run0_eq (box30493_4_gram142_run32_eq)

def box30493_4_gram142 : Tree 12 := .close 60 0xb1a4a1b3b453b1534382543131205410421040b8b1a48073215384924382b0728732b480216031204210a3b840b892b6a1768265a7b387b380b3b983b273b073b853715361538492b0726052405186b0a6802160712031204210b375826554935073b063985386537653b253425321536352605275325032
private theorem box30493_4_gram142_checked : box30493_4_gram142.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram138_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram142_run (by decide +kernel)

def box30493_4_gram138 : Tree 12 := .split 14 0x403186b03120a073b072a3b8b853b2534051b3755073215375327032 3 5 (-33874454728957) box30493_4_gram139 box30493_4_gram142
private theorem box30493_4_gram138_checked : box30493_4_gram138.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram137_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram138_run box30493_4_gram138_left_eq box30493_4_gram138_right_eq box30493_4_gram139_checked box30493_4_gram142_checked

private def box30493_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram137_right.bind (run row30493Orientation.signs 3 0x403131202153))).map Grid.toRows)
private def box30493_4_gram143_run0 : Option (Grid 12) := box30493_4_gram143_run0Rows.map Grid.ofRows
private theorem box30493_4_gram143_run0_eq : (box30493_4_gram137_right.bind (run row30493Orientation.signs 3 0x403131202153)) = box30493_4_gram143_run0 := by decide +kernel

private theorem box30493_4_gram143_run : box30493_4_gram137_right.bind (run row30493Orientation.signs 3 0x403131202153) = box30493_4_gram143_run0 :=
  box30493_4_gram143_run0_eq

private def box30493_4_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram143_run0 0 0 3 5 (-33874454728957) false).map Grid.toRows)
private def box30493_4_gram143_left : Option (Grid 12) := box30493_4_gram143_leftRows.map Grid.ofRows
private theorem box30493_4_gram143_left_eq : splitChild? row30493Orientation.signs box30493_4_gram143_run0 0 0 3 5 (-33874454728957) false = box30493_4_gram143_left := by decide +kernel

private def box30493_4_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_4_gram143_run0 0 0 3 5 (-33874454728957) true).map Grid.toRows)
private def box30493_4_gram143_right : Option (Grid 12) := box30493_4_gram143_rightRows.map Grid.ofRows
private theorem box30493_4_gram143_right_eq : splitChild? row30493Orientation.signs box30493_4_gram143_run0 0 0 3 5 (-33874454728957) true = box30493_4_gram143_right := by decide +kernel

private def box30493_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram143_left.bind (run row30493Orientation.signs 27 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453b153a341543143b5543143825461641042106153215340313120b3758265865321536352))).map Grid.toRows)
private def box30493_4_gram144_run0 : Option (Grid 12) := box30493_4_gram144_run0Rows.map Grid.ofRows
private theorem box30493_4_gram144_run0_eq : (box30493_4_gram143_left.bind (run row30493Orientation.signs 27 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453b153a341543143b5543143825461641042106153215340313120b3758265865321536352)) = box30493_4_gram144_run0 := by decide +kernel

private theorem box30493_4_gram144_run : box30493_4_gram143_left.bind (run row30493Orientation.signs 27 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453b153a341543143b5543143825461641042106153215340313120b3758265865321536352) = box30493_4_gram144_run0 :=
  box30493_4_gram144_run0_eq

def box30493_4_gram144 : Tree 12 := .close 27 0xb1a4a1b3a3b1a34143b5b1a4a154a5b3b453b153a341543143b5543143825461641042106153215340313120b3758265865321536352
private theorem box30493_4_gram144_checked : box30493_4_gram144.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram143_left = true :=
  Tree.checkToFrom_close_eq box30493_4_gram144_run (by decide +kernel)

private def box30493_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram143_right.bind (run row30493Orientation.signs 19 0xb1a4a1b3b1a4a154a5b3b453b15354314382546164104210a3b8b375b8536153215363527532))).map Grid.toRows)
private def box30493_4_gram145_run0 : Option (Grid 12) := box30493_4_gram145_run0Rows.map Grid.ofRows
private theorem box30493_4_gram145_run0_eq : (box30493_4_gram143_right.bind (run row30493Orientation.signs 19 0xb1a4a1b3b1a4a154a5b3b453b15354314382546164104210a3b8b375b8536153215363527532)) = box30493_4_gram145_run0 := by decide +kernel

private theorem box30493_4_gram145_run : box30493_4_gram143_right.bind (run row30493Orientation.signs 19 0xb1a4a1b3b1a4a154a5b3b453b15354314382546164104210a3b8b375b8536153215363527532) = box30493_4_gram145_run0 :=
  box30493_4_gram145_run0_eq

def box30493_4_gram145 : Tree 12 := .close 19 0xb1a4a1b3b1a4a154a5b3b453b15354314382546164104210a3b8b375b8536153215363527532
private theorem box30493_4_gram145_checked : box30493_4_gram145.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram143_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram145_run (by decide +kernel)

def box30493_4_gram143 : Tree 12 := .split 3 0x403131202153 3 5 (-33874454728957) box30493_4_gram144 box30493_4_gram145
private theorem box30493_4_gram143_checked : box30493_4_gram143.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram137_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram143_run box30493_4_gram143_left_eq box30493_4_gram143_right_eq box30493_4_gram144_checked box30493_4_gram145_checked

def box30493_4_gram137 : Tree 12 := .split 0 0x0 2 3 (128862748330825) box30493_4_gram138 box30493_4_gram143
private theorem box30493_4_gram137_checked : box30493_4_gram137.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram125_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram137_run box30493_4_gram137_left_eq box30493_4_gram137_right_eq box30493_4_gram138_checked box30493_4_gram143_checked

def box30493_4_gram125 : Tree 12 := .split 0 0x0 3 5 (-49843969530004) box30493_4_gram126 box30493_4_gram137
private theorem box30493_4_gram125_checked : box30493_4_gram125.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram124_left = true :=
  Tree.checkToFrom_split_eq box30493_4_gram125_run box30493_4_gram125_left_eq box30493_4_gram125_right_eq box30493_4_gram126_checked box30493_4_gram137_checked

private def box30493_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram124_right.bind (run row30493Orientation.signs 32 0x635161b05320312050b770b5b075b1a4215353b150b1b061b051b431b1a4b4535431a197a9848492549243824210b075a1848193b15384926152913240315021713031204210b0735073b06342532153635298329532703221303120))).map Grid.toRows)
private def box30493_4_gram146_run0 : Option (Grid 12) := box30493_4_gram146_run0Rows.map Grid.ofRows
private theorem box30493_4_gram146_run0_eq : (box30493_4_gram124_right.bind (run row30493Orientation.signs 32 0x635161b05320312050b770b5b075b1a4215353b150b1b061b051b431b1a4b4535431a197a9848492549243824210b075a1848193b15384926152913240315021713031204210b0735073b06342532153635298329532703221303120)) = box30493_4_gram146_run0 := by decide +kernel

private def box30493_4_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_4_gram146_run0.bind (run row30493Orientation.signs 14 0x635161b05320312050b770b5b075b1a4215353b150b1b061b051b431))).map Grid.toRows)
private def box30493_4_gram146_run32 : Option (Grid 12) := box30493_4_gram146_run32Rows.map Grid.ofRows
private theorem box30493_4_gram146_run32_eq : (box30493_4_gram146_run0.bind (run row30493Orientation.signs 14 0x635161b05320312050b770b5b075b1a4215353b150b1b061b051b431)) = box30493_4_gram146_run32 := by decide +kernel

private theorem box30493_4_gram146_run : box30493_4_gram124_right.bind (run row30493Orientation.signs 46 0x635161b05320312050b770b5b075b1a4215353b150b1b061b051b431b1a4b4535431a197a9848492549243824210b075a1848193b15384926152913240315021713031204210b0735073b06342532153635298329532703221303120) = box30493_4_gram146_run32 :=
  run_from_eq row30493Orientation.signs 32 14 0x635161b05320312050b770b5b075b1a4215353b150b1b061b051b431b1a4b4535431a197a9848492549243824210b075a1848193b15384926152913240315021713031204210b0735073b06342532153635298329532703221303120 box30493_4_gram146_run0_eq (box30493_4_gram146_run32_eq)

def box30493_4_gram146 : Tree 12 := .close 46 0x635161b05320312050b770b5b075b1a4215353b150b1b061b051b431b1a4b4535431a197a9848492549243824210b075a1848193b15384926152913240315021713031204210b0735073b06342532153635298329532703221303120
private theorem box30493_4_gram146_checked : box30493_4_gram146.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram124_right = true :=
  Tree.checkToFrom_close_eq box30493_4_gram146_run (by decide +kernel)

def box30493_4_gram124 : Tree 12 := .split 3 0xb37532657153 2 3 (145955495361107) box30493_4_gram125 box30493_4_gram146
private theorem box30493_4_gram124_checked : box30493_4_gram124.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram120_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram124_run box30493_4_gram124_left_eq box30493_4_gram124_right_eq box30493_4_gram125_checked box30493_4_gram146_checked

def box30493_4_gram120 : Tree 12 := .split 3 0x983221305320 3 5 (-81782999132097) box30493_4_gram121 box30493_4_gram124
theorem box30493_4_gram120_checked : box30493_4_gram120.checkToFrom row30493Orientation.signs (fun _ => false) box30493_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_4_gram120_run box30493_4_gram120_left_eq box30493_4_gram120_right_eq box30493_4_gram121_checked box30493_4_gram124_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
