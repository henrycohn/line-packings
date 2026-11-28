module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box10.Bounds

/-! # Gram checks for row 30243 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30243_10_gram1_run : box30243_10_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_10_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_10_gram0_left

private def box30243_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram0_left 0 0 3 4 (-6415420491205) false).map Grid.toRows)
private def box30243_10_gram1_left : Option (Grid 12) := box30243_10_gram1_leftRows.map Grid.ofRows
private theorem box30243_10_gram1_left_eq : splitChild? row30243Orientation.signs box30243_10_gram0_left 0 0 3 4 (-6415420491205) false = box30243_10_gram1_left := by decide +kernel

private def box30243_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram0_left 0 0 3 4 (-6415420491205) true).map Grid.toRows)
private def box30243_10_gram1_right : Option (Grid 12) := box30243_10_gram1_rightRows.map Grid.ofRows
private theorem box30243_10_gram1_right_eq : splitChild? row30243Orientation.signs box30243_10_gram0_left 0 0 3 4 (-6415420491205) true = box30243_10_gram1_right := by decide +kernel

private def box30243_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram1_left.bind (run row30243Orientation.signs 8 0x31848453543164303184548384534031))).map Grid.toRows)
private def box30243_10_gram2_run0 : Option (Grid 12) := box30243_10_gram2_run0Rows.map Grid.ofRows
private theorem box30243_10_gram2_run0_eq : (box30243_10_gram1_left.bind (run row30243Orientation.signs 8 0x31848453543164303184548384534031)) = box30243_10_gram2_run0 := by decide +kernel

private theorem box30243_10_gram2_run : box30243_10_gram1_left.bind (run row30243Orientation.signs 8 0x31848453543164303184548384534031) = box30243_10_gram2_run0 :=
  box30243_10_gram2_run0_eq

private def box30243_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram2_run0 0 0 1 3 (60974499781534) false).map Grid.toRows)
private def box30243_10_gram2_left : Option (Grid 12) := box30243_10_gram2_leftRows.map Grid.ofRows
private theorem box30243_10_gram2_left_eq : splitChild? row30243Orientation.signs box30243_10_gram2_run0 0 0 1 3 (60974499781534) false = box30243_10_gram2_left := by decide +kernel

private def box30243_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram2_run0 0 0 1 3 (60974499781534) true).map Grid.toRows)
private def box30243_10_gram2_right : Option (Grid 12) := box30243_10_gram2_rightRows.map Grid.ofRows
private theorem box30243_10_gram2_right_eq : splitChild? row30243Orientation.signs box30243_10_gram2_run0 0 0 1 3 (60974499781534) true = box30243_10_gram2_right := by decide +kernel

private def box30243_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram2_left.bind (run row30243Orientation.signs 32 0x64a8a18665436152a68154618631653164a865436152a68154616543615254618631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a8a18665436152a6818631653164a86152a6818631653161206084406365436143863164315431612064a861a8a18460848453a681648143814081a5718031217064bab497a1868175a18474537153a68143818175a18474837183845381537153543140316130))).map Grid.toRows)
private def box30243_10_gram3_run0 : Option (Grid 12) := box30243_10_gram3_run0Rows.map Grid.ofRows
private theorem box30243_10_gram3_run0_eq : (box30243_10_gram2_left.bind (run row30243Orientation.signs 32 0x64a8a18665436152a68154618631653164a865436152a68154616543615254618631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a8a18665436152a6818631653164a86152a6818631653161206084406365436143863164315431612064a861a8a18460848453a681648143814081a5718031217064bab497a1868175a18474537153a68143818175a18474837183845381537153543140316130)) = box30243_10_gram3_run0 := by decide +kernel

private def box30243_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram3_run0.bind (run row30243Orientation.signs 32 0x64a8a18665436152a68154618631653164a865436152a68154616543615254618631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a8a18665436152a6818631653164a86152a6818631653161206084406365436143863164315431))).map Grid.toRows)
private def box30243_10_gram3_run32 : Option (Grid 12) := box30243_10_gram3_run32Rows.map Grid.ofRows
private theorem box30243_10_gram3_run32_eq : (box30243_10_gram3_run0.bind (run row30243Orientation.signs 32 0x64a8a18665436152a68154618631653164a865436152a68154616543615254618631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a8a18665436152a6818631653164a86152a6818631653161206084406365436143863164315431)) = box30243_10_gram3_run32 := by decide +kernel

private def box30243_10_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram3_run32.bind (run row30243Orientation.signs 28 0x64a8a18665436152a68154618631653164a865436152a68154616543615254618631653164a861a865436152a6818631653164a861a86543))).map Grid.toRows)
private def box30243_10_gram3_run64 : Option (Grid 12) := box30243_10_gram3_run64Rows.map Grid.ofRows
private theorem box30243_10_gram3_run64_eq : (box30243_10_gram3_run32.bind (run row30243Orientation.signs 28 0x64a8a18665436152a68154618631653164a865436152a68154616543615254618631653164a861a865436152a6818631653164a861a86543)) = box30243_10_gram3_run64 := by decide +kernel

private theorem box30243_10_gram3_run : box30243_10_gram2_left.bind (run row30243Orientation.signs 92 0x64a8a18665436152a68154618631653164a865436152a68154616543615254618631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a8a18665436152a6818631653164a86152a6818631653161206084406365436143863164315431612064a861a8a18460848453a681648143814081a5718031217064bab497a1868175a18474537153a68143818175a18474837183845381537153543140316130) = box30243_10_gram3_run64 :=
  run_from_eq row30243Orientation.signs 32 60 0x64a8a18665436152a68154618631653164a865436152a68154616543615254618631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a8a18665436152a6818631653164a86152a6818631653161206084406365436143863164315431612064a861a8a18460848453a681648143814081a5718031217064bab497a1868175a18474537153a68143818175a18474837183845381537153543140316130 box30243_10_gram3_run0_eq (run_from_eq row30243Orientation.signs 32 28 0x64a8a18665436152a68154618631653164a865436152a68154616543615254618631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a8a18665436152a6818631653164a86152a6818631653161206084406365436143863164315431 box30243_10_gram3_run32_eq (box30243_10_gram3_run64_eq))

private def box30243_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram3_run64 0 0 3 4 (-39343007509391) false).map Grid.toRows)
private def box30243_10_gram3_left : Option (Grid 12) := box30243_10_gram3_leftRows.map Grid.ofRows
private theorem box30243_10_gram3_left_eq : splitChild? row30243Orientation.signs box30243_10_gram3_run64 0 0 3 4 (-39343007509391) false = box30243_10_gram3_left := by decide +kernel

private def box30243_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram3_run64 0 0 3 4 (-39343007509391) true).map Grid.toRows)
private def box30243_10_gram3_right : Option (Grid 12) := box30243_10_gram3_rightRows.map Grid.ofRows
private theorem box30243_10_gram3_right_eq : splitChild? row30243Orientation.signs box30243_10_gram3_run64 0 0 3 4 (-39343007509391) true = box30243_10_gram3_right := by decide +kernel

private def box30243_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram3_left.bind (run row30243Orientation.signs 10 0x31a4a1843164a354548384536143615264315431))).map Grid.toRows)
private def box30243_10_gram4_run0 : Option (Grid 12) := box30243_10_gram4_run0Rows.map Grid.ofRows
private theorem box30243_10_gram4_run0_eq : (box30243_10_gram3_left.bind (run row30243Orientation.signs 10 0x31a4a1843164a354548384536143615264315431)) = box30243_10_gram4_run0 := by decide +kernel

private theorem box30243_10_gram4_run : box30243_10_gram3_left.bind (run row30243Orientation.signs 10 0x31a4a1843164a354548384536143615264315431) = box30243_10_gram4_run0 :=
  box30243_10_gram4_run0_eq

def box30243_10_gram4 : Tree 12 := .close 10 0x31a4a1843164a354548384536143615264315431
private theorem box30243_10_gram4_checked : box30243_10_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box30243_10_gram4_run (by decide +kernel)

private def box30243_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram3_right.bind (run row30243Orientation.signs 22 0x61436152654254616531421064a8428621868265406384538643654361436152a68186316531643154314270))).map Grid.toRows)
private def box30243_10_gram5_run0 : Option (Grid 12) := box30243_10_gram5_run0Rows.map Grid.ofRows
private theorem box30243_10_gram5_run0_eq : (box30243_10_gram3_right.bind (run row30243Orientation.signs 22 0x61436152654254616531421064a8428621868265406384538643654361436152a68186316531643154314270)) = box30243_10_gram5_run0 := by decide +kernel

private theorem box30243_10_gram5_run : box30243_10_gram3_right.bind (run row30243Orientation.signs 22 0x61436152654254616531421064a8428621868265406384538643654361436152a68186316531643154314270) = box30243_10_gram5_run0 :=
  box30243_10_gram5_run0_eq

def box30243_10_gram5 : Tree 12 := .close 22 0x61436152654254616531421064a8428621868265406384538643654361436152a68186316531643154314270
private theorem box30243_10_gram5_checked : box30243_10_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram5_run (by decide +kernel)

def box30243_10_gram3 : Tree 12 := .split 92 0x64a8a18665436152a68154618631653164a865436152a68154616543615254618631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a865436152a6818631653164a861a8a18665436152a6818631653164a86152a6818631653161206084406365436143863164315431612064a861a8a18460848453a681648143814081a5718031217064bab497a1868175a18474537153a68143818175a18474837183845381537153543140316130 3 4 (-39343007509391) box30243_10_gram4 box30243_10_gram5
private theorem box30243_10_gram3_checked : box30243_10_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram3_run box30243_10_gram3_left_eq box30243_10_gram3_right_eq box30243_10_gram4_checked box30243_10_gram5_checked

private def box30243_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram2_right.bind (run row30243Orientation.signs 11 0x318686a4a684845364536153a6814381653154316130))).map Grid.toRows)
private def box30243_10_gram6_run0 : Option (Grid 12) := box30243_10_gram6_run0Rows.map Grid.ofRows
private theorem box30243_10_gram6_run0_eq : (box30243_10_gram2_right.bind (run row30243Orientation.signs 11 0x318686a4a684845364536153a6814381653154316130)) = box30243_10_gram6_run0 := by decide +kernel

private theorem box30243_10_gram6_run : box30243_10_gram2_right.bind (run row30243Orientation.signs 11 0x318686a4a684845364536153a6814381653154316130) = box30243_10_gram6_run0 :=
  box30243_10_gram6_run0_eq

def box30243_10_gram6 : Tree 12 := .close 11 0x318686a4a684845364536153a6814381653154316130
private theorem box30243_10_gram6_checked : box30243_10_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram6_run (by decide +kernel)

def box30243_10_gram2 : Tree 12 := .split 8 0x31848453543164303184548384534031 1 3 (60974499781534) box30243_10_gram3 box30243_10_gram6
private theorem box30243_10_gram2_checked : box30243_10_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram2_run box30243_10_gram2_left_eq box30243_10_gram2_right_eq box30243_10_gram3_checked box30243_10_gram6_checked

private theorem box30243_10_gram7_run : box30243_10_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_10_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_10_gram1_right

private def box30243_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram1_right 0 0 1 3 (82388743978617) false).map Grid.toRows)
private def box30243_10_gram7_left : Option (Grid 12) := box30243_10_gram7_leftRows.map Grid.ofRows
private theorem box30243_10_gram7_left_eq : splitChild? row30243Orientation.signs box30243_10_gram1_right 0 0 1 3 (82388743978617) false = box30243_10_gram7_left := by decide +kernel

private def box30243_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram1_right 0 0 1 3 (82388743978617) true).map Grid.toRows)
private def box30243_10_gram7_right : Option (Grid 12) := box30243_10_gram7_rightRows.map Grid.ofRows
private theorem box30243_10_gram7_right_eq : splitChild? row30243Orientation.signs box30243_10_gram1_right 0 0 1 3 (82388743978617) true = box30243_10_gram7_right := by decide +kernel

private def box30243_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram7_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_10_gram8_run0 : Option (Grid 12) := box30243_10_gram8_run0Rows.map Grid.ofRows
private theorem box30243_10_gram8_run0_eq : (box30243_10_gram7_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_10_gram8_run0 := by decide +kernel

private theorem box30243_10_gram8_run : box30243_10_gram7_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_10_gram8_run0 :=
  box30243_10_gram8_run0_eq

private def box30243_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram8_run0 0 0 3 4 (29295762609791) false).map Grid.toRows)
private def box30243_10_gram8_left : Option (Grid 12) := box30243_10_gram8_leftRows.map Grid.ofRows
private theorem box30243_10_gram8_left_eq : splitChild? row30243Orientation.signs box30243_10_gram8_run0 0 0 3 4 (29295762609791) false = box30243_10_gram8_left := by decide +kernel

private def box30243_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram8_run0 0 0 3 4 (29295762609791) true).map Grid.toRows)
private def box30243_10_gram8_right : Option (Grid 12) := box30243_10_gram8_rightRows.map Grid.ofRows
private theorem box30243_10_gram8_right_eq : splitChild? row30243Orientation.signs box30243_10_gram8_run0 0 0 3 4 (29295762609791) true = box30243_10_gram8_right := by decide +kernel

private theorem box30243_10_gram9_run : box30243_10_gram8_left.bind (run row30243Orientation.signs 0 0x0) = box30243_10_gram8_left :=
  run_from_zero row30243Orientation.signs 0 box30243_10_gram8_left

private def box30243_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram8_left 0 0 1 3 (53397231421433) false).map Grid.toRows)
private def box30243_10_gram9_left : Option (Grid 12) := box30243_10_gram9_leftRows.map Grid.ofRows
private theorem box30243_10_gram9_left_eq : splitChild? row30243Orientation.signs box30243_10_gram8_left 0 0 1 3 (53397231421433) false = box30243_10_gram9_left := by decide +kernel

private def box30243_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram8_left 0 0 1 3 (53397231421433) true).map Grid.toRows)
private def box30243_10_gram9_right : Option (Grid 12) := box30243_10_gram9_rightRows.map Grid.ofRows
private theorem box30243_10_gram9_right_eq : splitChild? row30243Orientation.signs box30243_10_gram8_left 0 0 1 3 (53397231421433) true = box30243_10_gram9_right := by decide +kernel

private def box30243_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram9_left.bind (run row30243Orientation.signs 17 0x64baa681a186a18421706430b49781759384a574a174845374537153543140316130))).map Grid.toRows)
private def box30243_10_gram10_run0 : Option (Grid 12) := box30243_10_gram10_run0Rows.map Grid.ofRows
private theorem box30243_10_gram10_run0_eq : (box30243_10_gram9_left.bind (run row30243Orientation.signs 17 0x64baa681a186a18421706430b49781759384a574a174845374537153543140316130)) = box30243_10_gram10_run0 := by decide +kernel

private theorem box30243_10_gram10_run : box30243_10_gram9_left.bind (run row30243Orientation.signs 17 0x64baa681a186a18421706430b49781759384a574a174845374537153543140316130) = box30243_10_gram10_run0 :=
  box30243_10_gram10_run0_eq

private def box30243_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram10_run0 0 0 3 4 (11440171059293) false).map Grid.toRows)
private def box30243_10_gram10_left : Option (Grid 12) := box30243_10_gram10_leftRows.map Grid.ofRows
private theorem box30243_10_gram10_left_eq : splitChild? row30243Orientation.signs box30243_10_gram10_run0 0 0 3 4 (11440171059293) false = box30243_10_gram10_left := by decide +kernel

private def box30243_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram10_run0 0 0 3 4 (11440171059293) true).map Grid.toRows)
private def box30243_10_gram10_right : Option (Grid 12) := box30243_10_gram10_rightRows.map Grid.ofRows
private theorem box30243_10_gram10_right_eq : splitChild? row30243Orientation.signs box30243_10_gram10_run0 0 0 3 4 (11440171059293) true = box30243_10_gram10_right := by decide +kernel

private def box30243_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram10_left.bind (run row30243Orientation.signs 32 0x5043546250626052654264316120421064a84286826540638643654360436052a68164314270612064a8605386436543a681863164ba61a8b497a684a184845374535043643154314031))).map Grid.toRows)
private def box30243_10_gram11_run0 : Option (Grid 12) := box30243_10_gram11_run0Rows.map Grid.ofRows
private theorem box30243_10_gram11_run0_eq : (box30243_10_gram10_left.bind (run row30243Orientation.signs 32 0x5043546250626052654264316120421064a84286826540638643654360436052a68164314270612064a8605386436543a681863164ba61a8b497a684a184845374535043643154314031)) = box30243_10_gram11_run0 := by decide +kernel

private def box30243_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram11_run0.bind (run row30243Orientation.signs 5 0x50435462506260526542))).map Grid.toRows)
private def box30243_10_gram11_run32 : Option (Grid 12) := box30243_10_gram11_run32Rows.map Grid.ofRows
private theorem box30243_10_gram11_run32_eq : (box30243_10_gram11_run0.bind (run row30243Orientation.signs 5 0x50435462506260526542)) = box30243_10_gram11_run32 := by decide +kernel

private theorem box30243_10_gram11_run : box30243_10_gram10_left.bind (run row30243Orientation.signs 37 0x5043546250626052654264316120421064a84286826540638643654360436052a68164314270612064a8605386436543a681863164ba61a8b497a684a184845374535043643154314031) = box30243_10_gram11_run32 :=
  run_from_eq row30243Orientation.signs 32 5 0x5043546250626052654264316120421064a84286826540638643654360436052a68164314270612064a8605386436543a681863164ba61a8b497a684a184845374535043643154314031 box30243_10_gram11_run0_eq (box30243_10_gram11_run32_eq)

def box30243_10_gram11 : Tree 12 := .close 37 0x5043546250626052654264316120421064a84286826540638643654360436052a68164314270612064a8605386436543a681863164ba61a8b497a684a184845374535043643154314031
private theorem box30243_10_gram11_checked : box30243_10_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box30243_10_gram11_run (by decide +kernel)

private def box30243_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram10_right.bind (run row30243Orientation.signs 32 0xa354a57391439381a354a57391439381a354a57391439381a354a57360536543914393819143938164ba9143a681938161a8b497a174a3547453914350415431))).map Grid.toRows)
private def box30243_10_gram12_run0 : Option (Grid 12) := box30243_10_gram12_run0Rows.map Grid.ofRows
private theorem box30243_10_gram12_run0_eq : (box30243_10_gram10_right.bind (run row30243Orientation.signs 32 0xa354a57391439381a354a57391439381a354a57391439381a354a57360536543914393819143938164ba9143a681938161a8b497a174a3547453914350415431)) = box30243_10_gram12_run0 := by decide +kernel

private theorem box30243_10_gram12_run : box30243_10_gram10_right.bind (run row30243Orientation.signs 32 0xa354a57391439381a354a57391439381a354a57391439381a354a57360536543914393819143938164ba9143a681938161a8b497a174a3547453914350415431) = box30243_10_gram12_run0 :=
  box30243_10_gram12_run0_eq

private def box30243_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram12_run0 0 0 1 3 (38901475142841) false).map Grid.toRows)
private def box30243_10_gram12_left : Option (Grid 12) := box30243_10_gram12_leftRows.map Grid.ofRows
private theorem box30243_10_gram12_left_eq : splitChild? row30243Orientation.signs box30243_10_gram12_run0 0 0 1 3 (38901475142841) false = box30243_10_gram12_left := by decide +kernel

private def box30243_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram12_run0 0 0 1 3 (38901475142841) true).map Grid.toRows)
private def box30243_10_gram12_right : Option (Grid 12) := box30243_10_gram12_rightRows.map Grid.ofRows
private theorem box30243_10_gram12_right_eq : splitChild? row30243Orientation.signs box30243_10_gram12_run0 0 0 1 3 (38901475142841) true = box30243_10_gram12_right := by decide +kernel

private def box30243_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram12_left.bind (run row30243Orientation.signs 19 0x96baa6b9a9b6a981a68196819631863161a88175a174a1547453715391439381863154316130))).map Grid.toRows)
private def box30243_10_gram13_run0 : Option (Grid 12) := box30243_10_gram13_run0Rows.map Grid.ofRows
private theorem box30243_10_gram13_run0_eq : (box30243_10_gram12_left.bind (run row30243Orientation.signs 19 0x96baa6b9a9b6a981a68196819631863161a88175a174a1547453715391439381863154316130)) = box30243_10_gram13_run0 := by decide +kernel

private theorem box30243_10_gram13_run : box30243_10_gram12_left.bind (run row30243Orientation.signs 19 0x96baa6b9a9b6a981a68196819631863161a88175a174a1547453715391439381863154316130) = box30243_10_gram13_run0 :=
  box30243_10_gram13_run0_eq

def box30243_10_gram13 : Tree 12 := .close 19 0x96baa6b9a9b6a981a68196819631863161a88175a174a1547453715391439381863154316130
private theorem box30243_10_gram13_checked : box30243_10_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box30243_10_gram13_run (by decide +kernel)

private def box30243_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram12_right.bind (run row30243Orientation.signs 17 0x918797b6b7a6817576a4a67396737653745371539381963176316531643154316130))).map Grid.toRows)
private def box30243_10_gram14_run0 : Option (Grid 12) := box30243_10_gram14_run0Rows.map Grid.ofRows
private theorem box30243_10_gram14_run0_eq : (box30243_10_gram12_right.bind (run row30243Orientation.signs 17 0x918797b6b7a6817576a4a67396737653745371539381963176316531643154316130)) = box30243_10_gram14_run0 := by decide +kernel

private theorem box30243_10_gram14_run : box30243_10_gram12_right.bind (run row30243Orientation.signs 17 0x918797b6b7a6817576a4a67396737653745371539381963176316531643154316130) = box30243_10_gram14_run0 :=
  box30243_10_gram14_run0_eq

def box30243_10_gram14 : Tree 12 := .close 17 0x918797b6b7a6817576a4a67396737653745371539381963176316531643154316130
private theorem box30243_10_gram14_checked : box30243_10_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram14_run (by decide +kernel)

def box30243_10_gram12 : Tree 12 := .split 32 0xa354a57391439381a354a57391439381a354a57391439381a354a57360536543914393819143938164ba9143a681938161a8b497a174a3547453914350415431 1 3 (38901475142841) box30243_10_gram13 box30243_10_gram14
private theorem box30243_10_gram12_checked : box30243_10_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box30243_10_gram12_run box30243_10_gram12_left_eq box30243_10_gram12_right_eq box30243_10_gram13_checked box30243_10_gram14_checked

def box30243_10_gram10 : Tree 12 := .split 17 0x64baa681a186a18421706430b49781759384a574a174845374537153543140316130 3 4 (11440171059293) box30243_10_gram11 box30243_10_gram12
private theorem box30243_10_gram10_checked : box30243_10_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram10_run box30243_10_gram10_left_eq box30243_10_gram10_right_eq box30243_10_gram11_checked box30243_10_gram12_checked

private def box30243_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram9_right.bind (run row30243Orientation.signs 32 0x40a774a6a086a87676a4a084a6738673a063706340637653604374a1a6817681a381a3416531643180316430613064bab497a1868175a18486538453745381537153615360535043a6816531543140316130))).map Grid.toRows)
private def box30243_10_gram15_run0 : Option (Grid 12) := box30243_10_gram15_run0Rows.map Grid.ofRows
private theorem box30243_10_gram15_run0_eq : (box30243_10_gram9_right.bind (run row30243Orientation.signs 32 0x40a774a6a086a87676a4a084a6738673a063706340637653604374a1a6817681a381a3416531643180316430613064bab497a1868175a18486538453745381537153615360535043a6816531543140316130)) = box30243_10_gram15_run0 := by decide +kernel

private def box30243_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram15_run0.bind (run row30243Orientation.signs 9 0x40a774a6a086a87676a4a084a6738673a063))).map Grid.toRows)
private def box30243_10_gram15_run32 : Option (Grid 12) := box30243_10_gram15_run32Rows.map Grid.ofRows
private theorem box30243_10_gram15_run32_eq : (box30243_10_gram15_run0.bind (run row30243Orientation.signs 9 0x40a774a6a086a87676a4a084a6738673a063)) = box30243_10_gram15_run32 := by decide +kernel

private theorem box30243_10_gram15_run : box30243_10_gram9_right.bind (run row30243Orientation.signs 41 0x40a774a6a086a87676a4a084a6738673a063706340637653604374a1a6817681a381a3416531643180316430613064bab497a1868175a18486538453745381537153615360535043a6816531543140316130) = box30243_10_gram15_run32 :=
  run_from_eq row30243Orientation.signs 32 9 0x40a774a6a086a87676a4a084a6738673a063706340637653604374a1a6817681a381a3416531643180316430613064bab497a1868175a18486538453745381537153615360535043a6816531543140316130 box30243_10_gram15_run0_eq (box30243_10_gram15_run32_eq)

def box30243_10_gram15 : Tree 12 := .close 41 0x40a774a6a086a87676a4a084a6738673a063706340637653604374a1a6817681a381a3416531643180316430613064bab497a1868175a18486538453745381537153615360535043a6816531543140316130
private theorem box30243_10_gram15_checked : box30243_10_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram15_run (by decide +kernel)

def box30243_10_gram9 : Tree 12 := .split 0 0x0 1 3 (53397231421433) box30243_10_gram10 box30243_10_gram15
private theorem box30243_10_gram9_checked : box30243_10_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram9_run box30243_10_gram9_left_eq box30243_10_gram9_right_eq box30243_10_gram10_checked box30243_10_gram15_checked

private def box30243_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram8_right.bind (run row30243Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box30243_10_gram16_run0 : Option (Grid 12) := box30243_10_gram16_run0Rows.map Grid.ofRows
private theorem box30243_10_gram16_run0_eq : (box30243_10_gram8_right.bind (run row30243Orientation.signs 2 0x64304031)) = box30243_10_gram16_run0 := by decide +kernel

private theorem box30243_10_gram16_run : box30243_10_gram8_right.bind (run row30243Orientation.signs 2 0x64304031) = box30243_10_gram16_run0 :=
  box30243_10_gram16_run0_eq

private def box30243_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram16_run0 0 0 1 3 (53397231421433) false).map Grid.toRows)
private def box30243_10_gram16_left : Option (Grid 12) := box30243_10_gram16_leftRows.map Grid.ofRows
private theorem box30243_10_gram16_left_eq : splitChild? row30243Orientation.signs box30243_10_gram16_run0 0 0 1 3 (53397231421433) false = box30243_10_gram16_left := by decide +kernel

private def box30243_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram16_run0 0 0 1 3 (53397231421433) true).map Grid.toRows)
private def box30243_10_gram16_right : Option (Grid 12) := box30243_10_gram16_rightRows.map Grid.ofRows
private theorem box30243_10_gram16_right_eq : splitChild? row30243Orientation.signs box30243_10_gram16_run0 0 0 1 3 (53397231421433) true = box30243_10_gram16_right := by decide +kernel

private def box30243_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram16_left.bind (run row30243Orientation.signs 6 0x217064308175918471534031))).map Grid.toRows)
private def box30243_10_gram17_run0 : Option (Grid 12) := box30243_10_gram17_run0Rows.map Grid.ofRows
private theorem box30243_10_gram17_run0_eq : (box30243_10_gram16_left.bind (run row30243Orientation.signs 6 0x217064308175918471534031)) = box30243_10_gram17_run0 := by decide +kernel

private theorem box30243_10_gram17_run : box30243_10_gram16_left.bind (run row30243Orientation.signs 6 0x217064308175918471534031) = box30243_10_gram17_run0 :=
  box30243_10_gram17_run0_eq

private def box30243_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram17_run0 0 0 3 4 (47151354160289) false).map Grid.toRows)
private def box30243_10_gram17_left : Option (Grid 12) := box30243_10_gram17_leftRows.map Grid.ofRows
private theorem box30243_10_gram17_left_eq : splitChild? row30243Orientation.signs box30243_10_gram17_run0 0 0 3 4 (47151354160289) false = box30243_10_gram17_left := by decide +kernel

private def box30243_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram17_run0 0 0 3 4 (47151354160289) true).map Grid.toRows)
private def box30243_10_gram17_right : Option (Grid 12) := box30243_10_gram17_rightRows.map Grid.ofRows
private theorem box30243_10_gram17_right_eq : splitChild? row30243Orientation.signs box30243_10_gram17_run0 0 0 3 4 (47151354160289) true = box30243_10_gram17_right := by decide +kernel

private def box30243_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram17_left.bind (run row30243Orientation.signs 32 0xa354a5739143a9819381a354a57391439381a354a573914393819143938191439381a3549143938191439381a341a574a174a1547453605391435043938154314031))).map Grid.toRows)
private def box30243_10_gram18_run0 : Option (Grid 12) := box30243_10_gram18_run0Rows.map Grid.ofRows
private theorem box30243_10_gram18_run0_eq : (box30243_10_gram17_left.bind (run row30243Orientation.signs 32 0xa354a5739143a9819381a354a57391439381a354a573914393819143938191439381a3549143938191439381a341a574a174a1547453605391435043938154314031)) = box30243_10_gram18_run0 := by decide +kernel

private def box30243_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram18_run0.bind (run row30243Orientation.signs 1 0xa354))).map Grid.toRows)
private def box30243_10_gram18_run32 : Option (Grid 12) := box30243_10_gram18_run32Rows.map Grid.ofRows
private theorem box30243_10_gram18_run32_eq : (box30243_10_gram18_run0.bind (run row30243Orientation.signs 1 0xa354)) = box30243_10_gram18_run32 := by decide +kernel

private theorem box30243_10_gram18_run : box30243_10_gram17_left.bind (run row30243Orientation.signs 33 0xa354a5739143a9819381a354a57391439381a354a573914393819143938191439381a3549143938191439381a341a574a174a1547453605391435043938154314031) = box30243_10_gram18_run32 :=
  run_from_eq row30243Orientation.signs 32 1 0xa354a5739143a9819381a354a57391439381a354a573914393819143938191439381a3549143938191439381a341a574a174a1547453605391435043938154314031 box30243_10_gram18_run0_eq (box30243_10_gram18_run32_eq)

private def box30243_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram18_run32 0 0 1 3 (38901475142841) false).map Grid.toRows)
private def box30243_10_gram18_left : Option (Grid 12) := box30243_10_gram18_leftRows.map Grid.ofRows
private theorem box30243_10_gram18_left_eq : splitChild? row30243Orientation.signs box30243_10_gram18_run32 0 0 1 3 (38901475142841) false = box30243_10_gram18_left := by decide +kernel

private def box30243_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram18_run32 0 0 1 3 (38901475142841) true).map Grid.toRows)
private def box30243_10_gram18_right : Option (Grid 12) := box30243_10_gram18_rightRows.map Grid.ofRows
private theorem box30243_10_gram18_right_eq : splitChild? row30243Orientation.signs box30243_10_gram18_run32 0 0 1 3 (38901475142841) true = box30243_10_gram18_right := by decide +kernel

private def box30243_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram18_left.bind (run row30243Orientation.signs 32 0x8653654365428691427096ba64baa6b9b4a9a9b67093a973654391439781a68193819081a34196318631643190318031421061a88175a174a354a154a573745371539143a6819381a3418631543140316130))).map Grid.toRows)
private def box30243_10_gram19_run0 : Option (Grid 12) := box30243_10_gram19_run0Rows.map Grid.ofRows
private theorem box30243_10_gram19_run0_eq : (box30243_10_gram18_left.bind (run row30243Orientation.signs 32 0x8653654365428691427096ba64baa6b9b4a9a9b67093a973654391439781a68193819081a34196318631643190318031421061a88175a174a354a154a573745371539143a6819381a3418631543140316130)) = box30243_10_gram19_run0 := by decide +kernel

private def box30243_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram19_run0.bind (run row30243Orientation.signs 9 0x8653654365428691427096ba64baa6b9b4a9))).map Grid.toRows)
private def box30243_10_gram19_run32 : Option (Grid 12) := box30243_10_gram19_run32Rows.map Grid.ofRows
private theorem box30243_10_gram19_run32_eq : (box30243_10_gram19_run0.bind (run row30243Orientation.signs 9 0x8653654365428691427096ba64baa6b9b4a9)) = box30243_10_gram19_run32 := by decide +kernel

private theorem box30243_10_gram19_run : box30243_10_gram18_left.bind (run row30243Orientation.signs 41 0x8653654365428691427096ba64baa6b9b4a9a9b67093a973654391439781a68193819081a34196318631643190318031421061a88175a174a354a154a573745371539143a6819381a3418631543140316130) = box30243_10_gram19_run32 :=
  run_from_eq row30243Orientation.signs 32 9 0x8653654365428691427096ba64baa6b9b4a9a9b67093a973654391439781a68193819081a34196318631643190318031421061a88175a174a354a154a573745371539143a6819381a3418631543140316130 box30243_10_gram19_run0_eq (box30243_10_gram19_run32_eq)

def box30243_10_gram19 : Tree 12 := .close 41 0x8653654365428691427096ba64baa6b9b4a9a9b67093a973654391439781a68193819081a34196318631643190318031421061a88175a174a354a154a573745371539143a6819381a3418631543140316130
private theorem box30243_10_gram19_checked : box30243_10_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box30243_10_gram19_run (by decide +kernel)

private def box30243_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram18_right.bind (run row30243Orientation.signs 20 0x91a8a197a9b6a18697858175a174a673967386737653745371537643954393816531643154316130))).map Grid.toRows)
private def box30243_10_gram20_run0 : Option (Grid 12) := box30243_10_gram20_run0Rows.map Grid.ofRows
private theorem box30243_10_gram20_run0_eq : (box30243_10_gram18_right.bind (run row30243Orientation.signs 20 0x91a8a197a9b6a18697858175a174a673967386737653745371537643954393816531643154316130)) = box30243_10_gram20_run0 := by decide +kernel

private theorem box30243_10_gram20_run : box30243_10_gram18_right.bind (run row30243Orientation.signs 20 0x91a8a197a9b6a18697858175a174a673967386737653745371537643954393816531643154316130) = box30243_10_gram20_run0 :=
  box30243_10_gram20_run0_eq

def box30243_10_gram20 : Tree 12 := .close 20 0x91a8a197a9b6a18697858175a174a673967386737653745371537643954393816531643154316130
private theorem box30243_10_gram20_checked : box30243_10_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram20_run (by decide +kernel)

def box30243_10_gram18 : Tree 12 := .split 33 0xa354a5739143a9819381a354a57391439381a354a573914393819143938191439381a3549143938191439381a341a574a174a1547453605391435043938154314031 1 3 (38901475142841) box30243_10_gram19 box30243_10_gram20
private theorem box30243_10_gram18_checked : box30243_10_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram18_run box30243_10_gram18_left_eq box30243_10_gram18_right_eq box30243_10_gram19_checked box30243_10_gram20_checked

private def box30243_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram17_right.bind (run row30243Orientation.signs 19 0x9143a981938191439381914393819143938191439381a1747453605391435043938154314031))).map Grid.toRows)
private def box30243_10_gram21_run0 : Option (Grid 12) := box30243_10_gram21_run0Rows.map Grid.ofRows
private theorem box30243_10_gram21_run0_eq : (box30243_10_gram17_right.bind (run row30243Orientation.signs 19 0x9143a981938191439381914393819143938191439381a1747453605391435043938154314031)) = box30243_10_gram21_run0 := by decide +kernel

private theorem box30243_10_gram21_run : box30243_10_gram17_right.bind (run row30243Orientation.signs 19 0x9143a981938191439381914393819143938191439381a1747453605391435043938154314031) = box30243_10_gram21_run0 :=
  box30243_10_gram21_run0_eq

private def box30243_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram21_run0 0 0 1 3 (38901475142841) false).map Grid.toRows)
private def box30243_10_gram21_left : Option (Grid 12) := box30243_10_gram21_leftRows.map Grid.ofRows
private theorem box30243_10_gram21_left_eq : splitChild? row30243Orientation.signs box30243_10_gram21_run0 0 0 1 3 (38901475142841) false = box30243_10_gram21_left := by decide +kernel

private def box30243_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram21_run0 0 0 1 3 (38901475142841) true).map Grid.toRows)
private def box30243_10_gram21_right : Option (Grid 12) := box30243_10_gram21_rightRows.map Grid.ofRows
private theorem box30243_10_gram21_right_eq : splitChild? row30243Orientation.signs box30243_10_gram21_run0 0 0 1 3 (38901475142841) true = box30243_10_gram21_right := by decide +kernel

private def box30243_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram21_left.bind (run row30243Orientation.signs 32 0xa197a9b6a1869785a654654296319531427096ba64baa6b9a9b6a9747093a97395439781a6819381a34196314210b4a88175a574a174845374537153654391439043938186316431543140316130))).map Grid.toRows)
private def box30243_10_gram22_run0 : Option (Grid 12) := box30243_10_gram22_run0Rows.map Grid.ofRows
private theorem box30243_10_gram22_run0_eq : (box30243_10_gram21_left.bind (run row30243Orientation.signs 32 0xa197a9b6a1869785a654654296319531427096ba64baa6b9a9b6a9747093a97395439781a6819381a34196314210b4a88175a574a174845374537153654391439043938186316431543140316130)) = box30243_10_gram22_run0 := by decide +kernel

private def box30243_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram22_run0.bind (run row30243Orientation.signs 7 0xa197a9b6a1869785a65465429631))).map Grid.toRows)
private def box30243_10_gram22_run32 : Option (Grid 12) := box30243_10_gram22_run32Rows.map Grid.ofRows
private theorem box30243_10_gram22_run32_eq : (box30243_10_gram22_run0.bind (run row30243Orientation.signs 7 0xa197a9b6a1869785a65465429631)) = box30243_10_gram22_run32 := by decide +kernel

private theorem box30243_10_gram22_run : box30243_10_gram21_left.bind (run row30243Orientation.signs 39 0xa197a9b6a1869785a654654296319531427096ba64baa6b9a9b6a9747093a97395439781a6819381a34196314210b4a88175a574a174845374537153654391439043938186316431543140316130) = box30243_10_gram22_run32 :=
  run_from_eq row30243Orientation.signs 32 7 0xa197a9b6a1869785a654654296319531427096ba64baa6b9a9b6a9747093a97395439781a6819381a34196314210b4a88175a574a174845374537153654391439043938186316431543140316130 box30243_10_gram22_run0_eq (box30243_10_gram22_run32_eq)

def box30243_10_gram22 : Tree 12 := .close 39 0xa197a9b6a1869785a654654296319531427096ba64baa6b9a9b6a9747093a97395439781a6819381a34196314210b4a88175a574a174845374537153654391439043938186316431543140316130
private theorem box30243_10_gram22_checked : box30243_10_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box30243_10_gram22_run (by decide +kernel)

private def box30243_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram21_right.bind (run row30243Orientation.signs 26 0xa861a6416431613064baa6b9b4a961a8a9b6a1868175a174608396738673765374537153a6817681938186316531543180316130))).map Grid.toRows)
private def box30243_10_gram23_run0 : Option (Grid 12) := box30243_10_gram23_run0Rows.map Grid.ofRows
private theorem box30243_10_gram23_run0_eq : (box30243_10_gram21_right.bind (run row30243Orientation.signs 26 0xa861a6416431613064baa6b9b4a961a8a9b6a1868175a174608396738673765374537153a6817681938186316531543180316130)) = box30243_10_gram23_run0 := by decide +kernel

private theorem box30243_10_gram23_run : box30243_10_gram21_right.bind (run row30243Orientation.signs 26 0xa861a6416431613064baa6b9b4a961a8a9b6a1868175a174608396738673765374537153a6817681938186316531543180316130) = box30243_10_gram23_run0 :=
  box30243_10_gram23_run0_eq

def box30243_10_gram23 : Tree 12 := .close 26 0xa861a6416431613064baa6b9b4a961a8a9b6a1868175a174608396738673765374537153a6817681938186316531543180316130
private theorem box30243_10_gram23_checked : box30243_10_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram23_run (by decide +kernel)

def box30243_10_gram21 : Tree 12 := .split 19 0x9143a981938191439381914393819143938191439381a1747453605391435043938154314031 1 3 (38901475142841) box30243_10_gram22 box30243_10_gram23
private theorem box30243_10_gram21_checked : box30243_10_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box30243_10_gram21_run box30243_10_gram21_left_eq box30243_10_gram21_right_eq box30243_10_gram22_checked box30243_10_gram23_checked

def box30243_10_gram17 : Tree 12 := .split 6 0x217064308175918471534031 3 4 (47151354160289) box30243_10_gram18 box30243_10_gram21
private theorem box30243_10_gram17_checked : box30243_10_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram17_run box30243_10_gram17_left_eq box30243_10_gram17_right_eq box30243_10_gram18_checked box30243_10_gram21_checked

private def box30243_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram16_right.bind (run row30243Orientation.signs 24 0x64bab7a6a673a341a186867370637653a681768165316130b49781757453645371536153605350436531543140316130))).map Grid.toRows)
private def box30243_10_gram24_run0 : Option (Grid 12) := box30243_10_gram24_run0Rows.map Grid.ofRows
private theorem box30243_10_gram24_run0_eq : (box30243_10_gram16_right.bind (run row30243Orientation.signs 24 0x64bab7a6a673a341a186867370637653a681768165316130b49781757453645371536153605350436531543140316130)) = box30243_10_gram24_run0 := by decide +kernel

private theorem box30243_10_gram24_run : box30243_10_gram16_right.bind (run row30243Orientation.signs 24 0x64bab7a6a673a341a186867370637653a681768165316130b49781757453645371536153605350436531543140316130) = box30243_10_gram24_run0 :=
  box30243_10_gram24_run0_eq

private def box30243_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram24_run0 0 0 3 4 (47151354160289) false).map Grid.toRows)
private def box30243_10_gram24_left : Option (Grid 12) := box30243_10_gram24_leftRows.map Grid.ofRows
private theorem box30243_10_gram24_left_eq : splitChild? row30243Orientation.signs box30243_10_gram24_run0 0 0 3 4 (47151354160289) false = box30243_10_gram24_left := by decide +kernel

private def box30243_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_10_gram24_run0 0 0 3 4 (47151354160289) true).map Grid.toRows)
private def box30243_10_gram24_right : Option (Grid 12) := box30243_10_gram24_rightRows.map Grid.ofRows
private theorem box30243_10_gram24_right_eq : splitChild? row30243Orientation.signs box30243_10_gram24_run0 0 0 3 4 (47151354160289) true = box30243_10_gram24_right := by decide +kernel

private def box30243_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram24_left.bind (run row30243Orientation.signs 12 0x604360525031403164bab476317571a4a174745364315431))).map Grid.toRows)
private def box30243_10_gram25_run0 : Option (Grid 12) := box30243_10_gram25_run0Rows.map Grid.ofRows
private theorem box30243_10_gram25_run0_eq : (box30243_10_gram24_left.bind (run row30243Orientation.signs 12 0x604360525031403164bab476317571a4a174745364315431)) = box30243_10_gram25_run0 := by decide +kernel

private theorem box30243_10_gram25_run : box30243_10_gram24_left.bind (run row30243Orientation.signs 12 0x604360525031403164bab476317571a4a174745364315431) = box30243_10_gram25_run0 :=
  box30243_10_gram25_run0_eq

def box30243_10_gram25 : Tree 12 := .close 12 0x604360525031403164bab476317571a4a174745364315431
private theorem box30243_10_gram25_checked : box30243_10_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box30243_10_gram25_run (by decide +kernel)

private def box30243_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram24_right.bind (run row30243Orientation.signs 27 0x40a7a097a9b6a086a0744063968196ba64bab4a9a9b6a6739673914390438043a981968193819081a341a0419184a174845374535431))).map Grid.toRows)
private def box30243_10_gram26_run0 : Option (Grid 12) := box30243_10_gram26_run0Rows.map Grid.ofRows
private theorem box30243_10_gram26_run0_eq : (box30243_10_gram24_right.bind (run row30243Orientation.signs 27 0x40a7a097a9b6a086a0744063968196ba64bab4a9a9b6a6739673914390438043a981968193819081a341a0419184a174845374535431)) = box30243_10_gram26_run0 := by decide +kernel

private theorem box30243_10_gram26_run : box30243_10_gram24_right.bind (run row30243Orientation.signs 27 0x40a7a097a9b6a086a0744063968196ba64bab4a9a9b6a6739673914390438043a981968193819081a341a0419184a174845374535431) = box30243_10_gram26_run0 :=
  box30243_10_gram26_run0_eq

def box30243_10_gram26 : Tree 12 := .close 27 0x40a7a097a9b6a086a0744063968196ba64bab4a9a9b6a6739673914390438043a981968193819081a341a0419184a174845374535431
private theorem box30243_10_gram26_checked : box30243_10_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram26_run (by decide +kernel)

def box30243_10_gram24 : Tree 12 := .split 24 0x64bab7a6a673a341a186867370637653a681768165316130b49781757453645371536153605350436531543140316130 3 4 (47151354160289) box30243_10_gram25 box30243_10_gram26
private theorem box30243_10_gram24_checked : box30243_10_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box30243_10_gram24_run box30243_10_gram24_left_eq box30243_10_gram24_right_eq box30243_10_gram25_checked box30243_10_gram26_checked

def box30243_10_gram16 : Tree 12 := .split 2 0x64304031 1 3 (53397231421433) box30243_10_gram17 box30243_10_gram24
private theorem box30243_10_gram16_checked : box30243_10_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box30243_10_gram16_run box30243_10_gram16_left_eq box30243_10_gram16_right_eq box30243_10_gram17_checked box30243_10_gram24_checked

def box30243_10_gram8 : Tree 12 := .split 1 0x7183 3 4 (29295762609791) box30243_10_gram9 box30243_10_gram16
private theorem box30243_10_gram8_checked : box30243_10_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram8_run box30243_10_gram8_left_eq box30243_10_gram8_right_eq box30243_10_gram9_checked box30243_10_gram16_checked

private def box30243_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_10_gram7_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210))).map Grid.toRows)
private def box30243_10_gram27_run0 : Option (Grid 12) := box30243_10_gram27_run0Rows.map Grid.ofRows
private theorem box30243_10_gram27_run0_eq : (box30243_10_gram7_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210)) = box30243_10_gram27_run0 := by decide +kernel

private theorem box30243_10_gram27_run : box30243_10_gram7_right.bind (run row30243Orientation.signs 7 0x6130316561536032653161303210) = box30243_10_gram27_run0 :=
  box30243_10_gram27_run0_eq

def box30243_10_gram27 : Tree 12 := .close 7 0x6130316561536032653161303210
private theorem box30243_10_gram27_checked : box30243_10_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_10_gram27_run (by decide +kernel)

def box30243_10_gram7 : Tree 12 := .split 0 0x0 1 3 (82388743978617) box30243_10_gram8 box30243_10_gram27
private theorem box30243_10_gram7_checked : box30243_10_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_10_gram7_run box30243_10_gram7_left_eq box30243_10_gram7_right_eq box30243_10_gram8_checked box30243_10_gram27_checked

def box30243_10_gram1 : Tree 12 := .split 0 0x0 3 4 (-6415420491205) box30243_10_gram2 box30243_10_gram7
theorem box30243_10_gram1_checked : box30243_10_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_10_gram1_run box30243_10_gram1_left_eq box30243_10_gram1_right_eq box30243_10_gram2_checked box30243_10_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
