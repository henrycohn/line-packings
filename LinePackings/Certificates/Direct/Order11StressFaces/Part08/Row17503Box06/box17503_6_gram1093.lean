module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram1093_run : box17503_6_gram1067_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1067_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1067_right

private def box17503_6_gram1093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1067_right 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram1093_left : Option (Grid 11) := box17503_6_gram1093_leftRows.map Grid.ofRows
private theorem box17503_6_gram1093_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1067_right 0 0 1 8 (123295766157314) false = box17503_6_gram1093_left := by decide +kernel

private def box17503_6_gram1093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1067_right 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram1093_right : Option (Grid 11) := box17503_6_gram1093_rightRows.map Grid.ofRows
private theorem box17503_6_gram1093_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1067_right 0 0 1 8 (123295766157314) true = box17503_6_gram1093_right := by decide +kernel

private def box17503_6_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1093_left.bind (run row17503Orientation.signs 7 0x904151a4918484a0a08140818031))).map Grid.toRows)
private def box17503_6_gram1094_run0 : Option (Grid 11) := box17503_6_gram1094_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1094_run0_eq : (box17503_6_gram1093_left.bind (run row17503Orientation.signs 7 0x904151a4918484a0a08140818031)) = box17503_6_gram1094_run0 := by decide +kernel

private theorem box17503_6_gram1094_run : box17503_6_gram1093_left.bind (run row17503Orientation.signs 7 0x904151a4918484a0a08140818031) = box17503_6_gram1094_run0 :=
  box17503_6_gram1094_run0_eq

private def box17503_6_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1094_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1094_left : Option (Grid 11) := box17503_6_gram1094_leftRows.map Grid.ofRows
private theorem box17503_6_gram1094_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1094_run0 0 0 1 10 (159067640473903) false = box17503_6_gram1094_left := by decide +kernel

private def box17503_6_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1094_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1094_right : Option (Grid 11) := box17503_6_gram1094_rightRows.map Grid.ofRows
private theorem box17503_6_gram1094_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1094_run0 0 0 1 10 (159067640473903) true = box17503_6_gram1094_right := by decide +kernel

private def box17503_6_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1094_left.bind (run row17503Orientation.signs 8 0x80949052923121a032404298a2859285938182a042a09580a2859184908484a082a0a250431050a840a1a081))).map Grid.toRows)
private def box17503_6_gram1095_run0 : Option (Grid 11) := box17503_6_gram1095_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1095_run0_eq : (box17503_6_gram1094_left.bind (run row17503Orientation.signs 8 0x80949052923121a032404298a2859285938182a042a09580a2859184908484a082a0a250431050a840a1a081)) = box17503_6_gram1095_run0 := by decide +kernel

private def box17503_6_gram1095_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1095_run0.bind (run row17503Orientation.signs 8 0x80949052923121a032404298a2859285938182a042a09580a2859184))).map Grid.toRows)
private def box17503_6_gram1095_run8 : Option (Grid 11) := box17503_6_gram1095_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1095_run8_eq : (box17503_6_gram1095_run0.bind (run row17503Orientation.signs 8 0x80949052923121a032404298a2859285938182a042a09580a2859184)) = box17503_6_gram1095_run8 := by decide +kernel

private def box17503_6_gram1095_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1095_run8.bind (run row17503Orientation.signs 6 0x80949052923121a032404298))).map Grid.toRows)
private def box17503_6_gram1095_run16 : Option (Grid 11) := box17503_6_gram1095_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1095_run16_eq : (box17503_6_gram1095_run8.bind (run row17503Orientation.signs 6 0x80949052923121a032404298)) = box17503_6_gram1095_run16 := by decide +kernel

private theorem box17503_6_gram1095_run : box17503_6_gram1094_left.bind (run row17503Orientation.signs 22 0x80949052923121a032404298a2859285938182a042a09580a2859184908484a082a0a250431050a840a1a081) = box17503_6_gram1095_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x80949052923121a032404298a2859285938182a042a09580a2859184908484a082a0a250431050a840a1a081 box17503_6_gram1095_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x80949052923121a032404298a2859285938182a042a09580a2859184 box17503_6_gram1095_run8_eq (box17503_6_gram1095_run16_eq))

def box17503_6_gram1095 : Tree 11 := .close 22 0x80949052923121a032404298a2859285938182a042a09580a2859184908484a082a0a250431050a840a1a081
private theorem box17503_6_gram1095_checked : box17503_6_gram1095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1094_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1095_run (by decide +kernel)

private def box17503_6_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1094_right.bind (run row17503Orientation.signs 8 0x4210409821a490524298a2859285958282a042a0a28592859543938182a053a8a285918454a1438184a082a0a250a310431051a850a851a454a140a1a041))).map Grid.toRows)
private def box17503_6_gram1096_run0 : Option (Grid 11) := box17503_6_gram1096_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1096_run0_eq : (box17503_6_gram1094_right.bind (run row17503Orientation.signs 8 0x4210409821a490524298a2859285958282a042a0a28592859543938182a053a8a285918454a1438184a082a0a250a310431051a850a851a454a140a1a041)) = box17503_6_gram1096_run0 := by decide +kernel

private def box17503_6_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1096_run0.bind (run row17503Orientation.signs 8 0x4210409821a490524298a2859285958282a042a0a28592859543938182a053a8a285918454a1438184a082a0a250))).map Grid.toRows)
private def box17503_6_gram1096_run8 : Option (Grid 11) := box17503_6_gram1096_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1096_run8_eq : (box17503_6_gram1096_run0.bind (run row17503Orientation.signs 8 0x4210409821a490524298a2859285958282a042a0a28592859543938182a053a8a285918454a1438184a082a0a250)) = box17503_6_gram1096_run8 := by decide +kernel

private def box17503_6_gram1096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1096_run8.bind (run row17503Orientation.signs 8 0x4210409821a490524298a2859285958282a042a0a28592859543938182a0))).map Grid.toRows)
private def box17503_6_gram1096_run16 : Option (Grid 11) := box17503_6_gram1096_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1096_run16_eq : (box17503_6_gram1096_run8.bind (run row17503Orientation.signs 8 0x4210409821a490524298a2859285958282a042a0a28592859543938182a0)) = box17503_6_gram1096_run16 := by decide +kernel

private def box17503_6_gram1096_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1096_run16.bind (run row17503Orientation.signs 7 0x4210409821a490524298a2859285))).map Grid.toRows)
private def box17503_6_gram1096_run24 : Option (Grid 11) := box17503_6_gram1096_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1096_run24_eq : (box17503_6_gram1096_run16.bind (run row17503Orientation.signs 7 0x4210409821a490524298a2859285)) = box17503_6_gram1096_run24 := by decide +kernel

private theorem box17503_6_gram1096_run : box17503_6_gram1094_right.bind (run row17503Orientation.signs 31 0x4210409821a490524298a2859285958282a042a0a28592859543938182a053a8a285918454a1438184a082a0a250a310431051a850a851a454a140a1a041) = box17503_6_gram1096_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x4210409821a490524298a2859285958282a042a0a28592859543938182a053a8a285918454a1438184a082a0a250a310431051a850a851a454a140a1a041 box17503_6_gram1096_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x4210409821a490524298a2859285958282a042a0a28592859543938182a053a8a285918454a1438184a082a0a250 box17503_6_gram1096_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x4210409821a490524298a2859285958282a042a0a28592859543938182a0 box17503_6_gram1096_run16_eq (box17503_6_gram1096_run24_eq)))

def box17503_6_gram1096 : Tree 11 := .close 31 0x4210409821a490524298a2859285958282a042a0a28592859543938182a053a8a285918454a1438184a082a0a250a310431051a850a851a454a140a1a041
private theorem box17503_6_gram1096_checked : box17503_6_gram1096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1094_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1096_run (by decide +kernel)

def box17503_6_gram1094 : Tree 11 := .split 7 0x904151a4918484a0a08140818031 1 10 (159067640473903) box17503_6_gram1095 box17503_6_gram1096
private theorem box17503_6_gram1094_checked : box17503_6_gram1094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1093_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1094_run box17503_6_gram1094_left_eq box17503_6_gram1094_right_eq box17503_6_gram1095_checked box17503_6_gram1096_checked

private def box17503_6_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1093_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram1097_run0 : Option (Grid 11) := box17503_6_gram1097_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1097_run0_eq : (box17503_6_gram1093_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram1097_run0 := by decide +kernel

private theorem box17503_6_gram1097_run : box17503_6_gram1093_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram1097_run0 :=
  box17503_6_gram1097_run0_eq

private def box17503_6_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1097_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1097_left : Option (Grid 11) := box17503_6_gram1097_leftRows.map Grid.ofRows
private theorem box17503_6_gram1097_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1097_run0 0 0 1 10 (159067640473903) false = box17503_6_gram1097_left := by decide +kernel

private def box17503_6_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1097_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1097_right : Option (Grid 11) := box17503_6_gram1097_rightRows.map Grid.ofRows
private theorem box17503_6_gram1097_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1097_run0 0 0 1 10 (159067640473903) true = box17503_6_gram1097_right := by decide +kernel

private def box17503_6_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1097_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a25151a851a440a1a081))).map Grid.toRows)
private def box17503_6_gram1098_run0 : Option (Grid 11) := box17503_6_gram1098_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1098_run0_eq : (box17503_6_gram1097_left.bind (run row17503Orientation.signs 8 0x82a0a28582a0a28582a0a28582a0a25151a851a440a1a081)) = box17503_6_gram1098_run0 := by decide +kernel

private def box17503_6_gram1098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1098_run0.bind (run row17503Orientation.signs 4 0x82a0a28582a0a285))).map Grid.toRows)
private def box17503_6_gram1098_run8 : Option (Grid 11) := box17503_6_gram1098_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1098_run8_eq : (box17503_6_gram1098_run0.bind (run row17503Orientation.signs 4 0x82a0a28582a0a285)) = box17503_6_gram1098_run8 := by decide +kernel

private theorem box17503_6_gram1098_run : box17503_6_gram1097_left.bind (run row17503Orientation.signs 12 0x82a0a28582a0a28582a0a28582a0a25151a851a440a1a081) = box17503_6_gram1098_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x82a0a28582a0a28582a0a28582a0a25151a851a440a1a081 box17503_6_gram1098_run0_eq (box17503_6_gram1098_run8_eq)

private def box17503_6_gram1098_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1098_run8 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram1098_left : Option (Grid 11) := box17503_6_gram1098_leftRows.map Grid.ofRows
private theorem box17503_6_gram1098_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1098_run8 0 0 8 10 (-57309910024797) false = box17503_6_gram1098_left := by decide +kernel

private def box17503_6_gram1098_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1098_run8 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram1098_right : Option (Grid 11) := box17503_6_gram1098_rightRows.map Grid.ofRows
private theorem box17503_6_gram1098_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1098_run8 0 0 8 10 (-57309910024797) true = box17503_6_gram1098_right := by decide +kernel

private def box17503_6_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1098_left.bind (run row17503Orientation.signs 7 0x54a1904153a851a8a28591a4a381))).map Grid.toRows)
private def box17503_6_gram1099_run0 : Option (Grid 11) := box17503_6_gram1099_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1099_run0_eq : (box17503_6_gram1098_left.bind (run row17503Orientation.signs 7 0x54a1904153a851a8a28591a4a381)) = box17503_6_gram1099_run0 := by decide +kernel

private theorem box17503_6_gram1099_run : box17503_6_gram1098_left.bind (run row17503Orientation.signs 7 0x54a1904153a851a8a28591a4a381) = box17503_6_gram1099_run0 :=
  box17503_6_gram1099_run0_eq

private def box17503_6_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1099_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1099_left : Option (Grid 11) := box17503_6_gram1099_leftRows.map Grid.ofRows
private theorem box17503_6_gram1099_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1099_run0 0 0 1 8 (135617603363148) false = box17503_6_gram1099_left := by decide +kernel

private def box17503_6_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1099_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1099_right : Option (Grid 11) := box17503_6_gram1099_rightRows.map Grid.ofRows
private theorem box17503_6_gram1099_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1099_run0 0 0 1 8 (135617603363148) true = box17503_6_gram1099_right := by decide +kernel

private def box17503_6_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1099_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1100_run0 : Option (Grid 11) := box17503_6_gram1100_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1100_run0_eq : (box17503_6_gram1099_left.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a050a89184954384a193814381a0818031)) = box17503_6_gram1100_run0 := by decide +kernel

private def box17503_6_gram1100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1100_run0.bind (run row17503Orientation.signs 6 0x8094905292a1a981408121a0))).map Grid.toRows)
private def box17503_6_gram1100_run8 : Option (Grid 11) := box17503_6_gram1100_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1100_run8_eq : (box17503_6_gram1100_run0.bind (run row17503Orientation.signs 6 0x8094905292a1a981408121a0)) = box17503_6_gram1100_run8 := by decide +kernel

private theorem box17503_6_gram1100_run : box17503_6_gram1099_left.bind (run row17503Orientation.signs 14 0x8094905292a1a981408121a050a89184954384a193814381a0818031) = box17503_6_gram1100_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x8094905292a1a981408121a050a89184954384a193814381a0818031 box17503_6_gram1100_run0_eq (box17503_6_gram1100_run8_eq)

def box17503_6_gram1100 : Tree 11 := .close 14 0x8094905292a1a981408121a050a89184954384a193814381a0818031
private theorem box17503_6_gram1100_checked : box17503_6_gram1100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1099_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1100_run (by decide +kernel)

private def box17503_6_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1099_right.bind (run row17503Orientation.signs 8 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285a9439543905254a192a1a98193814381408182a042a021a053a851a850a891849084954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1101_run0 : Option (Grid 11) := box17503_6_gram1101_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1101_run0_eq : (box17503_6_gram1099_right.bind (run row17503Orientation.signs 8 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285a9439543905254a192a1a98193814381408182a042a021a053a851a850a891849084954384a1a38193814381a0818031)) = box17503_6_gram1101_run0 := by decide +kernel

private def box17503_6_gram1101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1101_run0.bind (run row17503Orientation.signs 8 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285a9439543905254a192a1a98193814381408182a042a021a053a851a850a89184))).map Grid.toRows)
private def box17503_6_gram1101_run8 : Option (Grid 11) := box17503_6_gram1101_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1101_run8_eq : (box17503_6_gram1101_run0.bind (run row17503Orientation.signs 8 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285a9439543905254a192a1a98193814381408182a042a021a053a851a850a89184)) = box17503_6_gram1101_run8 := by decide +kernel

private def box17503_6_gram1101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1101_run8.bind (run row17503Orientation.signs 8 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285a9439543905254a192a1a98193814381))).map Grid.toRows)
private def box17503_6_gram1101_run16 : Option (Grid 11) := box17503_6_gram1101_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1101_run16_eq : (box17503_6_gram1101_run8.bind (run row17503Orientation.signs 8 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285a9439543905254a192a1a98193814381)) = box17503_6_gram1101_run16 := by decide +kernel

private def box17503_6_gram1101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1101_run16.bind (run row17503Orientation.signs 8 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285))).map Grid.toRows)
private def box17503_6_gram1101_run24 : Option (Grid 11) := box17503_6_gram1101_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1101_run24_eq : (box17503_6_gram1101_run16.bind (run row17503Orientation.signs 8 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285)) = box17503_6_gram1101_run24 := by decide +kernel

private def box17503_6_gram1101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1101_run24.bind (run row17503Orientation.signs 8 0x943292a142a14381a241a9218490a94032402130a920321032a9))).map Grid.toRows)
private def box17503_6_gram1101_run32 : Option (Grid 11) := box17503_6_gram1101_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1101_run32_eq : (box17503_6_gram1101_run24.bind (run row17503Orientation.signs 8 0x943292a142a14381a241a9218490a94032402130a920321032a9)) = box17503_6_gram1101_run32 := by decide +kernel

private def box17503_6_gram1101_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1101_run32.bind (run row17503Orientation.signs 5 0x943292a142a14381a241))).map Grid.toRows)
private def box17503_6_gram1101_run40 : Option (Grid 11) := box17503_6_gram1101_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1101_run40_eq : (box17503_6_gram1101_run32.bind (run row17503Orientation.signs 5 0x943292a142a14381a241)) = box17503_6_gram1101_run40 := by decide +kernel

private theorem box17503_6_gram1101_run : box17503_6_gram1099_right.bind (run row17503Orientation.signs 45 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285a9439543905254a192a1a98193814381408182a042a021a053a851a850a891849084954384a1a38193814381a0818031) = box17503_6_gram1101_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285a9439543905254a192a1a98193814381408182a042a021a053a851a850a891849084954384a1a38193814381a0818031 box17503_6_gram1101_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285a9439543905254a192a1a98193814381408182a042a021a053a851a850a89184 box17503_6_gram1101_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285a9439543905254a192a1a98193814381 box17503_6_gram1101_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285 box17503_6_gram1101_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x943292a142a14381a241a9218490a94032402130a920321032a9 box17503_6_gram1101_run32_eq (box17503_6_gram1101_run40_eq)))))

def box17503_6_gram1101 : Tree 11 := .close 45 0x943292a142a14381a241a9218490a94032402130a920321032a921a993a891a842984098a985a2859285a9439543905254a192a1a98193814381408182a042a021a053a851a850a891849084954384a1a38193814381a0818031
private theorem box17503_6_gram1101_checked : box17503_6_gram1101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1099_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1101_run (by decide +kernel)

def box17503_6_gram1099 : Tree 11 := .split 7 0x54a1904153a851a8a28591a4a381 1 8 (135617603363148) box17503_6_gram1100 box17503_6_gram1101
private theorem box17503_6_gram1099_checked : box17503_6_gram1099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1098_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1099_run box17503_6_gram1099_left_eq box17503_6_gram1099_right_eq box17503_6_gram1100_checked box17503_6_gram1101_checked

private def box17503_6_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1098_right.bind (run row17503Orientation.signs 8 0xa28554a1904182a053a851a8918484a1a381a081))).map Grid.toRows)
private def box17503_6_gram1102_run0 : Option (Grid 11) := box17503_6_gram1102_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1102_run0_eq : (box17503_6_gram1098_right.bind (run row17503Orientation.signs 8 0xa28554a1904182a053a851a8918484a1a381a081)) = box17503_6_gram1102_run0 := by decide +kernel

private def box17503_6_gram1102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1102_run0.bind (run row17503Orientation.signs 2 0xa28554a1))).map Grid.toRows)
private def box17503_6_gram1102_run8 : Option (Grid 11) := box17503_6_gram1102_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1102_run8_eq : (box17503_6_gram1102_run0.bind (run row17503Orientation.signs 2 0xa28554a1)) = box17503_6_gram1102_run8 := by decide +kernel

private theorem box17503_6_gram1102_run : box17503_6_gram1098_right.bind (run row17503Orientation.signs 10 0xa28554a1904182a053a851a8918484a1a381a081) = box17503_6_gram1102_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28554a1904182a053a851a8918484a1a381a081 box17503_6_gram1102_run0_eq (box17503_6_gram1102_run8_eq)

private def box17503_6_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1102_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1102_left : Option (Grid 11) := box17503_6_gram1102_leftRows.map Grid.ofRows
private theorem box17503_6_gram1102_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1102_run8 0 0 1 8 (135617603363148) false = box17503_6_gram1102_left := by decide +kernel

private def box17503_6_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1102_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1102_right : Option (Grid 11) := box17503_6_gram1102_rightRows.map Grid.ofRows
private theorem box17503_6_gram1102_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1102_run8 0 0 1 8 (135617603363148) true = box17503_6_gram1102_right := by decide +kernel

private def box17503_6_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1102_left.bind (run row17503Orientation.signs 8 0x5094954350929582905292a1a98143819081408184a082a021a050a891849084954384a193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1103_run0 : Option (Grid 11) := box17503_6_gram1103_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1103_run0_eq : (box17503_6_gram1102_left.bind (run row17503Orientation.signs 8 0x5094954350929582905292a1a98143819081408184a082a021a050a891849084954384a193814381a0818031)) = box17503_6_gram1103_run0 := by decide +kernel

private def box17503_6_gram1103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1103_run0.bind (run row17503Orientation.signs 8 0x5094954350929582905292a1a98143819081408184a082a021a050a8))).map Grid.toRows)
private def box17503_6_gram1103_run8 : Option (Grid 11) := box17503_6_gram1103_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1103_run8_eq : (box17503_6_gram1103_run0.bind (run row17503Orientation.signs 8 0x5094954350929582905292a1a98143819081408184a082a021a050a8)) = box17503_6_gram1103_run8 := by decide +kernel

private def box17503_6_gram1103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1103_run8.bind (run row17503Orientation.signs 6 0x5094954350929582905292a1))).map Grid.toRows)
private def box17503_6_gram1103_run16 : Option (Grid 11) := box17503_6_gram1103_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1103_run16_eq : (box17503_6_gram1103_run8.bind (run row17503Orientation.signs 6 0x5094954350929582905292a1)) = box17503_6_gram1103_run16 := by decide +kernel

private theorem box17503_6_gram1103_run : box17503_6_gram1102_left.bind (run row17503Orientation.signs 22 0x5094954350929582905292a1a98143819081408184a082a021a050a891849084954384a193814381a0818031) = box17503_6_gram1103_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x5094954350929582905292a1a98143819081408184a082a021a050a891849084954384a193814381a0818031 box17503_6_gram1103_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x5094954350929582905292a1a98143819081408184a082a021a050a8 box17503_6_gram1103_run8_eq (box17503_6_gram1103_run16_eq))

def box17503_6_gram1103 : Tree 11 := .close 22 0x5094954350929582905292a1a98143819081408184a082a021a050a891849084954384a193814381a0818031
private theorem box17503_6_gram1103_checked : box17503_6_gram1103.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1102_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1103_run (by decide +kernel)

private def box17503_6_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1102_right.bind (run row17503Orientation.signs 8 0x80949052504254a1408142a051a850a842989285954384a193814381))).map Grid.toRows)
private def box17503_6_gram1104_run0 : Option (Grid 11) := box17503_6_gram1104_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1104_run0_eq : (box17503_6_gram1102_right.bind (run row17503Orientation.signs 8 0x80949052504254a1408142a051a850a842989285954384a193814381)) = box17503_6_gram1104_run0 := by decide +kernel

private def box17503_6_gram1104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1104_run0.bind (run row17503Orientation.signs 6 0x80949052504254a1408142a0))).map Grid.toRows)
private def box17503_6_gram1104_run8 : Option (Grid 11) := box17503_6_gram1104_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1104_run8_eq : (box17503_6_gram1104_run0.bind (run row17503Orientation.signs 6 0x80949052504254a1408142a0)) = box17503_6_gram1104_run8 := by decide +kernel

private theorem box17503_6_gram1104_run : box17503_6_gram1102_right.bind (run row17503Orientation.signs 14 0x80949052504254a1408142a051a850a842989285954384a193814381) = box17503_6_gram1104_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x80949052504254a1408142a051a850a842989285954384a193814381 box17503_6_gram1104_run0_eq (box17503_6_gram1104_run8_eq)

def box17503_6_gram1104 : Tree 11 := .close 14 0x80949052504254a1408142a051a850a842989285954384a193814381
private theorem box17503_6_gram1104_checked : box17503_6_gram1104.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1102_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1104_run (by decide +kernel)

def box17503_6_gram1102 : Tree 11 := .split 10 0xa28554a1904182a053a851a8918484a1a381a081 1 8 (135617603363148) box17503_6_gram1103 box17503_6_gram1104
private theorem box17503_6_gram1102_checked : box17503_6_gram1102.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1098_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1102_run box17503_6_gram1102_left_eq box17503_6_gram1102_right_eq box17503_6_gram1103_checked box17503_6_gram1104_checked

def box17503_6_gram1098 : Tree 11 := .split 12 0x82a0a28582a0a28582a0a28582a0a25151a851a440a1a081 8 10 (-57309910024797) box17503_6_gram1099 box17503_6_gram1102
private theorem box17503_6_gram1098_checked : box17503_6_gram1098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1097_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1098_run box17503_6_gram1098_left_eq box17503_6_gram1098_right_eq box17503_6_gram1099_checked box17503_6_gram1102_checked

private def box17503_6_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1097_right.bind (run row17503Orientation.signs 4 0x51a440a1a081a041))).map Grid.toRows)
private def box17503_6_gram1105_run0 : Option (Grid 11) := box17503_6_gram1105_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1105_run0_eq : (box17503_6_gram1097_right.bind (run row17503Orientation.signs 4 0x51a440a1a081a041)) = box17503_6_gram1105_run0 := by decide +kernel

private theorem box17503_6_gram1105_run : box17503_6_gram1097_right.bind (run row17503Orientation.signs 4 0x51a440a1a081a041) = box17503_6_gram1105_run0 :=
  box17503_6_gram1105_run0_eq

private def box17503_6_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1105_run0 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram1105_left : Option (Grid 11) := box17503_6_gram1105_leftRows.map Grid.ofRows
private theorem box17503_6_gram1105_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1105_run0 0 0 8 10 (-57309910024797) false = box17503_6_gram1105_left := by decide +kernel

private def box17503_6_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1105_run0 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram1105_right : Option (Grid 11) := box17503_6_gram1105_rightRows.map Grid.ofRows
private theorem box17503_6_gram1105_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1105_run0 0 0 8 10 (-57309910024797) true = box17503_6_gram1105_right := by decide +kernel

private def box17503_6_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1105_left.bind (run row17503Orientation.signs 8 0x91a4a981a28591a4a981904182a0a28582a0a25151a891a484a1))).map Grid.toRows)
private def box17503_6_gram1106_run0 : Option (Grid 11) := box17503_6_gram1106_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1106_run0_eq : (box17503_6_gram1105_left.bind (run row17503Orientation.signs 8 0x91a4a981a28591a4a981904182a0a28582a0a25151a891a484a1)) = box17503_6_gram1106_run0 := by decide +kernel

private def box17503_6_gram1106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1106_run0.bind (run row17503Orientation.signs 5 0x91a4a981a28591a4a981))).map Grid.toRows)
private def box17503_6_gram1106_run8 : Option (Grid 11) := box17503_6_gram1106_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1106_run8_eq : (box17503_6_gram1106_run0.bind (run row17503Orientation.signs 5 0x91a4a981a28591a4a981)) = box17503_6_gram1106_run8 := by decide +kernel

private theorem box17503_6_gram1106_run : box17503_6_gram1105_left.bind (run row17503Orientation.signs 13 0x91a4a981a28591a4a981904182a0a28582a0a25151a891a484a1) = box17503_6_gram1106_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91a4a981a28591a4a981904182a0a28582a0a25151a891a484a1 box17503_6_gram1106_run0_eq (box17503_6_gram1106_run8_eq)

private def box17503_6_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1106_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1106_left : Option (Grid 11) := box17503_6_gram1106_leftRows.map Grid.ofRows
private theorem box17503_6_gram1106_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1106_run8 0 0 1 8 (135617603363148) false = box17503_6_gram1106_left := by decide +kernel

private def box17503_6_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1106_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1106_right : Option (Grid 11) := box17503_6_gram1106_rightRows.map Grid.ofRows
private theorem box17503_6_gram1106_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1106_run8 0 0 1 8 (135617603363148) true = box17503_6_gram1106_right := by decide +kernel

private def box17503_6_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1106_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a2859285a943954354a19381438182a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1107_run0 : Option (Grid 11) := box17503_6_gram1107_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1107_run0_eq : (box17503_6_gram1106_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a2859285a943954354a19381438182a053a851a8918484a1a381a0818031)) = box17503_6_gram1107_run0 := by decide +kernel

private def box17503_6_gram1107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1107_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a2859285a943954354a193814381))).map Grid.toRows)
private def box17503_6_gram1107_run8 : Option (Grid 11) := box17503_6_gram1107_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1107_run8_eq : (box17503_6_gram1107_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298a2859285a943954354a193814381)) = box17503_6_gram1107_run8 := by decide +kernel

private def box17503_6_gram1107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1107_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8))).map Grid.toRows)
private def box17503_6_gram1107_run16 : Option (Grid 11) := box17503_6_gram1107_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1107_run16_eq : (box17503_6_gram1107_run8.bind (run row17503Orientation.signs 4 0x312032a921a993a8)) = box17503_6_gram1107_run16 := by decide +kernel

private theorem box17503_6_gram1107_run : box17503_6_gram1106_left.bind (run row17503Orientation.signs 20 0x312032a921a993a8a298a2859285a943954354a19381438182a053a851a8918484a1a381a0818031) = box17503_6_gram1107_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x312032a921a993a8a298a2859285a943954354a19381438182a053a851a8918484a1a381a0818031 box17503_6_gram1107_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a921a993a8a298a2859285a943954354a193814381 box17503_6_gram1107_run8_eq (box17503_6_gram1107_run16_eq))

def box17503_6_gram1107 : Tree 11 := .close 20 0x312032a921a993a8a298a2859285a943954354a19381438182a053a851a8918484a1a381a0818031
private theorem box17503_6_gram1107_checked : box17503_6_gram1107.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1106_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1107_run (by decide +kernel)

private def box17503_6_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1106_right.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1438182a021a093a853a891a851a850a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1108_run0 : Option (Grid 11) := box17503_6_gram1108_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1108_run0_eq : (box17503_6_gram1106_right.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1438182a021a093a853a891a851a850a8a94384a1a981a38193814381a0818031)) = box17503_6_gram1108_run0 := by decide +kernel

private def box17503_6_gram1108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1108_run0.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1438182a021a093a853a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram1108_run8 : Option (Grid 11) := box17503_6_gram1108_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1108_run8_eq : (box17503_6_gram1108_run0.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1438182a021a093a853a891a851a850a8)) = box17503_6_gram1108_run8 := by decide +kernel

private def box17503_6_gram1108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1108_run8.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1))).map Grid.toRows)
private def box17503_6_gram1108_run16 : Option (Grid 11) := box17503_6_gram1108_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1108_run16_eq : (box17503_6_gram1108_run8.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1)) = box17503_6_gram1108_run16 := by decide +kernel

private def box17503_6_gram1108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1108_run16.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8))).map Grid.toRows)
private def box17503_6_gram1108_run24 : Option (Grid 11) := box17503_6_gram1108_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1108_run24_eq : (box17503_6_gram1108_run16.bind (run row17503Orientation.signs 8 0x5092958292a182a1a2918231a9212130321032a921a993a890a8)) = box17503_6_gram1108_run24 := by decide +kernel

private def box17503_6_gram1108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1108_run24.bind (run row17503Orientation.signs 5 0x5092958292a182a1a291))).map Grid.toRows)
private def box17503_6_gram1108_run32 : Option (Grid 11) := box17503_6_gram1108_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1108_run32_eq : (box17503_6_gram1108_run24.bind (run row17503Orientation.signs 5 0x5092958292a182a1a291)) = box17503_6_gram1108_run32 := by decide +kernel

private theorem box17503_6_gram1108_run : box17503_6_gram1106_right.bind (run row17503Orientation.signs 37 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1438182a021a093a853a891a851a850a8a94384a1a981a38193814381a0818031) = box17503_6_gram1108_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1438182a021a093a853a891a851a850a8a94384a1a981a38193814381a0818031 box17503_6_gram1108_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1438182a021a093a853a891a851a850a8 box17503_6_gram1108_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1 box17503_6_gram1108_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x5092958292a182a1a2918231a9212130321032a921a993a890a8 box17503_6_gram1108_run24_eq (box17503_6_gram1108_run32_eq))))

def box17503_6_gram1108 : Tree 11 := .close 37 0x5092958292a182a1a2918231a9212130321032a921a993a890a8a298a985a285928591a4a943954354a1438182a021a093a853a891a851a850a8a94384a1a981a38193814381a0818031
private theorem box17503_6_gram1108_checked : box17503_6_gram1108.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1106_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1108_run (by decide +kernel)

def box17503_6_gram1106 : Tree 11 := .split 13 0x91a4a981a28591a4a981904182a0a28582a0a25151a891a484a1 1 8 (135617603363148) box17503_6_gram1107 box17503_6_gram1108
private theorem box17503_6_gram1106_checked : box17503_6_gram1106.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1105_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1106_run box17503_6_gram1106_left_eq box17503_6_gram1106_right_eq box17503_6_gram1107_checked box17503_6_gram1108_checked

private def box17503_6_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1105_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a8a081))).map Grid.toRows)
private def box17503_6_gram1109_run0 : Option (Grid 11) := box17503_6_gram1109_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1109_run0_eq : (box17503_6_gram1105_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a8a081)) = box17503_6_gram1109_run0 := by decide +kernel

private theorem box17503_6_gram1109_run : box17503_6_gram1105_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a251904151a8a081) = box17503_6_gram1109_run0 :=
  box17503_6_gram1109_run0_eq

private def box17503_6_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1109_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1109_left : Option (Grid 11) := box17503_6_gram1109_leftRows.map Grid.ofRows
private theorem box17503_6_gram1109_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1109_run0 0 0 1 8 (135617603363148) false = box17503_6_gram1109_left := by decide +kernel

private def box17503_6_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1109_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1109_right : Option (Grid 11) := box17503_6_gram1109_rightRows.map Grid.ofRows
private theorem box17503_6_gram1109_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1109_run0 0 0 1 8 (135617603363148) true = box17503_6_gram1109_right := by decide +kernel

private def box17503_6_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1109_left.bind (run row17503Orientation.signs 8 0xa2412130321032a921a993a8a29842982198a985a2859285a9439543958254a192a1a9819381438182a021a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1110_run0 : Option (Grid 11) := box17503_6_gram1110_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1110_run0_eq : (box17503_6_gram1109_left.bind (run row17503Orientation.signs 8 0xa2412130321032a921a993a8a29842982198a985a2859285a9439543958254a192a1a9819381438182a021a053a851a8918484a1a381a0818031)) = box17503_6_gram1110_run0 := by decide +kernel

private def box17503_6_gram1110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1110_run0.bind (run row17503Orientation.signs 8 0xa2412130321032a921a993a8a29842982198a985a2859285a9439543958254a192a1a9819381438182a0))).map Grid.toRows)
private def box17503_6_gram1110_run8 : Option (Grid 11) := box17503_6_gram1110_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1110_run8_eq : (box17503_6_gram1110_run0.bind (run row17503Orientation.signs 8 0xa2412130321032a921a993a8a29842982198a985a2859285a9439543958254a192a1a9819381438182a0)) = box17503_6_gram1110_run8 := by decide +kernel

private def box17503_6_gram1110_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1110_run8.bind (run row17503Orientation.signs 8 0xa2412130321032a921a993a8a29842982198a985a2859285a943))).map Grid.toRows)
private def box17503_6_gram1110_run16 : Option (Grid 11) := box17503_6_gram1110_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1110_run16_eq : (box17503_6_gram1110_run8.bind (run row17503Orientation.signs 8 0xa2412130321032a921a993a8a29842982198a985a2859285a943)) = box17503_6_gram1110_run16 := by decide +kernel

private def box17503_6_gram1110_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1110_run16.bind (run row17503Orientation.signs 5 0xa2412130321032a921a9))).map Grid.toRows)
private def box17503_6_gram1110_run24 : Option (Grid 11) := box17503_6_gram1110_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1110_run24_eq : (box17503_6_gram1110_run16.bind (run row17503Orientation.signs 5 0xa2412130321032a921a9)) = box17503_6_gram1110_run24 := by decide +kernel

private theorem box17503_6_gram1110_run : box17503_6_gram1109_left.bind (run row17503Orientation.signs 29 0xa2412130321032a921a993a8a29842982198a985a2859285a9439543958254a192a1a9819381438182a021a053a851a8918484a1a381a0818031) = box17503_6_gram1110_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa2412130321032a921a993a8a29842982198a985a2859285a9439543958254a192a1a9819381438182a021a053a851a8918484a1a381a0818031 box17503_6_gram1110_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa2412130321032a921a993a8a29842982198a985a2859285a9439543958254a192a1a9819381438182a0 box17503_6_gram1110_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa2412130321032a921a993a8a29842982198a985a2859285a943 box17503_6_gram1110_run16_eq (box17503_6_gram1110_run24_eq)))

def box17503_6_gram1110 : Tree 11 := .close 29 0xa2412130321032a921a993a8a29842982198a985a2859285a9439543958254a192a1a9819381438182a021a053a851a8918484a1a381a0818031
private theorem box17503_6_gram1110_checked : box17503_6_gram1110.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1109_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1110_run (by decide +kernel)

private def box17503_6_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1109_right.bind (run row17503Orientation.signs 8 0x9052504292a890a842989285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1111_run0 : Option (Grid 11) := box17503_6_gram1111_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1111_run0_eq : (box17503_6_gram1109_right.bind (run row17503Orientation.signs 8 0x9052504292a890a842989285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_6_gram1111_run0 := by decide +kernel

private def box17503_6_gram1111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1111_run0.bind (run row17503Orientation.signs 8 0x9052504292a890a842989285a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_6_gram1111_run8 : Option (Grid 11) := box17503_6_gram1111_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1111_run8_eq : (box17503_6_gram1111_run0.bind (run row17503Orientation.signs 8 0x9052504292a890a842989285a943954354a1a98193814381408182a0)) = box17503_6_gram1111_run8 := by decide +kernel

private def box17503_6_gram1111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1111_run8.bind (run row17503Orientation.signs 6 0x9052504292a890a842989285))).map Grid.toRows)
private def box17503_6_gram1111_run16 : Option (Grid 11) := box17503_6_gram1111_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1111_run16_eq : (box17503_6_gram1111_run8.bind (run row17503Orientation.signs 6 0x9052504292a890a842989285)) = box17503_6_gram1111_run16 := by decide +kernel

private theorem box17503_6_gram1111_run : box17503_6_gram1109_right.bind (run row17503Orientation.signs 22 0x9052504292a890a842989285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_6_gram1111_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9052504292a890a842989285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_6_gram1111_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9052504292a890a842989285a943954354a1a98193814381408182a0 box17503_6_gram1111_run8_eq (box17503_6_gram1111_run16_eq))

def box17503_6_gram1111 : Tree 11 := .close 22 0x9052504292a890a842989285a943954354a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_6_gram1111_checked : box17503_6_gram1111.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1109_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1111_run (by decide +kernel)

def box17503_6_gram1109 : Tree 11 := .split 8 0xa28582a0a28582a0a251904151a8a081 1 8 (135617603363148) box17503_6_gram1110 box17503_6_gram1111
private theorem box17503_6_gram1109_checked : box17503_6_gram1109.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1105_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1109_run box17503_6_gram1109_left_eq box17503_6_gram1109_right_eq box17503_6_gram1110_checked box17503_6_gram1111_checked

def box17503_6_gram1105 : Tree 11 := .split 4 0x51a440a1a081a041 8 10 (-57309910024797) box17503_6_gram1106 box17503_6_gram1109
private theorem box17503_6_gram1105_checked : box17503_6_gram1105.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1097_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1105_run box17503_6_gram1105_left_eq box17503_6_gram1105_right_eq box17503_6_gram1106_checked box17503_6_gram1109_checked

def box17503_6_gram1097 : Tree 11 := .split 1 0x8031 1 10 (159067640473903) box17503_6_gram1098 box17503_6_gram1105
private theorem box17503_6_gram1097_checked : box17503_6_gram1097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1093_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1097_run box17503_6_gram1097_left_eq box17503_6_gram1097_right_eq box17503_6_gram1098_checked box17503_6_gram1105_checked

def box17503_6_gram1093 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram1094 box17503_6_gram1097
theorem box17503_6_gram1093_checked : box17503_6_gram1093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1067_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1093_run box17503_6_gram1093_left_eq box17503_6_gram1093_right_eq box17503_6_gram1094_checked box17503_6_gram1097_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
