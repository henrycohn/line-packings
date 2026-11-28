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
private theorem box17503_6_gram1134_run : box17503_6_gram1112_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1112_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1112_right

private def box17503_6_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1112_right 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram1134_left : Option (Grid 11) := box17503_6_gram1134_leftRows.map Grid.ofRows
private theorem box17503_6_gram1134_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1112_right 0 0 1 8 (123295766157314) false = box17503_6_gram1134_left := by decide +kernel

private def box17503_6_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1112_right 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram1134_right : Option (Grid 11) := box17503_6_gram1134_rightRows.map Grid.ofRows
private theorem box17503_6_gram1134_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1112_right 0 0 1 8 (123295766157314) true = box17503_6_gram1134_right := by decide +kernel

private def box17503_6_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1134_left.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_6_gram1135_run0 : Option (Grid 11) := box17503_6_gram1135_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1135_run0_eq : (box17503_6_gram1134_left.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_6_gram1135_run0 := by decide +kernel

private theorem box17503_6_gram1135_run : box17503_6_gram1134_left.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_6_gram1135_run0 :=
  box17503_6_gram1135_run0_eq

private def box17503_6_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1135_run0 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1135_left : Option (Grid 11) := box17503_6_gram1135_leftRows.map Grid.ofRows
private theorem box17503_6_gram1135_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1135_run0 0 0 1 10 (184507073086180) false = box17503_6_gram1135_left := by decide +kernel

private def box17503_6_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1135_run0 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1135_right : Option (Grid 11) := box17503_6_gram1135_rightRows.map Grid.ofRows
private theorem box17503_6_gram1135_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1135_run0 0 0 1 10 (184507073086180) true = box17503_6_gram1135_right := by decide +kernel

private def box17503_6_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1135_left.bind (run row17503Orientation.signs 8 0x82a0a285438184a082a0a250a310431050a851a440a1a081))).map Grid.toRows)
private def box17503_6_gram1136_run0 : Option (Grid 11) := box17503_6_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1136_run0_eq : (box17503_6_gram1135_left.bind (run row17503Orientation.signs 8 0x82a0a285438184a082a0a250a310431050a851a440a1a081)) = box17503_6_gram1136_run0 := by decide +kernel

private def box17503_6_gram1136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1136_run0.bind (run row17503Orientation.signs 4 0x82a0a285438184a0))).map Grid.toRows)
private def box17503_6_gram1136_run8 : Option (Grid 11) := box17503_6_gram1136_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1136_run8_eq : (box17503_6_gram1136_run0.bind (run row17503Orientation.signs 4 0x82a0a285438184a0)) = box17503_6_gram1136_run8 := by decide +kernel

private theorem box17503_6_gram1136_run : box17503_6_gram1135_left.bind (run row17503Orientation.signs 12 0x82a0a285438184a082a0a250a310431050a851a440a1a081) = box17503_6_gram1136_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x82a0a285438184a082a0a250a310431050a851a440a1a081 box17503_6_gram1136_run0_eq (box17503_6_gram1136_run8_eq)

private def box17503_6_gram1136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1136_run8 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram1136_left : Option (Grid 11) := box17503_6_gram1136_leftRows.map Grid.ofRows
private theorem box17503_6_gram1136_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1136_run8 0 0 8 10 (-57309910024797) false = box17503_6_gram1136_left := by decide +kernel

private def box17503_6_gram1136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1136_run8 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram1136_right : Option (Grid 11) := box17503_6_gram1136_rightRows.map Grid.ofRows
private theorem box17503_6_gram1136_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1136_run8 0 0 8 10 (-57309910024797) true = box17503_6_gram1136_right := by decide +kernel

private def box17503_6_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1136_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908191a490a4a98090529285954354a19381904121a053a851a8a285918484a0))).map Grid.toRows)
private def box17503_6_gram1137_run0 : Option (Grid 11) := box17503_6_gram1137_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1137_run0_eq : (box17503_6_gram1136_left.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908191a490a4a98090529285954354a19381904121a053a851a8a285918484a0)) = box17503_6_gram1137_run0 := by decide +kernel

private def box17503_6_gram1137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1137_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908191a490a4a98090529285954354a1))).map Grid.toRows)
private def box17503_6_gram1137_run8 : Option (Grid 11) := box17503_6_gram1137_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1137_run8_eq : (box17503_6_gram1137_run0.bind (run row17503Orientation.signs 8 0x90a2905292a1a981908191a490a4a98090529285954354a1)) = box17503_6_gram1137_run8 := by decide +kernel

private def box17503_6_gram1137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1137_run8.bind (run row17503Orientation.signs 4 0x90a2905292a1a981))).map Grid.toRows)
private def box17503_6_gram1137_run16 : Option (Grid 11) := box17503_6_gram1137_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1137_run16_eq : (box17503_6_gram1137_run8.bind (run row17503Orientation.signs 4 0x90a2905292a1a981)) = box17503_6_gram1137_run16 := by decide +kernel

private theorem box17503_6_gram1137_run : box17503_6_gram1136_left.bind (run row17503Orientation.signs 20 0x90a2905292a1a981908191a490a4a98090529285954354a19381904121a053a851a8a285918484a0) = box17503_6_gram1137_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90a2905292a1a981908191a490a4a98090529285954354a19381904121a053a851a8a285918484a0 box17503_6_gram1137_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90a2905292a1a981908191a490a4a98090529285954354a1 box17503_6_gram1137_run8_eq (box17503_6_gram1137_run16_eq))

def box17503_6_gram1137 : Tree 11 := .close 20 0x90a2905292a1a981908191a490a4a98090529285954354a19381904121a053a851a8a285918484a0
private theorem box17503_6_gram1137_checked : box17503_6_gram1137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1136_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1137_run (by decide +kernel)

private def box17503_6_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1136_right.bind (run row17503Orientation.signs 8 0x50929582905250429081429892859184954354a193814381904184a082a0431053a851a850a8a285918484a140a1a081))).map Grid.toRows)
private def box17503_6_gram1138_run0 : Option (Grid 11) := box17503_6_gram1138_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1138_run0_eq : (box17503_6_gram1136_right.bind (run row17503Orientation.signs 8 0x50929582905250429081429892859184954354a193814381904184a082a0431053a851a850a8a285918484a140a1a081)) = box17503_6_gram1138_run0 := by decide +kernel

private def box17503_6_gram1138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1138_run0.bind (run row17503Orientation.signs 8 0x50929582905250429081429892859184954354a193814381904184a082a04310))).map Grid.toRows)
private def box17503_6_gram1138_run8 : Option (Grid 11) := box17503_6_gram1138_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1138_run8_eq : (box17503_6_gram1138_run0.bind (run row17503Orientation.signs 8 0x50929582905250429081429892859184954354a193814381904184a082a04310)) = box17503_6_gram1138_run8 := by decide +kernel

private def box17503_6_gram1138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1138_run8.bind (run row17503Orientation.signs 8 0x50929582905250429081429892859184))).map Grid.toRows)
private def box17503_6_gram1138_run16 : Option (Grid 11) := box17503_6_gram1138_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1138_run16_eq : (box17503_6_gram1138_run8.bind (run row17503Orientation.signs 8 0x50929582905250429081429892859184)) = box17503_6_gram1138_run16 := by decide +kernel

private theorem box17503_6_gram1138_run : box17503_6_gram1136_right.bind (run row17503Orientation.signs 24 0x50929582905250429081429892859184954354a193814381904184a082a0431053a851a850a8a285918484a140a1a081) = box17503_6_gram1138_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x50929582905250429081429892859184954354a193814381904184a082a0431053a851a850a8a285918484a140a1a081 box17503_6_gram1138_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x50929582905250429081429892859184954354a193814381904184a082a04310 box17503_6_gram1138_run8_eq (box17503_6_gram1138_run16_eq))

def box17503_6_gram1138 : Tree 11 := .close 24 0x50929582905250429081429892859184954354a193814381904184a082a0431053a851a850a8a285918484a140a1a081
private theorem box17503_6_gram1138_checked : box17503_6_gram1138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1136_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1138_run (by decide +kernel)

def box17503_6_gram1136 : Tree 11 := .split 12 0x82a0a285438184a082a0a250a310431050a851a440a1a081 8 10 (-57309910024797) box17503_6_gram1137 box17503_6_gram1138
private theorem box17503_6_gram1136_checked : box17503_6_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1135_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1136_run box17503_6_gram1136_left_eq box17503_6_gram1136_right_eq box17503_6_gram1137_checked box17503_6_gram1138_checked

private def box17503_6_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1135_right.bind (run row17503Orientation.signs 8 0x82a0a28551a454a182a0a31051a851a4a041))).map Grid.toRows)
private def box17503_6_gram1139_run0 : Option (Grid 11) := box17503_6_gram1139_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1139_run0_eq : (box17503_6_gram1135_right.bind (run row17503Orientation.signs 8 0x82a0a28551a454a182a0a31051a851a4a041)) = box17503_6_gram1139_run0 := by decide +kernel

private def box17503_6_gram1139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1139_run0.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_6_gram1139_run8 : Option (Grid 11) := box17503_6_gram1139_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1139_run8_eq : (box17503_6_gram1139_run0.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_6_gram1139_run8 := by decide +kernel

private theorem box17503_6_gram1139_run : box17503_6_gram1135_right.bind (run row17503Orientation.signs 9 0x82a0a28551a454a182a0a31051a851a4a041) = box17503_6_gram1139_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x82a0a28551a454a182a0a31051a851a4a041 box17503_6_gram1139_run0_eq (box17503_6_gram1139_run8_eq)

private def box17503_6_gram1139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1139_run8 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram1139_left : Option (Grid 11) := box17503_6_gram1139_leftRows.map Grid.ofRows
private theorem box17503_6_gram1139_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1139_run8 0 0 8 10 (-57309910024797) false = box17503_6_gram1139_left := by decide +kernel

private def box17503_6_gram1139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1139_run8 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram1139_right : Option (Grid 11) := box17503_6_gram1139_rightRows.map Grid.ofRows
private theorem box17503_6_gram1139_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1139_run8 0 0 8 10 (-57309910024797) true = box17503_6_gram1139_right := by decide +kernel

private def box17503_6_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1139_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a981321021a053a8a28591a484a1))).map Grid.toRows)
private def box17503_6_gram1140_run0 : Option (Grid 11) := box17503_6_gram1140_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1140_run0_eq : (box17503_6_gram1139_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a981321021a053a8a28591a484a1)) = box17503_6_gram1140_run0 := by decide +kernel

private def box17503_6_gram1140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1140_run0.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981))).map Grid.toRows)
private def box17503_6_gram1140_run8 : Option (Grid 11) := box17503_6_gram1140_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1140_run8_eq : (box17503_6_gram1140_run0.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981)) = box17503_6_gram1140_run8 := by decide +kernel

private theorem box17503_6_gram1140_run : box17503_6_gram1139_left.bind (run row17503Orientation.signs 12 0x91a4a98191a4a98191a4a981321021a053a8a28591a484a1) = box17503_6_gram1140_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x91a4a98191a4a98191a4a981321021a053a8a28591a484a1 box17503_6_gram1140_run0_eq (box17503_6_gram1140_run8_eq)

private def box17503_6_gram1140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1140_run8 0 0 1 8 (110973928951480) false).map Grid.toRows)
private def box17503_6_gram1140_left : Option (Grid 11) := box17503_6_gram1140_leftRows.map Grid.ofRows
private theorem box17503_6_gram1140_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1140_run8 0 0 1 8 (110973928951480) false = box17503_6_gram1140_left := by decide +kernel

private def box17503_6_gram1140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1140_run8 0 0 1 8 (110973928951480) true).map Grid.toRows)
private def box17503_6_gram1140_right : Option (Grid 11) := box17503_6_gram1140_rightRows.map Grid.ofRows
private theorem box17503_6_gram1140_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1140_run8 0 0 1 8 (110973928951480) true = box17503_6_gram1140_right := by decide +kernel

private def box17503_6_gram1141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1140_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a9439381438182a032a04310918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1141_run0 : Option (Grid 11) := box17503_6_gram1141_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1141_run0_eq : (box17503_6_gram1140_left.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a9439381438182a032a04310918484a140a1a381a0818031)) = box17503_6_gram1141_run0 := by decide +kernel

private def box17503_6_gram1141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1141_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a9439381438182a0))).map Grid.toRows)
private def box17503_6_gram1141_run8 : Option (Grid 11) := box17503_6_gram1141_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1141_run8_eq : (box17503_6_gram1141_run0.bind (run row17503Orientation.signs 8 0x82a992a8a298a28592a3a9439381438182a0)) = box17503_6_gram1141_run8 := by decide +kernel

private def box17503_6_gram1141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1141_run8.bind (run row17503Orientation.signs 1 0x82a9))).map Grid.toRows)
private def box17503_6_gram1141_run16 : Option (Grid 11) := box17503_6_gram1141_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1141_run16_eq : (box17503_6_gram1141_run8.bind (run row17503Orientation.signs 1 0x82a9)) = box17503_6_gram1141_run16 := by decide +kernel

private theorem box17503_6_gram1141_run : box17503_6_gram1140_left.bind (run row17503Orientation.signs 17 0x82a992a8a298a28592a3a9439381438182a032a04310918484a140a1a381a0818031) = box17503_6_gram1141_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82a992a8a298a28592a3a9439381438182a032a04310918484a140a1a381a0818031 box17503_6_gram1141_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82a992a8a298a28592a3a9439381438182a0 box17503_6_gram1141_run8_eq (box17503_6_gram1141_run16_eq))

def box17503_6_gram1141 : Tree 11 := .close 17 0x82a992a8a298a28592a3a9439381438182a032a04310918484a140a1a381a0818031
private theorem box17503_6_gram1141_checked : box17503_6_gram1141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1140_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1141_run (by decide +kernel)

private def box17503_6_gram1142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1140_right.bind (run row17503Orientation.signs 8 0xa921a280918082302130a92032a993a892a890a8a28591a4a9439052438182a093a850a895a392a39083a94384a1a981a381938143818031))).map Grid.toRows)
private def box17503_6_gram1142_run0 : Option (Grid 11) := box17503_6_gram1142_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1142_run0_eq : (box17503_6_gram1140_right.bind (run row17503Orientation.signs 8 0xa921a280918082302130a92032a993a892a890a8a28591a4a9439052438182a093a850a895a392a39083a94384a1a981a381938143818031)) = box17503_6_gram1142_run0 := by decide +kernel

private def box17503_6_gram1142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1142_run0.bind (run row17503Orientation.signs 8 0xa921a280918082302130a92032a993a892a890a8a28591a4a9439052438182a093a850a895a392a3))).map Grid.toRows)
private def box17503_6_gram1142_run8 : Option (Grid 11) := box17503_6_gram1142_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1142_run8_eq : (box17503_6_gram1142_run0.bind (run row17503Orientation.signs 8 0xa921a280918082302130a92032a993a892a890a8a28591a4a9439052438182a093a850a895a392a3)) = box17503_6_gram1142_run8 := by decide +kernel

private def box17503_6_gram1142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1142_run8.bind (run row17503Orientation.signs 8 0xa921a280918082302130a92032a993a892a890a8a28591a4))).map Grid.toRows)
private def box17503_6_gram1142_run16 : Option (Grid 11) := box17503_6_gram1142_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1142_run16_eq : (box17503_6_gram1142_run8.bind (run row17503Orientation.signs 8 0xa921a280918082302130a92032a993a892a890a8a28591a4)) = box17503_6_gram1142_run16 := by decide +kernel

private def box17503_6_gram1142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1142_run16.bind (run row17503Orientation.signs 4 0xa921a28091808230))).map Grid.toRows)
private def box17503_6_gram1142_run24 : Option (Grid 11) := box17503_6_gram1142_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1142_run24_eq : (box17503_6_gram1142_run16.bind (run row17503Orientation.signs 4 0xa921a28091808230)) = box17503_6_gram1142_run24 := by decide +kernel

private theorem box17503_6_gram1142_run : box17503_6_gram1140_right.bind (run row17503Orientation.signs 28 0xa921a280918082302130a92032a993a892a890a8a28591a4a9439052438182a093a850a895a392a39083a94384a1a981a381938143818031) = box17503_6_gram1142_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa921a280918082302130a92032a993a892a890a8a28591a4a9439052438182a093a850a895a392a39083a94384a1a981a381938143818031 box17503_6_gram1142_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa921a280918082302130a92032a993a892a890a8a28591a4a9439052438182a093a850a895a392a3 box17503_6_gram1142_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa921a280918082302130a92032a993a892a890a8a28591a4 box17503_6_gram1142_run16_eq (box17503_6_gram1142_run24_eq)))

def box17503_6_gram1142 : Tree 11 := .close 28 0xa921a280918082302130a92032a993a892a890a8a28591a4a9439052438182a093a850a895a392a39083a94384a1a981a381938143818031
private theorem box17503_6_gram1142_checked : box17503_6_gram1142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1140_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1142_run (by decide +kernel)

def box17503_6_gram1140 : Tree 11 := .split 12 0x91a4a98191a4a98191a4a981321021a053a8a28591a484a1 1 8 (110973928951480) box17503_6_gram1141 box17503_6_gram1142
private theorem box17503_6_gram1140_checked : box17503_6_gram1140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1139_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1140_run box17503_6_gram1140_left_eq box17503_6_gram1140_right_eq box17503_6_gram1141_checked box17503_6_gram1142_checked

private def box17503_6_gram1143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1139_right.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052a98092859543905253a8a2859285954354a1a98193814381904182a0a310431053a851a850a8a285918484a140a1a081))).map Grid.toRows)
private def box17503_6_gram1143_run0 : Option (Grid 11) := box17503_6_gram1143_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1143_run0_eq : (box17503_6_gram1139_right.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052a98092859543905253a8a2859285954354a1a98193814381904182a0a310431053a851a850a8a285918484a140a1a081)) = box17503_6_gram1143_run0 := by decide +kernel

private def box17503_6_gram1143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1143_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052a98092859543905253a8a2859285954354a1a98193814381904182a0a3104310))).map Grid.toRows)
private def box17503_6_gram1143_run8 : Option (Grid 11) := box17503_6_gram1143_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1143_run8_eq : (box17503_6_gram1143_run0.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052a98092859543905253a8a2859285954354a1a98193814381904182a0a3104310)) = box17503_6_gram1143_run8 := by decide +kernel

private def box17503_6_gram1143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1143_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052a98092859543905253a8a28592859543))).map Grid.toRows)
private def box17503_6_gram1143_run16 : Option (Grid 11) := box17503_6_gram1143_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1143_run16_eq : (box17503_6_gram1143_run8.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052a98092859543905253a8a28592859543)) = box17503_6_gram1143_run16 := by decide +kernel

private def box17503_6_gram1143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1143_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052))).map Grid.toRows)
private def box17503_6_gram1143_run24 : Option (Grid 11) := box17503_6_gram1143_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1143_run24_eq : (box17503_6_gram1143_run16.bind (run row17503Orientation.signs 8 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052)) = box17503_6_gram1143_run24 := by decide +kernel

private def box17503_6_gram1143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1143_run24.bind (run row17503Orientation.signs 7 0xa941a92191802130a92032a993a8))).map Grid.toRows)
private def box17503_6_gram1143_run32 : Option (Grid 11) := box17503_6_gram1143_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1143_run32_eq : (box17503_6_gram1143_run24.bind (run row17503Orientation.signs 7 0xa941a92191802130a92032a993a8)) = box17503_6_gram1143_run32 := by decide +kernel

private theorem box17503_6_gram1143_run : box17503_6_gram1139_right.bind (run row17503Orientation.signs 39 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052a98092859543905253a8a2859285954354a1a98193814381904182a0a310431053a851a850a8a285918484a140a1a081) = box17503_6_gram1143_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052a98092859543905253a8a2859285954354a1a98193814381904182a0a310431053a851a850a8a285918484a140a1a081 box17503_6_gram1143_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052a98092859543905253a8a2859285954354a1a98193814381904182a0a3104310 box17503_6_gram1143_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052a98092859543905253a8a28592859543 box17503_6_gram1143_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052 box17503_6_gram1143_run24_eq (box17503_6_gram1143_run32_eq))))

def box17503_6_gram1143 : Tree 11 := .close 39 0xa941a92191802130a92032a993a891a4a943a9819381908191a490a49052a98092859543905253a8a2859285954354a1a98193814381904182a0a310431053a851a850a8a285918484a140a1a081
private theorem box17503_6_gram1143_checked : box17503_6_gram1143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1139_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1143_run (by decide +kernel)

def box17503_6_gram1139 : Tree 11 := .split 9 0x82a0a28551a454a182a0a31051a851a4a041 8 10 (-57309910024797) box17503_6_gram1140 box17503_6_gram1143
private theorem box17503_6_gram1139_checked : box17503_6_gram1139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1135_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1139_run box17503_6_gram1139_left_eq box17503_6_gram1139_right_eq box17503_6_gram1140_checked box17503_6_gram1143_checked

def box17503_6_gram1135 : Tree 11 := .split 2 0xa0818031 1 10 (184507073086180) box17503_6_gram1136 box17503_6_gram1139
private theorem box17503_6_gram1135_checked : box17503_6_gram1135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1134_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1135_run box17503_6_gram1135_left_eq box17503_6_gram1135_right_eq box17503_6_gram1136_checked box17503_6_gram1139_checked

private def box17503_6_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1134_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram1144_run0 : Option (Grid 11) := box17503_6_gram1144_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1144_run0_eq : (box17503_6_gram1134_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram1144_run0 := by decide +kernel

private theorem box17503_6_gram1144_run : box17503_6_gram1134_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram1144_run0 :=
  box17503_6_gram1144_run0_eq

private def box17503_6_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1144_run0 0 0 1 10 (184507073086180) false).map Grid.toRows)
private def box17503_6_gram1144_left : Option (Grid 11) := box17503_6_gram1144_leftRows.map Grid.ofRows
private theorem box17503_6_gram1144_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1144_run0 0 0 1 10 (184507073086180) false = box17503_6_gram1144_left := by decide +kernel

private def box17503_6_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1144_run0 0 0 1 10 (184507073086180) true).map Grid.toRows)
private def box17503_6_gram1144_right : Option (Grid 11) := box17503_6_gram1144_rightRows.map Grid.ofRows
private theorem box17503_6_gram1144_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1144_run0 0 0 1 10 (184507073086180) true = box17503_6_gram1144_right := by decide +kernel

private def box17503_6_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1144_left.bind (run row17503Orientation.signs 5 0x84a051a440a1a081a031))).map Grid.toRows)
private def box17503_6_gram1145_run0 : Option (Grid 11) := box17503_6_gram1145_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1145_run0_eq : (box17503_6_gram1144_left.bind (run row17503Orientation.signs 5 0x84a051a440a1a081a031)) = box17503_6_gram1145_run0 := by decide +kernel

private theorem box17503_6_gram1145_run : box17503_6_gram1144_left.bind (run row17503Orientation.signs 5 0x84a051a440a1a081a031) = box17503_6_gram1145_run0 :=
  box17503_6_gram1145_run0_eq

private def box17503_6_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1145_run0 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram1145_left : Option (Grid 11) := box17503_6_gram1145_leftRows.map Grid.ofRows
private theorem box17503_6_gram1145_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1145_run0 0 0 8 10 (-57309910024797) false = box17503_6_gram1145_left := by decide +kernel

private def box17503_6_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1145_run0 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram1145_right : Option (Grid 11) := box17503_6_gram1145_rightRows.map Grid.ofRows
private theorem box17503_6_gram1145_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1145_run0 0 0 8 10 (-57309910024797) true = box17503_6_gram1145_right := by decide +kernel

private def box17503_6_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1145_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4504354a1a981438153a891a851a891a484a1a381))).map Grid.toRows)
private def box17503_6_gram1146_run0 : Option (Grid 11) := box17503_6_gram1146_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1146_run0_eq : (box17503_6_gram1145_left.bind (run row17503Orientation.signs 8 0x91a4a98191a4504354a1a981438153a891a851a891a484a1a381)) = box17503_6_gram1146_run0 := by decide +kernel

private def box17503_6_gram1146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1146_run0.bind (run row17503Orientation.signs 5 0x91a4a98191a4504354a1))).map Grid.toRows)
private def box17503_6_gram1146_run8 : Option (Grid 11) := box17503_6_gram1146_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1146_run8_eq : (box17503_6_gram1146_run0.bind (run row17503Orientation.signs 5 0x91a4a98191a4504354a1)) = box17503_6_gram1146_run8 := by decide +kernel

private theorem box17503_6_gram1146_run : box17503_6_gram1145_left.bind (run row17503Orientation.signs 13 0x91a4a98191a4504354a1a981438153a891a851a891a484a1a381) = box17503_6_gram1146_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91a4a98191a4504354a1a981438153a891a851a891a484a1a381 box17503_6_gram1146_run0_eq (box17503_6_gram1146_run8_eq)

private def box17503_6_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1146_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1146_left : Option (Grid 11) := box17503_6_gram1146_leftRows.map Grid.ofRows
private theorem box17503_6_gram1146_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1146_run8 0 0 1 8 (135617603363148) false = box17503_6_gram1146_left := by decide +kernel

private def box17503_6_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1146_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1146_right : Option (Grid 11) := box17503_6_gram1146_rightRows.map Grid.ofRows
private theorem box17503_6_gram1146_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1146_run8 0 0 1 8 (135617603363148) true = box17503_6_gram1146_right := by decide +kernel

private def box17503_6_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1146_left.bind (run row17503Orientation.signs 8 0x8094905292a1213032a995a893a8a28591a4a943954354a1438182a0a25093a851a850a8a94384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1147_run0 : Option (Grid 11) := box17503_6_gram1147_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1147_run0_eq : (box17503_6_gram1146_left.bind (run row17503Orientation.signs 8 0x8094905292a1213032a995a893a8a28591a4a943954354a1438182a0a25093a851a850a8a94384a140a1a38193814381a0818031)) = box17503_6_gram1147_run0 := by decide +kernel

private def box17503_6_gram1147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1147_run0.bind (run row17503Orientation.signs 8 0x8094905292a1213032a995a893a8a28591a4a943954354a1438182a0a25093a851a850a8))).map Grid.toRows)
private def box17503_6_gram1147_run8 : Option (Grid 11) := box17503_6_gram1147_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1147_run8_eq : (box17503_6_gram1147_run0.bind (run row17503Orientation.signs 8 0x8094905292a1213032a995a893a8a28591a4a943954354a1438182a0a25093a851a850a8)) = box17503_6_gram1147_run8 := by decide +kernel

private def box17503_6_gram1147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1147_run8.bind (run row17503Orientation.signs 8 0x8094905292a1213032a995a893a8a28591a4a943))).map Grid.toRows)
private def box17503_6_gram1147_run16 : Option (Grid 11) := box17503_6_gram1147_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1147_run16_eq : (box17503_6_gram1147_run8.bind (run row17503Orientation.signs 8 0x8094905292a1213032a995a893a8a28591a4a943)) = box17503_6_gram1147_run16 := by decide +kernel

private def box17503_6_gram1147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1147_run16.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_6_gram1147_run24 : Option (Grid 11) := box17503_6_gram1147_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1147_run24_eq : (box17503_6_gram1147_run16.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_6_gram1147_run24 := by decide +kernel

private theorem box17503_6_gram1147_run : box17503_6_gram1146_left.bind (run row17503Orientation.signs 26 0x8094905292a1213032a995a893a8a28591a4a943954354a1438182a0a25093a851a850a8a94384a140a1a38193814381a0818031) = box17503_6_gram1147_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x8094905292a1213032a995a893a8a28591a4a943954354a1438182a0a25093a851a850a8a94384a140a1a38193814381a0818031 box17503_6_gram1147_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x8094905292a1213032a995a893a8a28591a4a943954354a1438182a0a25093a851a850a8 box17503_6_gram1147_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a1213032a995a893a8a28591a4a943 box17503_6_gram1147_run16_eq (box17503_6_gram1147_run24_eq)))

def box17503_6_gram1147 : Tree 11 := .close 26 0x8094905292a1213032a995a893a8a28591a4a943954354a1438182a0a25093a851a850a8a94384a140a1a38193814381a0818031
private theorem box17503_6_gram1147_checked : box17503_6_gram1147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1146_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1147_run (by decide +kernel)

private def box17503_6_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1146_right.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a095a8a985a285a943438182a0a250215095a893a891a851a850a895a3a94384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1148_run0 : Option (Grid 11) := box17503_6_gram1148_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1148_run0_eq : (box17503_6_gram1146_right.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a095a8a985a285a943438182a0a250215095a893a891a851a850a895a3a94384a1a38193814381a0818031)) = box17503_6_gram1148_run0 := by decide +kernel

private def box17503_6_gram1148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1148_run0.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a095a8a985a285a943438182a0a250215095a893a891a851a850a8))).map Grid.toRows)
private def box17503_6_gram1148_run8 : Option (Grid 11) := box17503_6_gram1148_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1148_run8_eq : (box17503_6_gram1148_run0.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a095a8a985a285a943438182a0a250215095a893a891a851a850a8)) = box17503_6_gram1148_run8 := by decide +kernel

private def box17503_6_gram1148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1148_run8.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a095a8a985a285a9434381))).map Grid.toRows)
private def box17503_6_gram1148_run16 : Option (Grid 11) := box17503_6_gram1148_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1148_run16_eq : (box17503_6_gram1148_run8.bind (run row17503Orientation.signs 8 0x321032a821988295a285928591a482a095a8a985a285a9434381)) = box17503_6_gram1148_run16 := by decide +kernel

private def box17503_6_gram1148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1148_run16.bind (run row17503Orientation.signs 5 0x321032a821988295a285))).map Grid.toRows)
private def box17503_6_gram1148_run24 : Option (Grid 11) := box17503_6_gram1148_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1148_run24_eq : (box17503_6_gram1148_run16.bind (run row17503Orientation.signs 5 0x321032a821988295a285)) = box17503_6_gram1148_run24 := by decide +kernel

private theorem box17503_6_gram1148_run : box17503_6_gram1146_right.bind (run row17503Orientation.signs 29 0x321032a821988295a285928591a482a095a8a985a285a943438182a0a250215095a893a891a851a850a895a3a94384a1a38193814381a0818031) = box17503_6_gram1148_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x321032a821988295a285928591a482a095a8a985a285a943438182a0a250215095a893a891a851a850a895a3a94384a1a38193814381a0818031 box17503_6_gram1148_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a821988295a285928591a482a095a8a985a285a943438182a0a250215095a893a891a851a850a8 box17503_6_gram1148_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a821988295a285928591a482a095a8a985a285a9434381 box17503_6_gram1148_run16_eq (box17503_6_gram1148_run24_eq)))

def box17503_6_gram1148 : Tree 11 := .close 29 0x321032a821988295a285928591a482a095a8a985a285a943438182a0a250215095a893a891a851a850a895a3a94384a1a38193814381a0818031
private theorem box17503_6_gram1148_checked : box17503_6_gram1148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1146_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1148_run (by decide +kernel)

def box17503_6_gram1146 : Tree 11 := .split 13 0x91a4a98191a4504354a1a981438153a891a851a891a484a1a381 1 8 (135617603363148) box17503_6_gram1147 box17503_6_gram1148
private theorem box17503_6_gram1146_checked : box17503_6_gram1146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1145_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1146_run box17503_6_gram1146_left_eq box17503_6_gram1146_right_eq box17503_6_gram1147_checked box17503_6_gram1148_checked

private def box17503_6_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1145_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a050a1a25151a8a081))).map Grid.toRows)
private def box17503_6_gram1149_run0 : Option (Grid 11) := box17503_6_gram1149_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1149_run0_eq : (box17503_6_gram1145_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a050a1a25151a8a081)) = box17503_6_gram1149_run0 := by decide +kernel

private theorem box17503_6_gram1149_run : box17503_6_gram1145_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a050a1a25151a8a081) = box17503_6_gram1149_run0 :=
  box17503_6_gram1149_run0_eq

private def box17503_6_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1149_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1149_left : Option (Grid 11) := box17503_6_gram1149_leftRows.map Grid.ofRows
private theorem box17503_6_gram1149_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1149_run0 0 0 1 8 (135617603363148) false = box17503_6_gram1149_left := by decide +kernel

private def box17503_6_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1149_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1149_right : Option (Grid 11) := box17503_6_gram1149_rightRows.map Grid.ofRows
private theorem box17503_6_gram1149_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1149_run0 0 0 1 8 (135617603363148) true = box17503_6_gram1149_right := by decide +kernel

private def box17503_6_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1149_left.bind (run row17503Orientation.signs 8 0x953292319521932132402130432032a995a893a832a84298a2859285a943954354a1a98193814381408182a042a053a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1150_run0 : Option (Grid 11) := box17503_6_gram1150_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1150_run0_eq : (box17503_6_gram1149_left.bind (run row17503Orientation.signs 8 0x953292319521932132402130432032a995a893a832a84298a2859285a943954354a1a98193814381408182a042a053a851a8918484a1a381a0818031)) = box17503_6_gram1150_run0 := by decide +kernel

private def box17503_6_gram1150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1150_run0.bind (run row17503Orientation.signs 8 0x953292319521932132402130432032a995a893a832a84298a2859285a943954354a1a98193814381408182a0))).map Grid.toRows)
private def box17503_6_gram1150_run8 : Option (Grid 11) := box17503_6_gram1150_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1150_run8_eq : (box17503_6_gram1150_run0.bind (run row17503Orientation.signs 8 0x953292319521932132402130432032a995a893a832a84298a2859285a943954354a1a98193814381408182a0)) = box17503_6_gram1150_run8 := by decide +kernel

private def box17503_6_gram1150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1150_run8.bind (run row17503Orientation.signs 8 0x953292319521932132402130432032a995a893a832a84298a2859285))).map Grid.toRows)
private def box17503_6_gram1150_run16 : Option (Grid 11) := box17503_6_gram1150_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1150_run16_eq : (box17503_6_gram1150_run8.bind (run row17503Orientation.signs 8 0x953292319521932132402130432032a995a893a832a84298a2859285)) = box17503_6_gram1150_run16 := by decide +kernel

private def box17503_6_gram1150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1150_run16.bind (run row17503Orientation.signs 6 0x953292319521932132402130))).map Grid.toRows)
private def box17503_6_gram1150_run24 : Option (Grid 11) := box17503_6_gram1150_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1150_run24_eq : (box17503_6_gram1150_run16.bind (run row17503Orientation.signs 6 0x953292319521932132402130)) = box17503_6_gram1150_run24 := by decide +kernel

private theorem box17503_6_gram1150_run : box17503_6_gram1149_left.bind (run row17503Orientation.signs 30 0x953292319521932132402130432032a995a893a832a84298a2859285a943954354a1a98193814381408182a042a053a851a8918484a1a381a0818031) = box17503_6_gram1150_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x953292319521932132402130432032a995a893a832a84298a2859285a943954354a1a98193814381408182a042a053a851a8918484a1a381a0818031 box17503_6_gram1150_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x953292319521932132402130432032a995a893a832a84298a2859285a943954354a1a98193814381408182a0 box17503_6_gram1150_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x953292319521932132402130432032a995a893a832a84298a2859285 box17503_6_gram1150_run16_eq (box17503_6_gram1150_run24_eq)))

def box17503_6_gram1150 : Tree 11 := .close 30 0x953292319521932132402130432032a995a893a832a84298a2859285a943954354a1a98193814381408182a042a053a851a8918484a1a381a0818031
private theorem box17503_6_gram1150_checked : box17503_6_gram1150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1149_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1150_run (by decide +kernel)

private def box17503_6_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1149_right.bind (run row17503Orientation.signs 8 0x8094905292a8a28592a3a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram1151_run0 : Option (Grid 11) := box17503_6_gram1151_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1151_run0_eq : (box17503_6_gram1149_right.bind (run row17503Orientation.signs 8 0x8094905292a8a28592a3a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031)) = box17503_6_gram1151_run0 := by decide +kernel

private def box17503_6_gram1151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1151_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a28592a3a943954354a1a98193814381408182a053a8))).map Grid.toRows)
private def box17503_6_gram1151_run8 : Option (Grid 11) := box17503_6_gram1151_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1151_run8_eq : (box17503_6_gram1151_run0.bind (run row17503Orientation.signs 8 0x8094905292a8a28592a3a943954354a1a98193814381408182a053a8)) = box17503_6_gram1151_run8 := by decide +kernel

private def box17503_6_gram1151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1151_run8.bind (run row17503Orientation.signs 6 0x8094905292a8a28592a3a943))).map Grid.toRows)
private def box17503_6_gram1151_run16 : Option (Grid 11) := box17503_6_gram1151_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1151_run16_eq : (box17503_6_gram1151_run8.bind (run row17503Orientation.signs 6 0x8094905292a8a28592a3a943)) = box17503_6_gram1151_run16 := by decide +kernel

private theorem box17503_6_gram1151_run : box17503_6_gram1149_right.bind (run row17503Orientation.signs 22 0x8094905292a8a28592a3a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031) = box17503_6_gram1151_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094905292a8a28592a3a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031 box17503_6_gram1151_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292a8a28592a3a943954354a1a98193814381408182a053a8 box17503_6_gram1151_run8_eq (box17503_6_gram1151_run16_eq))

def box17503_6_gram1151 : Tree 11 := .close 22 0x8094905292a8a28592a3a943954354a1a98193814381408182a053a891a851a850a8918484a1a381a0818031
private theorem box17503_6_gram1151_checked : box17503_6_gram1151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1149_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1151_run (by decide +kernel)

def box17503_6_gram1149 : Tree 11 := .split 8 0xa28582a0a28582a050a1a25151a8a081 1 8 (135617603363148) box17503_6_gram1150 box17503_6_gram1151
private theorem box17503_6_gram1149_checked : box17503_6_gram1149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1145_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1149_run box17503_6_gram1149_left_eq box17503_6_gram1149_right_eq box17503_6_gram1150_checked box17503_6_gram1151_checked

def box17503_6_gram1145 : Tree 11 := .split 5 0x84a051a440a1a081a031 8 10 (-57309910024797) box17503_6_gram1146 box17503_6_gram1149
private theorem box17503_6_gram1145_checked : box17503_6_gram1145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1144_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1145_run box17503_6_gram1145_left_eq box17503_6_gram1145_right_eq box17503_6_gram1146_checked box17503_6_gram1149_checked

private def box17503_6_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1144_right.bind (run row17503Orientation.signs 8 0x91a4504353a887a384a354a354a14381a37184a053a851a851a4718387a184a140a1a031a310))).map Grid.toRows)
private def box17503_6_gram1152_run0 : Option (Grid 11) := box17503_6_gram1152_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1152_run0_eq : (box17503_6_gram1144_right.bind (run row17503Orientation.signs 8 0x91a4504353a887a384a354a354a14381a37184a053a851a851a4718387a184a140a1a031a310)) = box17503_6_gram1152_run0 := by decide +kernel

private def box17503_6_gram1152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1152_run0.bind (run row17503Orientation.signs 8 0x91a4504353a887a384a354a354a14381a37184a053a8))).map Grid.toRows)
private def box17503_6_gram1152_run8 : Option (Grid 11) := box17503_6_gram1152_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1152_run8_eq : (box17503_6_gram1152_run0.bind (run row17503Orientation.signs 8 0x91a4504353a887a384a354a354a14381a37184a053a8)) = box17503_6_gram1152_run8 := by decide +kernel

private def box17503_6_gram1152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1152_run8.bind (run row17503Orientation.signs 3 0x91a4504353a8))).map Grid.toRows)
private def box17503_6_gram1152_run16 : Option (Grid 11) := box17503_6_gram1152_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1152_run16_eq : (box17503_6_gram1152_run8.bind (run row17503Orientation.signs 3 0x91a4504353a8)) = box17503_6_gram1152_run16 := by decide +kernel

private theorem box17503_6_gram1152_run : box17503_6_gram1144_right.bind (run row17503Orientation.signs 19 0x91a4504353a887a384a354a354a14381a37184a053a851a851a4718387a184a140a1a031a310) = box17503_6_gram1152_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x91a4504353a887a384a354a354a14381a37184a053a851a851a4718387a184a140a1a031a310 box17503_6_gram1152_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x91a4504353a887a384a354a354a14381a37184a053a8 box17503_6_gram1152_run8_eq (box17503_6_gram1152_run16_eq))

private def box17503_6_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1152_run16 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram1152_left : Option (Grid 11) := box17503_6_gram1152_leftRows.map Grid.ofRows
private theorem box17503_6_gram1152_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1152_run16 0 0 8 10 (-57309910024797) false = box17503_6_gram1152_left := by decide +kernel

private def box17503_6_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1152_run16 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram1152_right : Option (Grid 11) := box17503_6_gram1152_rightRows.map Grid.ofRows
private theorem box17503_6_gram1152_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1152_run16 0 0 8 10 (-57309910024797) true = box17503_6_gram1152_right := by decide +kernel

private def box17503_6_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1152_left.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943a251215095a893a853a8a98551a487a395a354a3a94393814381a37153a891a851a850a891a4718387a184a1a981a081))).map Grid.toRows)
private def box17503_6_gram1153_run0 : Option (Grid 11) := box17503_6_gram1153_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1153_run0_eq : (box17503_6_gram1152_left.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943a251215095a893a853a8a98551a487a395a354a3a94393814381a37153a891a851a850a891a4718387a184a1a981a081)) = box17503_6_gram1153_run0 := by decide +kernel

private def box17503_6_gram1153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1153_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943a251215095a893a853a8a98551a487a395a354a3a94393814381a37153a891a8))).map Grid.toRows)
private def box17503_6_gram1153_run8 : Option (Grid 11) := box17503_6_gram1153_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1153_run8_eq : (box17503_6_gram1153_run0.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943a251215095a893a853a8a98551a487a395a354a3a94393814381a37153a891a8)) = box17503_6_gram1153_run8 := by decide +kernel

private def box17503_6_gram1153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1153_run8.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943a251215095a893a853a8a98551a487a3))).map Grid.toRows)
private def box17503_6_gram1153_run16 : Option (Grid 11) := box17503_6_gram1153_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1153_run16_eq : (box17503_6_gram1153_run8.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943a251215095a893a853a8a98551a487a3)) = box17503_6_gram1153_run16 := by decide +kernel

private def box17503_6_gram1153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1153_run16.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943))).map Grid.toRows)
private def box17503_6_gram1153_run24 : Option (Grid 11) := box17503_6_gram1153_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1153_run24_eq : (box17503_6_gram1153_run16.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943)) = box17503_6_gram1153_run24 := by decide +kernel

private def box17503_6_gram1153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1153_run24.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a492a382a3a293a253a943a371a25121303210))).map Grid.toRows)
private def box17503_6_gram1153_run32 : Option (Grid 11) := box17503_6_gram1153_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1153_run32_eq : (box17503_6_gram1153_run24.bind (run row17503Orientation.signs 8 0x321032a921988295a28591a492a382a3a293a253a943a371a25121303210)) = box17503_6_gram1153_run32 := by decide +kernel

private def box17503_6_gram1153_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1153_run32.bind (run row17503Orientation.signs 7 0x321032a921988295a28591a492a3))).map Grid.toRows)
private def box17503_6_gram1153_run40 : Option (Grid 11) := box17503_6_gram1153_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1153_run40_eq : (box17503_6_gram1153_run32.bind (run row17503Orientation.signs 7 0x321032a921988295a28591a492a3)) = box17503_6_gram1153_run40 := by decide +kernel

private theorem box17503_6_gram1153_run : box17503_6_gram1152_left.bind (run row17503Orientation.signs 47 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943a251215095a893a853a8a98551a487a395a354a3a94393814381a37153a891a851a850a891a4718387a184a1a981a081) = box17503_6_gram1153_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943a251215095a893a853a8a98551a487a395a354a3a94393814381a37153a891a851a850a891a4718387a184a1a981a081 box17503_6_gram1153_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943a251215095a893a853a8a98551a487a395a354a3a94393814381a37153a891a8 box17503_6_gram1153_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943a251215095a893a853a8a98551a487a3 box17503_6_gram1153_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943 box17503_6_gram1153_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921988295a28591a492a382a3a293a253a943a371a25121303210 box17503_6_gram1153_run32_eq (box17503_6_gram1153_run40_eq)))))

def box17503_6_gram1153 : Tree 11 := .close 47 0x321032a921988295a28591a492a382a3a293a253a943a371a2512130321095a893a8329551a454a392a37183a943a251215095a893a853a8a98551a487a395a354a3a94393814381a37153a891a851a850a891a4718387a184a1a981a081
private theorem box17503_6_gram1153_checked : box17503_6_gram1153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1152_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1153_run (by decide +kernel)

private def box17503_6_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1152_right.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981))).map Grid.toRows)
private def box17503_6_gram1154_run0 : Option (Grid 11) := box17503_6_gram1154_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1154_run0_eq : (box17503_6_gram1152_right.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981)) = box17503_6_gram1154_run0 := by decide +kernel

private theorem box17503_6_gram1154_run : box17503_6_gram1152_right.bind (run row17503Orientation.signs 4 0x91a4a98191a4a981) = box17503_6_gram1154_run0 :=
  box17503_6_gram1154_run0_eq

private def box17503_6_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1154_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1154_left : Option (Grid 11) := box17503_6_gram1154_leftRows.map Grid.ofRows
private theorem box17503_6_gram1154_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1154_run0 0 0 1 8 (135617603363148) false = box17503_6_gram1154_left := by decide +kernel

private def box17503_6_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1154_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1154_right : Option (Grid 11) := box17503_6_gram1154_rightRows.map Grid.ofRows
private theorem box17503_6_gram1154_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1154_run0 0 0 1 8 (135617603363148) true = box17503_6_gram1154_right := by decide +kernel

private def box17503_6_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1154_left.bind (run row17503Orientation.signs 8 0x809490529271726121306120321032a995a893a861987296a285928591a495a3a94397814381408182a0a250215093a853a851a850a8a94384a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1155_run0 : Option (Grid 11) := box17503_6_gram1155_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1155_run0_eq : (box17503_6_gram1154_left.bind (run row17503Orientation.signs 8 0x809490529271726121306120321032a995a893a861987296a285928591a495a3a94397814381408182a0a250215093a853a851a850a8a94384a1a981a38193814381a0818031)) = box17503_6_gram1155_run0 := by decide +kernel

private def box17503_6_gram1155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1155_run0.bind (run row17503Orientation.signs 8 0x809490529271726121306120321032a995a893a861987296a285928591a495a3a94397814381408182a0a250215093a853a851a850a8))).map Grid.toRows)
private def box17503_6_gram1155_run8 : Option (Grid 11) := box17503_6_gram1155_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1155_run8_eq : (box17503_6_gram1155_run0.bind (run row17503Orientation.signs 8 0x809490529271726121306120321032a995a893a861987296a285928591a495a3a94397814381408182a0a250215093a853a851a850a8)) = box17503_6_gram1155_run8 := by decide +kernel

private def box17503_6_gram1155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1155_run8.bind (run row17503Orientation.signs 8 0x809490529271726121306120321032a995a893a861987296a285928591a495a3a94397814381))).map Grid.toRows)
private def box17503_6_gram1155_run16 : Option (Grid 11) := box17503_6_gram1155_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1155_run16_eq : (box17503_6_gram1155_run8.bind (run row17503Orientation.signs 8 0x809490529271726121306120321032a995a893a861987296a285928591a495a3a94397814381)) = box17503_6_gram1155_run16 := by decide +kernel

private def box17503_6_gram1155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1155_run16.bind (run row17503Orientation.signs 8 0x809490529271726121306120321032a995a893a86198))).map Grid.toRows)
private def box17503_6_gram1155_run24 : Option (Grid 11) := box17503_6_gram1155_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1155_run24_eq : (box17503_6_gram1155_run16.bind (run row17503Orientation.signs 8 0x809490529271726121306120321032a995a893a86198)) = box17503_6_gram1155_run24 := by decide +kernel

private def box17503_6_gram1155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1155_run24.bind (run row17503Orientation.signs 3 0x809490529271))).map Grid.toRows)
private def box17503_6_gram1155_run32 : Option (Grid 11) := box17503_6_gram1155_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1155_run32_eq : (box17503_6_gram1155_run24.bind (run row17503Orientation.signs 3 0x809490529271)) = box17503_6_gram1155_run32 := by decide +kernel

private theorem box17503_6_gram1155_run : box17503_6_gram1154_left.bind (run row17503Orientation.signs 35 0x809490529271726121306120321032a995a893a861987296a285928591a495a3a94397814381408182a0a250215093a853a851a850a8a94384a1a981a38193814381a0818031) = box17503_6_gram1155_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x809490529271726121306120321032a995a893a861987296a285928591a495a3a94397814381408182a0a250215093a853a851a850a8a94384a1a981a38193814381a0818031 box17503_6_gram1155_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x809490529271726121306120321032a995a893a861987296a285928591a495a3a94397814381408182a0a250215093a853a851a850a8 box17503_6_gram1155_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x809490529271726121306120321032a995a893a861987296a285928591a495a3a94397814381 box17503_6_gram1155_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x809490529271726121306120321032a995a893a86198 box17503_6_gram1155_run24_eq (box17503_6_gram1155_run32_eq))))

def box17503_6_gram1155 : Tree 11 := .close 35 0x809490529271726121306120321032a995a893a861987296a285928591a495a3a94397814381408182a0a250215093a853a851a850a8a94384a1a981a38193814381a0818031
private theorem box17503_6_gram1155_checked : box17503_6_gram1155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1154_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1155_run (by decide +kernel)

private def box17503_6_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1154_right.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a495a392a3a9434381a371a25182a0a250215093a853a891a851a850a851a47183a94387a184a1a98193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1156_run0 : Option (Grid 11) := box17503_6_gram1156_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1156_run0_eq : (box17503_6_gram1154_right.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a495a392a3a9434381a371a25182a0a250215093a853a891a851a850a851a47183a94387a184a1a98193814381a0818031)) = box17503_6_gram1156_run0 := by decide +kernel

private def box17503_6_gram1156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1156_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a495a392a3a9434381a371a25182a0a250215093a853a891a851a850a851a47183))).map Grid.toRows)
private def box17503_6_gram1156_run8 : Option (Grid 11) := box17503_6_gram1156_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1156_run8_eq : (box17503_6_gram1156_run0.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a495a392a3a9434381a371a25182a0a250215093a853a891a851a850a851a47183)) = box17503_6_gram1156_run8 := by decide +kernel

private def box17503_6_gram1156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1156_run8.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a495a392a3a9434381a371a25182a0a250))).map Grid.toRows)
private def box17503_6_gram1156_run16 : Option (Grid 11) := box17503_6_gram1156_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1156_run16_eq : (box17503_6_gram1156_run8.bind (run row17503Orientation.signs 8 0x312032a993a821988295a28591a495a392a3a9434381a371a25182a0a250)) = box17503_6_gram1156_run16 := by decide +kernel

private def box17503_6_gram1156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1156_run16.bind (run row17503Orientation.signs 7 0x312032a993a821988295a28591a4))).map Grid.toRows)
private def box17503_6_gram1156_run24 : Option (Grid 11) := box17503_6_gram1156_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1156_run24_eq : (box17503_6_gram1156_run16.bind (run row17503Orientation.signs 7 0x312032a993a821988295a28591a4)) = box17503_6_gram1156_run24 := by decide +kernel

private theorem box17503_6_gram1156_run : box17503_6_gram1154_right.bind (run row17503Orientation.signs 31 0x312032a993a821988295a28591a495a392a3a9434381a371a25182a0a250215093a853a891a851a850a851a47183a94387a184a1a98193814381a0818031) = box17503_6_gram1156_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x312032a993a821988295a28591a495a392a3a9434381a371a25182a0a250215093a853a891a851a850a851a47183a94387a184a1a98193814381a0818031 box17503_6_gram1156_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x312032a993a821988295a28591a495a392a3a9434381a371a25182a0a250215093a853a891a851a850a851a47183 box17503_6_gram1156_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a993a821988295a28591a495a392a3a9434381a371a25182a0a250 box17503_6_gram1156_run16_eq (box17503_6_gram1156_run24_eq)))

def box17503_6_gram1156 : Tree 11 := .close 31 0x312032a993a821988295a28591a495a392a3a9434381a371a25182a0a250215093a853a891a851a850a851a47183a94387a184a1a98193814381a0818031
private theorem box17503_6_gram1156_checked : box17503_6_gram1156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1154_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1156_run (by decide +kernel)

def box17503_6_gram1154 : Tree 11 := .split 4 0x91a4a98191a4a981 1 8 (135617603363148) box17503_6_gram1155 box17503_6_gram1156
private theorem box17503_6_gram1154_checked : box17503_6_gram1154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1152_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1154_run box17503_6_gram1154_left_eq box17503_6_gram1154_right_eq box17503_6_gram1155_checked box17503_6_gram1156_checked

def box17503_6_gram1152 : Tree 11 := .split 19 0x91a4504353a887a384a354a354a14381a37184a053a851a851a4718387a184a140a1a031a310 8 10 (-57309910024797) box17503_6_gram1153 box17503_6_gram1154
private theorem box17503_6_gram1152_checked : box17503_6_gram1152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1144_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1152_run box17503_6_gram1152_left_eq box17503_6_gram1152_right_eq box17503_6_gram1153_checked box17503_6_gram1154_checked

def box17503_6_gram1144 : Tree 11 := .split 1 0x8031 1 10 (184507073086180) box17503_6_gram1145 box17503_6_gram1152
private theorem box17503_6_gram1144_checked : box17503_6_gram1144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1134_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1144_run box17503_6_gram1144_left_eq box17503_6_gram1144_right_eq box17503_6_gram1145_checked box17503_6_gram1152_checked

def box17503_6_gram1134 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram1135 box17503_6_gram1144
theorem box17503_6_gram1134_checked : box17503_6_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1112_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1134_run box17503_6_gram1134_left_eq box17503_6_gram1134_right_eq box17503_6_gram1135_checked box17503_6_gram1144_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
