module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1054_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_14_gram1080_run0 : Option (Grid 11) := box36647_14_gram1080_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1080_run0_eq : (box36647_14_gram1054_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_14_gram1080_run0 := by decide +kernel

private theorem box36647_14_gram1080_run : box36647_14_gram1054_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_14_gram1080_run0 :=
  box36647_14_gram1080_run0_eq

private def box36647_14_gram1080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1080_run0 0 0 5 6 (52726045636846) false).map Grid.toRows)
private def box36647_14_gram1080_left : Option (Grid 11) := box36647_14_gram1080_leftRows.map Grid.ofRows
private theorem box36647_14_gram1080_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1080_run0 0 0 5 6 (52726045636846) false = box36647_14_gram1080_left := by decide +kernel

private def box36647_14_gram1080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1080_run0 0 0 5 6 (52726045636846) true).map Grid.toRows)
private def box36647_14_gram1080_right : Option (Grid 11) := box36647_14_gram1080_rightRows.map Grid.ofRows
private theorem box36647_14_gram1080_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1080_run0 0 0 5 6 (52726045636846) true = box36647_14_gram1080_right := by decide +kernel

private def box36647_14_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1080_left.bind (run row36647Orientation.signs 8 0xa465a26565a2a06260525041a26540a165a2a06260525041a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_14_gram1081_run0 : Option (Grid 11) := box36647_14_gram1081_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1081_run0_eq : (box36647_14_gram1080_left.bind (run row36647Orientation.signs 8 0xa465a26565a2a06260525041a26540a165a2a06260525041a26565a2a26565a261a5a265)) = box36647_14_gram1081_run0 := by decide +kernel

private def box36647_14_gram1081_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1081_run0.bind (run row36647Orientation.signs 8 0xa465a26565a2a06260525041a26540a165a2a062))).map Grid.toRows)
private def box36647_14_gram1081_run8 : Option (Grid 11) := box36647_14_gram1081_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1081_run8_eq : (box36647_14_gram1081_run0.bind (run row36647Orientation.signs 8 0xa465a26565a2a06260525041a26540a165a2a062)) = box36647_14_gram1081_run8 := by decide +kernel

private def box36647_14_gram1081_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1081_run8.bind (run row36647Orientation.signs 2 0xa465a265))).map Grid.toRows)
private def box36647_14_gram1081_run16 : Option (Grid 11) := box36647_14_gram1081_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1081_run16_eq : (box36647_14_gram1081_run8.bind (run row36647Orientation.signs 2 0xa465a265)) = box36647_14_gram1081_run16 := by decide +kernel

private theorem box36647_14_gram1081_run : box36647_14_gram1080_left.bind (run row36647Orientation.signs 18 0xa465a26565a2a06260525041a26540a165a2a06260525041a26565a2a26565a261a5a265) = box36647_14_gram1081_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0xa465a26565a2a06260525041a26540a165a2a06260525041a26565a2a26565a261a5a265 box36647_14_gram1081_run0_eq (run_from_eq row36647Orientation.signs 8 2 0xa465a26565a2a06260525041a26540a165a2a062 box36647_14_gram1081_run8_eq (box36647_14_gram1081_run16_eq))

private def box36647_14_gram1081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1081_run16 0 0 4 5 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram1081_left : Option (Grid 11) := box36647_14_gram1081_leftRows.map Grid.ofRows
private theorem box36647_14_gram1081_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1081_run16 0 0 4 5 (176009099206376) false = box36647_14_gram1081_left := by decide +kernel

private def box36647_14_gram1081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1081_run16 0 0 4 5 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram1081_right : Option (Grid 11) := box36647_14_gram1081_rightRows.map Grid.ofRows
private theorem box36647_14_gram1081_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1081_run16 0 0 4 5 (176009099206376) true = box36647_14_gram1081_right := by decide +kernel

private def box36647_14_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1081_left.bind (run row36647Orientation.signs 8 0x5164615465a26451a265619465a291a49154))).map Grid.toRows)
private def box36647_14_gram1082_run0 : Option (Grid 11) := box36647_14_gram1082_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1082_run0_eq : (box36647_14_gram1081_left.bind (run row36647Orientation.signs 8 0x5164615465a26451a265619465a291a49154)) = box36647_14_gram1082_run0 := by decide +kernel

private def box36647_14_gram1082_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1082_run0.bind (run row36647Orientation.signs 1 0x5164))).map Grid.toRows)
private def box36647_14_gram1082_run8 : Option (Grid 11) := box36647_14_gram1082_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1082_run8_eq : (box36647_14_gram1082_run0.bind (run row36647Orientation.signs 1 0x5164)) = box36647_14_gram1082_run8 := by decide +kernel

private theorem box36647_14_gram1082_run : box36647_14_gram1081_left.bind (run row36647Orientation.signs 9 0x5164615465a26451a265619465a291a49154) = box36647_14_gram1082_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x5164615465a26451a265619465a291a49154 box36647_14_gram1082_run0_eq (box36647_14_gram1082_run8_eq)

def box36647_14_gram1082 : Tree 11 := .close 9 0x5164615465a26451a265619465a291a49154
private theorem box36647_14_gram1082_checked : box36647_14_gram1082.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1081_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1082_run (by decide +kernel)

private def box36647_14_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1081_right.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165216598a491a461a461947691a9613140312021a992a642a6a46591a476946194a9649154715465a240a1a45174519541))).map Grid.toRows)
private def box36647_14_gram1083_run0 : Option (Grid 11) := box36647_14_gram1083_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1083_run0_eq : (box36647_14_gram1081_right.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165216598a491a461a461947691a9613140312021a992a642a6a46591a476946194a9649154715465a240a1a45174519541)) = box36647_14_gram1083_run0 := by decide +kernel

private def box36647_14_gram1083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1083_run0.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165216598a491a461a461947691a9613140312021a992a642a6a46591a476946194))).map Grid.toRows)
private def box36647_14_gram1083_run8 : Option (Grid 11) := box36647_14_gram1083_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1083_run8_eq : (box36647_14_gram1083_run0.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165216598a491a461a461947691a9613140312021a992a642a6a46591a476946194)) = box36647_14_gram1083_run8 := by decide +kernel

private def box36647_14_gram1083_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1083_run8.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165216598a491a461a461947691a9613140))).map Grid.toRows)
private def box36647_14_gram1083_run16 : Option (Grid 11) := box36647_14_gram1083_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1083_run16_eq : (box36647_14_gram1083_run8.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165216598a491a461a461947691a9613140)) = box36647_14_gram1083_run16 := by decide +kernel

private def box36647_14_gram1083_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1083_run16.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165))).map Grid.toRows)
private def box36647_14_gram1083_run24 : Option (Grid 11) := box36647_14_gram1083_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1083_run24_eq : (box36647_14_gram1083_run16.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165)) = box36647_14_gram1083_run24 := by decide +kernel

private def box36647_14_gram1083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1083_run24.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961))).map Grid.toRows)
private def box36647_14_gram1083_run32 : Option (Grid 11) := box36647_14_gram1083_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1083_run32_eq : (box36647_14_gram1083_run24.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961)) = box36647_14_gram1083_run32 := by decide +kernel

private def box36647_14_gram1083_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1083_run32.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a48594))).map Grid.toRows)
private def box36647_14_gram1083_run40 : Option (Grid 11) := box36647_14_gram1083_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1083_run40_eq : (box36647_14_gram1083_run32.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a48594)) = box36647_14_gram1083_run40 := by decide +kernel

private def box36647_14_gram1083_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1083_run40.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a5))).map Grid.toRows)
private def box36647_14_gram1083_run48 : Option (Grid 11) := box36647_14_gram1083_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1083_run48_eq : (box36647_14_gram1083_run40.bind (run row36647Orientation.signs 8 0x72313120321021a992a6317672a561a521a5)) = box36647_14_gram1083_run48 := by decide +kernel

private def box36647_14_gram1083_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1083_run48.bind (run row36647Orientation.signs 1 0x7231))).map Grid.toRows)
private def box36647_14_gram1083_run56 : Option (Grid 11) := box36647_14_gram1083_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1083_run56_eq : (box36647_14_gram1083_run48.bind (run row36647Orientation.signs 1 0x7231)) = box36647_14_gram1083_run56 := by decide +kernel

private theorem box36647_14_gram1083_run : box36647_14_gram1081_right.bind (run row36647Orientation.signs 57 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165216598a491a461a461947691a9613140312021a992a642a6a46591a476946194a9649154715465a240a1a45174519541) = box36647_14_gram1083_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165216598a491a461a461947691a9613140312021a992a642a6a46591a476946194a9649154715465a240a1a45174519541 box36647_14_gram1083_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165216598a491a461a461947691a9613140312021a992a642a6a46591a476946194 box36647_14_gram1083_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165216598a491a461a461947691a9613140 box36647_14_gram1083_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165 box36647_14_gram1083_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961 box36647_14_gram1083_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a48594 box36647_14_gram1083_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x72313120321021a992a6317672a561a521a5 box36647_14_gram1083_run48_eq (box36647_14_gram1083_run56_eq)))))))

def box36647_14_gram1083 : Tree 11 := .close 57 0x72313120321021a992a6317672a561a521a56385a765a165716586a491a461a485949864a16465a2534295a1a7917691a961a4616451425131203210a265a1657165216598a491a461a461947691a9613140312021a992a642a6a46591a476946194a9649154715465a240a1a45174519541
private theorem box36647_14_gram1083_checked : box36647_14_gram1083.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1081_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1083_run (by decide +kernel)

def box36647_14_gram1081 : Tree 11 := .split 18 0xa465a26565a2a06260525041a26540a165a2a06260525041a26565a2a26565a261a5a265 4 5 (176009099206376) box36647_14_gram1082 box36647_14_gram1083
private theorem box36647_14_gram1081_checked : box36647_14_gram1081.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1080_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1081_run box36647_14_gram1081_left_eq box36647_14_gram1081_right_eq box36647_14_gram1082_checked box36647_14_gram1083_checked

private def box36647_14_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1080_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram1084_run0 : Option (Grid 11) := box36647_14_gram1084_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1084_run0_eq : (box36647_14_gram1080_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram1084_run0 := by decide +kernel

private theorem box36647_14_gram1084_run : box36647_14_gram1080_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram1084_run0 :=
  box36647_14_gram1084_run0_eq

private def box36647_14_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1084_run0 0 0 4 5 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram1084_left : Option (Grid 11) := box36647_14_gram1084_leftRows.map Grid.ofRows
private theorem box36647_14_gram1084_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1084_run0 0 0 4 5 (176009099206376) false = box36647_14_gram1084_left := by decide +kernel

private def box36647_14_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1084_run0 0 0 4 5 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram1084_right : Option (Grid 11) := box36647_14_gram1084_rightRows.map Grid.ofRows
private theorem box36647_14_gram1084_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1084_run0 0 0 4 5 (176009099206376) true = box36647_14_gram1084_right := by decide +kernel

private def box36647_14_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1084_left.bind (run row36647Orientation.signs 8 0x21a691a461946152a96121a691a461947154a96191a46152a961745121a6619471546152215091a491545041))).map Grid.toRows)
private def box36647_14_gram1085_run0 : Option (Grid 11) := box36647_14_gram1085_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1085_run0_eq : (box36647_14_gram1084_left.bind (run row36647Orientation.signs 8 0x21a691a461946152a96121a691a461947154a96191a46152a961745121a6619471546152215091a491545041)) = box36647_14_gram1085_run0 := by decide +kernel

private def box36647_14_gram1085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1085_run0.bind (run row36647Orientation.signs 8 0x21a691a461946152a96121a691a461947154a96191a46152a9617451))).map Grid.toRows)
private def box36647_14_gram1085_run8 : Option (Grid 11) := box36647_14_gram1085_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1085_run8_eq : (box36647_14_gram1085_run0.bind (run row36647Orientation.signs 8 0x21a691a461946152a96121a691a461947154a96191a46152a9617451)) = box36647_14_gram1085_run8 := by decide +kernel

private def box36647_14_gram1085_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1085_run8.bind (run row36647Orientation.signs 6 0x21a691a461946152a96121a6))).map Grid.toRows)
private def box36647_14_gram1085_run16 : Option (Grid 11) := box36647_14_gram1085_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1085_run16_eq : (box36647_14_gram1085_run8.bind (run row36647Orientation.signs 6 0x21a691a461946152a96121a6)) = box36647_14_gram1085_run16 := by decide +kernel

private theorem box36647_14_gram1085_run : box36647_14_gram1084_left.bind (run row36647Orientation.signs 22 0x21a691a461946152a96121a691a461947154a96191a46152a961745121a6619471546152215091a491545041) = box36647_14_gram1085_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x21a691a461946152a96121a691a461947154a96191a46152a961745121a6619471546152215091a491545041 box36647_14_gram1085_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x21a691a461946152a96121a691a461947154a96191a46152a9617451 box36647_14_gram1085_run8_eq (box36647_14_gram1085_run16_eq))

private def box36647_14_gram1085_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1085_run16 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram1085_left : Option (Grid 11) := box36647_14_gram1085_leftRows.map Grid.ofRows
private theorem box36647_14_gram1085_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1085_run16 0 0 4 6 (-126695877778564) false = box36647_14_gram1085_left := by decide +kernel

private def box36647_14_gram1085_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1085_run16 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram1085_right : Option (Grid 11) := box36647_14_gram1085_rightRows.map Grid.ofRows
private theorem box36647_14_gram1085_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1085_run16 0 0 4 6 (-126695877778564) true = box36647_14_gram1085_right := by decide +kernel

private def box36647_14_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1085_left.bind (run row36647Orientation.signs 8 0x7691a9619164618481a991646152a96121a691a461846152a96181a921a686a491a47694619498646152a961))).map Grid.toRows)
private def box36647_14_gram1086_run0 : Option (Grid 11) := box36647_14_gram1086_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1086_run0_eq : (box36647_14_gram1085_left.bind (run row36647Orientation.signs 8 0x7691a9619164618481a991646152a96121a691a461846152a96181a921a686a491a47694619498646152a961)) = box36647_14_gram1086_run0 := by decide +kernel

private def box36647_14_gram1086_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1086_run0.bind (run row36647Orientation.signs 8 0x7691a9619164618481a991646152a96121a691a461846152a96181a9))).map Grid.toRows)
private def box36647_14_gram1086_run8 : Option (Grid 11) := box36647_14_gram1086_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1086_run8_eq : (box36647_14_gram1086_run0.bind (run row36647Orientation.signs 8 0x7691a9619164618481a991646152a96121a691a461846152a96181a9)) = box36647_14_gram1086_run8 := by decide +kernel

private def box36647_14_gram1086_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1086_run8.bind (run row36647Orientation.signs 6 0x7691a9619164618481a99164))).map Grid.toRows)
private def box36647_14_gram1086_run16 : Option (Grid 11) := box36647_14_gram1086_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1086_run16_eq : (box36647_14_gram1086_run8.bind (run row36647Orientation.signs 6 0x7691a9619164618481a99164)) = box36647_14_gram1086_run16 := by decide +kernel

private theorem box36647_14_gram1086_run : box36647_14_gram1085_left.bind (run row36647Orientation.signs 22 0x7691a9619164618481a991646152a96121a691a461846152a96181a921a686a491a47694619498646152a961) = box36647_14_gram1086_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x7691a9619164618481a991646152a96121a691a461846152a96181a921a686a491a47694619498646152a961 box36647_14_gram1086_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x7691a9619164618481a991646152a96121a691a461846152a96181a9 box36647_14_gram1086_run8_eq (box36647_14_gram1086_run16_eq))

private def box36647_14_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1086_run16 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram1086_left : Option (Grid 11) := box36647_14_gram1086_leftRows.map Grid.ofRows
private theorem box36647_14_gram1086_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1086_run16 0 0 5 6 (77382656350752) false = box36647_14_gram1086_left := by decide +kernel

private def box36647_14_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1086_run16 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram1086_right : Option (Grid 11) := box36647_14_gram1086_rightRows.map Grid.ofRows
private theorem box36647_14_gram1086_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1086_run16 0 0 5 6 (77382656350752) true = box36647_14_gram1086_right := by decide +kernel

private def box36647_14_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1086_left.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a642967165216598a486a492a482a491a498646154a4627691a961a46154616451425192a642a6a26571652165916461546152))).map Grid.toRows)
private def box36647_14_gram1087_run0 : Option (Grid 11) := box36647_14_gram1087_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1087_run0_eq : (box36647_14_gram1086_left.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a642967165216598a486a492a482a491a498646154a4627691a961a46154616451425192a642a6a26571652165916461546152)) = box36647_14_gram1087_run0 := by decide +kernel

private def box36647_14_gram1087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1087_run0.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a642967165216598a486a492a482a491a498646154a4627691a961a461546164514251))).map Grid.toRows)
private def box36647_14_gram1087_run8 : Option (Grid 11) := box36647_14_gram1087_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1087_run8_eq : (box36647_14_gram1087_run0.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a642967165216598a486a492a482a491a498646154a4627691a961a461546164514251)) = box36647_14_gram1087_run8 := by decide +kernel

private def box36647_14_gram1087_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1087_run8.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a642967165216598a486a492a482a491a49864))).map Grid.toRows)
private def box36647_14_gram1087_run16 : Option (Grid 11) := box36647_14_gram1087_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1087_run16_eq : (box36647_14_gram1087_run8.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a642967165216598a486a492a482a491a49864)) = box36647_14_gram1087_run16 := by decide +kernel

private def box36647_14_gram1087_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1087_run16.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a64296))).map Grid.toRows)
private def box36647_14_gram1087_run24 : Option (Grid 11) := box36647_14_gram1087_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1087_run24_eq : (box36647_14_gram1087_run16.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a64296)) = box36647_14_gram1087_run24 := by decide +kernel

private def box36647_14_gram1087_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1087_run24.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461))).map Grid.toRows)
private def box36647_14_gram1087_run32 : Option (Grid 11) := box36647_14_gram1087_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1087_run32_eq : (box36647_14_gram1087_run24.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461)) = box36647_14_gram1087_run32 := by decide +kernel

private def box36647_14_gram1087_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1087_run32.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372))).map Grid.toRows)
private def box36647_14_gram1087_run40 : Option (Grid 11) := box36647_14_gram1087_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1087_run40_eq : (box36647_14_gram1087_run32.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372)) = box36647_14_gram1087_run40 := by decide +kernel

private def box36647_14_gram1087_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1087_run40.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a5))).map Grid.toRows)
private def box36647_14_gram1087_run48 : Option (Grid 11) := box36647_14_gram1087_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1087_run48_eq : (box36647_14_gram1087_run40.bind (run row36647Orientation.signs 8 0x4321213031203210328782a642963176217672a5)) = box36647_14_gram1087_run48 := by decide +kernel

private def box36647_14_gram1087_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1087_run48.bind (run row36647Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box36647_14_gram1087_run56 : Option (Grid 11) := box36647_14_gram1087_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1087_run56_eq : (box36647_14_gram1087_run48.bind (run row36647Orientation.signs 2 0x43212130)) = box36647_14_gram1087_run56 := by decide +kernel

private theorem box36647_14_gram1087_run : box36647_14_gram1086_left.bind (run row36647Orientation.signs 58 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a642967165216598a486a492a482a491a498646154a4627691a961a46154616451425192a642a6a26571652165916461546152) = box36647_14_gram1087_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a642967165216598a486a492a482a491a498646154a4627691a961a46154616451425192a642a6a26571652165916461546152 box36647_14_gram1087_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a642967165216598a486a492a482a491a498646154a4627691a961a461546164514251 box36647_14_gram1087_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a642967165216598a486a492a482a491a49864 box36647_14_gram1087_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a64296 box36647_14_gram1087_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461 box36647_14_gram1087_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372 box36647_14_gram1087_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x4321213031203210328782a642963176217672a5 box36647_14_gram1087_run48_eq (box36647_14_gram1087_run56_eq)))))))

def box36647_14_gram1087 : Tree 11 := .close 58 0x4321213031203210328782a642963176217672a563858765716586a4a264926461544372a46287425342a7917691a96174615461645142518541312081a992a682a642967165216598a486a492a482a491a498646154a4627691a961a46154616451425192a642a6a26571652165916461546152
private theorem box36647_14_gram1087_checked : box36647_14_gram1087.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1086_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1087_run (by decide +kernel)

private def box36647_14_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1086_right.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a681a64296927672a5216586a492a491a461a4a164825471545042a7917691a961a46174514251a2657165216591646152))).map Grid.toRows)
private def box36647_14_gram1088_run0 : Option (Grid 11) := box36647_14_gram1088_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1088_run0_eq : (box36647_14_gram1086_right.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a681a64296927672a5216586a492a491a461a4a164825471545042a7917691a961a46174514251a2657165216591646152)) = box36647_14_gram1088_run0 := by decide +kernel

private def box36647_14_gram1088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1088_run0.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a681a64296927672a5216586a492a491a461a4a164825471545042a7917691a961))).map Grid.toRows)
private def box36647_14_gram1088_run8 : Option (Grid 11) := box36647_14_gram1088_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1088_run8_eq : (box36647_14_gram1088_run0.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a681a64296927672a5216586a492a491a461a4a164825471545042a7917691a961)) = box36647_14_gram1088_run8 := by decide +kernel

private def box36647_14_gram1088_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1088_run8.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a681a64296927672a5216586a492a491a4))).map Grid.toRows)
private def box36647_14_gram1088_run16 : Option (Grid 11) := box36647_14_gram1088_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1088_run16_eq : (box36647_14_gram1088_run8.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a681a64296927672a5216586a492a491a4)) = box36647_14_gram1088_run16 := by decide +kernel

private def box36647_14_gram1088_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1088_run16.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a6))).map Grid.toRows)
private def box36647_14_gram1088_run24 : Option (Grid 11) := box36647_14_gram1088_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1088_run24_eq : (box36647_14_gram1088_run16.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a6)) = box36647_14_gram1088_run24 := by decide +kernel

private def box36647_14_gram1088_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1088_run24.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691))).map Grid.toRows)
private def box36647_14_gram1088_run32 : Option (Grid 11) := box36647_14_gram1088_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1088_run32_eq : (box36647_14_gram1088_run24.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691)) = box36647_14_gram1088_run32 := by decide +kernel

private def box36647_14_gram1088_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1088_run32.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4))).map Grid.toRows)
private def box36647_14_gram1088_run40 : Option (Grid 11) := box36647_14_gram1088_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1088_run40_eq : (box36647_14_gram1088_run32.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4)) = box36647_14_gram1088_run40 := by decide +kernel

private def box36647_14_gram1088_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1088_run40.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a46142518641854132403120))).map Grid.toRows)
private def box36647_14_gram1088_run48 : Option (Grid 11) := box36647_14_gram1088_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1088_run48_eq : (box36647_14_gram1088_run40.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a46142518641854132403120)) = box36647_14_gram1088_run48 := by decide +kernel

private def box36647_14_gram1088_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1088_run48.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372))).map Grid.toRows)
private def box36647_14_gram1088_run56 : Option (Grid 11) := box36647_14_gram1088_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1088_run56_eq : (box36647_14_gram1088_run48.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372)) = box36647_14_gram1088_run56 := by decide +kernel

private def box36647_14_gram1088_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1088_run56.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a6))).map Grid.toRows)
private def box36647_14_gram1088_run64 : Option (Grid 11) := box36647_14_gram1088_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1088_run64_eq : (box36647_14_gram1088_run56.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a6)) = box36647_14_gram1088_run64 := by decide +kernel

private def box36647_14_gram1088_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1088_run64.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a7858675))).map Grid.toRows)
private def box36647_14_gram1088_run72 : Option (Grid 11) := box36647_14_gram1088_run72Rows.map Grid.ofRows
private theorem box36647_14_gram1088_run72_eq : (box36647_14_gram1088_run64.bind (run row36647Orientation.signs 8 0x428782a67496827676a572a5a7858675)) = box36647_14_gram1088_run72 := by decide +kernel

private theorem box36647_14_gram1088_run : box36647_14_gram1086_right.bind (run row36647Orientation.signs 80 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a681a64296927672a5216586a492a491a461a4a164825471545042a7917691a961a46174514251a2657165216591646152) = box36647_14_gram1088_run72 :=
  run_from_eq row36647Orientation.signs 8 72 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a681a64296927672a5216586a492a491a461a4a164825471545042a7917691a961a46174514251a2657165216591646152 box36647_14_gram1088_run0_eq (run_from_eq row36647Orientation.signs 8 64 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a681a64296927672a5216586a492a491a461a4a164825471545042a7917691a961 box36647_14_gram1088_run8_eq (run_from_eq row36647Orientation.signs 8 56 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a681a64296927672a5216586a492a491a4 box36647_14_gram1088_run16_eq (run_from_eq row36647Orientation.signs 8 48 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a6 box36647_14_gram1088_run24_eq (run_from_eq row36647Orientation.signs 8 40 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691 box36647_14_gram1088_run32_eq (run_from_eq row36647Orientation.signs 8 32 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4 box36647_14_gram1088_run40_eq (run_from_eq row36647Orientation.signs 8 24 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a46142518641854132403120 box36647_14_gram1088_run48_eq (run_from_eq row36647Orientation.signs 8 16 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372 box36647_14_gram1088_run56_eq (run_from_eq row36647Orientation.signs 8 8 0x428782a67496827676a572a5a785867587327432769143614251321063a882a6 box36647_14_gram1088_run64_eq (box36647_14_gram1088_run72_eq)))))))))

def box36647_14_gram1088 : Tree 11 := .close 80 0x428782a67496827676a572a5a785867587327432769143614251321063a882a62196716591a461a431a4926443826372a3427691a4614251864185413240312082a64296927672a57195216591a461a4a7949264816443824372956274627691a9619561a461425140518641502182a681a64296927672a5216586a492a491a461a4a164825471545042a7917691a961a46174514251a2657165216591646152
private theorem box36647_14_gram1088_checked : box36647_14_gram1088.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1086_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1088_run (by decide +kernel)

def box36647_14_gram1086 : Tree 11 := .split 22 0x7691a9619164618481a991646152a96121a691a461846152a96181a921a686a491a47694619498646152a961 5 6 (77382656350752) box36647_14_gram1087 box36647_14_gram1088
private theorem box36647_14_gram1086_checked : box36647_14_gram1086.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1085_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1086_run box36647_14_gram1086_left_eq box36647_14_gram1086_right_eq box36647_14_gram1087_checked box36647_14_gram1088_checked

private def box36647_14_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1085_right.bind (run row36647Orientation.signs 6 0x6542425142a621a661a46194))).map Grid.toRows)
private def box36647_14_gram1089_run0 : Option (Grid 11) := box36647_14_gram1089_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1089_run0_eq : (box36647_14_gram1085_right.bind (run row36647Orientation.signs 6 0x6542425142a621a661a46194)) = box36647_14_gram1089_run0 := by decide +kernel

private theorem box36647_14_gram1089_run : box36647_14_gram1085_right.bind (run row36647Orientation.signs 6 0x6542425142a621a661a46194) = box36647_14_gram1089_run0 :=
  box36647_14_gram1089_run0_eq

def box36647_14_gram1089 : Tree 11 := .close 6 0x6542425142a621a661a46194
private theorem box36647_14_gram1089_checked : box36647_14_gram1089.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1085_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1089_run (by decide +kernel)

def box36647_14_gram1085 : Tree 11 := .split 22 0x21a691a461946152a96121a691a461947154a96191a46152a961745121a6619471546152215091a491545041 4 6 (-126695877778564) box36647_14_gram1086 box36647_14_gram1089
private theorem box36647_14_gram1085_checked : box36647_14_gram1085.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1084_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1085_run box36647_14_gram1085_left_eq box36647_14_gram1085_right_eq box36647_14_gram1086_checked box36647_14_gram1089_checked

private def box36647_14_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1084_right.bind (run row36647Orientation.signs 8 0x95a191a46152a96121a661a46194615221a9927691a4a9648154a451))).map Grid.toRows)
private def box36647_14_gram1090_run0 : Option (Grid 11) := box36647_14_gram1090_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1090_run0_eq : (box36647_14_gram1084_right.bind (run row36647Orientation.signs 8 0x95a191a46152a96121a661a46194615221a9927691a4a9648154a451)) = box36647_14_gram1090_run0 := by decide +kernel

private def box36647_14_gram1090_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1090_run0.bind (run row36647Orientation.signs 6 0x95a191a46152a96121a661a4))).map Grid.toRows)
private def box36647_14_gram1090_run8 : Option (Grid 11) := box36647_14_gram1090_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1090_run8_eq : (box36647_14_gram1090_run0.bind (run row36647Orientation.signs 6 0x95a191a46152a96121a661a4)) = box36647_14_gram1090_run8 := by decide +kernel

private theorem box36647_14_gram1090_run : box36647_14_gram1084_right.bind (run row36647Orientation.signs 14 0x95a191a46152a96121a661a46194615221a9927691a4a9648154a451) = box36647_14_gram1090_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x95a191a46152a96121a661a46194615221a9927691a4a9648154a451 box36647_14_gram1090_run0_eq (box36647_14_gram1090_run8_eq)

private def box36647_14_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1090_run8 0 0 4 6 (-126695877778564) false).map Grid.toRows)
private def box36647_14_gram1090_left : Option (Grid 11) := box36647_14_gram1090_leftRows.map Grid.ofRows
private theorem box36647_14_gram1090_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1090_run8 0 0 4 6 (-126695877778564) false = box36647_14_gram1090_left := by decide +kernel

private def box36647_14_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1090_run8 0 0 4 6 (-126695877778564) true).map Grid.toRows)
private def box36647_14_gram1090_right : Option (Grid 11) := box36647_14_gram1090_rightRows.map Grid.ofRows
private theorem box36647_14_gram1090_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1090_run8 0 0 4 6 (-126695877778564) true = box36647_14_gram1090_right := by decide +kernel

private def box36647_14_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1090_left.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a47571658254874253427691a96174617451425186418541312082a621a6716561848164a791769181a97195958498648654))).map Grid.toRows)
private def box36647_14_gram1091_run0 : Option (Grid 11) := box36647_14_gram1091_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1091_run0_eq : (box36647_14_gram1090_left.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a47571658254874253427691a96174617451425186418541312082a621a6716561848164a791769181a97195958498648654)) = box36647_14_gram1091_run0 := by decide +kernel

private def box36647_14_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1091_run0.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a47571658254874253427691a96174617451425186418541312082a621a671656184))).map Grid.toRows)
private def box36647_14_gram1091_run8 : Option (Grid 11) := box36647_14_gram1091_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1091_run8_eq : (box36647_14_gram1091_run0.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a47571658254874253427691a96174617451425186418541312082a621a671656184)) = box36647_14_gram1091_run8 := by decide +kernel

private def box36647_14_gram1091_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1091_run8.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a47571658254874253427691a96174617451))).map Grid.toRows)
private def box36647_14_gram1091_run16 : Option (Grid 11) := box36647_14_gram1091_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1091_run16_eq : (box36647_14_gram1091_run8.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a47571658254874253427691a96174617451)) = box36647_14_gram1091_run16 := by decide +kernel

private def box36647_14_gram1091_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1091_run16.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a475))).map Grid.toRows)
private def box36647_14_gram1091_run24 : Option (Grid 11) := box36647_14_gram1091_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1091_run24_eq : (box36647_14_gram1091_run16.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a475)) = box36647_14_gram1091_run24 := by decide +kernel

private def box36647_14_gram1091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1091_run24.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a4))).map Grid.toRows)
private def box36647_14_gram1091_run32 : Option (Grid 11) := box36647_14_gram1091_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1091_run32_eq : (box36647_14_gram1091_run24.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a4)) = box36647_14_gram1091_run32 := by decide +kernel

private def box36647_14_gram1091_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1091_run32.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a3428732769143814251))).map Grid.toRows)
private def box36647_14_gram1091_run40 : Option (Grid 11) := box36647_14_gram1091_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1091_run40_eq : (box36647_14_gram1091_run32.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a3428732769143814251)) = box36647_14_gram1091_run40 := by decide +kernel

private def box36647_14_gram1091_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1091_run40.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165))).map Grid.toRows)
private def box36647_14_gram1091_run48 : Option (Grid 11) := box36647_14_gram1091_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1091_run48_eq : (box36647_14_gram1091_run40.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165)) = box36647_14_gram1091_run48 := by decide +kernel

private def box36647_14_gram1091_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1091_run48.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120))).map Grid.toRows)
private def box36647_14_gram1091_run56 : Option (Grid 11) := box36647_14_gram1091_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1091_run56_eq : (box36647_14_gram1091_run48.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120)) = box36647_14_gram1091_run56 := by decide +kernel

private def box36647_14_gram1091_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1091_run56.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a853768276317621767285))).map Grid.toRows)
private def box36647_14_gram1091_run64 : Option (Grid 11) := box36647_14_gram1091_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1091_run64_eq : (box36647_14_gram1091_run56.bind (run row36647Orientation.signs 8 0x91767685867571656152873265327691321063a853768276317621767285)) = box36647_14_gram1091_run64 := by decide +kernel

private def box36647_14_gram1091_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1091_run64.bind (run row36647Orientation.signs 7 0x9176768586757165615287326532))).map Grid.toRows)
private def box36647_14_gram1091_run72 : Option (Grid 11) := box36647_14_gram1091_run72Rows.map Grid.ofRows
private theorem box36647_14_gram1091_run72_eq : (box36647_14_gram1091_run64.bind (run row36647Orientation.signs 7 0x9176768586757165615287326532)) = box36647_14_gram1091_run72 := by decide +kernel

private theorem box36647_14_gram1091_run : box36647_14_gram1090_left.bind (run row36647Orientation.signs 79 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a47571658254874253427691a96174617451425186418541312082a621a6716561848164a791769181a97195958498648654) = box36647_14_gram1091_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a47571658254874253427691a96174617451425186418541312082a621a6716561848164a791769181a97195958498648654 box36647_14_gram1091_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a47571658254874253427691a96174617451425186418541312082a621a671656184 box36647_14_gram1091_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a47571658254874253427691a96174617451 box36647_14_gram1091_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a475 box36647_14_gram1091_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a4 box36647_14_gram1091_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a3428732769143814251 box36647_14_gram1091_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165 box36647_14_gram1091_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120 box36647_14_gram1091_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x91767685867571656152873265327691321063a853768276317621767285 box36647_14_gram1091_run64_eq (box36647_14_gram1091_run72_eq)))))))))

def box36647_14_gram1091 : Tree 11 := .close 79 0x91767685867571656152873265327691321063a8537682763176217672858675716591a461848672873276913120321063a88276317621767285a4757165618482548672a34287327691438142513120321063a831762176a385716591a47691746163a8538782a6a3854285a47571658254874253427691a96174617451425186418541312082a621a6716561848164a791769181a97195958498648654
private theorem box36647_14_gram1091_checked : box36647_14_gram1091.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1090_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1091_run (by decide +kernel)

private def box36647_14_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1090_right.bind (run row36647Orientation.signs 7 0x6541652121a661a561a4a164a461))).map Grid.toRows)
private def box36647_14_gram1092_run0 : Option (Grid 11) := box36647_14_gram1092_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1092_run0_eq : (box36647_14_gram1090_right.bind (run row36647Orientation.signs 7 0x6541652121a661a561a4a164a461)) = box36647_14_gram1092_run0 := by decide +kernel

private theorem box36647_14_gram1092_run : box36647_14_gram1090_right.bind (run row36647Orientation.signs 7 0x6541652121a661a561a4a164a461) = box36647_14_gram1092_run0 :=
  box36647_14_gram1092_run0_eq

def box36647_14_gram1092 : Tree 11 := .close 7 0x6541652121a661a561a4a164a461
private theorem box36647_14_gram1092_checked : box36647_14_gram1092.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1090_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1092_run (by decide +kernel)

def box36647_14_gram1090 : Tree 11 := .split 14 0x95a191a46152a96121a661a46194615221a9927691a4a9648154a451 4 6 (-126695877778564) box36647_14_gram1091 box36647_14_gram1092
private theorem box36647_14_gram1090_checked : box36647_14_gram1090.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1084_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1090_run box36647_14_gram1090_left_eq box36647_14_gram1090_right_eq box36647_14_gram1091_checked box36647_14_gram1092_checked

def box36647_14_gram1084 : Tree 11 := .split 1 0xa265 4 5 (176009099206376) box36647_14_gram1085 box36647_14_gram1090
private theorem box36647_14_gram1084_checked : box36647_14_gram1084.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1080_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1084_run box36647_14_gram1084_left_eq box36647_14_gram1084_right_eq box36647_14_gram1085_checked box36647_14_gram1090_checked

def box36647_14_gram1080 : Tree 11 := .split 1 0xa964 5 6 (52726045636846) box36647_14_gram1081 box36647_14_gram1084
theorem box36647_14_gram1080_checked : box36647_14_gram1080.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1054_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1080_run box36647_14_gram1080_left_eq box36647_14_gram1080_right_eq box36647_14_gram1081_checked box36647_14_gram1084_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
