module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_0_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram265_right.bind (run row36647Orientation.signs 8 0x2150915495415041715474514051504140515041a4514051))).map Grid.toRows)
private def box36647_0_gram305_run0 : Option (Grid 11) := box36647_0_gram305_run0Rows.map Grid.ofRows
private theorem box36647_0_gram305_run0_eq : (box36647_0_gram265_right.bind (run row36647Orientation.signs 8 0x2150915495415041715474514051504140515041a4514051)) = box36647_0_gram305_run0 := by decide +kernel

private def box36647_0_gram305_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram305_run0.bind (run row36647Orientation.signs 4 0x2150915495415041))).map Grid.toRows)
private def box36647_0_gram305_run8 : Option (Grid 11) := box36647_0_gram305_run8Rows.map Grid.ofRows
private theorem box36647_0_gram305_run8_eq : (box36647_0_gram305_run0.bind (run row36647Orientation.signs 4 0x2150915495415041)) = box36647_0_gram305_run8 := by decide +kernel

private theorem box36647_0_gram305_run : box36647_0_gram265_right.bind (run row36647Orientation.signs 12 0x2150915495415041715474514051504140515041a4514051) = box36647_0_gram305_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x2150915495415041715474514051504140515041a4514051 box36647_0_gram305_run0_eq (box36647_0_gram305_run8_eq)

private def box36647_0_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram305_run8 0 0 5 6 (142622073275567) false).map Grid.toRows)
private def box36647_0_gram305_left : Option (Grid 11) := box36647_0_gram305_leftRows.map Grid.ofRows
private theorem box36647_0_gram305_left_eq : splitChild? row36647Orientation.signs box36647_0_gram305_run8 0 0 5 6 (142622073275567) false = box36647_0_gram305_left := by decide +kernel

private def box36647_0_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram305_run8 0 0 5 6 (142622073275567) true).map Grid.toRows)
private def box36647_0_gram305_right : Option (Grid 11) := box36647_0_gram305_rightRows.map Grid.ofRows
private theorem box36647_0_gram305_right_eq : splitChild? row36647Orientation.signs box36647_0_gram305_run8 0 0 5 6 (142622073275567) true = box36647_0_gram305_right := by decide +kernel

private def box36647_0_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram305_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_0_gram306_run0 : Option (Grid 11) := box36647_0_gram306_run0Rows.map Grid.ofRows
private theorem box36647_0_gram306_run0_eq : (box36647_0_gram305_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_0_gram306_run0 := by decide +kernel

private theorem box36647_0_gram306_run : box36647_0_gram305_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_0_gram306_run0 :=
  box36647_0_gram306_run0_eq

private def box36647_0_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram306_run0 0 0 4 6 (-142622073275568) false).map Grid.toRows)
private def box36647_0_gram306_left : Option (Grid 11) := box36647_0_gram306_leftRows.map Grid.ofRows
private theorem box36647_0_gram306_left_eq : splitChild? row36647Orientation.signs box36647_0_gram306_run0 0 0 4 6 (-142622073275568) false = box36647_0_gram306_left := by decide +kernel

private def box36647_0_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram306_run0 0 0 4 6 (-142622073275568) true).map Grid.toRows)
private def box36647_0_gram306_right : Option (Grid 11) := box36647_0_gram306_rightRows.map Grid.ofRows
private theorem box36647_0_gram306_right_eq : splitChild? row36647Orientation.signs box36647_0_gram306_run0 0 0 4 6 (-142622073275568) true = box36647_0_gram306_right := by decide +kernel

private def box36647_0_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram306_left.bind (run row36647Orientation.signs 4 0xa964a49698648654))).map Grid.toRows)
private def box36647_0_gram307_run0 : Option (Grid 11) := box36647_0_gram307_run0Rows.map Grid.ofRows
private theorem box36647_0_gram307_run0_eq : (box36647_0_gram306_left.bind (run row36647Orientation.signs 4 0xa964a49698648654)) = box36647_0_gram307_run0 := by decide +kernel

private theorem box36647_0_gram307_run : box36647_0_gram306_left.bind (run row36647Orientation.signs 4 0xa964a49698648654) = box36647_0_gram307_run0 :=
  box36647_0_gram307_run0_eq

private def box36647_0_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram307_run0 0 0 4 5 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram307_left : Option (Grid 11) := box36647_0_gram307_leftRows.map Grid.ofRows
private theorem box36647_0_gram307_left_eq : splitChild? row36647Orientation.signs box36647_0_gram307_run0 0 0 4 5 (168634836135957) false = box36647_0_gram307_left := by decide +kernel

private def box36647_0_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram307_run0 0 0 4 5 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram307_right : Option (Grid 11) := box36647_0_gram307_rightRows.map Grid.ofRows
private theorem box36647_0_gram307_right_eq : splitChild? row36647Orientation.signs box36647_0_gram307_run0 0 0 4 5 (168634836135957) true = box36647_0_gram307_right := by decide +kernel

private def box36647_0_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram307_left.bind (run row36647Orientation.signs 7 0x4251954192766175769491547154))).map Grid.toRows)
private def box36647_0_gram308_run0 : Option (Grid 11) := box36647_0_gram308_run0Rows.map Grid.ofRows
private theorem box36647_0_gram308_run0_eq : (box36647_0_gram307_left.bind (run row36647Orientation.signs 7 0x4251954192766175769491547154)) = box36647_0_gram308_run0 := by decide +kernel

private theorem box36647_0_gram308_run : box36647_0_gram307_left.bind (run row36647Orientation.signs 7 0x4251954192766175769491547154) = box36647_0_gram308_run0 :=
  box36647_0_gram308_run0_eq

private def box36647_0_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram308_run0 0 0 5 6 (116609310415177) false).map Grid.toRows)
private def box36647_0_gram308_left : Option (Grid 11) := box36647_0_gram308_leftRows.map Grid.ofRows
private theorem box36647_0_gram308_left_eq : splitChild? row36647Orientation.signs box36647_0_gram308_run0 0 0 5 6 (116609310415177) false = box36647_0_gram308_left := by decide +kernel

private def box36647_0_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram308_run0 0 0 5 6 (116609310415177) true).map Grid.toRows)
private def box36647_0_gram308_right : Option (Grid 11) := box36647_0_gram308_rightRows.map Grid.ofRows
private theorem box36647_0_gram308_right_eq : splitChild? row36647Orientation.signs box36647_0_gram308_run0 0 0 5 6 (116609310415177) true = box36647_0_gram308_right := by decide +kernel

private def box36647_0_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram308_left.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a96161949154615295617451954192766175716521a47694915471546152956174514251716521a46152425121a482a642a5a265))).map Grid.toRows)
private def box36647_0_gram309_run0 : Option (Grid 11) := box36647_0_gram309_run0Rows.map Grid.ofRows
private theorem box36647_0_gram309_run0_eq : (box36647_0_gram308_left.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a96161949154615295617451954192766175716521a47694915471546152956174514251716521a46152425121a482a642a5a265)) = box36647_0_gram309_run0 := by decide +kernel

private def box36647_0_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram309_run0.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a96161949154615295617451954192766175716521a47694915471546152956174514251))).map Grid.toRows)
private def box36647_0_gram309_run8 : Option (Grid 11) := box36647_0_gram309_run8Rows.map Grid.ofRows
private theorem box36647_0_gram309_run8_eq : (box36647_0_gram309_run0.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a96161949154615295617451954192766175716521a47694915471546152956174514251)) = box36647_0_gram309_run8 := by decide +kernel

private def box36647_0_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram309_run8.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a961619491546152956174519541927661757165))).map Grid.toRows)
private def box36647_0_gram309_run16 : Option (Grid 11) := box36647_0_gram309_run16Rows.map Grid.ofRows
private theorem box36647_0_gram309_run16_eq : (box36647_0_gram309_run8.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a961619491546152956174519541927661757165)) = box36647_0_gram309_run16 := by decide +kernel

private def box36647_0_gram309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram309_run16.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a9616194))).map Grid.toRows)
private def box36647_0_gram309_run24 : Option (Grid 11) := box36647_0_gram309_run24Rows.map Grid.ofRows
private theorem box36647_0_gram309_run24_eq : (box36647_0_gram309_run16.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a9616194)) = box36647_0_gram309_run24 := by decide +kernel

private def box36647_0_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram309_run24.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562))).map Grid.toRows)
private def box36647_0_gram309_run32 : Option (Grid 11) := box36647_0_gram309_run32Rows.map Grid.ofRows
private theorem box36647_0_gram309_run32_eq : (box36647_0_gram309_run24.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562)) = box36647_0_gram309_run32 := by decide +kernel

private def box36647_0_gram309_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram309_run32.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a9))).map Grid.toRows)
private def box36647_0_gram309_run40 : Option (Grid 11) := box36647_0_gram309_run40Rows.map Grid.ofRows
private theorem box36647_0_gram309_run40_eq : (box36647_0_gram309_run32.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a9)) = box36647_0_gram309_run40 := by decide +kernel

private def box36647_0_gram309_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram309_run40.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1))).map Grid.toRows)
private def box36647_0_gram309_run48 : Option (Grid 11) := box36647_0_gram309_run48Rows.map Grid.ofRows
private theorem box36647_0_gram309_run48_eq : (box36647_0_gram309_run40.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1)) = box36647_0_gram309_run48 := by decide +kernel

private def box36647_0_gram309_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram309_run48.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a9749642969276))).map Grid.toRows)
private def box36647_0_gram309_run56 : Option (Grid 11) := box36647_0_gram309_run56Rows.map Grid.ofRows
private theorem box36647_0_gram309_run56_eq : (box36647_0_gram309_run48.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a9749642969276)) = box36647_0_gram309_run56 := by decide +kernel

private def box36647_0_gram309_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram309_run56.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691))).map Grid.toRows)
private def box36647_0_gram309_run64 : Option (Grid 11) := box36647_0_gram309_run64Rows.map Grid.ofRows
private theorem box36647_0_gram309_run64_eq : (box36647_0_gram309_run56.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691)) = box36647_0_gram309_run64 := by decide +kernel

private def box36647_0_gram309_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram309_run64.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154))).map Grid.toRows)
private def box36647_0_gram309_run72 : Option (Grid 11) := box36647_0_gram309_run72Rows.map Grid.ofRows
private theorem box36647_0_gram309_run72_eq : (box36647_0_gram309_run64.bind (run row36647Orientation.signs 8 0x874287324251321021a9319782a64296927672a5825491547154)) = box36647_0_gram309_run72 := by decide +kernel

private def box36647_0_gram309_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram309_run72.bind (run row36647Orientation.signs 5 0x874287324251321021a9))).map Grid.toRows)
private def box36647_0_gram309_run80 : Option (Grid 11) := box36647_0_gram309_run80Rows.map Grid.ofRows
private theorem box36647_0_gram309_run80_eq : (box36647_0_gram309_run72.bind (run row36647Orientation.signs 5 0x874287324251321021a9)) = box36647_0_gram309_run80 := by decide +kernel

private theorem box36647_0_gram309_run : box36647_0_gram308_left.bind (run row36647Orientation.signs 85 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a96161949154615295617451954192766175716521a47694915471546152956174514251716521a46152425121a482a642a5a265) = box36647_0_gram309_run80 :=
  run_from_eq row36647Orientation.signs 8 77 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a96161949154615295617451954192766175716521a47694915471546152956174514251716521a46152425121a482a642a5a265 box36647_0_gram309_run0_eq (run_from_eq row36647Orientation.signs 8 69 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a96161949154615295617451954192766175716521a47694915471546152956174514251 box36647_0_gram309_run8_eq (run_from_eq row36647Orientation.signs 8 61 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a961619491546152956174519541927661757165 box36647_0_gram309_run16_eq (run_from_eq row36647Orientation.signs 8 53 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a9616194 box36647_0_gram309_run24_eq (run_from_eq row36647Orientation.signs 8 45 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562 box36647_0_gram309_run32_eq (run_from_eq row36647Orientation.signs 8 37 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a9 box36647_0_gram309_run40_eq (run_from_eq row36647Orientation.signs 8 29 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1 box36647_0_gram309_run48_eq (run_from_eq row36647Orientation.signs 8 21 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a9749642969276 box36647_0_gram309_run56_eq (run_from_eq row36647Orientation.signs 8 13 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691 box36647_0_gram309_run64_eq (run_from_eq row36647Orientation.signs 8 5 0x874287324251321021a9319782a64296927672a5825491547154 box36647_0_gram309_run72_eq (box36647_0_gram309_run80_eq))))))))))

def box36647_0_gram309 : Tree 11 := .close 85 0x874287324251321021a9319782a64296927672a5825491547154749295628652854293a192a1a7917691a96142513120321021a974964296927676a572a56184825491547154956292a1a7917691a961956174514251312081a992767165216576946184915471549562615292a1a96181a921a991a4a96161949154615295617451954192766175716521a47694915471546152956174514251716521a46152425121a482a642a5a265
private theorem box36647_0_gram309_checked : box36647_0_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram308_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram309_run (by decide +kernel)

private def box36647_0_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram308_right.bind (run row36647Orientation.signs 8 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961745142513120321081a921a9927686a576949154715471a2956292a1a96185a642a561757465a2658654915495626152))).map Grid.toRows)
private def box36647_0_gram310_run0 : Option (Grid 11) := box36647_0_gram310_run0Rows.map Grid.ofRows
private theorem box36647_0_gram310_run0_eq : (box36647_0_gram308_right.bind (run row36647Orientation.signs 8 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961745142513120321081a921a9927686a576949154715471a2956292a1a96185a642a561757465a2658654915495626152)) = box36647_0_gram310_run0 := by decide +kernel

private def box36647_0_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram310_run0.bind (run row36647Orientation.signs 8 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961745142513120321081a921a9927686a576949154715471a2956292a1a96185a6))).map Grid.toRows)
private def box36647_0_gram310_run8 : Option (Grid 11) := box36647_0_gram310_run8Rows.map Grid.ofRows
private theorem box36647_0_gram310_run8_eq : (box36647_0_gram310_run0.bind (run row36647Orientation.signs 8 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961745142513120321081a921a9927686a576949154715471a2956292a1a96185a6)) = box36647_0_gram310_run8 := by decide +kernel

private def box36647_0_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram310_run8.bind (run row36647Orientation.signs 8 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961745142513120321081a921a9927686a5))).map Grid.toRows)
private def box36647_0_gram310_run16 : Option (Grid 11) := box36647_0_gram310_run16Rows.map Grid.ofRows
private theorem box36647_0_gram310_run16_eq : (box36647_0_gram310_run8.bind (run row36647Orientation.signs 8 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961745142513120321081a921a9927686a5)) = box36647_0_gram310_run16 := by decide +kernel

private def box36647_0_gram310_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram310_run16.bind (run row36647Orientation.signs 8 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961))).map Grid.toRows)
private def box36647_0_gram310_run24 : Option (Grid 11) := box36647_0_gram310_run24Rows.map Grid.ofRows
private theorem box36647_0_gram310_run24_eq : (box36647_0_gram310_run16.bind (run row36647Orientation.signs 8 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961)) = box36647_0_gram310_run24 := by decide +kernel

private def box36647_0_gram310_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram310_run24.bind (run row36647Orientation.signs 8 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a4))).map Grid.toRows)
private def box36647_0_gram310_run32 : Option (Grid 11) := box36647_0_gram310_run32Rows.map Grid.ofRows
private theorem box36647_0_gram310_run32_eq : (box36647_0_gram310_run24.bind (run row36647Orientation.signs 8 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a4)) = box36647_0_gram310_run32 := by decide +kernel

private def box36647_0_gram310_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram310_run32.bind (run row36647Orientation.signs 8 0x91759173716363729562615293a163a192a1))).map Grid.toRows)
private def box36647_0_gram310_run40 : Option (Grid 11) := box36647_0_gram310_run40Rows.map Grid.ofRows
private theorem box36647_0_gram310_run40_eq : (box36647_0_gram310_run32.bind (run row36647Orientation.signs 8 0x91759173716363729562615293a163a192a1)) = box36647_0_gram310_run40 := by decide +kernel

private def box36647_0_gram310_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram310_run40.bind (run row36647Orientation.signs 1 0x9175))).map Grid.toRows)
private def box36647_0_gram310_run48 : Option (Grid 11) := box36647_0_gram310_run48Rows.map Grid.ofRows
private theorem box36647_0_gram310_run48_eq : (box36647_0_gram310_run40.bind (run row36647Orientation.signs 1 0x9175)) = box36647_0_gram310_run48 := by decide +kernel

private theorem box36647_0_gram310_run : box36647_0_gram308_right.bind (run row36647Orientation.signs 49 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961745142513120321081a921a9927686a576949154715471a2956292a1a96185a642a561757465a2658654915495626152) = box36647_0_gram310_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961745142513120321081a921a9927686a576949154715471a2956292a1a96185a642a561757465a2658654915495626152 box36647_0_gram310_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961745142513120321081a921a9927686a576949154715471a2956292a1a96185a6 box36647_0_gram310_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961745142513120321081a921a9927686a5 box36647_0_gram310_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961 box36647_0_gram310_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a4 box36647_0_gram310_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x91759173716363729562615293a163a192a1 box36647_0_gram310_run40_eq (box36647_0_gram310_run48_eq))))))

def box36647_0_gram310 : Tree 11 := .close 49 0x91759173716363729562615293a163a192a17691a391a9613120321021a9719532a491a4618443729562a452615292a1a961745142513120321081a921a9927686a576949154715471a2956292a1a96185a642a561757465a2658654915495626152
private theorem box36647_0_gram310_checked : box36647_0_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram308_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram310_run (by decide +kernel)

def box36647_0_gram308 : Tree 11 := .split 7 0x4251954192766175769491547154 5 6 (116609310415177) box36647_0_gram309 box36647_0_gram310
private theorem box36647_0_gram308_checked : box36647_0_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram307_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram308_run box36647_0_gram308_left_eq box36647_0_gram308_right_eq box36647_0_gram309_checked box36647_0_gram310_checked

private def box36647_0_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram307_right.bind (run row36647Orientation.signs 8 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a4618461527691a961312081a921a9927691a47694618471546152a96181a921a992766175746591a47694a96486547154a4517451))).map Grid.toRows)
private def box36647_0_gram311_run0 : Option (Grid 11) := box36647_0_gram311_run0Rows.map Grid.ofRows
private theorem box36647_0_gram311_run0_eq : (box36647_0_gram307_right.bind (run row36647Orientation.signs 8 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a4618461527691a961312081a921a9927691a47694618471546152a96181a921a992766175746591a47694a96486547154a4517451)) = box36647_0_gram311_run0 := by decide +kernel

private def box36647_0_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram311_run0.bind (run row36647Orientation.signs 8 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a4618461527691a961312081a921a9927691a47694618471546152a96181a921a992766175))).map Grid.toRows)
private def box36647_0_gram311_run8 : Option (Grid 11) := box36647_0_gram311_run8Rows.map Grid.ofRows
private theorem box36647_0_gram311_run8_eq : (box36647_0_gram311_run0.bind (run row36647Orientation.signs 8 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a4618461527691a961312081a921a9927691a47694618471546152a96181a921a992766175)) = box36647_0_gram311_run8 := by decide +kernel

private def box36647_0_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram311_run8.bind (run row36647Orientation.signs 8 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a4618461527691a961312081a921a9927691a47694))).map Grid.toRows)
private def box36647_0_gram311_run16 : Option (Grid 11) := box36647_0_gram311_run16Rows.map Grid.ofRows
private theorem box36647_0_gram311_run16_eq : (box36647_0_gram311_run8.bind (run row36647Orientation.signs 8 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a4618461527691a961312081a921a9927691a47694)) = box36647_0_gram311_run16 := by decide +kernel

private def box36647_0_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram311_run16.bind (run row36647Orientation.signs 8 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a461846152))).map Grid.toRows)
private def box36647_0_gram311_run24 : Option (Grid 11) := box36647_0_gram311_run24Rows.map Grid.ofRows
private theorem box36647_0_gram311_run24_eq : (box36647_0_gram311_run16.bind (run row36647Orientation.signs 8 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a461846152)) = box36647_0_gram311_run24 := by decide +kernel

private def box36647_0_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram311_run24.bind (run row36647Orientation.signs 8 0x6532321021a963a853973197715493a1a391a9619541))).map Grid.toRows)
private def box36647_0_gram311_run32 : Option (Grid 11) := box36647_0_gram311_run32Rows.map Grid.ofRows
private theorem box36647_0_gram311_run32_eq : (box36647_0_gram311_run24.bind (run row36647Orientation.signs 8 0x6532321021a963a853973197715493a1a391a9619541)) = box36647_0_gram311_run32 := by decide +kernel

private def box36647_0_gram311_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram311_run32.bind (run row36647Orientation.signs 3 0x6532321021a9))).map Grid.toRows)
private def box36647_0_gram311_run40 : Option (Grid 11) := box36647_0_gram311_run40Rows.map Grid.ofRows
private theorem box36647_0_gram311_run40_eq : (box36647_0_gram311_run32.bind (run row36647Orientation.signs 3 0x6532321021a9)) = box36647_0_gram311_run40 := by decide +kernel

private theorem box36647_0_gram311_run : box36647_0_gram307_right.bind (run row36647Orientation.signs 43 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a4618461527691a961312081a921a9927691a47694618471546152a96181a921a992766175746591a47694a96486547154a4517451) = box36647_0_gram311_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a4618461527691a961312081a921a9927691a47694618471546152a96181a921a992766175746591a47694a96486547154a4517451 box36647_0_gram311_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a4618461527691a961312081a921a9927691a47694618471546152a96181a921a992766175 box36647_0_gram311_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a4618461527691a961312081a921a9927691a47694 box36647_0_gram311_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a461846152 box36647_0_gram311_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x6532321021a963a853973197715493a1a391a9619541 box36647_0_gram311_run32_eq (box36647_0_gram311_run40_eq)))))

def box36647_0_gram311 : Tree 11 := .close 43 0x6532321021a963a853973197715493a1a391a96195413120321021a97496927691a4618461527691a961312081a921a9927691a47694618471546152a96181a921a992766175746591a47694a96486547154a4517451
private theorem box36647_0_gram311_checked : box36647_0_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram307_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram311_run (by decide +kernel)

def box36647_0_gram307 : Tree 11 := .split 4 0xa964a49698648654 4 5 (168634836135957) box36647_0_gram308 box36647_0_gram311
private theorem box36647_0_gram307_checked : box36647_0_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram306_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram307_run box36647_0_gram307_left_eq box36647_0_gram307_right_eq box36647_0_gram308_checked box36647_0_gram311_checked

private def box36647_0_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram306_right.bind (run row36647Orientation.signs 2 0xa9649864))).map Grid.toRows)
private def box36647_0_gram312_run0 : Option (Grid 11) := box36647_0_gram312_run0Rows.map Grid.ofRows
private theorem box36647_0_gram312_run0_eq : (box36647_0_gram306_right.bind (run row36647Orientation.signs 2 0xa9649864)) = box36647_0_gram312_run0 := by decide +kernel

private theorem box36647_0_gram312_run : box36647_0_gram306_right.bind (run row36647Orientation.signs 2 0xa9649864) = box36647_0_gram312_run0 :=
  box36647_0_gram312_run0_eq

private def box36647_0_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram312_run0 0 0 4 5 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram312_left : Option (Grid 11) := box36647_0_gram312_leftRows.map Grid.ofRows
private theorem box36647_0_gram312_left_eq : splitChild? row36647Orientation.signs box36647_0_gram312_run0 0 0 4 5 (168634836135957) false = box36647_0_gram312_left := by decide +kernel

private def box36647_0_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram312_run0 0 0 4 5 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram312_right : Option (Grid 11) := box36647_0_gram312_rightRows.map Grid.ofRows
private theorem box36647_0_gram312_right_eq : splitChild? row36647Orientation.signs box36647_0_gram312_run0 0 0 4 5 (168634836135957) true = box36647_0_gram312_right := by decide +kernel

private def box36647_0_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram312_left.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a9916482547154215474627691a961425121a94296927682a56194615292a17691a961854181a921a9927691a476946194a96191a4619491547154))).map Grid.toRows)
private def box36647_0_gram313_run0 : Option (Grid 11) := box36647_0_gram313_run0Rows.map Grid.ofRows
private theorem box36647_0_gram313_run0_eq : (box36647_0_gram312_left.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a9916482547154215474627691a961425121a94296927682a56194615292a17691a961854181a921a9927691a476946194a96191a4619491547154)) = box36647_0_gram313_run0 := by decide +kernel

private def box36647_0_gram313_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram313_run0.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a9916482547154215474627691a961425121a94296927682a56194615292a17691a961854181a921a99276))).map Grid.toRows)
private def box36647_0_gram313_run8 : Option (Grid 11) := box36647_0_gram313_run8Rows.map Grid.ofRows
private theorem box36647_0_gram313_run8_eq : (box36647_0_gram313_run0.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a9916482547154215474627691a961425121a94296927682a56194615292a17691a961854181a921a99276)) = box36647_0_gram313_run8 := by decide +kernel

private def box36647_0_gram313_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram313_run8.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a9916482547154215474627691a961425121a94296927682a56194))).map Grid.toRows)
private def box36647_0_gram313_run16 : Option (Grid 11) := box36647_0_gram313_run16Rows.map Grid.ofRows
private theorem box36647_0_gram313_run16_eq : (box36647_0_gram313_run8.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a9916482547154215474627691a961425121a94296927682a56194)) = box36647_0_gram313_run16 := by decide +kernel

private def box36647_0_gram313_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram313_run16.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a991648254715421547462))).map Grid.toRows)
private def box36647_0_gram313_run24 : Option (Grid 11) := box36647_0_gram313_run24Rows.map Grid.ofRows
private theorem box36647_0_gram313_run24_eq : (box36647_0_gram313_run16.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a991648254715421547462)) = box36647_0_gram313_run24 := by decide +kernel

private def box36647_0_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram313_run24.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a45261528742764276914251))).map Grid.toRows)
private def box36647_0_gram313_run32 : Option (Grid 11) := box36647_0_gram313_run32Rows.map Grid.ofRows
private theorem box36647_0_gram313_run32_eq : (box36647_0_gram313_run24.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a45261528742764276914251)) = box36647_0_gram313_run32 := by decide +kernel

private def box36647_0_gram313_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram313_run32.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a264825486726472))).map Grid.toRows)
private def box36647_0_gram313_run40 : Option (Grid 11) := box36647_0_gram313_run40Rows.map Grid.ofRows
private theorem box36647_0_gram313_run40_eq : (box36647_0_gram313_run32.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a264825486726472)) = box36647_0_gram313_run40 := by decide +kernel

private def box36647_0_gram313_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram313_run40.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a642969276))).map Grid.toRows)
private def box36647_0_gram313_run48 : Option (Grid 11) := box36647_0_gram313_run48Rows.map Grid.ofRows
private theorem box36647_0_gram313_run48_eq : (box36647_0_gram313_run40.bind (run row36647Orientation.signs 8 0x834243a1a461425132403120321021a982a642969276)) = box36647_0_gram313_run48 := by decide +kernel

private def box36647_0_gram313_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram313_run48.bind (run row36647Orientation.signs 3 0x834243a1a461))).map Grid.toRows)
private def box36647_0_gram313_run56 : Option (Grid 11) := box36647_0_gram313_run56Rows.map Grid.ofRows
private theorem box36647_0_gram313_run56_eq : (box36647_0_gram313_run48.bind (run row36647Orientation.signs 3 0x834243a1a461)) = box36647_0_gram313_run56 := by decide +kernel

private theorem box36647_0_gram313_run : box36647_0_gram312_left.bind (run row36647Orientation.signs 59 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a9916482547154215474627691a961425121a94296927682a56194615292a17691a961854181a921a9927691a476946194a96191a4619491547154) = box36647_0_gram313_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a9916482547154215474627691a961425121a94296927682a56194615292a17691a961854181a921a9927691a476946194a96191a4619491547154 box36647_0_gram313_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a9916482547154215474627691a961425121a94296927682a56194615292a17691a961854181a921a99276 box36647_0_gram313_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a9916482547154215474627691a961425121a94296927682a56194 box36647_0_gram313_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a991648254715421547462 box36647_0_gram313_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a45261528742764276914251 box36647_0_gram313_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a264825486726472 box36647_0_gram313_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x834243a1a461425132403120321021a982a642969276 box36647_0_gram313_run48_eq (box36647_0_gram313_run56_eq)))))))

def box36647_0_gram313 : Tree 11 := .close 59 0x834243a1a461425132403120321021a982a64296927692a432a491a46184a26482548672647243727462a452615287427642769142513120321081a9916482547154215474627691a961425121a94296927682a56194615292a17691a961854181a921a9927691a476946194a96191a4619491547154
private theorem box36647_0_gram313_checked : box36647_0_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram312_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram313_run (by decide +kernel)

private def box36647_0_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram312_right.bind (run row36647Orientation.signs 8 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561a461425195413120321021a9927691a461a4619461527691a96121a9927691a476946194a96491547154a45174519541))).map Grid.toRows)
private def box36647_0_gram314_run0 : Option (Grid 11) := box36647_0_gram314_run0Rows.map Grid.ofRows
private theorem box36647_0_gram314_run0_eq : (box36647_0_gram312_right.bind (run row36647Orientation.signs 8 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561a461425195413120321021a9927691a461a4619461527691a96121a9927691a476946194a96491547154a45174519541)) = box36647_0_gram314_run0 := by decide +kernel

private def box36647_0_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram314_run0.bind (run row36647Orientation.signs 8 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561a461425195413120321021a9927691a461a4619461527691a96121a9927691a4))).map Grid.toRows)
private def box36647_0_gram314_run8 : Option (Grid 11) := box36647_0_gram314_run8Rows.map Grid.ofRows
private theorem box36647_0_gram314_run8_eq : (box36647_0_gram314_run0.bind (run row36647Orientation.signs 8 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561a461425195413120321021a9927691a461a4619461527691a96121a9927691a4)) = box36647_0_gram314_run8 := by decide +kernel

private def box36647_0_gram314_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram314_run8.bind (run row36647Orientation.signs 8 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561a461425195413120321021a9927691a4))).map Grid.toRows)
private def box36647_0_gram314_run16 : Option (Grid 11) := box36647_0_gram314_run16Rows.map Grid.ofRows
private theorem box36647_0_gram314_run16_eq : (box36647_0_gram314_run8.bind (run row36647Orientation.signs 8 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561a461425195413120321021a9927691a4)) = box36647_0_gram314_run16 := by decide +kernel

private def box36647_0_gram314_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram314_run16.bind (run row36647Orientation.signs 8 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561))).map Grid.toRows)
private def box36647_0_gram314_run24 : Option (Grid 11) := box36647_0_gram314_run24Rows.map Grid.ofRows
private theorem box36647_0_gram314_run24_eq : (box36647_0_gram314_run16.bind (run row36647Orientation.signs 8 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561)) = box36647_0_gram314_run24 := by decide +kernel

private def box36647_0_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram314_run24.bind (run row36647Orientation.signs 8 0x31203210329731972196927672a5719592a4))).map Grid.toRows)
private def box36647_0_gram314_run32 : Option (Grid 11) := box36647_0_gram314_run32Rows.map Grid.ofRows
private theorem box36647_0_gram314_run32_eq : (box36647_0_gram314_run24.bind (run row36647Orientation.signs 8 0x31203210329731972196927672a5719592a4)) = box36647_0_gram314_run32 := by decide +kernel

private def box36647_0_gram314_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram314_run32.bind (run row36647Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36647_0_gram314_run40 : Option (Grid 11) := box36647_0_gram314_run40Rows.map Grid.ofRows
private theorem box36647_0_gram314_run40_eq : (box36647_0_gram314_run32.bind (run row36647Orientation.signs 1 0x3120)) = box36647_0_gram314_run40 := by decide +kernel

private theorem box36647_0_gram314_run : box36647_0_gram312_right.bind (run row36647Orientation.signs 41 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561a461425195413120321021a9927691a461a4619461527691a96121a9927691a476946194a96491547154a45174519541) = box36647_0_gram314_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561a461425195413120321021a9927691a461a4619461527691a96121a9927691a476946194a96491547154a45174519541 box36647_0_gram314_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561a461425195413120321021a9927691a461a4619461527691a96121a9927691a4 box36647_0_gram314_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561a461425195413120321021a9927691a4 box36647_0_gram314_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561 box36647_0_gram314_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x31203210329731972196927672a5719592a4 box36647_0_gram314_run32_eq (box36647_0_gram314_run40_eq)))))

def box36647_0_gram314 : Tree 11 := .close 41 0x31203210329731972196927672a5719592a491a461a493a1a7917691a291a9619561a461425195413120321021a9927691a461a4619461527691a96121a9927691a476946194a96491547154a45174519541
private theorem box36647_0_gram314_checked : box36647_0_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram312_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram314_run (by decide +kernel)

def box36647_0_gram312 : Tree 11 := .split 2 0xa9649864 4 5 (168634836135957) box36647_0_gram313 box36647_0_gram314
private theorem box36647_0_gram312_checked : box36647_0_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram306_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram312_run box36647_0_gram312_left_eq box36647_0_gram312_right_eq box36647_0_gram313_checked box36647_0_gram314_checked

def box36647_0_gram306 : Tree 11 := .split 2 0xa2656152 4 6 (-142622073275568) box36647_0_gram307 box36647_0_gram312
private theorem box36647_0_gram306_checked : box36647_0_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram305_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram306_run box36647_0_gram306_left_eq box36647_0_gram306_right_eq box36647_0_gram307_checked box36647_0_gram312_checked

private def box36647_0_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram305_right.bind (run row36647Orientation.signs 6 0x9154745171a295a642a5a265))).map Grid.toRows)
private def box36647_0_gram315_run0 : Option (Grid 11) := box36647_0_gram315_run0Rows.map Grid.ofRows
private theorem box36647_0_gram315_run0_eq : (box36647_0_gram305_right.bind (run row36647Orientation.signs 6 0x9154745171a295a642a5a265)) = box36647_0_gram315_run0 := by decide +kernel

private theorem box36647_0_gram315_run : box36647_0_gram305_right.bind (run row36647Orientation.signs 6 0x9154745171a295a642a5a265) = box36647_0_gram315_run0 :=
  box36647_0_gram315_run0_eq

private def box36647_0_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram315_run0 0 0 4 6 (-142622073275568) false).map Grid.toRows)
private def box36647_0_gram315_left : Option (Grid 11) := box36647_0_gram315_leftRows.map Grid.ofRows
private theorem box36647_0_gram315_left_eq : splitChild? row36647Orientation.signs box36647_0_gram315_run0 0 0 4 6 (-142622073275568) false = box36647_0_gram315_left := by decide +kernel

private def box36647_0_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram315_run0 0 0 4 6 (-142622073275568) true).map Grid.toRows)
private def box36647_0_gram315_right : Option (Grid 11) := box36647_0_gram315_rightRows.map Grid.ofRows
private theorem box36647_0_gram315_right_eq : splitChild? row36647Orientation.signs box36647_0_gram315_run0 0 0 4 6 (-142622073275568) true = box36647_0_gram315_right := by decide +kernel

private def box36647_0_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram315_left.bind (run row36647Orientation.signs 1 0x6054))).map Grid.toRows)
private def box36647_0_gram316_run0 : Option (Grid 11) := box36647_0_gram316_run0Rows.map Grid.ofRows
private theorem box36647_0_gram316_run0_eq : (box36647_0_gram315_left.bind (run row36647Orientation.signs 1 0x6054)) = box36647_0_gram316_run0 := by decide +kernel

private theorem box36647_0_gram316_run : box36647_0_gram315_left.bind (run row36647Orientation.signs 1 0x6054) = box36647_0_gram316_run0 :=
  box36647_0_gram316_run0_eq

def box36647_0_gram316 : Tree 11 := .close 1 0x6054
private theorem box36647_0_gram316_checked : box36647_0_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram315_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram316_run (by decide +kernel)

private def box36647_0_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram315_right.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452615292a142a1a961429691a421a4615292a1a961425121a461524251429621a4619492a1425121a9927691a47694a964))).map Grid.toRows)
private def box36647_0_gram317_run0 : Option (Grid 11) := box36647_0_gram317_run0Rows.map Grid.ofRows
private theorem box36647_0_gram317_run0_eq : (box36647_0_gram315_right.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452615292a142a1a961429691a421a4615292a1a961425121a461524251429621a4619492a1425121a9927691a47694a964)) = box36647_0_gram317_run0 := by decide +kernel

private def box36647_0_gram317_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram317_run0.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452615292a142a1a961429691a421a4615292a1a961425121a461524251429621a4))).map Grid.toRows)
private def box36647_0_gram317_run8 : Option (Grid 11) := box36647_0_gram317_run8Rows.map Grid.ofRows
private theorem box36647_0_gram317_run8_eq : (box36647_0_gram317_run0.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452615292a142a1a961429691a421a4615292a1a961425121a461524251429621a4)) = box36647_0_gram317_run8 := by decide +kernel

private def box36647_0_gram317_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram317_run8.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452615292a142a1a961429691a421a46152))).map Grid.toRows)
private def box36647_0_gram317_run16 : Option (Grid 11) := box36647_0_gram317_run16Rows.map Grid.ofRows
private theorem box36647_0_gram317_run16_eq : (box36647_0_gram317_run8.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452615292a142a1a961429691a421a46152)) = box36647_0_gram317_run16 := by decide +kernel

private def box36647_0_gram317_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram317_run16.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452))).map Grid.toRows)
private def box36647_0_gram317_run24 : Option (Grid 11) := box36647_0_gram317_run24Rows.map Grid.ofRows
private theorem box36647_0_gram317_run24_eq : (box36647_0_gram317_run16.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452)) = box36647_0_gram317_run24 := by decide +kernel

private def box36647_0_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram317_run24.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a4526152))).map Grid.toRows)
private def box36647_0_gram317_run32 : Option (Grid 11) := box36647_0_gram317_run32Rows.map Grid.ofRows
private theorem box36647_0_gram317_run32_eq : (box36647_0_gram317_run24.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a4526152)) = box36647_0_gram317_run32 := by decide +kernel

private def box36647_0_gram317_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram317_run32.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152))).map Grid.toRows)
private def box36647_0_gram317_run40 : Option (Grid 11) := box36647_0_gram317_run40Rows.map Grid.ofRows
private theorem box36647_0_gram317_run40_eq : (box36647_0_gram317_run32.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152)) = box36647_0_gram317_run40 := by decide +kernel

private def box36647_0_gram317_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram317_run40.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a452))).map Grid.toRows)
private def box36647_0_gram317_run48 : Option (Grid 11) := box36647_0_gram317_run48Rows.map Grid.ofRows
private theorem box36647_0_gram317_run48_eq : (box36647_0_gram317_run40.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a452)) = box36647_0_gram317_run48 := by decide +kernel

private def box36647_0_gram317_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram317_run48.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a4526152))).map Grid.toRows)
private def box36647_0_gram317_run56 : Option (Grid 11) := box36647_0_gram317_run56Rows.map Grid.ofRows
private theorem box36647_0_gram317_run56_eq : (box36647_0_gram317_run48.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a4526152)) = box36647_0_gram317_run56 := by decide +kernel

private def box36647_0_gram317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram317_run56.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961))).map Grid.toRows)
private def box36647_0_gram317_run64 : Option (Grid 11) := box36647_0_gram317_run64Rows.map Grid.ofRows
private theorem box36647_0_gram317_run64_eq : (box36647_0_gram317_run56.bind (run row36647Orientation.signs 8 0x62a565a2a24142969276a19576929562a45292a1a291a961)) = box36647_0_gram317_run64 := by decide +kernel

private def box36647_0_gram317_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram317_run64.bind (run row36647Orientation.signs 4 0x62a565a2a2414296))).map Grid.toRows)
private def box36647_0_gram317_run72 : Option (Grid 11) := box36647_0_gram317_run72Rows.map Grid.ofRows
private theorem box36647_0_gram317_run72_eq : (box36647_0_gram317_run64.bind (run row36647Orientation.signs 4 0x62a565a2a2414296)) = box36647_0_gram317_run72 := by decide +kernel

private theorem box36647_0_gram317_run : box36647_0_gram315_right.bind (run row36647Orientation.signs 76 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452615292a142a1a961429691a421a4615292a1a961425121a461524251429621a4619492a1425121a9927691a47694a964) = box36647_0_gram317_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452615292a142a1a961429691a421a4615292a1a961425121a461524251429621a4619492a1425121a9927691a47694a964 box36647_0_gram317_run0_eq (run_from_eq row36647Orientation.signs 8 60 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452615292a142a1a961429691a421a4615292a1a961425121a461524251429621a4 box36647_0_gram317_run8_eq (run_from_eq row36647Orientation.signs 8 52 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452615292a142a1a961429691a421a46152 box36647_0_gram317_run16_eq (run_from_eq row36647Orientation.signs 8 44 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452 box36647_0_gram317_run24_eq (run_from_eq row36647Orientation.signs 8 36 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a4526152 box36647_0_gram317_run32_eq (run_from_eq row36647Orientation.signs 8 28 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152 box36647_0_gram317_run40_eq (run_from_eq row36647Orientation.signs 8 20 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a452 box36647_0_gram317_run48_eq (run_from_eq row36647Orientation.signs 8 12 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a4526152 box36647_0_gram317_run56_eq (run_from_eq row36647Orientation.signs 8 4 0x62a565a2a24142969276a19576929562a45292a1a291a961 box36647_0_gram317_run64_eq (box36647_0_gram317_run72_eq)))))))))

def box36647_0_gram317 : Tree 11 := .close 76 0x62a565a2a24142969276a19576929562a45292a1a291a961425121a9a296927691a47692a452615292a1a961425121a991a461a4a254a4526152a961425121a991a46194a4526152a961425121a9429691a46194a452615292a142a1a96121a9429691a46194a452615292a142a1a961429691a421a4615292a1a961425121a461524251429621a4619492a1425121a9927691a47694a964
private theorem box36647_0_gram317_checked : box36647_0_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram315_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram317_run (by decide +kernel)

def box36647_0_gram315 : Tree 11 := .split 6 0x9154745171a295a642a5a265 4 6 (-142622073275568) box36647_0_gram316 box36647_0_gram317
private theorem box36647_0_gram315_checked : box36647_0_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram305_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram315_run box36647_0_gram315_left_eq box36647_0_gram315_right_eq box36647_0_gram316_checked box36647_0_gram317_checked

def box36647_0_gram305 : Tree 11 := .split 12 0x2150915495415041715474514051504140515041a4514051 5 6 (142622073275567) box36647_0_gram306 box36647_0_gram315
theorem box36647_0_gram305_checked : box36647_0_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram265_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram305_run box36647_0_gram305_left_eq box36647_0_gram305_right_eq box36647_0_gram306_checked box36647_0_gram315_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
