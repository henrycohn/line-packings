module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box12.Bounds

/-! # Gram checks for row 27679 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_12_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram263_right.bind (run row27679Orientation.signs 5 0x54939143904373414031))).map Grid.toRows)
private def box27679_12_gram285_run0 : Option (Grid 12) := box27679_12_gram285_run0Rows.map Grid.ofRows
private theorem box27679_12_gram285_run0_eq : (box27679_12_gram263_right.bind (run row27679Orientation.signs 5 0x54939143904373414031)) = box27679_12_gram285_run0 := by decide +kernel

private theorem box27679_12_gram285_run : box27679_12_gram263_right.bind (run row27679Orientation.signs 5 0x54939143904373414031) = box27679_12_gram285_run0 :=
  box27679_12_gram285_run0_eq

private def box27679_12_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram285_run0 0 0 1 7 (-44341538886162) false).map Grid.toRows)
private def box27679_12_gram285_left : Option (Grid 12) := box27679_12_gram285_leftRows.map Grid.ofRows
private theorem box27679_12_gram285_left_eq : splitChild? row27679Orientation.signs box27679_12_gram285_run0 0 0 1 7 (-44341538886162) false = box27679_12_gram285_left := by decide +kernel

private def box27679_12_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram285_run0 0 0 1 7 (-44341538886162) true).map Grid.toRows)
private def box27679_12_gram285_right : Option (Grid 12) := box27679_12_gram285_rightRows.map Grid.ofRows
private theorem box27679_12_gram285_right_eq : splitChild? row27679Orientation.signs box27679_12_gram285_run0 0 0 1 7 (-44341538886162) true = box27679_12_gram285_right := by decide +kernel

private def box27679_12_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram285_left.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_12_gram286_run0 : Option (Grid 12) := box27679_12_gram286_run0Rows.map Grid.ofRows
private theorem box27679_12_gram286_run0_eq : (box27679_12_gram285_left.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_12_gram286_run0 := by decide +kernel

private theorem box27679_12_gram286_run : box27679_12_gram285_left.bind (run row27679Orientation.signs 2 0x70317341) = box27679_12_gram286_run0 :=
  box27679_12_gram286_run0_eq

private def box27679_12_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram286_run0 0 0 3 4 (155605910976610) false).map Grid.toRows)
private def box27679_12_gram286_left : Option (Grid 12) := box27679_12_gram286_leftRows.map Grid.ofRows
private theorem box27679_12_gram286_left_eq : splitChild? row27679Orientation.signs box27679_12_gram286_run0 0 0 3 4 (155605910976610) false = box27679_12_gram286_left := by decide +kernel

private def box27679_12_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram286_run0 0 0 3 4 (155605910976610) true).map Grid.toRows)
private def box27679_12_gram286_right : Option (Grid 12) := box27679_12_gram286_rightRows.map Grid.ofRows
private theorem box27679_12_gram286_right_eq : splitChild? row27679Orientation.signs box27679_12_gram286_run0 0 0 3 4 (155605910976610) true = box27679_12_gram286_right := by decide +kernel

private def box27679_12_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram286_left.bind (run row27679Orientation.signs 26 0xa8b7a174b781a490b184a074a49084a7a074a091a471a490a187a174a074a8b7a091b7813270b184b19381939843914390434031))).map Grid.toRows)
private def box27679_12_gram287_run0 : Option (Grid 12) := box27679_12_gram287_run0Rows.map Grid.ofRows
private theorem box27679_12_gram287_run0_eq : (box27679_12_gram286_left.bind (run row27679Orientation.signs 26 0xa8b7a174b781a490b184a074a49084a7a074a091a471a490a187a174a074a8b7a091b7813270b184b19381939843914390434031)) = box27679_12_gram287_run0 := by decide +kernel

private theorem box27679_12_gram287_run : box27679_12_gram286_left.bind (run row27679Orientation.signs 26 0xa8b7a174b781a490b184a074a49084a7a074a091a471a490a187a174a074a8b7a091b7813270b184b19381939843914390434031) = box27679_12_gram287_run0 :=
  box27679_12_gram287_run0_eq

private def box27679_12_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram287_run0 0 0 1 7 (-53218227587014) false).map Grid.toRows)
private def box27679_12_gram287_left : Option (Grid 12) := box27679_12_gram287_leftRows.map Grid.ofRows
private theorem box27679_12_gram287_left_eq : splitChild? row27679Orientation.signs box27679_12_gram287_run0 0 0 1 7 (-53218227587014) false = box27679_12_gram287_left := by decide +kernel

private def box27679_12_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram287_run0 0 0 1 7 (-53218227587014) true).map Grid.toRows)
private def box27679_12_gram287_right : Option (Grid 12) := box27679_12_gram287_rightRows.map Grid.ofRows
private theorem box27679_12_gram287_right_eq : splitChild? row27679Orientation.signs box27679_12_gram287_run0 0 0 1 7 (-53218227587014) true = box27679_12_gram287_right := by decide +kernel

private def box27679_12_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram287_left.bind (run row27679Orientation.signs 3 0xa187a8715471))).map Grid.toRows)
private def box27679_12_gram288_run0 : Option (Grid 12) := box27679_12_gram288_run0Rows.map Grid.ofRows
private theorem box27679_12_gram288_run0_eq : (box27679_12_gram287_left.bind (run row27679Orientation.signs 3 0xa187a8715471)) = box27679_12_gram288_run0 := by decide +kernel

private theorem box27679_12_gram288_run : box27679_12_gram287_left.bind (run row27679Orientation.signs 3 0xa187a8715471) = box27679_12_gram288_run0 :=
  box27679_12_gram288_run0_eq

private def box27679_12_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram288_run0 0 0 3 4 (150798470392181) false).map Grid.toRows)
private def box27679_12_gram288_left : Option (Grid 12) := box27679_12_gram288_leftRows.map Grid.ofRows
private theorem box27679_12_gram288_left_eq : splitChild? row27679Orientation.signs box27679_12_gram288_run0 0 0 3 4 (150798470392181) false = box27679_12_gram288_left := by decide +kernel

private def box27679_12_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram288_run0 0 0 3 4 (150798470392181) true).map Grid.toRows)
private def box27679_12_gram288_right : Option (Grid 12) := box27679_12_gram288_rightRows.map Grid.ofRows
private theorem box27679_12_gram288_right_eq : splitChild? row27679Orientation.signs box27679_12_gram288_run0 0 0 3 4 (150798470392181) true = box27679_12_gram288_right := by decide +kernel

private def box27679_12_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram288_left.bind (run row27679Orientation.signs 2 0x91434031))).map Grid.toRows)
private def box27679_12_gram289_run0 : Option (Grid 12) := box27679_12_gram289_run0Rows.map Grid.ofRows
private theorem box27679_12_gram289_run0_eq : (box27679_12_gram288_left.bind (run row27679Orientation.signs 2 0x91434031)) = box27679_12_gram289_run0 := by decide +kernel

private theorem box27679_12_gram289_run : box27679_12_gram288_left.bind (run row27679Orientation.signs 2 0x91434031) = box27679_12_gram289_run0 :=
  box27679_12_gram289_run0_eq

private def box27679_12_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram289_run0 0 0 1 7 (-57656571937440) false).map Grid.toRows)
private def box27679_12_gram289_left : Option (Grid 12) := box27679_12_gram289_leftRows.map Grid.ofRows
private theorem box27679_12_gram289_left_eq : splitChild? row27679Orientation.signs box27679_12_gram289_run0 0 0 1 7 (-57656571937440) false = box27679_12_gram289_left := by decide +kernel

private def box27679_12_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram289_run0 0 0 1 7 (-57656571937440) true).map Grid.toRows)
private def box27679_12_gram289_right : Option (Grid 12) := box27679_12_gram289_rightRows.map Grid.ofRows
private theorem box27679_12_gram289_right_eq : splitChild? row27679Orientation.signs box27679_12_gram289_run0 0 0 1 7 (-57656571937440) true = box27679_12_gram289_right := by decide +kernel

private def box27679_12_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram289_left.bind (run row27679Orientation.signs 14 0x719661a576a3a673a653763253413270a397a387a187974173417041))).map Grid.toRows)
private def box27679_12_gram290_run0 : Option (Grid 12) := box27679_12_gram290_run0Rows.map Grid.ofRows
private theorem box27679_12_gram290_run0_eq : (box27679_12_gram289_left.bind (run row27679Orientation.signs 14 0x719661a576a3a673a653763253413270a397a387a187974173417041)) = box27679_12_gram290_run0 := by decide +kernel

private theorem box27679_12_gram290_run : box27679_12_gram289_left.bind (run row27679Orientation.signs 14 0x719661a576a3a673a653763253413270a397a387a187974173417041) = box27679_12_gram290_run0 :=
  box27679_12_gram290_run0_eq

def box27679_12_gram290 : Tree 12 := .close 14 0x719661a576a3a673a653763253413270a397a387a187974173417041
private theorem box27679_12_gram290_checked : box27679_12_gram290.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram289_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram290_run (by decide +kernel)

private def box27679_12_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram289_right.bind (run row27679Orientation.signs 15 0x719661a576a3a673a653763253413270a397a387a1875471974173417041))).map Grid.toRows)
private def box27679_12_gram291_run0 : Option (Grid 12) := box27679_12_gram291_run0Rows.map Grid.ofRows
private theorem box27679_12_gram291_run0_eq : (box27679_12_gram289_right.bind (run row27679Orientation.signs 15 0x719661a576a3a673a653763253413270a397a387a1875471974173417041)) = box27679_12_gram291_run0 := by decide +kernel

private theorem box27679_12_gram291_run : box27679_12_gram289_right.bind (run row27679Orientation.signs 15 0x719661a576a3a673a653763253413270a397a387a1875471974173417041) = box27679_12_gram291_run0 :=
  box27679_12_gram291_run0_eq

def box27679_12_gram291 : Tree 12 := .close 15 0x719661a576a3a673a653763253413270a397a387a1875471974173417041
private theorem box27679_12_gram291_checked : box27679_12_gram291.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram289_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram291_run (by decide +kernel)

def box27679_12_gram289 : Tree 12 := .split 2 0x91434031 1 7 (-57656571937440) box27679_12_gram290 box27679_12_gram291
private theorem box27679_12_gram289_checked : box27679_12_gram289.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram288_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram289_run box27679_12_gram289_left_eq box27679_12_gram289_right_eq box27679_12_gram290_checked box27679_12_gram291_checked

private def box27679_12_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram288_right.bind (run row27679Orientation.signs 32 0x10636072768181a761a5a17586b475a3a6737563a34153416431b690b490a49064907620631060b984a7b096a09661a5a365b084b064a6736173607270625471b490a49064907620631060b9a096a395b684b084b064a6537653607275328671957153416431b49061a5b08475a3a67352735263765364715471a341b49061a5a395b08475a3a67375639571a471a3415341b49084a7a395b084a17475a3a971b6719571a4715471a341b490a49084a7a097b084a1746173756386537632a4719741a4903270a087a074b0838073914390437341534170414031))).map Grid.toRows)
private def box27679_12_gram292_run0 : Option (Grid 12) := box27679_12_gram292_run0Rows.map Grid.ofRows
private theorem box27679_12_gram292_run0_eq : (box27679_12_gram288_right.bind (run row27679Orientation.signs 32 0x10636072768181a761a5a17586b475a3a6737563a34153416431b690b490a49064907620631060b984a7b096a09661a5a365b084b064a6736173607270625471b490a49064907620631060b9a096a395b684b084b064a6537653607275328671957153416431b49061a5b08475a3a67352735263765364715471a341b49061a5a395b08475a3a67375639571a471a3415341b49084a7a395b084a17475a3a971b6719571a4715471a341b490a49084a7a097b084a1746173756386537632a4719741a4903270a087a074b0838073914390437341534170414031)) = box27679_12_gram292_run0 := by decide +kernel

private def box27679_12_gram292_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram292_run0.bind (run row27679Orientation.signs 32 0x10636072768181a761a5a17586b475a3a6737563a34153416431b690b490a49064907620631060b984a7b096a09661a5a365b084b064a6736173607270625471b490a49064907620631060b9a096a395b684b084b064a6537653607275328671957153416431b49061a5b08475a3a67352735263765364715471a341b49061a5a395b08475a3a67375639571a471a3415341b49084a7a395b084))).map Grid.toRows)
private def box27679_12_gram292_run32 : Option (Grid 12) := box27679_12_gram292_run32Rows.map Grid.ofRows
private theorem box27679_12_gram292_run32_eq : (box27679_12_gram292_run0.bind (run row27679Orientation.signs 32 0x10636072768181a761a5a17586b475a3a6737563a34153416431b690b490a49064907620631060b984a7b096a09661a5a365b084b064a6736173607270625471b490a49064907620631060b9a096a395b684b084b064a6537653607275328671957153416431b49061a5b08475a3a67352735263765364715471a341b49061a5a395b08475a3a67375639571a471a3415341b49084a7a395b084)) = box27679_12_gram292_run32 := by decide +kernel

private def box27679_12_gram292_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram292_run32.bind (run row27679Orientation.signs 32 0x10636072768181a761a5a17586b475a3a6737563a34153416431b690b490a49064907620631060b984a7b096a09661a5a365b084b064a6736173607270625471b490a49064907620631060b9a096a395b684b084b064a6537653))).map Grid.toRows)
private def box27679_12_gram292_run64 : Option (Grid 12) := box27679_12_gram292_run64Rows.map Grid.ofRows
private theorem box27679_12_gram292_run64_eq : (box27679_12_gram292_run32.bind (run row27679Orientation.signs 32 0x10636072768181a761a5a17586b475a3a6737563a34153416431b690b490a49064907620631060b984a7b096a09661a5a365b084b064a6736173607270625471b490a49064907620631060b9a096a395b684b084b064a6537653)) = box27679_12_gram292_run64 := by decide +kernel

private def box27679_12_gram292_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram292_run64.bind (run row27679Orientation.signs 13 0x10636072768181a761a5a17586b475a3a6737563a34153416431))).map Grid.toRows)
private def box27679_12_gram292_run96 : Option (Grid 12) := box27679_12_gram292_run96Rows.map Grid.ofRows
private theorem box27679_12_gram292_run96_eq : (box27679_12_gram292_run64.bind (run row27679Orientation.signs 13 0x10636072768181a761a5a17586b475a3a6737563a34153416431)) = box27679_12_gram292_run96 := by decide +kernel

private theorem box27679_12_gram292_run : box27679_12_gram288_right.bind (run row27679Orientation.signs 109 0x10636072768181a761a5a17586b475a3a6737563a34153416431b690b490a49064907620631060b984a7b096a09661a5a365b084b064a6736173607270625471b490a49064907620631060b9a096a395b684b084b064a6537653607275328671957153416431b49061a5b08475a3a67352735263765364715471a341b49061a5a395b08475a3a67375639571a471a3415341b49084a7a395b084a17475a3a971b6719571a4715471a341b490a49084a7a097b084a1746173756386537632a4719741a4903270a087a074b0838073914390437341534170414031) = box27679_12_gram292_run96 :=
  run_from_eq row27679Orientation.signs 32 77 0x10636072768181a761a5a17586b475a3a6737563a34153416431b690b490a49064907620631060b984a7b096a09661a5a365b084b064a6736173607270625471b490a49064907620631060b9a096a395b684b084b064a6537653607275328671957153416431b49061a5b08475a3a67352735263765364715471a341b49061a5a395b08475a3a67375639571a471a3415341b49084a7a395b084a17475a3a971b6719571a4715471a341b490a49084a7a097b084a1746173756386537632a4719741a4903270a087a074b0838073914390437341534170414031 box27679_12_gram292_run0_eq (run_from_eq row27679Orientation.signs 32 45 0x10636072768181a761a5a17586b475a3a6737563a34153416431b690b490a49064907620631060b984a7b096a09661a5a365b084b064a6736173607270625471b490a49064907620631060b9a096a395b684b084b064a6537653607275328671957153416431b49061a5b08475a3a67352735263765364715471a341b49061a5a395b08475a3a67375639571a471a3415341b49084a7a395b084 box27679_12_gram292_run32_eq (run_from_eq row27679Orientation.signs 32 13 0x10636072768181a761a5a17586b475a3a6737563a34153416431b690b490a49064907620631060b984a7b096a09661a5a365b084b064a6736173607270625471b490a49064907620631060b9a096a395b684b084b064a6537653 box27679_12_gram292_run64_eq (box27679_12_gram292_run96_eq)))

def box27679_12_gram292 : Tree 12 := .close 109 0x10636072768181a761a5a17586b475a3a6737563a34153416431b690b490a49064907620631060b984a7b096a09661a5a365b084b064a6736173607270625471b490a49064907620631060b9a096a395b684b084b064a6537653607275328671957153416431b49061a5b08475a3a67352735263765364715471a341b49061a5a395b08475a3a67375639571a471a3415341b49084a7a395b084a17475a3a971b6719571a4715471a341b490a49084a7a097b084a1746173756386537632a4719741a4903270a087a074b0838073914390437341534170414031
private theorem box27679_12_gram292_checked : box27679_12_gram292.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram288_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram292_run (by decide +kernel)

def box27679_12_gram288 : Tree 12 := .split 3 0xa187a8715471 3 4 (150798470392181) box27679_12_gram289 box27679_12_gram292
private theorem box27679_12_gram288_checked : box27679_12_gram288.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram287_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram288_run box27679_12_gram288_left_eq box27679_12_gram288_right_eq box27679_12_gram289_checked box27679_12_gram292_checked

private def box27679_12_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram287_right.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087a09661a580b4b084b064a673a653607270627632a341b490a49064906310321060b984a7b096a09661a5b084a174b064a67361732173765360727632b671a4716471a341b490a4902130321060b984a761a5b08475a3a67361732173a65376537632b781b671a051a3415031b490a4902130321050a984a7a08761a5b084a17475a3a67321737632a971a471a34153417031b490a49032702130321084a7a397a097a187a087b084b174a174b08321738073a8719571a47154719741734170417031))).map Grid.toRows)
private def box27679_12_gram293_run0 : Option (Grid 12) := box27679_12_gram293_run0Rows.map Grid.ofRows
private theorem box27679_12_gram293_run0_eq : (box27679_12_gram287_right.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087a09661a580b4b084b064a673a653607270627632a341b490a49064906310321060b984a7b096a09661a5b084a174b064a67361732173765360727632b671a4716471a341b490a4902130321060b984a761a5b08475a3a67361732173a65376537632b781b671a051a3415031b490a4902130321050a984a7a08761a5b084a17475a3a67321737632a971a471a34153417031b490a49032702130321084a7a397a097a187a087b084b174a174b08321738073a8719571a47154719741734170417031)) = box27679_12_gram293_run0 := by decide +kernel

private def box27679_12_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram293_run0.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087a09661a580b4b084b064a673a653607270627632a341b490a49064906310321060b984a7b096a09661a5b084a174b064a67361732173765360727632b671a4716471a341b490a4902130321060b984a761a5b08475a3a67361732173a65376537632b781b671a051a3415031b490a4902130321050a984a7a08761a5b084a17475a3))).map Grid.toRows)
private def box27679_12_gram293_run32 : Option (Grid 12) := box27679_12_gram293_run32Rows.map Grid.ofRows
private theorem box27679_12_gram293_run32_eq : (box27679_12_gram293_run0.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087a09661a580b4b084b064a673a653607270627632a341b490a49064906310321060b984a7b096a09661a5b084a174b064a67361732173765360727632b671a4716471a341b490a4902130321060b984a761a5b08475a3a67361732173a65376537632b781b671a051a3415031b490a4902130321050a984a7a08761a5b084a17475a3)) = box27679_12_gram293_run32 := by decide +kernel

private def box27679_12_gram293_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram293_run32.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087a09661a580b4b084b064a673a653607270627632a341b490a49064906310321060b984a7b096a09661a5b084a174b064a67361732173765360727632b671a4716471))).map Grid.toRows)
private def box27679_12_gram293_run64 : Option (Grid 12) := box27679_12_gram293_run64Rows.map Grid.ofRows
private theorem box27679_12_gram293_run64_eq : (box27679_12_gram293_run32.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087a09661a580b4b084b064a673a653607270627632a341b490a49064906310321060b984a7b096a09661a5b084a174b064a67361732173765360727632b671a4716471)) = box27679_12_gram293_run64 := by decide +kernel

private def box27679_12_gram293_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram293_run64.bind (run row27679Orientation.signs 8 0xa651a690a190a960613060b9a087a096))).map Grid.toRows)
private def box27679_12_gram293_run96 : Option (Grid 12) := box27679_12_gram293_run96Rows.map Grid.ofRows
private theorem box27679_12_gram293_run96_eq : (box27679_12_gram293_run64.bind (run row27679Orientation.signs 8 0xa651a690a190a960613060b9a087a096)) = box27679_12_gram293_run96 := by decide +kernel

private theorem box27679_12_gram293_run : box27679_12_gram287_right.bind (run row27679Orientation.signs 104 0xa651a690a190a960613060b9a087a09661a580b4b084b064a673a653607270627632a341b490a49064906310321060b984a7b096a09661a5b084a174b064a67361732173765360727632b671a4716471a341b490a4902130321060b984a761a5b08475a3a67361732173a65376537632b781b671a051a3415031b490a4902130321050a984a7a08761a5b084a17475a3a67321737632a971a471a34153417031b490a49032702130321084a7a397a097a187a087b084b174a174b08321738073a8719571a47154719741734170417031) = box27679_12_gram293_run96 :=
  run_from_eq row27679Orientation.signs 32 72 0xa651a690a190a960613060b9a087a09661a580b4b084b064a673a653607270627632a341b490a49064906310321060b984a7b096a09661a5b084a174b064a67361732173765360727632b671a4716471a341b490a4902130321060b984a761a5b08475a3a67361732173a65376537632b781b671a051a3415031b490a4902130321050a984a7a08761a5b084a17475a3a67321737632a971a471a34153417031b490a49032702130321084a7a397a097a187a087b084b174a174b08321738073a8719571a47154719741734170417031 box27679_12_gram293_run0_eq (run_from_eq row27679Orientation.signs 32 40 0xa651a690a190a960613060b9a087a09661a580b4b084b064a673a653607270627632a341b490a49064906310321060b984a7b096a09661a5b084a174b064a67361732173765360727632b671a4716471a341b490a4902130321060b984a761a5b08475a3a67361732173a65376537632b781b671a051a3415031b490a4902130321050a984a7a08761a5b084a17475a3 box27679_12_gram293_run32_eq (run_from_eq row27679Orientation.signs 32 8 0xa651a690a190a960613060b9a087a09661a580b4b084b064a673a653607270627632a341b490a49064906310321060b984a7b096a09661a5b084a174b064a67361732173765360727632b671a4716471 box27679_12_gram293_run64_eq (box27679_12_gram293_run96_eq)))

def box27679_12_gram293 : Tree 12 := .close 104 0xa651a690a190a960613060b9a087a09661a580b4b084b064a673a653607270627632a341b490a49064906310321060b984a7b096a09661a5b084a174b064a67361732173765360727632b671a4716471a341b490a4902130321060b984a761a5b08475a3a67361732173a65376537632b781b671a051a3415031b490a4902130321050a984a7a08761a5b084a17475a3a67321737632a971a471a34153417031b490a49032702130321084a7a397a097a187a087b084b174a174b08321738073a8719571a47154719741734170417031
private theorem box27679_12_gram293_checked : box27679_12_gram293.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram287_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram293_run (by decide +kernel)

def box27679_12_gram287 : Tree 12 := .split 26 0xa8b7a174b781a490b184a074a49084a7a074a091a471a490a187a174a074a8b7a091b7813270b184b19381939843914390434031 1 7 (-53218227587014) box27679_12_gram288 box27679_12_gram293
private theorem box27679_12_gram287_checked : box27679_12_gram287.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram286_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram287_run box27679_12_gram287_left_eq box27679_12_gram287_right_eq box27679_12_gram288_checked box27679_12_gram293_checked

private def box27679_12_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram286_right.bind (run row27679Orientation.signs 31 0xa17475a3a3415341a4715471a4902130a187a087a1743270a8b7a397a0977094b781974197317031a490a087b184a0748193984391439043804373414031))).map Grid.toRows)
private def box27679_12_gram294_run0 : Option (Grid 12) := box27679_12_gram294_run0Rows.map Grid.ofRows
private theorem box27679_12_gram294_run0_eq : (box27679_12_gram286_right.bind (run row27679Orientation.signs 31 0xa17475a3a3415341a4715471a4902130a187a087a1743270a8b7a397a0977094b781974197317031a490a087b184a0748193984391439043804373414031)) = box27679_12_gram294_run0 := by decide +kernel

private theorem box27679_12_gram294_run : box27679_12_gram286_right.bind (run row27679Orientation.signs 31 0xa17475a3a3415341a4715471a4902130a187a087a1743270a8b7a397a0977094b781974197317031a490a087b184a0748193984391439043804373414031) = box27679_12_gram294_run0 :=
  box27679_12_gram294_run0_eq

private def box27679_12_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram294_run0 0 0 1 7 (-53218227587014) false).map Grid.toRows)
private def box27679_12_gram294_left : Option (Grid 12) := box27679_12_gram294_leftRows.map Grid.ofRows
private theorem box27679_12_gram294_left_eq : splitChild? row27679Orientation.signs box27679_12_gram294_run0 0 0 1 7 (-53218227587014) false = box27679_12_gram294_left := by decide +kernel

private def box27679_12_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_12_gram294_run0 0 0 1 7 (-53218227587014) true).map Grid.toRows)
private def box27679_12_gram294_right : Option (Grid 12) := box27679_12_gram294_rightRows.map Grid.ofRows
private theorem box27679_12_gram294_right_eq : splitChild? row27679Orientation.signs box27679_12_gram294_run0 0 0 1 7 (-53218227587014) true = box27679_12_gram294_right := by decide +kernel

private def box27679_12_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram294_left.bind (run row27679Orientation.signs 32 0x106360436072643161a5a6737653a341534175a3a47164715471a3415341a365a16575a3a6736173756376325471a341327075637632a471534170313270a397a1875471974173417041))).map Grid.toRows)
private def box27679_12_gram295_run0 : Option (Grid 12) := box27679_12_gram295_run0Rows.map Grid.ofRows
private theorem box27679_12_gram295_run0_eq : (box27679_12_gram294_left.bind (run row27679Orientation.signs 32 0x106360436072643161a5a6737653a341534175a3a47164715471a3415341a365a16575a3a6736173756376325471a341327075637632a471534170313270a397a1875471974173417041)) = box27679_12_gram295_run0 := by decide +kernel

private def box27679_12_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram295_run0.bind (run row27679Orientation.signs 5 0x106360436072643161a5))).map Grid.toRows)
private def box27679_12_gram295_run32 : Option (Grid 12) := box27679_12_gram295_run32Rows.map Grid.ofRows
private theorem box27679_12_gram295_run32_eq : (box27679_12_gram295_run0.bind (run row27679Orientation.signs 5 0x106360436072643161a5)) = box27679_12_gram295_run32 := by decide +kernel

private theorem box27679_12_gram295_run : box27679_12_gram294_left.bind (run row27679Orientation.signs 37 0x106360436072643161a5a6737653a341534175a3a47164715471a3415341a365a16575a3a6736173756376325471a341327075637632a471534170313270a397a1875471974173417041) = box27679_12_gram295_run32 :=
  run_from_eq row27679Orientation.signs 32 5 0x106360436072643161a5a6737653a341534175a3a47164715471a3415341a365a16575a3a6736173756376325471a341327075637632a471534170313270a397a1875471974173417041 box27679_12_gram295_run0_eq (box27679_12_gram295_run32_eq)

def box27679_12_gram295 : Tree 12 := .close 37 0x106360436072643161a5a6737653a341534175a3a47164715471a3415341a365a16575a3a6736173756376325471a341327075637632a471534170313270a397a1875471974173417041
private theorem box27679_12_gram295_checked : box27679_12_gram295.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram294_left = true :=
  Tree.checkToFrom_close_eq box27679_12_gram295_run (by decide +kernel)

private def box27679_12_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram294_right.bind (run row27679Orientation.signs 16 0xa17575a375637632a34153413210a397a187a1742173a4715471974173419731))).map Grid.toRows)
private def box27679_12_gram296_run0 : Option (Grid 12) := box27679_12_gram296_run0Rows.map Grid.ofRows
private theorem box27679_12_gram296_run0_eq : (box27679_12_gram294_right.bind (run row27679Orientation.signs 16 0xa17575a375637632a34153413210a397a187a1742173a4715471974173419731)) = box27679_12_gram296_run0 := by decide +kernel

private theorem box27679_12_gram296_run : box27679_12_gram294_right.bind (run row27679Orientation.signs 16 0xa17575a375637632a34153413210a397a187a1742173a4715471974173419731) = box27679_12_gram296_run0 :=
  box27679_12_gram296_run0_eq

def box27679_12_gram296 : Tree 12 := .close 16 0xa17575a375637632a34153413210a397a187a1742173a4715471974173419731
private theorem box27679_12_gram296_checked : box27679_12_gram296.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram294_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram296_run (by decide +kernel)

def box27679_12_gram294 : Tree 12 := .split 31 0xa17475a3a3415341a4715471a4902130a187a087a1743270a8b7a397a0977094b781974197317031a490a087b184a0748193984391439043804373414031 1 7 (-53218227587014) box27679_12_gram295 box27679_12_gram296
private theorem box27679_12_gram294_checked : box27679_12_gram294.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram286_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram294_run box27679_12_gram294_left_eq box27679_12_gram294_right_eq box27679_12_gram295_checked box27679_12_gram296_checked

def box27679_12_gram286 : Tree 12 := .split 2 0x70317341 3 4 (155605910976610) box27679_12_gram287 box27679_12_gram294
private theorem box27679_12_gram286_checked : box27679_12_gram286.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram285_left = true :=
  Tree.checkToFrom_split_eq box27679_12_gram286_run box27679_12_gram286_left_eq box27679_12_gram286_right_eq box27679_12_gram287_checked box27679_12_gram294_checked

private def box27679_12_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_12_gram285_right.bind (run row27679Orientation.signs 29 0x71a5a1757563763273413210a187719497a32173a341213032102173a4715341327021303210a397a187a8b470942173a4715471974173417031))).map Grid.toRows)
private def box27679_12_gram297_run0 : Option (Grid 12) := box27679_12_gram297_run0Rows.map Grid.ofRows
private theorem box27679_12_gram297_run0_eq : (box27679_12_gram285_right.bind (run row27679Orientation.signs 29 0x71a5a1757563763273413210a187719497a32173a341213032102173a4715341327021303210a397a187a8b470942173a4715471974173417031)) = box27679_12_gram297_run0 := by decide +kernel

private theorem box27679_12_gram297_run : box27679_12_gram285_right.bind (run row27679Orientation.signs 29 0x71a5a1757563763273413210a187719497a32173a341213032102173a4715341327021303210a397a187a8b470942173a4715471974173417031) = box27679_12_gram297_run0 :=
  box27679_12_gram297_run0_eq

def box27679_12_gram297 : Tree 12 := .close 29 0x71a5a1757563763273413210a187719497a32173a341213032102173a4715341327021303210a397a187a8b470942173a4715471974173417031
private theorem box27679_12_gram297_checked : box27679_12_gram297.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram285_right = true :=
  Tree.checkToFrom_close_eq box27679_12_gram297_run (by decide +kernel)

def box27679_12_gram285 : Tree 12 := .split 5 0x54939143904373414031 1 7 (-44341538886162) box27679_12_gram286 box27679_12_gram297
theorem box27679_12_gram285_checked : box27679_12_gram285.checkToFrom row27679Orientation.signs (fun _ => false) box27679_12_gram263_right = true :=
  Tree.checkToFrom_split_eq box27679_12_gram285_run box27679_12_gram285_left_eq box27679_12_gram285_right_eq box27679_12_gram286_checked box27679_12_gram297_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
