module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

/-! # Gram checks for row 27679 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_7_gram141_run : box27679_7_gram83_right.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram83_right :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram83_right

private def box27679_7_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram83_right 0 0 3 4 (146470171347142) false).map Grid.toRows)
private def box27679_7_gram141_left : Option (Grid 12) := box27679_7_gram141_leftRows.map Grid.ofRows
private theorem box27679_7_gram141_left_eq : splitChild? row27679Orientation.signs box27679_7_gram83_right 0 0 3 4 (146470171347142) false = box27679_7_gram141_left := by decide +kernel

private def box27679_7_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram83_right 0 0 3 4 (146470171347142) true).map Grid.toRows)
private def box27679_7_gram141_right : Option (Grid 12) := box27679_7_gram141_rightRows.map Grid.ofRows
private theorem box27679_7_gram141_right_eq : splitChild? row27679Orientation.signs box27679_7_gram83_right 0 0 3 4 (146470171347142) true = box27679_7_gram141_right := by decide +kernel

private def box27679_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram141_left.bind (run row27679Orientation.signs 7 0xa187a8b7b781b741b19391434031))).map Grid.toRows)
private def box27679_7_gram142_run0 : Option (Grid 12) := box27679_7_gram142_run0Rows.map Grid.ofRows
private theorem box27679_7_gram142_run0_eq : (box27679_7_gram141_left.bind (run row27679Orientation.signs 7 0xa187a8b7b781b741b19391434031)) = box27679_7_gram142_run0 := by decide +kernel

private theorem box27679_7_gram142_run : box27679_7_gram141_left.bind (run row27679Orientation.signs 7 0xa187a8b7b781b741b19391434031) = box27679_7_gram142_run0 :=
  box27679_7_gram142_run0_eq

private def box27679_7_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram142_run0 0 0 1 7 (-40848143362030) false).map Grid.toRows)
private def box27679_7_gram142_left : Option (Grid 12) := box27679_7_gram142_leftRows.map Grid.ofRows
private theorem box27679_7_gram142_left_eq : splitChild? row27679Orientation.signs box27679_7_gram142_run0 0 0 1 7 (-40848143362030) false = box27679_7_gram142_left := by decide +kernel

private def box27679_7_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram142_run0 0 0 1 7 (-40848143362030) true).map Grid.toRows)
private def box27679_7_gram142_right : Option (Grid 12) := box27679_7_gram142_rightRows.map Grid.ofRows
private theorem box27679_7_gram142_right_eq : splitChild? row27679Orientation.signs box27679_7_gram142_run0 0 0 1 7 (-40848143362030) true = box27679_7_gram142_right := by decide +kernel

private theorem box27679_7_gram143_run : box27679_7_gram142_left.bind (run row27679Orientation.signs 0 0x0) = box27679_7_gram142_left :=
  run_from_zero row27679Orientation.signs 0 box27679_7_gram142_left

private def box27679_7_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram142_left 0 0 3 4 (136424638172670) false).map Grid.toRows)
private def box27679_7_gram143_left : Option (Grid 12) := box27679_7_gram143_leftRows.map Grid.ofRows
private theorem box27679_7_gram143_left_eq : splitChild? row27679Orientation.signs box27679_7_gram142_left 0 0 3 4 (136424638172670) false = box27679_7_gram143_left := by decide +kernel

private def box27679_7_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram142_left 0 0 3 4 (136424638172670) true).map Grid.toRows)
private def box27679_7_gram143_right : Option (Grid 12) := box27679_7_gram143_rightRows.map Grid.ofRows
private theorem box27679_7_gram143_right_eq : splitChild? row27679Orientation.signs box27679_7_gram142_left 0 0 3 4 (136424638172670) true = box27679_7_gram143_right := by decide +kernel

private def box27679_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram143_left.bind (run row27679Orientation.signs 9 0xa09160946493984391439043604364314031))).map Grid.toRows)
private def box27679_7_gram144_run0 : Option (Grid 12) := box27679_7_gram144_run0Rows.map Grid.ofRows
private theorem box27679_7_gram144_run0_eq : (box27679_7_gram143_left.bind (run row27679Orientation.signs 9 0xa09160946493984391439043604364314031)) = box27679_7_gram144_run0 := by decide +kernel

private theorem box27679_7_gram144_run : box27679_7_gram143_left.bind (run row27679Orientation.signs 9 0xa09160946493984391439043604364314031) = box27679_7_gram144_run0 :=
  box27679_7_gram144_run0_eq

private def box27679_7_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram144_run0 0 0 1 7 (-50698914306655) false).map Grid.toRows)
private def box27679_7_gram144_left : Option (Grid 12) := box27679_7_gram144_leftRows.map Grid.ofRows
private theorem box27679_7_gram144_left_eq : splitChild? row27679Orientation.signs box27679_7_gram144_run0 0 0 1 7 (-50698914306655) false = box27679_7_gram144_left := by decide +kernel

private def box27679_7_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram144_run0 0 0 1 7 (-50698914306655) true).map Grid.toRows)
private def box27679_7_gram144_right : Option (Grid 12) := box27679_7_gram144_rightRows.map Grid.ofRows
private theorem box27679_7_gram144_right_eq : splitChild? row27679Orientation.signs box27679_7_gram144_run0 0 0 1 7 (-50698914306655) true = box27679_7_gram144_right := by decide +kernel

private def box27679_7_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram144_left.bind (run row27679Orientation.signs 32 0x1063604360727681649086b96485617581939853984360727632768175815481b67186718571327085ba86b984a761758193984376327581a871b67170515041a490327085ba84a7a08775a3819398438043b781a8715471a051705153415041a490984084a7a087b1a5a17575a380435471a051a49084a7a387a187a17575a3a091a871b571a051a490a387a187b1a5a895a471a0515341504185ba61977632a971b5718571547132707620a17575a37031a397a387a18798719571974173417041))).map Grid.toRows)
private def box27679_7_gram145_run0 : Option (Grid 12) := box27679_7_gram145_run0Rows.map Grid.ofRows
private theorem box27679_7_gram145_run0_eq : (box27679_7_gram144_left.bind (run row27679Orientation.signs 32 0x1063604360727681649086b96485617581939853984360727632768175815481b67186718571327085ba86b984a761758193984376327581a871b67170515041a490327085ba84a7a08775a3819398438043b781a8715471a051705153415041a490984084a7a087b1a5a17575a380435471a051a49084a7a387a187a17575a3a091a871b571a051a490a387a187b1a5a895a471a0515341504185ba61977632a971b5718571547132707620a17575a37031a397a387a18798719571974173417041)) = box27679_7_gram145_run0 := by decide +kernel

private def box27679_7_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram145_run0.bind (run row27679Orientation.signs 32 0x1063604360727681649086b96485617581939853984360727632768175815481b67186718571327085ba86b984a761758193984376327581a871b67170515041a490327085ba84a7a08775a3819398438043b781a8715471a051705153415041a490984084a7a087b1a5a17575a380435471a051a49084a7a387a187a17575a3a091))).map Grid.toRows)
private def box27679_7_gram145_run32 : Option (Grid 12) := box27679_7_gram145_run32Rows.map Grid.ofRows
private theorem box27679_7_gram145_run32_eq : (box27679_7_gram145_run0.bind (run row27679Orientation.signs 32 0x1063604360727681649086b96485617581939853984360727632768175815481b67186718571327085ba86b984a761758193984376327581a871b67170515041a490327085ba84a7a08775a3819398438043b781a8715471a051705153415041a490984084a7a087b1a5a17575a380435471a051a49084a7a387a187a17575a3a091)) = box27679_7_gram145_run32 := by decide +kernel

private def box27679_7_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram145_run32.bind (run row27679Orientation.signs 32 0x1063604360727681649086b96485617581939853984360727632768175815481b67186718571327085ba86b984a761758193984376327581a871b67170515041a490))).map Grid.toRows)
private def box27679_7_gram145_run64 : Option (Grid 12) := box27679_7_gram145_run64Rows.map Grid.ofRows
private theorem box27679_7_gram145_run64_eq : (box27679_7_gram145_run32.bind (run row27679Orientation.signs 32 0x1063604360727681649086b96485617581939853984360727632768175815481b67186718571327085ba86b984a761758193984376327581a871b67170515041a490)) = box27679_7_gram145_run64 := by decide +kernel

private def box27679_7_gram145_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram145_run64.bind (run row27679Orientation.signs 1 0x1063))).map Grid.toRows)
private def box27679_7_gram145_run96 : Option (Grid 12) := box27679_7_gram145_run96Rows.map Grid.ofRows
private theorem box27679_7_gram145_run96_eq : (box27679_7_gram145_run64.bind (run row27679Orientation.signs 1 0x1063)) = box27679_7_gram145_run96 := by decide +kernel

private theorem box27679_7_gram145_run : box27679_7_gram144_left.bind (run row27679Orientation.signs 97 0x1063604360727681649086b96485617581939853984360727632768175815481b67186718571327085ba86b984a761758193984376327581a871b67170515041a490327085ba84a7a08775a3819398438043b781a8715471a051705153415041a490984084a7a087b1a5a17575a380435471a051a49084a7a387a187a17575a3a091a871b571a051a490a387a187b1a5a895a471a0515341504185ba61977632a971b5718571547132707620a17575a37031a397a387a18798719571974173417041) = box27679_7_gram145_run96 :=
  run_from_eq row27679Orientation.signs 32 65 0x1063604360727681649086b96485617581939853984360727632768175815481b67186718571327085ba86b984a761758193984376327581a871b67170515041a490327085ba84a7a08775a3819398438043b781a8715471a051705153415041a490984084a7a087b1a5a17575a380435471a051a49084a7a387a187a17575a3a091a871b571a051a490a387a187b1a5a895a471a0515341504185ba61977632a971b5718571547132707620a17575a37031a397a387a18798719571974173417041 box27679_7_gram145_run0_eq (run_from_eq row27679Orientation.signs 32 33 0x1063604360727681649086b96485617581939853984360727632768175815481b67186718571327085ba86b984a761758193984376327581a871b67170515041a490327085ba84a7a08775a3819398438043b781a8715471a051705153415041a490984084a7a087b1a5a17575a380435471a051a49084a7a387a187a17575a3a091 box27679_7_gram145_run32_eq (run_from_eq row27679Orientation.signs 32 1 0x1063604360727681649086b96485617581939853984360727632768175815481b67186718571327085ba86b984a761758193984376327581a871b67170515041a490 box27679_7_gram145_run64_eq (box27679_7_gram145_run96_eq)))

def box27679_7_gram145 : Tree 12 := .close 97 0x1063604360727681649086b96485617581939853984360727632768175815481b67186718571327085ba86b984a761758193984376327581a871b67170515041a490327085ba84a7a08775a3819398438043b781a8715471a051705153415041a490984084a7a087b1a5a17575a380435471a051a49084a7a387a187a17575a3a091a871b571a051a490a387a187b1a5a895a471a0515341504185ba61977632a971b5718571547132707620a17575a37031a397a387a18798719571974173417041
private theorem box27679_7_gram145_checked : box27679_7_gram145.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram144_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram145_run (by decide +kernel)

private def box27679_7_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram144_right.bind (run row27679Orientation.signs 32 0xb084b064607264b0b490649060b9b084b064b0837653804360727581b671647185ba60a984a7b1a5a0956175b08476a375a3b193a6537632a091a971a871b5715031a490327084a76197a097a387a187a395a17575a38073a091b781a971a87153417031a4907620a8b7a397a097a387a1877094b384b174a174b7819571a47184715471974173417041))).map Grid.toRows)
private def box27679_7_gram146_run0 : Option (Grid 12) := box27679_7_gram146_run0Rows.map Grid.ofRows
private theorem box27679_7_gram146_run0_eq : (box27679_7_gram144_right.bind (run row27679Orientation.signs 32 0xb084b064607264b0b490649060b9b084b064b0837653804360727581b671647185ba60a984a7b1a5a0956175b08476a375a3b193a6537632a091a971a871b5715031a490327084a76197a097a387a187a395a17575a38073a091b781a971a87153417031a4907620a8b7a397a097a387a1877094b384b174a174b7819571a47184715471974173417041)) = box27679_7_gram146_run0 := by decide +kernel

private def box27679_7_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram146_run0.bind (run row27679Orientation.signs 32 0xb084b064607264b0b490649060b9b084b064b0837653804360727581b671647185ba60a984a7b1a5a0956175b08476a375a3b193a6537632a091a971a871b5715031a490327084a76197))).map Grid.toRows)
private def box27679_7_gram146_run32 : Option (Grid 12) := box27679_7_gram146_run32Rows.map Grid.ofRows
private theorem box27679_7_gram146_run32_eq : (box27679_7_gram146_run0.bind (run row27679Orientation.signs 32 0xb084b064607264b0b490649060b9b084b064b0837653804360727581b671647185ba60a984a7b1a5a0956175b08476a375a3b193a6537632a091a971a871b5715031a490327084a76197)) = box27679_7_gram146_run32 := by decide +kernel

private def box27679_7_gram146_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram146_run32.bind (run row27679Orientation.signs 5 0xb084b064607264b0b490))).map Grid.toRows)
private def box27679_7_gram146_run64 : Option (Grid 12) := box27679_7_gram146_run64Rows.map Grid.ofRows
private theorem box27679_7_gram146_run64_eq : (box27679_7_gram146_run32.bind (run row27679Orientation.signs 5 0xb084b064607264b0b490)) = box27679_7_gram146_run64 := by decide +kernel

private theorem box27679_7_gram146_run : box27679_7_gram144_right.bind (run row27679Orientation.signs 69 0xb084b064607264b0b490649060b9b084b064b0837653804360727581b671647185ba60a984a7b1a5a0956175b08476a375a3b193a6537632a091a971a871b5715031a490327084a76197a097a387a187a395a17575a38073a091b781a971a87153417031a4907620a8b7a397a097a387a1877094b384b174a174b7819571a47184715471974173417041) = box27679_7_gram146_run64 :=
  run_from_eq row27679Orientation.signs 32 37 0xb084b064607264b0b490649060b9b084b064b0837653804360727581b671647185ba60a984a7b1a5a0956175b08476a375a3b193a6537632a091a971a871b5715031a490327084a76197a097a387a187a395a17575a38073a091b781a971a87153417031a4907620a8b7a397a097a387a1877094b384b174a174b7819571a47184715471974173417041 box27679_7_gram146_run0_eq (run_from_eq row27679Orientation.signs 32 5 0xb084b064607264b0b490649060b9b084b064b0837653804360727581b671647185ba60a984a7b1a5a0956175b08476a375a3b193a6537632a091a971a871b5715031a490327084a76197 box27679_7_gram146_run32_eq (box27679_7_gram146_run64_eq))

def box27679_7_gram146 : Tree 12 := .close 69 0xb084b064607264b0b490649060b9b084b064b0837653804360727581b671647185ba60a984a7b1a5a0956175b08476a375a3b193a6537632a091a971a871b5715031a490327084a76197a097a387a187a395a17575a38073a091b781a971a87153417031a4907620a8b7a397a097a387a1877094b384b174a174b7819571a47184715471974173417041
private theorem box27679_7_gram146_checked : box27679_7_gram146.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram144_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram146_run (by decide +kernel)

def box27679_7_gram144 : Tree 12 := .split 9 0xa09160946493984391439043604364314031 1 7 (-50698914306655) box27679_7_gram145 box27679_7_gram146
private theorem box27679_7_gram144_checked : box27679_7_gram144.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram143_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram144_run box27679_7_gram144_left_eq box27679_7_gram144_right_eq box27679_7_gram145_checked box27679_7_gram146_checked

private def box27679_7_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram143_right.bind (run row27679Orientation.signs 3 0x549391434031))).map Grid.toRows)
private def box27679_7_gram147_run0 : Option (Grid 12) := box27679_7_gram147_run0Rows.map Grid.ofRows
private theorem box27679_7_gram147_run0_eq : (box27679_7_gram143_right.bind (run row27679Orientation.signs 3 0x549391434031)) = box27679_7_gram147_run0 := by decide +kernel

private theorem box27679_7_gram147_run : box27679_7_gram143_right.bind (run row27679Orientation.signs 3 0x549391434031) = box27679_7_gram147_run0 :=
  box27679_7_gram147_run0_eq

private def box27679_7_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram147_run0 0 0 1 7 (-50698914306655) false).map Grid.toRows)
private def box27679_7_gram147_left : Option (Grid 12) := box27679_7_gram147_leftRows.map Grid.ofRows
private theorem box27679_7_gram147_left_eq : splitChild? row27679Orientation.signs box27679_7_gram147_run0 0 0 1 7 (-50698914306655) false = box27679_7_gram147_left := by decide +kernel

private def box27679_7_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram147_run0 0 0 1 7 (-50698914306655) true).map Grid.toRows)
private def box27679_7_gram147_right : Option (Grid 12) := box27679_7_gram147_rightRows.map Grid.ofRows
private theorem box27679_7_gram147_right_eq : splitChild? row27679Orientation.signs box27679_7_gram147_run0 0 0 1 7 (-50698914306655) true = box27679_7_gram147_right := by decide +kernel

private def box27679_7_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram147_left.bind (run row27679Orientation.signs 18 0xa187a8b7b781b1a5a175b571327075a3534170417031a397a387a1877653547197417341))).map Grid.toRows)
private def box27679_7_gram148_run0 : Option (Grid 12) := box27679_7_gram148_run0Rows.map Grid.ofRows
private theorem box27679_7_gram148_run0_eq : (box27679_7_gram147_left.bind (run row27679Orientation.signs 18 0xa187a8b7b781b1a5a175b571327075a3534170417031a397a387a1877653547197417341)) = box27679_7_gram148_run0 := by decide +kernel

private theorem box27679_7_gram148_run : box27679_7_gram147_left.bind (run row27679Orientation.signs 18 0xa187a8b7b781b1a5a175b571327075a3534170417031a397a387a1877653547197417341) = box27679_7_gram148_run0 :=
  box27679_7_gram148_run0_eq

private def box27679_7_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram148_run0 0 0 3 4 (141447404759906) false).map Grid.toRows)
private def box27679_7_gram148_left : Option (Grid 12) := box27679_7_gram148_leftRows.map Grid.ofRows
private theorem box27679_7_gram148_left_eq : splitChild? row27679Orientation.signs box27679_7_gram148_run0 0 0 3 4 (141447404759906) false = box27679_7_gram148_left := by decide +kernel

private def box27679_7_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram148_run0 0 0 3 4 (141447404759906) true).map Grid.toRows)
private def box27679_7_gram148_right : Option (Grid 12) := box27679_7_gram148_rightRows.map Grid.ofRows
private theorem box27679_7_gram148_right_eq : splitChild? row27679Orientation.signs box27679_7_gram148_run0 0 0 3 4 (141447404759906) true = box27679_7_gram148_right := by decide +kernel

private def box27679_7_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram148_left.bind (run row27679Orientation.signs 32 0x719661a5976576a375a3a193a673a9539571a37153419576a376a17576a375a37563a6537632a9715471974153413270a397a387756391437632a87195715471734170414031))).map Grid.toRows)
private def box27679_7_gram149_run0 : Option (Grid 12) := box27679_7_gram149_run0Rows.map Grid.ofRows
private theorem box27679_7_gram149_run0_eq : (box27679_7_gram148_left.bind (run row27679Orientation.signs 32 0x719661a5976576a375a3a193a673a9539571a37153419576a376a17576a375a37563a6537632a9715471974153413270a397a387756391437632a87195715471734170414031)) = box27679_7_gram149_run0 := by decide +kernel

private def box27679_7_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram149_run0.bind (run row27679Orientation.signs 3 0x719661a59765))).map Grid.toRows)
private def box27679_7_gram149_run32 : Option (Grid 12) := box27679_7_gram149_run32Rows.map Grid.ofRows
private theorem box27679_7_gram149_run32_eq : (box27679_7_gram149_run0.bind (run row27679Orientation.signs 3 0x719661a59765)) = box27679_7_gram149_run32 := by decide +kernel

private theorem box27679_7_gram149_run : box27679_7_gram148_left.bind (run row27679Orientation.signs 35 0x719661a5976576a375a3a193a673a9539571a37153419576a376a17576a375a37563a6537632a9715471974153413270a397a387756391437632a87195715471734170414031) = box27679_7_gram149_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x719661a5976576a375a3a193a673a9539571a37153419576a376a17576a375a37563a6537632a9715471974153413270a397a387756391437632a87195715471734170414031 box27679_7_gram149_run0_eq (box27679_7_gram149_run32_eq)

def box27679_7_gram149 : Tree 12 := .close 35 0x719661a5976576a375a3a193a673a9539571a37153419576a376a17576a375a37563a6537632a9715471974153413270a397a387756391437632a87195715471734170414031
private theorem box27679_7_gram149_checked : box27679_7_gram149.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram148_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram149_run (by decide +kernel)

private def box27679_7_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram148_right.bind (run row27679Orientation.signs 22 0x719676a561a5a17575a3a6737563a6537632a37197413270a387a17575a37563914376327341534170414031))).map Grid.toRows)
private def box27679_7_gram150_run0 : Option (Grid 12) := box27679_7_gram150_run0Rows.map Grid.ofRows
private theorem box27679_7_gram150_run0_eq : (box27679_7_gram148_right.bind (run row27679Orientation.signs 22 0x719676a561a5a17575a3a6737563a6537632a37197413270a387a17575a37563914376327341534170414031)) = box27679_7_gram150_run0 := by decide +kernel

private theorem box27679_7_gram150_run : box27679_7_gram148_right.bind (run row27679Orientation.signs 22 0x719676a561a5a17575a3a6737563a6537632a37197413270a387a17575a37563914376327341534170414031) = box27679_7_gram150_run0 :=
  box27679_7_gram150_run0_eq

def box27679_7_gram150 : Tree 12 := .close 22 0x719676a561a5a17575a3a6737563a6537632a37197413270a387a17575a37563914376327341534170414031
private theorem box27679_7_gram150_checked : box27679_7_gram150.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram148_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram150_run (by decide +kernel)

def box27679_7_gram148 : Tree 12 := .split 18 0xa187a8b7b781b1a5a175b571327075a3534170417031a397a387a1877653547197417341 3 4 (141447404759906) box27679_7_gram149 box27679_7_gram150
private theorem box27679_7_gram148_checked : box27679_7_gram148.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram147_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram148_run box27679_7_gram148_left_eq box27679_7_gram148_right_eq box27679_7_gram149_checked box27679_7_gram150_checked

private def box27679_7_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram147_right.bind (run row27679Orientation.signs 32 0x10636072603161a5a6736173765376327581327085baa187a395a17575a3b593a971a871b5418541534170417031a8b7a397a387a187b384b174a1747653b7819571547197417341))).map Grid.toRows)
private def box27679_7_gram151_run0 : Option (Grid 12) := box27679_7_gram151_run0Rows.map Grid.ofRows
private theorem box27679_7_gram151_run0_eq : (box27679_7_gram147_right.bind (run row27679Orientation.signs 32 0x10636072603161a5a6736173765376327581327085baa187a395a17575a3b593a971a871b5418541534170417031a8b7a397a387a187b384b174a1747653b7819571547197417341)) = box27679_7_gram151_run0 := by decide +kernel

private def box27679_7_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram151_run0.bind (run row27679Orientation.signs 4 0x10636072603161a5))).map Grid.toRows)
private def box27679_7_gram151_run32 : Option (Grid 12) := box27679_7_gram151_run32Rows.map Grid.ofRows
private theorem box27679_7_gram151_run32_eq : (box27679_7_gram151_run0.bind (run row27679Orientation.signs 4 0x10636072603161a5)) = box27679_7_gram151_run32 := by decide +kernel

private theorem box27679_7_gram151_run : box27679_7_gram147_right.bind (run row27679Orientation.signs 36 0x10636072603161a5a6736173765376327581327085baa187a395a17575a3b593a971a871b5418541534170417031a8b7a397a387a187b384b174a1747653b7819571547197417341) = box27679_7_gram151_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x10636072603161a5a6736173765376327581327085baa187a395a17575a3b593a971a871b5418541534170417031a8b7a397a387a187b384b174a1747653b7819571547197417341 box27679_7_gram151_run0_eq (box27679_7_gram151_run32_eq)

def box27679_7_gram151 : Tree 12 := .close 36 0x10636072603161a5a6736173765376327581327085baa187a395a17575a3b593a971a871b5418541534170417031a8b7a397a387a187b384b174a1747653b7819571547197417341
private theorem box27679_7_gram151_checked : box27679_7_gram151.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram147_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram151_run (by decide +kernel)

def box27679_7_gram147 : Tree 12 := .split 3 0x549391434031 1 7 (-50698914306655) box27679_7_gram148 box27679_7_gram151
private theorem box27679_7_gram147_checked : box27679_7_gram147.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram143_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram147_run box27679_7_gram147_left_eq box27679_7_gram147_right_eq box27679_7_gram148_checked box27679_7_gram151_checked

def box27679_7_gram143 : Tree 12 := .split 0 0x0 3 4 (136424638172670) box27679_7_gram144 box27679_7_gram147
private theorem box27679_7_gram143_checked : box27679_7_gram143.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram142_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram143_run box27679_7_gram143_left_eq box27679_7_gram143_right_eq box27679_7_gram144_checked box27679_7_gram147_checked

private def box27679_7_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram142_right.bind (run row27679Orientation.signs 28 0x64306072706270317385765360437581857185baa8b7b593645375a1b781b5415341a187a8b4b384b174a1749571a4718471547197417341))).map Grid.toRows)
private def box27679_7_gram152_run0 : Option (Grid 12) := box27679_7_gram152_run0Rows.map Grid.ofRows
private theorem box27679_7_gram152_run0_eq : (box27679_7_gram142_right.bind (run row27679Orientation.signs 28 0x64306072706270317385765360437581857185baa8b7b593645375a1b781b5415341a187a8b4b384b174a1749571a4718471547197417341)) = box27679_7_gram152_run0 := by decide +kernel

private theorem box27679_7_gram152_run : box27679_7_gram142_right.bind (run row27679Orientation.signs 28 0x64306072706270317385765360437581857185baa8b7b593645375a1b781b5415341a187a8b4b384b174a1749571a4718471547197417341) = box27679_7_gram152_run0 :=
  box27679_7_gram152_run0_eq

def box27679_7_gram152 : Tree 12 := .close 28 0x64306072706270317385765360437581857185baa8b7b593645375a1b781b5415341a187a8b4b384b174a1749571a4718471547197417341
private theorem box27679_7_gram152_checked : box27679_7_gram152.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram142_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram152_run (by decide +kernel)

def box27679_7_gram142 : Tree 12 := .split 7 0xa187a8b7b781b741b19391434031 1 7 (-40848143362030) box27679_7_gram143 box27679_7_gram152
private theorem box27679_7_gram142_checked : box27679_7_gram142.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram141_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram142_run box27679_7_gram142_left_eq box27679_7_gram142_right_eq box27679_7_gram143_checked box27679_7_gram152_checked

private def box27679_7_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram141_right.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031))).map Grid.toRows)
private def box27679_7_gram153_run0 : Option (Grid 12) := box27679_7_gram153_run0Rows.map Grid.ofRows
private theorem box27679_7_gram153_run0_eq : (box27679_7_gram141_right.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031)) = box27679_7_gram153_run0 := by decide +kernel

private theorem box27679_7_gram153_run : box27679_7_gram141_right.bind (run row27679Orientation.signs 8 0xa187a8b7b781b741b193914390434031) = box27679_7_gram153_run0 :=
  box27679_7_gram153_run0_eq

private def box27679_7_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram153_run0 0 0 1 7 (-40848143362030) false).map Grid.toRows)
private def box27679_7_gram153_left : Option (Grid 12) := box27679_7_gram153_leftRows.map Grid.ofRows
private theorem box27679_7_gram153_left_eq : splitChild? row27679Orientation.signs box27679_7_gram153_run0 0 0 1 7 (-40848143362030) false = box27679_7_gram153_left := by decide +kernel

private def box27679_7_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram153_run0 0 0 1 7 (-40848143362030) true).map Grid.toRows)
private def box27679_7_gram153_right : Option (Grid 12) := box27679_7_gram153_rightRows.map Grid.ofRows
private theorem box27679_7_gram153_right_eq : splitChild? row27679Orientation.signs box27679_7_gram153_run0 0 0 1 7 (-40848143362030) true = box27679_7_gram153_right := by decide +kernel

private def box27679_7_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram153_left.bind (run row27679Orientation.signs 6 0x76537031a187547197417341))).map Grid.toRows)
private def box27679_7_gram154_run0 : Option (Grid 12) := box27679_7_gram154_run0Rows.map Grid.ofRows
private theorem box27679_7_gram154_run0_eq : (box27679_7_gram153_left.bind (run row27679Orientation.signs 6 0x76537031a187547197417341)) = box27679_7_gram154_run0 := by decide +kernel

private theorem box27679_7_gram154_run : box27679_7_gram153_left.bind (run row27679Orientation.signs 6 0x76537031a187547197417341) = box27679_7_gram154_run0 :=
  box27679_7_gram154_run0_eq

private def box27679_7_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram154_run0 0 0 3 4 (156515704521614) false).map Grid.toRows)
private def box27679_7_gram154_left : Option (Grid 12) := box27679_7_gram154_leftRows.map Grid.ofRows
private theorem box27679_7_gram154_left_eq : splitChild? row27679Orientation.signs box27679_7_gram154_run0 0 0 3 4 (156515704521614) false = box27679_7_gram154_left := by decide +kernel

private def box27679_7_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram154_run0 0 0 3 4 (156515704521614) true).map Grid.toRows)
private def box27679_7_gram154_right : Option (Grid 12) := box27679_7_gram154_rightRows.map Grid.ofRows
private theorem box27679_7_gram154_right_eq : splitChild? row27679Orientation.signs box27679_7_gram154_run0 0 0 3 4 (156515704521614) true = box27679_7_gram154_right := by decide +kernel

private def box27679_7_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram154_left.bind (run row27679Orientation.signs 2 0x91434031))).map Grid.toRows)
private def box27679_7_gram155_run0 : Option (Grid 12) := box27679_7_gram155_run0Rows.map Grid.ofRows
private theorem box27679_7_gram155_run0_eq : (box27679_7_gram154_left.bind (run row27679Orientation.signs 2 0x91434031)) = box27679_7_gram155_run0 := by decide +kernel

private theorem box27679_7_gram155_run : box27679_7_gram154_left.bind (run row27679Orientation.signs 2 0x91434031) = box27679_7_gram155_run0 :=
  box27679_7_gram155_run0_eq

private def box27679_7_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram155_run0 0 0 1 7 (-50698914306655) false).map Grid.toRows)
private def box27679_7_gram155_left : Option (Grid 12) := box27679_7_gram155_leftRows.map Grid.ofRows
private theorem box27679_7_gram155_left_eq : splitChild? row27679Orientation.signs box27679_7_gram155_run0 0 0 1 7 (-50698914306655) false = box27679_7_gram155_left := by decide +kernel

private def box27679_7_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram155_run0 0 0 1 7 (-50698914306655) true).map Grid.toRows)
private def box27679_7_gram155_right : Option (Grid 12) := box27679_7_gram155_rightRows.map Grid.ofRows
private theorem box27679_7_gram155_right_eq : splitChild? row27679Orientation.signs box27679_7_gram155_run0 0 0 1 7 (-50698914306655) true = box27679_7_gram155_right := by decide +kernel

private def box27679_7_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram155_left.bind (run row27679Orientation.signs 19 0x71a575635341a187a8715471a17575a37563763253413270a397a387a1875471974173417041))).map Grid.toRows)
private def box27679_7_gram156_run0 : Option (Grid 12) := box27679_7_gram156_run0Rows.map Grid.ofRows
private theorem box27679_7_gram156_run0_eq : (box27679_7_gram155_left.bind (run row27679Orientation.signs 19 0x71a575635341a187a8715471a17575a37563763253413270a397a387a1875471974173417041)) = box27679_7_gram156_run0 := by decide +kernel

private theorem box27679_7_gram156_run : box27679_7_gram155_left.bind (run row27679Orientation.signs 19 0x71a575635341a187a8715471a17575a37563763253413270a397a387a1875471974173417041) = box27679_7_gram156_run0 :=
  box27679_7_gram156_run0_eq

def box27679_7_gram156 : Tree 12 := .close 19 0x71a575635341a187a8715471a17575a37563763253413270a397a387a1875471974173417041
private theorem box27679_7_gram156_checked : box27679_7_gram156.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram155_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram156_run (by decide +kernel)

private def box27679_7_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram155_right.bind (run row27679Orientation.signs 32 0x1063607276a1a6716371734160a9a187a08771a561a5a17575a3a67361737563a6537632a971a871a3415341a4903270a8b7a397a097a187a087a8b4a174b781a471847154719741734170417031))).map Grid.toRows)
private def box27679_7_gram157_run0 : Option (Grid 12) := box27679_7_gram157_run0Rows.map Grid.ofRows
private theorem box27679_7_gram157_run0_eq : (box27679_7_gram155_right.bind (run row27679Orientation.signs 32 0x1063607276a1a6716371734160a9a187a08771a561a5a17575a3a67361737563a6537632a971a871a3415341a4903270a8b7a397a097a187a087a8b4a174b781a471847154719741734170417031)) = box27679_7_gram157_run0 := by decide +kernel

private def box27679_7_gram157_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram157_run0.bind (run row27679Orientation.signs 7 0x1063607276a1a6716371734160a9))).map Grid.toRows)
private def box27679_7_gram157_run32 : Option (Grid 12) := box27679_7_gram157_run32Rows.map Grid.ofRows
private theorem box27679_7_gram157_run32_eq : (box27679_7_gram157_run0.bind (run row27679Orientation.signs 7 0x1063607276a1a6716371734160a9)) = box27679_7_gram157_run32 := by decide +kernel

private theorem box27679_7_gram157_run : box27679_7_gram155_right.bind (run row27679Orientation.signs 39 0x1063607276a1a6716371734160a9a187a08771a561a5a17575a3a67361737563a6537632a971a871a3415341a4903270a8b7a397a097a187a087a8b4a174b781a471847154719741734170417031) = box27679_7_gram157_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x1063607276a1a6716371734160a9a187a08771a561a5a17575a3a67361737563a6537632a971a871a3415341a4903270a8b7a397a097a187a087a8b4a174b781a471847154719741734170417031 box27679_7_gram157_run0_eq (box27679_7_gram157_run32_eq)

def box27679_7_gram157 : Tree 12 := .close 39 0x1063607276a1a6716371734160a9a187a08771a561a5a17575a3a67361737563a6537632a971a871a3415341a4903270a8b7a397a097a187a087a8b4a174b781a471847154719741734170417031
private theorem box27679_7_gram157_checked : box27679_7_gram157.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram155_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram157_run (by decide +kernel)

def box27679_7_gram155 : Tree 12 := .split 2 0x91434031 1 7 (-50698914306655) box27679_7_gram156 box27679_7_gram157
private theorem box27679_7_gram155_checked : box27679_7_gram155.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram154_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram155_run box27679_7_gram155_left_eq box27679_7_gram155_right_eq box27679_7_gram156_checked box27679_7_gram157_checked

private def box27679_7_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram154_right.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871b5718571647154715341a4902130321085ba86b9a8b761a5a175a07475a3a6736173217375637632b781b6715471a371a3415341a49021303210b1a561a5a175217375637632b57154712130321075a3a673217375637632a3415341213032102173a471547121303210a17575a321738653a34121303210a187a0872173a471534132702130a8b7a3977094a174a074b193b0835491b781974198319731a49032709140a0877094b384b184b084a07481939843914390438043734170414031))).map Grid.toRows)
private def box27679_7_gram158_run0 : Option (Grid 12) := box27679_7_gram158_run0Rows.map Grid.ofRows
private theorem box27679_7_gram158_run0_eq : (box27679_7_gram154_right.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871b5718571647154715341a4902130321085ba86b9a8b761a5a175a07475a3a6736173217375637632b781b6715471a371a3415341a49021303210b1a561a5a175217375637632b57154712130321075a3a673217375637632a3415341213032102173a471547121303210a17575a321738653a34121303210a187a0872173a471534132702130a8b7a3977094a174a074b193b0835491b781974198319731a49032709140a0877094b384b184b084a07481939843914390438043734170414031)) = box27679_7_gram158_run0 := by decide +kernel

private def box27679_7_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram158_run0.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871b5718571647154715341a4902130321085ba86b9a8b761a5a175a07475a3a6736173217375637632b781b6715471a371a3415341a49021303210b1a561a5a175217375637632b57154712130321075a3a673217375637632a3415341213032102173a471547121303210a17575a321738653a34121303210a187a0872173a471))).map Grid.toRows)
private def box27679_7_gram158_run32 : Option (Grid 12) := box27679_7_gram158_run32Rows.map Grid.ofRows
private theorem box27679_7_gram158_run32_eq : (box27679_7_gram158_run0.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871b5718571647154715341a4902130321085ba86b9a8b761a5a175a07475a3a6736173217375637632b781b6715471a371a3415341a49021303210b1a561a5a175217375637632b57154712130321075a3a673217375637632a3415341213032102173a471547121303210a17575a321738653a34121303210a187a0872173a471)) = box27679_7_gram158_run32 := by decide +kernel

private def box27679_7_gram158_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram158_run32.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871b5718571647154715341a4902130321085ba86b9a8b761a5a175a07475a3a6736173217375637632b781b6715471a371a3415341a49021303210b1a561a5a175))).map Grid.toRows)
private def box27679_7_gram158_run64 : Option (Grid 12) := box27679_7_gram158_run64Rows.map Grid.ofRows
private theorem box27679_7_gram158_run64_eq : (box27679_7_gram158_run32.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871b5718571647154715341a4902130321085ba86b9a8b761a5a175a07475a3a6736173217375637632b781b6715471a371a3415341a49021303210b1a561a5a175)) = box27679_7_gram158_run64 := by decide +kernel

private def box27679_7_gram158_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram158_run64.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871))).map Grid.toRows)
private def box27679_7_gram158_run96 : Option (Grid 12) := box27679_7_gram158_run96Rows.map Grid.ofRows
private theorem box27679_7_gram158_run96_eq : (box27679_7_gram158_run64.bind (run row27679Orientation.signs 32 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871)) = box27679_7_gram158_run96 := by decide +kernel

private def box27679_7_gram158_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram158_run96.bind (run row27679Orientation.signs 18 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062))).map Grid.toRows)
private def box27679_7_gram158_run128 : Option (Grid 12) := box27679_7_gram158_run128Rows.map Grid.ofRows
private theorem box27679_7_gram158_run128_eq : (box27679_7_gram158_run96.bind (run row27679Orientation.signs 18 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062)) = box27679_7_gram158_run128 := by decide +kernel

private theorem box27679_7_gram158_run : box27679_7_gram154_right.bind (run row27679Orientation.signs 146 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871b5718571647154715341a4902130321085ba86b9a8b761a5a175a07475a3a6736173217375637632b781b6715471a371a3415341a49021303210b1a561a5a175217375637632b57154712130321075a3a673217375637632a3415341213032102173a471547121303210a17575a321738653a34121303210a187a0872173a471534132702130a8b7a3977094a174a074b193b0835491b781974198319731a49032709140a0877094b384b184b084a07481939843914390438043734170414031) = box27679_7_gram158_run128 :=
  run_from_eq row27679Orientation.signs 32 114 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871b5718571647154715341a4902130321085ba86b9a8b761a5a175a07475a3a6736173217375637632b781b6715471a371a3415341a49021303210b1a561a5a175217375637632b57154712130321075a3a673217375637632a3415341213032102173a471547121303210a17575a321738653a34121303210a187a0872173a471534132702130a8b7a3977094a174a074b193b0835491b781974198319731a49032709140a0877094b384b184b084a07481939843914390438043734170414031 box27679_7_gram158_run0_eq (run_from_eq row27679Orientation.signs 32 82 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871b5718571647154715341a4902130321085ba86b9a8b761a5a175a07475a3a6736173217375637632b781b6715471a371a3415341a49021303210b1a561a5a175217375637632b57154712130321075a3a673217375637632a3415341213032102173a471547121303210a17575a321738653a34121303210a187a0872173a471 box27679_7_gram158_run32_eq (run_from_eq row27679Orientation.signs 32 50 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871b5718571647154715341a4902130321085ba86b9a8b761a5a175a07475a3a6736173217375637632b781b6715471a371a3415341a49021303210b1a561a5a175 box27679_7_gram158_run64_eq (run_from_eq row27679Orientation.signs 32 18 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871 box27679_7_gram158_run96_eq (box27679_7_gram158_run128_eq))))

def box27679_7_gram158 : Tree 12 := .close 146 0xa651a690a190a960613060b9a087b096a09661a5b084b064a6738063a653865360727062b67186715341b49060b9a3b884a761a5a365b084a6737653763275815481b6715471a3715341b490a490321085ba84a7a187a0872173756376325481a971a871b5718571647154715341a4902130321085ba86b9a8b761a5a175a07475a3a6736173217375637632b781b6715471a371a3415341a49021303210b1a561a5a175217375637632b57154712130321075a3a673217375637632a3415341213032102173a471547121303210a17575a321738653a34121303210a187a0872173a471534132702130a8b7a3977094a174a074b193b0835491b781974198319731a49032709140a0877094b384b184b084a07481939843914390438043734170414031
private theorem box27679_7_gram158_checked : box27679_7_gram158.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram154_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram158_run (by decide +kernel)

def box27679_7_gram154 : Tree 12 := .split 6 0x76537031a187547197417341 3 4 (156515704521614) box27679_7_gram155 box27679_7_gram158
private theorem box27679_7_gram154_checked : box27679_7_gram154.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram153_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram154_run box27679_7_gram154_left_eq box27679_7_gram154_right_eq box27679_7_gram155_checked box27679_7_gram158_checked

private def box27679_7_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram153_right.bind (run row27679Orientation.signs 32 0x726552737563526376537632758185715341321085baa8b7b573217375a154a1b7815341327021303210a187a8b47094b174a1742173a47184715471974173419731))).map Grid.toRows)
private def box27679_7_gram159_run0 : Option (Grid 12) := box27679_7_gram159_run0Rows.map Grid.ofRows
private theorem box27679_7_gram159_run0_eq : (box27679_7_gram153_right.bind (run row27679Orientation.signs 32 0x726552737563526376537632758185715341321085baa8b7b573217375a154a1b7815341327021303210a187a8b47094b174a1742173a47184715471974173419731)) = box27679_7_gram159_run0 := by decide +kernel

private def box27679_7_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram159_run0.bind (run row27679Orientation.signs 1 0x7265))).map Grid.toRows)
private def box27679_7_gram159_run32 : Option (Grid 12) := box27679_7_gram159_run32Rows.map Grid.ofRows
private theorem box27679_7_gram159_run32_eq : (box27679_7_gram159_run0.bind (run row27679Orientation.signs 1 0x7265)) = box27679_7_gram159_run32 := by decide +kernel

private theorem box27679_7_gram159_run : box27679_7_gram153_right.bind (run row27679Orientation.signs 33 0x726552737563526376537632758185715341321085baa8b7b573217375a154a1b7815341327021303210a187a8b47094b174a1742173a47184715471974173419731) = box27679_7_gram159_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x726552737563526376537632758185715341321085baa8b7b573217375a154a1b7815341327021303210a187a8b47094b174a1742173a47184715471974173419731 box27679_7_gram159_run0_eq (box27679_7_gram159_run32_eq)

def box27679_7_gram159 : Tree 12 := .close 33 0x726552737563526376537632758185715341321085baa8b7b573217375a154a1b7815341327021303210a187a8b47094b174a1742173a47184715471974173419731
private theorem box27679_7_gram159_checked : box27679_7_gram159.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram153_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram159_run (by decide +kernel)

def box27679_7_gram153 : Tree 12 := .split 8 0xa187a8b7b781b741b193914390434031 1 7 (-40848143362030) box27679_7_gram154 box27679_7_gram159
private theorem box27679_7_gram153_checked : box27679_7_gram153.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram141_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram153_run box27679_7_gram153_left_eq box27679_7_gram153_right_eq box27679_7_gram154_checked box27679_7_gram159_checked

def box27679_7_gram141 : Tree 12 := .split 0 0x0 3 4 (146470171347142) box27679_7_gram142 box27679_7_gram153
theorem box27679_7_gram141_checked : box27679_7_gram141.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram83_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram141_run box27679_7_gram141_left_eq box27679_7_gram141_right_eq box27679_7_gram142_checked box27679_7_gram153_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
