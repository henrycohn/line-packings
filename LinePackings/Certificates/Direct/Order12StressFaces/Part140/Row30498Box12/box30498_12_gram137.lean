module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box12.Bounds

/-! # Gram checks for row 30498 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_12_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram121_right.bind (run row30498Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box30498_12_gram137_run0 : Option (Grid 12) := box30498_12_gram137_run0Rows.map Grid.ofRows
private theorem box30498_12_gram137_run0_eq : (box30498_12_gram121_right.bind (run row30498Orientation.signs 1 0x82a5)) = box30498_12_gram137_run0 := by decide +kernel

private theorem box30498_12_gram137_run : box30498_12_gram121_right.bind (run row30498Orientation.signs 1 0x82a5) = box30498_12_gram137_run0 :=
  box30498_12_gram137_run0_eq

private def box30498_12_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram137_run0 0 0 2 10 (-76395330172831) false).map Grid.toRows)
private def box30498_12_gram137_left : Option (Grid 12) := box30498_12_gram137_leftRows.map Grid.ofRows
private theorem box30498_12_gram137_left_eq : splitChild? row30498Orientation.signs box30498_12_gram137_run0 0 0 2 10 (-76395330172831) false = box30498_12_gram137_left := by decide +kernel

private def box30498_12_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram137_run0 0 0 2 10 (-76395330172831) true).map Grid.toRows)
private def box30498_12_gram137_right : Option (Grid 12) := box30498_12_gram137_rightRows.map Grid.ofRows
private theorem box30498_12_gram137_right_eq : splitChild? row30498Orientation.signs box30498_12_gram137_run0 0 0 2 10 (-76395330172831) true = box30498_12_gram137_right := by decide +kernel

private def box30498_12_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram137_left.bind (run row30498Orientation.signs 30 0x405154a242a640a66475b175547171b0b175807371b065a787a275a2b0a270a2ba62b762b052712075a850a8b2a582a587a276a265a250a2a082a072))).map Grid.toRows)
private def box30498_12_gram138_run0 : Option (Grid 12) := box30498_12_gram138_run0Rows.map Grid.ofRows
private theorem box30498_12_gram138_run0_eq : (box30498_12_gram137_left.bind (run row30498Orientation.signs 30 0x405154a242a640a66475b175547171b0b175807371b065a787a275a2b0a270a2ba62b762b052712075a850a8b2a582a587a276a265a250a2a082a072)) = box30498_12_gram138_run0 := by decide +kernel

private theorem box30498_12_gram138_run : box30498_12_gram137_left.bind (run row30498Orientation.signs 30 0x405154a242a640a66475b175547171b0b175807371b065a787a275a2b0a270a2ba62b762b052712075a850a8b2a582a587a276a265a250a2a082a072) = box30498_12_gram138_run0 :=
  box30498_12_gram138_run0_eq

private def box30498_12_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram138_run0 0 0 5 10 (109171522452786) false).map Grid.toRows)
private def box30498_12_gram138_left : Option (Grid 12) := box30498_12_gram138_leftRows.map Grid.ofRows
private theorem box30498_12_gram138_left_eq : splitChild? row30498Orientation.signs box30498_12_gram138_run0 0 0 5 10 (109171522452786) false = box30498_12_gram138_left := by decide +kernel

private def box30498_12_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram138_run0 0 0 5 10 (109171522452786) true).map Grid.toRows)
private def box30498_12_gram138_right : Option (Grid 12) := box30498_12_gram138_rightRows.map Grid.ofRows
private theorem box30498_12_gram138_right_eq : splitChild? row30498Orientation.signs box30498_12_gram138_run0 0 0 5 10 (109171522452786) true = box30498_12_gram138_right := by decide +kernel

private def box30498_12_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram138_left.bind (run row30498Orientation.signs 27 0x92ba84a2a942428092ba21a5218484a2a942428092ba84a2428084a2428084a2428081a584a2a1b04280807387a584a582a5a97575a2))).map Grid.toRows)
private def box30498_12_gram139_run0 : Option (Grid 12) := box30498_12_gram139_run0Rows.map Grid.ofRows
private theorem box30498_12_gram139_run0_eq : (box30498_12_gram138_left.bind (run row30498Orientation.signs 27 0x92ba84a2a942428092ba21a5218484a2a942428092ba84a2428084a2428084a2428081a584a2a1b04280807387a584a582a5a97575a2)) = box30498_12_gram139_run0 := by decide +kernel

private theorem box30498_12_gram139_run : box30498_12_gram138_left.bind (run row30498Orientation.signs 27 0x92ba84a2a942428092ba21a5218484a2a942428092ba84a2428084a2428084a2428081a584a2a1b04280807387a584a582a5a97575a2) = box30498_12_gram139_run0 :=
  box30498_12_gram139_run0_eq

private def box30498_12_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram139_run0 0 0 2 10 (-79162395099963) false).map Grid.toRows)
private def box30498_12_gram139_left : Option (Grid 12) := box30498_12_gram139_leftRows.map Grid.ofRows
private theorem box30498_12_gram139_left_eq : splitChild? row30498Orientation.signs box30498_12_gram139_run0 0 0 2 10 (-79162395099963) false = box30498_12_gram139_left := by decide +kernel

private def box30498_12_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram139_run0 0 0 2 10 (-79162395099963) true).map Grid.toRows)
private def box30498_12_gram139_right : Option (Grid 12) := box30498_12_gram139_rightRows.map Grid.ofRows
private theorem box30498_12_gram139_right_eq : splitChild? row30498Orientation.signs box30498_12_gram139_run0 0 0 2 10 (-79162395099963) true = box30498_12_gram139_right := by decide +kernel

private def box30498_12_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram139_left.bind (run row30498Orientation.signs 32 0x927697b596b592b5967595749274978374a29842547171b084a042a0712092ba95b740a621a521a4a154807387a254a2b0a270a260a26072ba62a942a04254714051a1b071b0428092ba42a687a5b2a582a5ba75b175b765b26576a275a265a284a254a2b0a270a250a2a082a072ba62a94242807120))).map Grid.toRows)
private def box30498_12_gram140_run0 : Option (Grid 12) := box30498_12_gram140_run0Rows.map Grid.ofRows
private theorem box30498_12_gram140_run0_eq : (box30498_12_gram139_left.bind (run row30498Orientation.signs 32 0x927697b596b592b5967595749274978374a29842547171b084a042a0712092ba95b740a621a521a4a154807387a254a2b0a270a260a26072ba62a942a04254714051a1b071b0428092ba42a687a5b2a582a5ba75b175b765b26576a275a265a284a254a2b0a270a250a2a082a072ba62a94242807120)) = box30498_12_gram140_run0 := by decide +kernel

private def box30498_12_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram140_run0.bind (run row30498Orientation.signs 27 0x927697b596b592b5967595749274978374a29842547171b084a042a0712092ba95b740a621a521a4a154807387a254a2b0a270a260a2))).map Grid.toRows)
private def box30498_12_gram140_run32 : Option (Grid 12) := box30498_12_gram140_run32Rows.map Grid.ofRows
private theorem box30498_12_gram140_run32_eq : (box30498_12_gram140_run0.bind (run row30498Orientation.signs 27 0x927697b596b592b5967595749274978374a29842547171b084a042a0712092ba95b740a621a521a4a154807387a254a2b0a270a260a2)) = box30498_12_gram140_run32 := by decide +kernel

private theorem box30498_12_gram140_run : box30498_12_gram139_left.bind (run row30498Orientation.signs 59 0x927697b596b592b5967595749274978374a29842547171b084a042a0712092ba95b740a621a521a4a154807387a254a2b0a270a260a26072ba62a942a04254714051a1b071b0428092ba42a687a5b2a582a5ba75b175b765b26576a275a265a284a254a2b0a270a250a2a082a072ba62a94242807120) = box30498_12_gram140_run32 :=
  run_from_eq row30498Orientation.signs 32 27 0x927697b596b592b5967595749274978374a29842547171b084a042a0712092ba95b740a621a521a4a154807387a254a2b0a270a260a26072ba62a942a04254714051a1b071b0428092ba42a687a5b2a582a5ba75b175b765b26576a275a265a284a254a2b0a270a250a2a082a072ba62a94242807120 box30498_12_gram140_run0_eq (box30498_12_gram140_run32_eq)

def box30498_12_gram140 : Tree 12 := .close 59 0x927697b596b592b5967595749274978374a29842547171b084a042a0712092ba95b740a621a521a4a154807387a254a2b0a270a260a26072ba62a942a04254714051a1b071b0428092ba42a687a5b2a582a5ba75b175b765b26576a275a265a284a254a2b0a270a250a2a082a072ba62a94242807120
private theorem box30498_12_gram140_checked : box30498_12_gram140.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram139_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram140_run (by decide +kernel)

private def box30498_12_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram139_right.bind (run row30498Orientation.signs 32 0x504140bab4975497978350a2a082b05298425041428092ba95b792749783807387a284a254a250a2a0824082ba62a94298424051428092ba42a687a582a5ba75b765b26576a275a265a284a254a250a2a072a9424280))).map Grid.toRows)
private def box30498_12_gram141_run0 : Option (Grid 12) := box30498_12_gram141_run0Rows.map Grid.ofRows
private theorem box30498_12_gram141_run0_eq : (box30498_12_gram139_right.bind (run row30498Orientation.signs 32 0x504140bab4975497978350a2a082b05298425041428092ba95b792749783807387a284a254a250a2a0824082ba62a94298424051428092ba42a687a582a5ba75b765b26576a275a265a284a254a250a2a072a9424280)) = box30498_12_gram141_run0 := by decide +kernel

private def box30498_12_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram141_run0.bind (run row30498Orientation.signs 11 0x504140bab4975497978350a2a082b052984250414280))).map Grid.toRows)
private def box30498_12_gram141_run32 : Option (Grid 12) := box30498_12_gram141_run32Rows.map Grid.ofRows
private theorem box30498_12_gram141_run32_eq : (box30498_12_gram141_run0.bind (run row30498Orientation.signs 11 0x504140bab4975497978350a2a082b052984250414280)) = box30498_12_gram141_run32 := by decide +kernel

private theorem box30498_12_gram141_run : box30498_12_gram139_right.bind (run row30498Orientation.signs 43 0x504140bab4975497978350a2a082b05298425041428092ba95b792749783807387a284a254a250a2a0824082ba62a94298424051428092ba42a687a582a5ba75b765b26576a275a265a284a254a250a2a072a9424280) = box30498_12_gram141_run32 :=
  run_from_eq row30498Orientation.signs 32 11 0x504140bab4975497978350a2a082b05298425041428092ba95b792749783807387a284a254a250a2a0824082ba62a94298424051428092ba42a687a582a5ba75b765b26576a275a265a284a254a250a2a072a9424280 box30498_12_gram141_run0_eq (box30498_12_gram141_run32_eq)

def box30498_12_gram141 : Tree 12 := .close 43 0x504140bab4975497978350a2a082b05298425041428092ba95b792749783807387a284a254a250a2a0824082ba62a94298424051428092ba42a687a582a5ba75b765b26576a275a265a284a254a250a2a072a9424280
private theorem box30498_12_gram141_checked : box30498_12_gram141.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram139_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram141_run (by decide +kernel)

def box30498_12_gram139 : Tree 12 := .split 27 0x92ba84a2a942428092ba21a5218484a2a942428092ba84a2428084a2428084a2428081a584a2a1b04280807387a584a582a5a97575a2 2 10 (-79162395099963) box30498_12_gram140 box30498_12_gram141
private theorem box30498_12_gram139_checked : box30498_12_gram139.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram138_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram139_run box30498_12_gram139_left_eq box30498_12_gram139_right_eq box30498_12_gram140_checked box30498_12_gram141_checked

private def box30498_12_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram138_right.bind (run row30498Orientation.signs 21 0x5041542050a840a660a2a042405142a050a88073a0424051428087a584a582a575a254a250a2547171b0))).map Grid.toRows)
private def box30498_12_gram142_run0 : Option (Grid 12) := box30498_12_gram142_run0Rows.map Grid.ofRows
private theorem box30498_12_gram142_run0_eq : (box30498_12_gram138_right.bind (run row30498Orientation.signs 21 0x5041542050a840a660a2a042405142a050a88073a0424051428087a584a582a575a254a250a2547171b0)) = box30498_12_gram142_run0 := by decide +kernel

private theorem box30498_12_gram142_run : box30498_12_gram138_right.bind (run row30498Orientation.signs 21 0x5041542050a840a660a2a042405142a050a88073a0424051428087a584a582a575a254a250a2547171b0) = box30498_12_gram142_run0 :=
  box30498_12_gram142_run0_eq

def box30498_12_gram142 : Tree 12 := .close 21 0x5041542050a840a660a2a042405142a050a88073a0424051428087a584a582a575a254a250a2547171b0
private theorem box30498_12_gram142_checked : box30498_12_gram142.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram138_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram142_run (by decide +kernel)

def box30498_12_gram138 : Tree 12 := .split 30 0x405154a242a640a66475b175547171b0b175807371b065a787a275a2b0a270a2ba62b762b052712075a850a8b2a582a587a276a265a250a2a082a072 5 10 (109171522452786) box30498_12_gram139 box30498_12_gram142
private theorem box30498_12_gram138_checked : box30498_12_gram138.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram137_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram138_run box30498_12_gram138_left_eq box30498_12_gram138_right_eq box30498_12_gram139_checked box30498_12_gram142_checked

private def box30498_12_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram137_right.bind (run row30498Orientation.signs 5 0xb762b26565a776a275a2))).map Grid.toRows)
private def box30498_12_gram143_run0 : Option (Grid 12) := box30498_12_gram143_run0Rows.map Grid.ofRows
private theorem box30498_12_gram143_run0_eq : (box30498_12_gram137_right.bind (run row30498Orientation.signs 5 0xb762b26565a776a275a2)) = box30498_12_gram143_run0 := by decide +kernel

private theorem box30498_12_gram143_run : box30498_12_gram137_right.bind (run row30498Orientation.signs 5 0xb762b26565a776a275a2) = box30498_12_gram143_run0 :=
  box30498_12_gram143_run0_eq

private def box30498_12_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram143_run0 0 0 5 10 (109171522452786) false).map Grid.toRows)
private def box30498_12_gram143_left : Option (Grid 12) := box30498_12_gram143_leftRows.map Grid.ofRows
private theorem box30498_12_gram143_left_eq : splitChild? row30498Orientation.signs box30498_12_gram143_run0 0 0 5 10 (109171522452786) false = box30498_12_gram143_left := by decide +kernel

private def box30498_12_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram143_run0 0 0 5 10 (109171522452786) true).map Grid.toRows)
private def box30498_12_gram143_right : Option (Grid 12) := box30498_12_gram143_rightRows.map Grid.ofRows
private theorem box30498_12_gram143_right_eq : splitChild? row30498Orientation.signs box30498_12_gram143_run0 0 0 5 10 (109171522452786) true = box30498_12_gram143_right := by decide +kernel

private def box30498_12_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram143_left.bind (run row30498Orientation.signs 32 0x53a895b7a375975353a895b7a375975353a8a37553a8a37553a895b76475a375547171b0712053a8a37553a82185a3758073b0a270a2a08253a887a582a581a5ba75b76575a265a2))).map Grid.toRows)
private def box30498_12_gram144_run0 : Option (Grid 12) := box30498_12_gram144_run0Rows.map Grid.ofRows
private theorem box30498_12_gram144_run0_eq : (box30498_12_gram143_left.bind (run row30498Orientation.signs 32 0x53a895b7a375975353a895b7a375975353a8a37553a8a37553a895b76475a375547171b0712053a8a37553a82185a3758073b0a270a2a08253a887a582a581a5ba75b76575a265a2)) = box30498_12_gram144_run0 := by decide +kernel

private def box30498_12_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram144_run0.bind (run row30498Orientation.signs 4 0x53a895b7a3759753))).map Grid.toRows)
private def box30498_12_gram144_run32 : Option (Grid 12) := box30498_12_gram144_run32Rows.map Grid.ofRows
private theorem box30498_12_gram144_run32_eq : (box30498_12_gram144_run0.bind (run row30498Orientation.signs 4 0x53a895b7a3759753)) = box30498_12_gram144_run32 := by decide +kernel

private theorem box30498_12_gram144_run : box30498_12_gram143_left.bind (run row30498Orientation.signs 36 0x53a895b7a375975353a895b7a375975353a8a37553a8a37553a895b76475a375547171b0712053a8a37553a82185a3758073b0a270a2a08253a887a582a581a5ba75b76575a265a2) = box30498_12_gram144_run32 :=
  run_from_eq row30498Orientation.signs 32 4 0x53a895b7a375975353a895b7a375975353a8a37553a8a37553a895b76475a375547171b0712053a8a37553a82185a3758073b0a270a2a08253a887a582a581a5ba75b76575a265a2 box30498_12_gram144_run0_eq (box30498_12_gram144_run32_eq)

private def box30498_12_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram144_run32 0 0 2 10 (-73628265245699) false).map Grid.toRows)
private def box30498_12_gram144_left : Option (Grid 12) := box30498_12_gram144_leftRows.map Grid.ofRows
private theorem box30498_12_gram144_left_eq : splitChild? row30498Orientation.signs box30498_12_gram144_run32 0 0 2 10 (-73628265245699) false = box30498_12_gram144_left := by decide +kernel

private def box30498_12_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram144_run32 0 0 2 10 (-73628265245699) true).map Grid.toRows)
private def box30498_12_gram144_right : Option (Grid 12) := box30498_12_gram144_rightRows.map Grid.ofRows
private theorem box30498_12_gram144_right_eq : splitChild? row30498Orientation.signs box30498_12_gram144_run32 0 0 2 10 (-73628265245699) true = box30498_12_gram144_right := by decide +kernel

private def box30498_12_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram144_left.bind (run row30498Orientation.signs 32 0x541040ba50a854b7ba97b497b7957495b47595749783807374a2b0a270a250a2a082a9429842a0425471405184a042a0712092ba40ba95b7b497549792b684a542a521a5a97596757194a9548073a9539853975370a250a2a082b052547140515041a1b071b02150712053a895b7549740a6a375b17591758073975387a2b0a270a250a2a082607271b07150215053a895b742a687a582a5ba75a375b765b265975376a275a265a2b0a270a250a2a082))).map Grid.toRows)
private def box30498_12_gram145_run0 : Option (Grid 12) := box30498_12_gram145_run0Rows.map Grid.ofRows
private theorem box30498_12_gram145_run0_eq : (box30498_12_gram144_left.bind (run row30498Orientation.signs 32 0x541040ba50a854b7ba97b497b7957495b47595749783807374a2b0a270a250a2a082a9429842a0425471405184a042a0712092ba40ba95b7b497549792b684a542a521a5a97596757194a9548073a9539853975370a250a2a082b052547140515041a1b071b02150712053a895b7549740a6a375b17591758073975387a2b0a270a250a2a082607271b07150215053a895b742a687a582a5ba75a375b765b265975376a275a265a2b0a270a250a2a082)) = box30498_12_gram145_run0 := by decide +kernel

private def box30498_12_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram145_run0.bind (run row30498Orientation.signs 32 0x541040ba50a854b7ba97b497b7957495b47595749783807374a2b0a270a250a2a082a9429842a0425471405184a042a0712092ba40ba95b7b497549792b684a542a521a5a97596757194a9548073a9539853975370a250a2a082b052547140515041a1b071b02150712053a895b75497))).map Grid.toRows)
private def box30498_12_gram145_run32 : Option (Grid 12) := box30498_12_gram145_run32Rows.map Grid.ofRows
private theorem box30498_12_gram145_run32_eq : (box30498_12_gram145_run0.bind (run row30498Orientation.signs 32 0x541040ba50a854b7ba97b497b7957495b47595749783807374a2b0a270a250a2a082a9429842a0425471405184a042a0712092ba40ba95b7b497549792b684a542a521a5a97596757194a9548073a9539853975370a250a2a082b052547140515041a1b071b02150712053a895b75497)) = box30498_12_gram145_run32 := by decide +kernel

private def box30498_12_gram145_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram145_run32.bind (run row30498Orientation.signs 24 0x541040ba50a854b7ba97b497b7957495b47595749783807374a2b0a270a250a2a082a9429842a0425471405184a042a0))).map Grid.toRows)
private def box30498_12_gram145_run64 : Option (Grid 12) := box30498_12_gram145_run64Rows.map Grid.ofRows
private theorem box30498_12_gram145_run64_eq : (box30498_12_gram145_run32.bind (run row30498Orientation.signs 24 0x541040ba50a854b7ba97b497b7957495b47595749783807374a2b0a270a250a2a082a9429842a0425471405184a042a0)) = box30498_12_gram145_run64 := by decide +kernel

private theorem box30498_12_gram145_run : box30498_12_gram144_left.bind (run row30498Orientation.signs 88 0x541040ba50a854b7ba97b497b7957495b47595749783807374a2b0a270a250a2a082a9429842a0425471405184a042a0712092ba40ba95b7b497549792b684a542a521a5a97596757194a9548073a9539853975370a250a2a082b052547140515041a1b071b02150712053a895b7549740a6a375b17591758073975387a2b0a270a250a2a082607271b07150215053a895b742a687a582a5ba75a375b765b265975376a275a265a2b0a270a250a2a082) = box30498_12_gram145_run64 :=
  run_from_eq row30498Orientation.signs 32 56 0x541040ba50a854b7ba97b497b7957495b47595749783807374a2b0a270a250a2a082a9429842a0425471405184a042a0712092ba40ba95b7b497549792b684a542a521a5a97596757194a9548073a9539853975370a250a2a082b052547140515041a1b071b02150712053a895b7549740a6a375b17591758073975387a2b0a270a250a2a082607271b07150215053a895b742a687a582a5ba75a375b765b265975376a275a265a2b0a270a250a2a082 box30498_12_gram145_run0_eq (run_from_eq row30498Orientation.signs 32 24 0x541040ba50a854b7ba97b497b7957495b47595749783807374a2b0a270a250a2a082a9429842a0425471405184a042a0712092ba40ba95b7b497549792b684a542a521a5a97596757194a9548073a9539853975370a250a2a082b052547140515041a1b071b02150712053a895b75497 box30498_12_gram145_run32_eq (box30498_12_gram145_run64_eq))

def box30498_12_gram145 : Tree 12 := .close 88 0x541040ba50a854b7ba97b497b7957495b47595749783807374a2b0a270a250a2a082a9429842a0425471405184a042a0712092ba40ba95b7b497549792b684a542a521a5a97596757194a9548073a9539853975370a250a2a082b052547140515041a1b071b02150712053a895b7549740a6a375b17591758073975387a2b0a270a250a2a082607271b07150215053a895b742a687a582a5ba75a375b765b265975376a275a265a2b0a270a250a2a082
private theorem box30498_12_gram145_checked : box30498_12_gram145.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram144_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram145_run (by decide +kernel)

private def box30498_12_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram144_right.bind (run row30498Orientation.signs 32 0x504150a8549740a550a4a0548073975370a2a08254714051504171b040ba53a895b7b4975497a375b1758073975387a2b0a270a250a2a082405153a895b782a5ba75a375b765b2658073975376a275a265a270a250a2a082))).map Grid.toRows)
private def box30498_12_gram146_run0 : Option (Grid 12) := box30498_12_gram146_run0Rows.map Grid.ofRows
private theorem box30498_12_gram146_run0_eq : (box30498_12_gram144_right.bind (run row30498Orientation.signs 32 0x504150a8549740a550a4a0548073975370a2a08254714051504171b040ba53a895b7b4975497a375b1758073975387a2b0a270a250a2a082405153a895b782a5ba75a375b765b2658073975376a275a265a270a250a2a082)) = box30498_12_gram146_run0 := by decide +kernel

private def box30498_12_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram146_run0.bind (run row30498Orientation.signs 12 0x504150a8549740a550a4a0548073975370a2a08254714051))).map Grid.toRows)
private def box30498_12_gram146_run32 : Option (Grid 12) := box30498_12_gram146_run32Rows.map Grid.ofRows
private theorem box30498_12_gram146_run32_eq : (box30498_12_gram146_run0.bind (run row30498Orientation.signs 12 0x504150a8549740a550a4a0548073975370a2a08254714051)) = box30498_12_gram146_run32 := by decide +kernel

private theorem box30498_12_gram146_run : box30498_12_gram144_right.bind (run row30498Orientation.signs 44 0x504150a8549740a550a4a0548073975370a2a08254714051504171b040ba53a895b7b4975497a375b1758073975387a2b0a270a250a2a082405153a895b782a5ba75a375b765b2658073975376a275a265a270a250a2a082) = box30498_12_gram146_run32 :=
  run_from_eq row30498Orientation.signs 32 12 0x504150a8549740a550a4a0548073975370a2a08254714051504171b040ba53a895b7b4975497a375b1758073975387a2b0a270a250a2a082405153a895b782a5ba75a375b765b2658073975376a275a265a270a250a2a082 box30498_12_gram146_run0_eq (box30498_12_gram146_run32_eq)

def box30498_12_gram146 : Tree 12 := .close 44 0x504150a8549740a550a4a0548073975370a2a08254714051504171b040ba53a895b7b4975497a375b1758073975387a2b0a270a250a2a082405153a895b782a5ba75a375b765b2658073975376a275a265a270a250a2a082
private theorem box30498_12_gram146_checked : box30498_12_gram146.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram144_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram146_run (by decide +kernel)

def box30498_12_gram144 : Tree 12 := .split 36 0x53a895b7a375975353a895b7a375975353a8a37553a8a37553a895b76475a375547171b0712053a8a37553a82185a3758073b0a270a2a08253a887a582a581a5ba75b76575a265a2 2 10 (-73628265245699) box30498_12_gram145 box30498_12_gram146
private theorem box30498_12_gram144_checked : box30498_12_gram144.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram143_left = true :=
  Tree.checkToFrom_split_eq box30498_12_gram144_run box30498_12_gram144_left_eq box30498_12_gram144_right_eq box30498_12_gram145_checked box30498_12_gram146_checked

private def box30498_12_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram143_right.bind (run row30498Orientation.signs 32 0x92ba9274978384a2a9429842428092ba9274978384a2a9429842428092ba84a2a942428092ba84a2a942428084a2428084a24051428042a684a5647550a2a0825471405171b0712092ba50a821858073b0a270a2a08254a787a5b2a582a581a5ba75a975b76575a265a2))).map Grid.toRows)
private def box30498_12_gram147_run0 : Option (Grid 12) := box30498_12_gram147_run0Rows.map Grid.ofRows
private theorem box30498_12_gram147_run0_eq : (box30498_12_gram143_right.bind (run row30498Orientation.signs 32 0x92ba9274978384a2a9429842428092ba9274978384a2a9429842428092ba84a2a942428092ba84a2a942428084a2428084a24051428042a684a5647550a2a0825471405171b0712092ba50a821858073b0a270a2a08254a787a5b2a582a581a5ba75a975b76575a265a2)) = box30498_12_gram147_run0 := by decide +kernel

private def box30498_12_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram147_run0.bind (run row30498Orientation.signs 21 0x92ba9274978384a2a9429842428092ba9274978384a2a9429842428092ba84a2a942428092ba84a2a942))).map Grid.toRows)
private def box30498_12_gram147_run32 : Option (Grid 12) := box30498_12_gram147_run32Rows.map Grid.ofRows
private theorem box30498_12_gram147_run32_eq : (box30498_12_gram147_run0.bind (run row30498Orientation.signs 21 0x92ba9274978384a2a9429842428092ba9274978384a2a9429842428092ba84a2a942428092ba84a2a942)) = box30498_12_gram147_run32 := by decide +kernel

private theorem box30498_12_gram147_run : box30498_12_gram143_right.bind (run row30498Orientation.signs 53 0x92ba9274978384a2a9429842428092ba9274978384a2a9429842428092ba84a2a942428092ba84a2a942428084a2428084a24051428042a684a5647550a2a0825471405171b0712092ba50a821858073b0a270a2a08254a787a5b2a582a581a5ba75a975b76575a265a2) = box30498_12_gram147_run32 :=
  run_from_eq row30498Orientation.signs 32 21 0x92ba9274978384a2a9429842428092ba9274978384a2a9429842428092ba84a2a942428092ba84a2a942428084a2428084a24051428042a684a5647550a2a0825471405171b0712092ba50a821858073b0a270a2a08254a787a5b2a582a581a5ba75a975b76575a265a2 box30498_12_gram147_run0_eq (box30498_12_gram147_run32_eq)

private def box30498_12_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram147_run32 0 0 2 10 (-73628265245699) false).map Grid.toRows)
private def box30498_12_gram147_left : Option (Grid 12) := box30498_12_gram147_leftRows.map Grid.ofRows
private theorem box30498_12_gram147_left_eq : splitChild? row30498Orientation.signs box30498_12_gram147_run32 0 0 2 10 (-73628265245699) false = box30498_12_gram147_left := by decide +kernel

private def box30498_12_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_12_gram147_run32 0 0 2 10 (-73628265245699) true).map Grid.toRows)
private def box30498_12_gram147_right : Option (Grid 12) := box30498_12_gram147_rightRows.map Grid.ofRows
private theorem box30498_12_gram147_right_eq : splitChild? row30498Orientation.signs box30498_12_gram147_run32 0 0 2 10 (-73628265245699) true = box30498_12_gram147_right := by decide +kernel

private def box30498_12_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram147_left.bind (run row30498Orientation.signs 32 0x541050a8549740a660a4978340a2a0829842a04240515041428092ba95b7549792749783807387a284a250a2a0824082a94298424051428092ba95b742a687a582a5ba75b765b2659274978387a276a275a265a284a254a250a2a94298424280))).map Grid.toRows)
private def box30498_12_gram148_run0 : Option (Grid 12) := box30498_12_gram148_run0Rows.map Grid.ofRows
private theorem box30498_12_gram148_run0_eq : (box30498_12_gram147_left.bind (run row30498Orientation.signs 32 0x541050a8549740a660a4978340a2a0829842a04240515041428092ba95b7549792749783807387a284a250a2a0824082a94298424051428092ba95b742a687a582a5ba75b765b2659274978387a276a275a265a284a254a250a2a94298424280)) = box30498_12_gram148_run0 := by decide +kernel

private def box30498_12_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram148_run0.bind (run row30498Orientation.signs 16 0x541050a8549740a660a4978340a2a0829842a04240515041428092ba95b75497))).map Grid.toRows)
private def box30498_12_gram148_run32 : Option (Grid 12) := box30498_12_gram148_run32Rows.map Grid.ofRows
private theorem box30498_12_gram148_run32_eq : (box30498_12_gram148_run0.bind (run row30498Orientation.signs 16 0x541050a8549740a660a4978340a2a0829842a04240515041428092ba95b75497)) = box30498_12_gram148_run32 := by decide +kernel

private theorem box30498_12_gram148_run : box30498_12_gram147_left.bind (run row30498Orientation.signs 48 0x541050a8549740a660a4978340a2a0829842a04240515041428092ba95b7549792749783807387a284a250a2a0824082a94298424051428092ba95b742a687a582a5ba75b765b2659274978387a276a275a265a284a254a250a2a94298424280) = box30498_12_gram148_run32 :=
  run_from_eq row30498Orientation.signs 32 16 0x541050a8549740a660a4978340a2a0829842a04240515041428092ba95b7549792749783807387a284a250a2a0824082a94298424051428092ba95b742a687a582a5ba75b765b2659274978387a276a275a265a284a254a250a2a94298424280 box30498_12_gram148_run0_eq (box30498_12_gram148_run32_eq)

def box30498_12_gram148 : Tree 12 := .close 48 0x541050a8549740a660a4978340a2a0829842a04240515041428092ba95b7549792749783807387a284a250a2a0824082a94298424051428092ba95b742a687a582a5ba75b765b2659274978387a276a275a265a284a254a250a2a94298424280
private theorem box30498_12_gram148_checked : box30498_12_gram148.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram147_left = true :=
  Tree.checkToFrom_close_eq box30498_12_gram148_run (by decide +kernel)

private def box30498_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_12_gram147_right.bind (run row30498Orientation.signs 24 0x504140bab4975497978387a2b0a250a2a0829842428092ba95b742a682a5ba75b765b265978387a276a275a265a284a2))).map Grid.toRows)
private def box30498_12_gram149_run0 : Option (Grid 12) := box30498_12_gram149_run0Rows.map Grid.ofRows
private theorem box30498_12_gram149_run0_eq : (box30498_12_gram147_right.bind (run row30498Orientation.signs 24 0x504140bab4975497978387a2b0a250a2a0829842428092ba95b742a682a5ba75b765b265978387a276a275a265a284a2)) = box30498_12_gram149_run0 := by decide +kernel

private theorem box30498_12_gram149_run : box30498_12_gram147_right.bind (run row30498Orientation.signs 24 0x504140bab4975497978387a2b0a250a2a0829842428092ba95b742a682a5ba75b765b265978387a276a275a265a284a2) = box30498_12_gram149_run0 :=
  box30498_12_gram149_run0_eq

def box30498_12_gram149 : Tree 12 := .close 24 0x504140bab4975497978387a2b0a250a2a0829842428092ba95b742a682a5ba75b765b265978387a276a275a265a284a2
private theorem box30498_12_gram149_checked : box30498_12_gram149.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram147_right = true :=
  Tree.checkToFrom_close_eq box30498_12_gram149_run (by decide +kernel)

def box30498_12_gram147 : Tree 12 := .split 53 0x92ba9274978384a2a9429842428092ba9274978384a2a9429842428092ba84a2a942428092ba84a2a942428084a2428084a24051428042a684a5647550a2a0825471405171b0712092ba50a821858073b0a270a2a08254a787a5b2a582a581a5ba75a975b76575a265a2 2 10 (-73628265245699) box30498_12_gram148 box30498_12_gram149
private theorem box30498_12_gram147_checked : box30498_12_gram147.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram143_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram147_run box30498_12_gram147_left_eq box30498_12_gram147_right_eq box30498_12_gram148_checked box30498_12_gram149_checked

def box30498_12_gram143 : Tree 12 := .split 5 0xb762b26565a776a275a2 5 10 (109171522452786) box30498_12_gram144 box30498_12_gram147
private theorem box30498_12_gram143_checked : box30498_12_gram143.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram137_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram143_run box30498_12_gram143_left_eq box30498_12_gram143_right_eq box30498_12_gram144_checked box30498_12_gram147_checked

def box30498_12_gram137 : Tree 12 := .split 1 0x82a5 2 10 (-76395330172831) box30498_12_gram138 box30498_12_gram143
theorem box30498_12_gram137_checked : box30498_12_gram137.checkToFrom row30498Orientation.signs (fun _ => false) box30498_12_gram121_right = true :=
  Tree.checkToFrom_split_eq box30498_12_gram137_run box30498_12_gram137_left_eq box30498_12_gram137_right_eq box30498_12_gram138_checked box30498_12_gram143_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
