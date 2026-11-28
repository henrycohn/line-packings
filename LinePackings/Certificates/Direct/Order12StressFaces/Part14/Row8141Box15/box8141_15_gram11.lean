module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box15.Bounds

/-! # Gram checks for row 8141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram10_left.bind (run row8141Orientation.signs 7 0x82b6b27690417240907340717031))).map Grid.toRows)
private def box8141_15_gram11_run0 : Option (Grid 12) := box8141_15_gram11_run0Rows.map Grid.ofRows
private theorem box8141_15_gram11_run0_eq : (box8141_15_gram10_left.bind (run row8141Orientation.signs 7 0x82b6b27690417240907340717031)) = box8141_15_gram11_run0 := by decide +kernel

private theorem box8141_15_gram11_run : box8141_15_gram10_left.bind (run row8141Orientation.signs 7 0x82b6b27690417240907340717031) = box8141_15_gram11_run0 :=
  box8141_15_gram11_run0_eq

private def box8141_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram11_run0 0 0 1 9 (115631168782545) false).map Grid.toRows)
private def box8141_15_gram11_left : Option (Grid 12) := box8141_15_gram11_leftRows.map Grid.ofRows
private theorem box8141_15_gram11_left_eq : splitChild? row8141Orientation.signs box8141_15_gram11_run0 0 0 1 9 (115631168782545) false = box8141_15_gram11_left := by decide +kernel

private def box8141_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram11_run0 0 0 1 9 (115631168782545) true).map Grid.toRows)
private def box8141_15_gram11_right : Option (Grid 12) := box8141_15_gram11_rightRows.map Grid.ofRows
private theorem box8141_15_gram11_right_eq : splitChild? row8141Orientation.signs box8141_15_gram11_run0 0 0 1 9 (115631168782545) true = box8141_15_gram11_right := by decide +kernel

private def box8141_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram11_left.bind (run row8141Orientation.signs 4 0x1073709190419031))).map Grid.toRows)
private def box8141_15_gram12_run0 : Option (Grid 12) := box8141_15_gram12_run0Rows.map Grid.ofRows
private theorem box8141_15_gram12_run0_eq : (box8141_15_gram11_left.bind (run row8141Orientation.signs 4 0x1073709190419031)) = box8141_15_gram12_run0 := by decide +kernel

private theorem box8141_15_gram12_run : box8141_15_gram11_left.bind (run row8141Orientation.signs 4 0x1073709190419031) = box8141_15_gram12_run0 :=
  box8141_15_gram12_run0_eq

def box8141_15_gram12 : Tree 12 := .close 4 0x1073709190419031
private theorem box8141_15_gram12_checked : box8141_15_gram12.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram12_run (by decide +kernel)

private def box8141_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram11_right.bind (run row8141Orientation.signs 32 0x96b76194b17376b1b37096b7b17376b1b071b32151b9b197b276b194b471b496b17396b776b996b776b996b7b37076b996b776b996b776b996b7b097904172403240214076b9b09896b7b062806276b143716071407176b9b198b197967474918091))).map Grid.toRows)
private def box8141_15_gram13_run0 : Option (Grid 12) := box8141_15_gram13_run0Rows.map Grid.ofRows
private theorem box8141_15_gram13_run0_eq : (box8141_15_gram11_right.bind (run row8141Orientation.signs 32 0x96b76194b17376b1b37096b7b17376b1b071b32151b9b197b276b194b471b496b17396b776b996b776b996b7b37076b996b776b996b776b996b7b097904172403240214076b9b09896b7b062806276b143716071407176b9b198b197967474918091)) = box8141_15_gram13_run0 := by decide +kernel

private def box8141_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram13_run0.bind (run row8141Orientation.signs 17 0x96b76194b17376b1b37096b7b17376b1b071b32151b9b197b276b194b471b496b173))).map Grid.toRows)
private def box8141_15_gram13_run32 : Option (Grid 12) := box8141_15_gram13_run32Rows.map Grid.ofRows
private theorem box8141_15_gram13_run32_eq : (box8141_15_gram13_run0.bind (run row8141Orientation.signs 17 0x96b76194b17376b1b37096b7b17376b1b071b32151b9b197b276b194b471b496b173)) = box8141_15_gram13_run32 := by decide +kernel

private theorem box8141_15_gram13_run : box8141_15_gram11_right.bind (run row8141Orientation.signs 49 0x96b76194b17376b1b37096b7b17376b1b071b32151b9b197b276b194b471b496b17396b776b996b776b996b7b37076b996b776b996b776b996b7b097904172403240214076b9b09896b7b062806276b143716071407176b9b198b197967474918091) = box8141_15_gram13_run32 :=
  run_from_eq row8141Orientation.signs 32 17 0x96b76194b17376b1b37096b7b17376b1b071b32151b9b197b276b194b471b496b17396b776b996b776b996b7b37076b996b776b996b776b996b7b097904172403240214076b9b09896b7b062806276b143716071407176b9b198b197967474918091 box8141_15_gram13_run0_eq (box8141_15_gram13_run32_eq)

private def box8141_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram13_run32 0 0 1 7 (63042770370329) false).map Grid.toRows)
private def box8141_15_gram13_left : Option (Grid 12) := box8141_15_gram13_leftRows.map Grid.ofRows
private theorem box8141_15_gram13_left_eq : splitChild? row8141Orientation.signs box8141_15_gram13_run32 0 0 1 7 (63042770370329) false = box8141_15_gram13_left := by decide +kernel

private def box8141_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_15_gram13_run32 0 0 1 7 (63042770370329) true).map Grid.toRows)
private def box8141_15_gram13_right : Option (Grid 12) := box8141_15_gram13_rightRows.map Grid.ofRows
private theorem box8141_15_gram13_right_eq : splitChild? row8141Orientation.signs box8141_15_gram13_run32 0 0 1 7 (63042770370329) true = box8141_15_gram13_right := by decide +kernel

private def box8141_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram13_left.bind (run row8141Orientation.signs 32 0x219592632163967163715190324076b95198509896b763b7b397907680766194617498648764816450629671937143716071407176b996b793b76174769174919671b37190717031))).map Grid.toRows)
private def box8141_15_gram14_run0 : Option (Grid 12) := box8141_15_gram14_run0Rows.map Grid.ofRows
private theorem box8141_15_gram14_run0_eq : (box8141_15_gram13_left.bind (run row8141Orientation.signs 32 0x219592632163967163715190324076b95198509896b763b7b397907680766194617498648764816450629671937143716071407176b996b793b76174769174919671b37190717031)) = box8141_15_gram14_run0 := by decide +kernel

private def box8141_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram14_run0.bind (run row8141Orientation.signs 4 0x2195926321639671))).map Grid.toRows)
private def box8141_15_gram14_run32 : Option (Grid 12) := box8141_15_gram14_run32Rows.map Grid.ofRows
private theorem box8141_15_gram14_run32_eq : (box8141_15_gram14_run0.bind (run row8141Orientation.signs 4 0x2195926321639671)) = box8141_15_gram14_run32 := by decide +kernel

private theorem box8141_15_gram14_run : box8141_15_gram13_left.bind (run row8141Orientation.signs 36 0x219592632163967163715190324076b95198509896b763b7b397907680766194617498648764816450629671937143716071407176b996b793b76174769174919671b37190717031) = box8141_15_gram14_run32 :=
  run_from_eq row8141Orientation.signs 32 4 0x219592632163967163715190324076b95198509896b763b7b397907680766194617498648764816450629671937143716071407176b996b793b76174769174919671b37190717031 box8141_15_gram14_run0_eq (box8141_15_gram14_run32_eq)

def box8141_15_gram14 : Tree 12 := .close 36 0x219592632163967163715190324076b95198509896b763b7b397907680766194617498648764816450629671937143716071407176b996b793b76174769174919671b37190717031
private theorem box8141_15_gram14_checked : box8141_15_gram14.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box8141_15_gram14_run (by decide +kernel)

private def box8141_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram13_right.bind (run row8141Orientation.signs 32 0x64a8a671a17076b996b7a187a052a2b19671a071217087b976b9a1b8509896b772b6b276a1b5b2a5a2856194a184617498648164a0438062506276b19671807160717240a498519896b7a387827661946174607498648764836476b19671637143714071724087b9a9b896b763b7b1976194967461749864b173a07396b176b17491907140717031))).map Grid.toRows)
private def box8141_15_gram15_run0 : Option (Grid 12) := box8141_15_gram15_run0Rows.map Grid.ofRows
private theorem box8141_15_gram15_run0_eq : (box8141_15_gram13_right.bind (run row8141Orientation.signs 32 0x64a8a671a17076b996b7a187a052a2b19671a071217087b976b9a1b8509896b772b6b276a1b5b2a5a2856194a184617498648164a0438062506276b19671807160717240a498519896b7a387827661946174607498648764836476b19671637143714071724087b9a9b896b763b7b1976194967461749864b173a07396b176b17491907140717031)) = box8141_15_gram15_run0 := by decide +kernel

private def box8141_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram15_run0.bind (run row8141Orientation.signs 32 0x64a8a671a17076b996b7a187a052a2b19671a071217087b976b9a1b8509896b772b6b276a1b5b2a5a2856194a184617498648164a0438062506276b19671807160717240a4985198))).map Grid.toRows)
private def box8141_15_gram15_run32 : Option (Grid 12) := box8141_15_gram15_run32Rows.map Grid.ofRows
private theorem box8141_15_gram15_run32_eq : (box8141_15_gram15_run0.bind (run row8141Orientation.signs 32 0x64a8a671a17076b996b7a187a052a2b19671a071217087b976b9a1b8509896b772b6b276a1b5b2a5a2856194a184617498648164a0438062506276b19671807160717240a4985198)) = box8141_15_gram15_run32 := by decide +kernel

private def box8141_15_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_15_gram15_run32.bind (run row8141Orientation.signs 4 0x64a8a671a17076b9))).map Grid.toRows)
private def box8141_15_gram15_run64 : Option (Grid 12) := box8141_15_gram15_run64Rows.map Grid.ofRows
private theorem box8141_15_gram15_run64_eq : (box8141_15_gram15_run32.bind (run row8141Orientation.signs 4 0x64a8a671a17076b9)) = box8141_15_gram15_run64 := by decide +kernel

private theorem box8141_15_gram15_run : box8141_15_gram13_right.bind (run row8141Orientation.signs 68 0x64a8a671a17076b996b7a187a052a2b19671a071217087b976b9a1b8509896b772b6b276a1b5b2a5a2856194a184617498648164a0438062506276b19671807160717240a498519896b7a387827661946174607498648764836476b19671637143714071724087b9a9b896b763b7b1976194967461749864b173a07396b176b17491907140717031) = box8141_15_gram15_run64 :=
  run_from_eq row8141Orientation.signs 32 36 0x64a8a671a17076b996b7a187a052a2b19671a071217087b976b9a1b8509896b772b6b276a1b5b2a5a2856194a184617498648164a0438062506276b19671807160717240a498519896b7a387827661946174607498648764836476b19671637143714071724087b9a9b896b763b7b1976194967461749864b173a07396b176b17491907140717031 box8141_15_gram15_run0_eq (run_from_eq row8141Orientation.signs 32 4 0x64a8a671a17076b996b7a187a052a2b19671a071217087b976b9a1b8509896b772b6b276a1b5b2a5a2856194a184617498648164a0438062506276b19671807160717240a4985198 box8141_15_gram15_run32_eq (box8141_15_gram15_run64_eq))

def box8141_15_gram15 : Tree 12 := .close 68 0x64a8a671a17076b996b7a187a052a2b19671a071217087b976b9a1b8509896b772b6b276a1b5b2a5a2856194a184617498648164a0438062506276b19671807160717240a498519896b7a387827661946174607498648764836476b19671637143714071724087b9a9b896b763b7b1976194967461749864b173a07396b176b17491907140717031
private theorem box8141_15_gram15_checked : box8141_15_gram15.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box8141_15_gram15_run (by decide +kernel)

def box8141_15_gram13 : Tree 12 := .split 49 0x96b76194b17376b1b37096b7b17376b1b071b32151b9b197b276b194b471b496b17396b776b996b776b996b7b37076b996b776b996b776b996b7b097904172403240214076b9b09896b7b062806276b143716071407176b9b198b197967474918091 1 7 (63042770370329) box8141_15_gram14 box8141_15_gram15
private theorem box8141_15_gram13_checked : box8141_15_gram13.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box8141_15_gram13_run box8141_15_gram13_left_eq box8141_15_gram13_right_eq box8141_15_gram14_checked box8141_15_gram15_checked

def box8141_15_gram11 : Tree 12 := .split 7 0x82b6b27690417240907340717031 1 9 (115631168782545) box8141_15_gram12 box8141_15_gram13
theorem box8141_15_gram11_checked : box8141_15_gram11.checkToFrom row8141Orientation.signs (fun _ => false) box8141_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box8141_15_gram11_run box8141_15_gram11_left_eq box8141_15_gram11_right_eq box8141_15_gram12_checked box8141_15_gram13_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
