module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box10.Bounds

/-! # Gram checks for row 5674 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_10_gram74_run : box5674_10_gram73_left.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram73_left :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram73_left

private def box5674_10_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram73_left 0 0 3 9 (-168393114622709) false).map Grid.toRows)
private def box5674_10_gram74_left : Option (Grid 12) := box5674_10_gram74_leftRows.map Grid.ofRows
private theorem box5674_10_gram74_left_eq : splitChild? row5674Orientation.signs box5674_10_gram73_left 0 0 3 9 (-168393114622709) false = box5674_10_gram74_left := by decide +kernel

private def box5674_10_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram73_left 0 0 3 9 (-168393114622709) true).map Grid.toRows)
private def box5674_10_gram74_right : Option (Grid 12) := box5674_10_gram74_rightRows.map Grid.ofRows
private theorem box5674_10_gram74_right_eq : splitChild? row5674Orientation.signs box5674_10_gram73_left 0 0 3 9 (-168393114622709) true = box5674_10_gram74_right := by decide +kernel

private def box5674_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram74_left.bind (run row5674Orientation.signs 6 0x429090764031769343919031))).map Grid.toRows)
private def box5674_10_gram75_run0 : Option (Grid 12) := box5674_10_gram75_run0Rows.map Grid.ofRows
private theorem box5674_10_gram75_run0_eq : (box5674_10_gram74_left.bind (run row5674Orientation.signs 6 0x429090764031769343919031)) = box5674_10_gram75_run0 := by decide +kernel

private theorem box5674_10_gram75_run : box5674_10_gram74_left.bind (run row5674Orientation.signs 6 0x429090764031769343919031) = box5674_10_gram75_run0 :=
  box5674_10_gram75_run0_eq

private def box5674_10_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram75_run0 0 0 7 9 (-93197953583197) false).map Grid.toRows)
private def box5674_10_gram75_left : Option (Grid 12) := box5674_10_gram75_leftRows.map Grid.ofRows
private theorem box5674_10_gram75_left_eq : splitChild? row5674Orientation.signs box5674_10_gram75_run0 0 0 7 9 (-93197953583197) false = box5674_10_gram75_left := by decide +kernel

private def box5674_10_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram75_run0 0 0 7 9 (-93197953583197) true).map Grid.toRows)
private def box5674_10_gram75_right : Option (Grid 12) := box5674_10_gram75_rightRows.map Grid.ofRows
private theorem box5674_10_gram75_right_eq : splitChild? row5674Orientation.signs box5674_10_gram75_run0 0 0 7 9 (-93197953583197) true = box5674_10_gram75_right := by decide +kernel

private def box5674_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram75_left.bind (run row5674Orientation.signs 8 0x423040934031a0634391a697a3979173))).map Grid.toRows)
private def box5674_10_gram76_run0 : Option (Grid 12) := box5674_10_gram76_run0Rows.map Grid.ofRows
private theorem box5674_10_gram76_run0_eq : (box5674_10_gram75_left.bind (run row5674Orientation.signs 8 0x423040934031a0634391a697a3979173)) = box5674_10_gram76_run0 := by decide +kernel

private theorem box5674_10_gram76_run : box5674_10_gram75_left.bind (run row5674Orientation.signs 8 0x423040934031a0634391a697a3979173) = box5674_10_gram76_run0 :=
  box5674_10_gram76_run0_eq

private def box5674_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram76_run0 0 0 3 9 (-188122396368742) false).map Grid.toRows)
private def box5674_10_gram76_left : Option (Grid 12) := box5674_10_gram76_leftRows.map Grid.ofRows
private theorem box5674_10_gram76_left_eq : splitChild? row5674Orientation.signs box5674_10_gram76_run0 0 0 3 9 (-188122396368742) false = box5674_10_gram76_left := by decide +kernel

private def box5674_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram76_run0 0 0 3 9 (-188122396368742) true).map Grid.toRows)
private def box5674_10_gram76_right : Option (Grid 12) := box5674_10_gram76_rightRows.map Grid.ofRows
private theorem box5674_10_gram76_right_eq : splitChild? row5674Orientation.signs box5674_10_gram76_run0 0 0 3 9 (-188122396368742) true = box5674_10_gram76_right := by decide +kernel

private def box5674_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram76_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_10_gram77_run0 : Option (Grid 12) := box5674_10_gram77_run0Rows.map Grid.ofRows
private theorem box5674_10_gram77_run0_eq : (box5674_10_gram76_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_10_gram77_run0 := by decide +kernel

private theorem box5674_10_gram77_run : box5674_10_gram76_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_10_gram77_run0 :=
  box5674_10_gram77_run0_eq

def box5674_10_gram77 : Tree 12 := .close 1 0x9031
private theorem box5674_10_gram77_checked : box5674_10_gram77.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram76_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram77_run (by decide +kernel)

private def box5674_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram76_right.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b43283418041403142303210609742b6b243814390438043b43243919261326121906430a697a09760977693649342934093917390639043))).map Grid.toRows)
private def box5674_10_gram78_run0 : Option (Grid 12) := box5674_10_gram78_run0Rows.map Grid.ofRows
private theorem box5674_10_gram78_run0_eq : (box5674_10_gram76_right.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b43283418041403142303210609742b6b243814390438043b43243919261326121906430a697a09760977693649342934093917390639043)) = box5674_10_gram78_run0 := by decide +kernel

private def box5674_10_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram78_run0.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b43283418041403142303210609742b6b243814390438043b43243919261326121906430a697a097))).map Grid.toRows)
private def box5674_10_gram78_run8 : Option (Grid 12) := box5674_10_gram78_run8Rows.map Grid.ofRows
private theorem box5674_10_gram78_run8_eq : (box5674_10_gram78_run0.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b43283418041403142303210609742b6b243814390438043b43243919261326121906430a697a097)) = box5674_10_gram78_run8 := by decide +kernel

private def box5674_10_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram78_run8.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b43283418041403142303210609742b6b243814390438043))).map Grid.toRows)
private def box5674_10_gram78_run16 : Option (Grid 12) := box5674_10_gram78_run16Rows.map Grid.ofRows
private theorem box5674_10_gram78_run16_eq : (box5674_10_gram78_run8.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b43283418041403142303210609742b6b243814390438043)) = box5674_10_gram78_run16 := by decide +kernel

private def box5674_10_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram78_run16.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b432834180414031))).map Grid.toRows)
private def box5674_10_gram78_run24 : Option (Grid 12) := box5674_10_gram78_run24Rows.map Grid.ofRows
private theorem box5674_10_gram78_run24_eq : (box5674_10_gram78_run16.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b432834180414031)) = box5674_10_gram78_run24 := by decide +kernel

private def box5674_10_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram78_run24.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b184))).map Grid.toRows)
private def box5674_10_gram78_run32 : Option (Grid 12) := box5674_10_gram78_run32Rows.map Grid.ofRows
private theorem box5674_10_gram78_run32_eq : (box5674_10_gram78_run24.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b184)) = box5674_10_gram78_run32 := by decide +kernel

private def box5674_10_gram78_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram78_run32.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b4308194b043b062))).map Grid.toRows)
private def box5674_10_gram78_run40 : Option (Grid 12) := box5674_10_gram78_run40Rows.map Grid.ofRows
private theorem box5674_10_gram78_run40_eq : (box5674_10_gram78_run32.bind (run row5674Orientation.signs 8 0x632121306120321021b6b184b4308194b043b062)) = box5674_10_gram78_run40 := by decide +kernel

private def box5674_10_gram78_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram78_run40.bind (run row5674Orientation.signs 2 0x63212130))).map Grid.toRows)
private def box5674_10_gram78_run48 : Option (Grid 12) := box5674_10_gram78_run48Rows.map Grid.ofRows
private theorem box5674_10_gram78_run48_eq : (box5674_10_gram78_run40.bind (run row5674Orientation.signs 2 0x63212130)) = box5674_10_gram78_run48 := by decide +kernel

private theorem box5674_10_gram78_run : box5674_10_gram76_right.bind (run row5674Orientation.signs 50 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b43283418041403142303210609742b6b243814390438043b43243919261326121906430a697a09760977693649342934093917390639043) = box5674_10_gram78_run48 :=
  run_from_eq row5674Orientation.signs 8 42 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b43283418041403142303210609742b6b243814390438043b43243919261326121906430a697a09760977693649342934093917390639043 box5674_10_gram78_run0_eq (run_from_eq row5674Orientation.signs 8 34 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b43283418041403142303210609742b6b243814390438043b43243919261326121906430a697a097 box5674_10_gram78_run8_eq (run_from_eq row5674Orientation.signs 8 26 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b43283418041403142303210609742b6b243814390438043 box5674_10_gram78_run16_eq (run_from_eq row5674Orientation.signs 8 18 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b432834180414031 box5674_10_gram78_run24_eq (run_from_eq row5674Orientation.signs 8 10 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b184 box5674_10_gram78_run32_eq (run_from_eq row5674Orientation.signs 8 2 0x632121306120321021b6b184b4308194b043b062 box5674_10_gram78_run40_eq (box5674_10_gram78_run48_eq))))))

def box5674_10_gram78 : Tree 12 := .close 50 0x632121306120321021b6b184b4308194b043b062b29121909870b4306097b0a6b396b18481439043b062b932b43283418041403142303210609742b6b243814390438043b43243919261326121906430a697a09760977693649342934093917390639043
private theorem box5674_10_gram78_checked : box5674_10_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram76_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram78_run (by decide +kernel)

def box5674_10_gram76 : Tree 12 := .split 8 0x423040934031a0634391a697a3979173 3 9 (-188122396368742) box5674_10_gram77 box5674_10_gram78
private theorem box5674_10_gram76_checked : box5674_10_gram76.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram75_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram76_run box5674_10_gram76_left_eq box5674_10_gram76_right_eq box5674_10_gram77_checked box5674_10_gram78_checked

private def box5674_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram75_right.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a09192613261403121904230931042103210907676934093a1739163439132612190913061309310a397609790767693749371939073))).map Grid.toRows)
private def box5674_10_gram79_run0 : Option (Grid 12) := box5674_10_gram79_run0Rows.map Grid.ofRows
private theorem box5674_10_gram79_run0_eq : (box5674_10_gram75_right.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a09192613261403121904230931042103210907676934093a1739163439132612190913061309310a397609790767693749371939073)) = box5674_10_gram79_run0 := by decide +kernel

private def box5674_10_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram79_run0.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a09192613261403121904230931042103210907676934093a173916343913261219091306130))).map Grid.toRows)
private def box5674_10_gram79_run8 : Option (Grid 12) := box5674_10_gram79_run8Rows.map Grid.ofRows
private theorem box5674_10_gram79_run8_eq : (box5674_10_gram79_run0.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a09192613261403121904230931042103210907676934093a173916343913261219091306130)) = box5674_10_gram79_run8 := by decide +kernel

private def box5674_10_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram79_run8.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a0919261326140312190423093104210321090767693))).map Grid.toRows)
private def box5674_10_gram79_run16 : Option (Grid 12) := box5674_10_gram79_run16Rows.map Grid.ofRows
private theorem box5674_10_gram79_run16_eq : (box5674_10_gram79_run8.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a0919261326140312190423093104210321090767693)) = box5674_10_gram79_run16 := by decide +kernel

private def box5674_10_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram79_run16.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a09192613261))).map Grid.toRows)
private def box5674_10_gram79_run24 : Option (Grid 12) := box5674_10_gram79_run24Rows.map Grid.ofRows
private theorem box5674_10_gram79_run24_eq : (box5674_10_gram79_run16.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a09192613261)) = box5674_10_gram79_run24 := by decide +kernel

private def box5674_10_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram79_run24.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097))).map Grid.toRows)
private def box5674_10_gram79_run32 : Option (Grid 12) := box5674_10_gram79_run32Rows.map Grid.ofRows
private theorem box5674_10_gram79_run32_eq : (box5674_10_gram79_run24.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097)) = box5674_10_gram79_run32 := by decide +kernel

private def box5674_10_gram79_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram79_run32.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163))).map Grid.toRows)
private def box5674_10_gram79_run40 : Option (Grid 12) := box5674_10_gram79_run40Rows.map Grid.ofRows
private theorem box5674_10_gram79_run40_eq : (box5674_10_gram79_run32.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163)) = box5674_10_gram79_run40 := by decide +kernel

private def box5674_10_gram79_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram79_run40.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076))).map Grid.toRows)
private def box5674_10_gram79_run48 : Option (Grid 12) := box5674_10_gram79_run48Rows.map Grid.ofRows
private theorem box5674_10_gram79_run48_eq : (box5674_10_gram79_run40.bind (run row5674Orientation.signs 8 0x21b6b18481747193b2902190b430613074b86097b7969076)) = box5674_10_gram79_run48 := by decide +kernel

private def box5674_10_gram79_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram79_run48.bind (run row5674Orientation.signs 4 0x21b6b18481747193))).map Grid.toRows)
private def box5674_10_gram79_run56 : Option (Grid 12) := box5674_10_gram79_run56Rows.map Grid.ofRows
private theorem box5674_10_gram79_run56_eq : (box5674_10_gram79_run48.bind (run row5674Orientation.signs 4 0x21b6b18481747193)) = box5674_10_gram79_run56 := by decide +kernel

private theorem box5674_10_gram79_run : box5674_10_gram75_right.bind (run row5674Orientation.signs 60 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a09192613261403121904230931042103210907676934093a1739163439132612190913061309310a397609790767693749371939073) = box5674_10_gram79_run56 :=
  run_from_eq row5674Orientation.signs 8 52 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a09192613261403121904230931042103210907676934093a1739163439132612190913061309310a397609790767693749371939073 box5674_10_gram79_run0_eq (run_from_eq row5674Orientation.signs 8 44 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a09192613261403121904230931042103210907676934093a173916343913261219091306130 box5674_10_gram79_run8_eq (run_from_eq row5674Orientation.signs 8 36 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a0919261326140312190423093104210321090767693 box5674_10_gram79_run16_eq (run_from_eq row5674Orientation.signs 8 28 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a09192613261 box5674_10_gram79_run24_eq (run_from_eq row5674Orientation.signs 8 20 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097 box5674_10_gram79_run32_eq (run_from_eq row5674Orientation.signs 8 12 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163 box5674_10_gram79_run40_eq (run_from_eq row5674Orientation.signs 8 4 0x21b6b18481747193b2902190b430613074b86097b7969076 box5674_10_gram79_run48_eq (box5674_10_gram79_run56_eq)))))))

def box5674_10_gram79 : Tree 12 := .close 60 0x21b6b18481747193b2902190b430613074b86097b7969076b943b043b06243914031b430b0a69163b243b0624230613042103210a697a097609776934093b2434391a09192613261403121904230931042103210907676934093a1739163439132612190913061309310a397609790767693749371939073
private theorem box5674_10_gram79_checked : box5674_10_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram75_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram79_run (by decide +kernel)

def box5674_10_gram75 : Tree 12 := .split 6 0x429090764031769343919031 7 9 (-93197953583197) box5674_10_gram76 box5674_10_gram79
private theorem box5674_10_gram75_checked : box5674_10_gram75.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram74_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram75_run box5674_10_gram75_left_eq box5674_10_gram75_right_eq box5674_10_gram76_checked box5674_10_gram79_checked

private def box5674_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram74_right.bind (run row5674Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5674_10_gram80_run0 : Option (Grid 12) := box5674_10_gram80_run0Rows.map Grid.ofRows
private theorem box5674_10_gram80_run0_eq : (box5674_10_gram74_right.bind (run row5674Orientation.signs 1 0x9063)) = box5674_10_gram80_run0 := by decide +kernel

private theorem box5674_10_gram80_run : box5674_10_gram74_right.bind (run row5674Orientation.signs 1 0x9063) = box5674_10_gram80_run0 :=
  box5674_10_gram80_run0_eq

private def box5674_10_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram80_run0 0 0 7 9 (-93197953583197) false).map Grid.toRows)
private def box5674_10_gram80_left : Option (Grid 12) := box5674_10_gram80_leftRows.map Grid.ofRows
private theorem box5674_10_gram80_left_eq : splitChild? row5674Orientation.signs box5674_10_gram80_run0 0 0 7 9 (-93197953583197) false = box5674_10_gram80_left := by decide +kernel

private def box5674_10_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram80_run0 0 0 7 9 (-93197953583197) true).map Grid.toRows)
private def box5674_10_gram80_right : Option (Grid 12) := box5674_10_gram80_rightRows.map Grid.ofRows
private theorem box5674_10_gram80_right_eq : splitChild? row5674Orientation.signs box5674_10_gram80_run0 0 0 7 9 (-93197953583197) true = box5674_10_gram80_right := by decide +kernel

private def box5674_10_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram80_left.bind (run row5674Orientation.signs 1 0xa397))).map Grid.toRows)
private def box5674_10_gram81_run0 : Option (Grid 12) := box5674_10_gram81_run0Rows.map Grid.ofRows
private theorem box5674_10_gram81_run0_eq : (box5674_10_gram80_left.bind (run row5674Orientation.signs 1 0xa397)) = box5674_10_gram81_run0 := by decide +kernel

private theorem box5674_10_gram81_run : box5674_10_gram80_left.bind (run row5674Orientation.signs 1 0xa397) = box5674_10_gram81_run0 :=
  box5674_10_gram81_run0_eq

private def box5674_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram81_run0 0 0 1 9 (45260457447350) false).map Grid.toRows)
private def box5674_10_gram81_left : Option (Grid 12) := box5674_10_gram81_leftRows.map Grid.ofRows
private theorem box5674_10_gram81_left_eq : splitChild? row5674Orientation.signs box5674_10_gram81_run0 0 0 1 9 (45260457447350) false = box5674_10_gram81_left := by decide +kernel

private def box5674_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram81_run0 0 0 1 9 (45260457447350) true).map Grid.toRows)
private def box5674_10_gram81_right : Option (Grid 12) := box5674_10_gram81_rightRows.map Grid.ofRows
private theorem box5674_10_gram81_right_eq : splitChild? row5674Orientation.signs box5674_10_gram81_run0 0 0 1 9 (45260457447350) true = box5674_10_gram81_right := by decide +kernel

private def box5674_10_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram81_left.bind (run row5674Orientation.signs 8 0x321080412190a295819495a2a291926121909870a295a1739261804140318043439140917190))).map Grid.toRows)
private def box5674_10_gram82_run0 : Option (Grid 12) := box5674_10_gram82_run0Rows.map Grid.ofRows
private theorem box5674_10_gram82_run0_eq : (box5674_10_gram81_left.bind (run row5674Orientation.signs 8 0x321080412190a295819495a2a291926121909870a295a1739261804140318043439140917190)) = box5674_10_gram82_run0 := by decide +kernel

private def box5674_10_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram82_run0.bind (run row5674Orientation.signs 8 0x321080412190a295819495a2a291926121909870a295))).map Grid.toRows)
private def box5674_10_gram82_run8 : Option (Grid 12) := box5674_10_gram82_run8Rows.map Grid.ofRows
private theorem box5674_10_gram82_run8_eq : (box5674_10_gram82_run0.bind (run row5674Orientation.signs 8 0x321080412190a295819495a2a291926121909870a295)) = box5674_10_gram82_run8 := by decide +kernel

private def box5674_10_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram82_run8.bind (run row5674Orientation.signs 3 0x321080412190))).map Grid.toRows)
private def box5674_10_gram82_run16 : Option (Grid 12) := box5674_10_gram82_run16Rows.map Grid.ofRows
private theorem box5674_10_gram82_run16_eq : (box5674_10_gram82_run8.bind (run row5674Orientation.signs 3 0x321080412190)) = box5674_10_gram82_run16 := by decide +kernel

private theorem box5674_10_gram82_run : box5674_10_gram81_left.bind (run row5674Orientation.signs 19 0x321080412190a295819495a2a291926121909870a295a1739261804140318043439140917190) = box5674_10_gram82_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x321080412190a295819495a2a291926121909870a295a1739261804140318043439140917190 box5674_10_gram82_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x321080412190a295819495a2a291926121909870a295 box5674_10_gram82_run8_eq (box5674_10_gram82_run16_eq))

private def box5674_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram82_run16 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5674_10_gram82_left : Option (Grid 12) := box5674_10_gram82_leftRows.map Grid.ofRows
private theorem box5674_10_gram82_left_eq : splitChild? row5674Orientation.signs box5674_10_gram82_run16 0 0 3 9 (-148663832876677) false = box5674_10_gram82_left := by decide +kernel

private def box5674_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram82_run16 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5674_10_gram82_right : Option (Grid 12) := box5674_10_gram82_rightRows.map Grid.ofRows
private theorem box5674_10_gram82_right_eq : splitChild? row5674Orientation.signs box5674_10_gram82_run16 0 0 3 9 (-148663832876677) true = box5674_10_gram82_right := by decide +kernel

private def box5674_10_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram82_left.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a291326180413210b796b396a2958194a173804395a26592b932a29140919261403121909870a3977693b2939073906380434391))).map Grid.toRows)
private def box5674_10_gram83_run0 : Option (Grid 12) := box5674_10_gram83_run0Rows.map Grid.ofRows
private theorem box5674_10_gram83_run0_eq : (box5674_10_gram82_left.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a291326180413210b796b396a2958194a173804395a26592b932a29140919261403121909870a3977693b2939073906380434391)) = box5674_10_gram83_run0 := by decide +kernel

private def box5674_10_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram83_run0.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a291326180413210b796b396a2958194a173804395a26592b932a2914091926140312190))).map Grid.toRows)
private def box5674_10_gram83_run8 : Option (Grid 12) := box5674_10_gram83_run8Rows.map Grid.ofRows
private theorem box5674_10_gram83_run8_eq : (box5674_10_gram83_run0.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a291326180413210b796b396a2958194a173804395a26592b932a2914091926140312190)) = box5674_10_gram83_run8 := by decide +kernel

private def box5674_10_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram83_run8.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a291326180413210b796b396a2958194a1738043))).map Grid.toRows)
private def box5674_10_gram83_run16 : Option (Grid 12) := box5674_10_gram83_run16Rows.map Grid.ofRows
private theorem box5674_10_gram83_run16_eq : (box5674_10_gram83_run8.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a291326180413210b796b396a2958194a1738043)) = box5674_10_gram83_run16 := by decide +kernel

private def box5674_10_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram83_run16.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a2913261))).map Grid.toRows)
private def box5674_10_gram83_run24 : Option (Grid 12) := box5674_10_gram83_run24Rows.map Grid.ofRows
private theorem box5674_10_gram83_run24_eq : (box5674_10_gram83_run16.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a2913261)) = box5674_10_gram83_run24 := by decide +kernel

private def box5674_10_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram83_run24.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293))).map Grid.toRows)
private def box5674_10_gram83_run32 : Option (Grid 12) := box5674_10_gram83_run32Rows.map Grid.ofRows
private theorem box5674_10_gram83_run32_eq : (box5674_10_gram83_run24.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293)) = box5674_10_gram83_run32 := by decide +kernel

private def box5674_10_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram83_run32.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184))).map Grid.toRows)
private def box5674_10_gram83_run40 : Option (Grid 12) := box5674_10_gram83_run40Rows.map Grid.ofRows
private theorem box5674_10_gram83_run40_eq : (box5674_10_gram83_run32.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184)) = box5674_10_gram83_run40 := by decide +kernel

private def box5674_10_gram83_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram83_run40.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130))).map Grid.toRows)
private def box5674_10_gram83_run48 : Option (Grid 12) := box5674_10_gram83_run48Rows.map Grid.ofRows
private theorem box5674_10_gram83_run48_eq : (box5674_10_gram83_run40.bind (run row5674Orientation.signs 8 0x62b1b26121906130b18490636072b162b4326032b291429142302130)) = box5674_10_gram83_run48 := by decide +kernel

private def box5674_10_gram83_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram83_run48.bind (run row5674Orientation.signs 6 0x62b1b26121906130b1849063))).map Grid.toRows)
private def box5674_10_gram83_run56 : Option (Grid 12) := box5674_10_gram83_run56Rows.map Grid.ofRows
private theorem box5674_10_gram83_run56_eq : (box5674_10_gram83_run48.bind (run row5674Orientation.signs 6 0x62b1b26121906130b1849063)) = box5674_10_gram83_run56 := by decide +kernel

private theorem box5674_10_gram83_run : box5674_10_gram82_left.bind (run row5674Orientation.signs 62 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a291326180413210b796b396a2958194a173804395a26592b932a29140919261403121909870a3977693b2939073906380434391) = box5674_10_gram83_run56 :=
  run_from_eq row5674Orientation.signs 8 54 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a291326180413210b796b396a2958194a173804395a26592b932a29140919261403121909870a3977693b2939073906380434391 box5674_10_gram83_run0_eq (run_from_eq row5674Orientation.signs 8 46 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a291326180413210b796b396a2958194a173804395a26592b932a2914091926140312190 box5674_10_gram83_run8_eq (run_from_eq row5674Orientation.signs 8 38 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a291326180413210b796b396a2958194a1738043 box5674_10_gram83_run16_eq (run_from_eq row5674Orientation.signs 8 30 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a2913261 box5674_10_gram83_run24_eq (run_from_eq row5674Orientation.signs 8 22 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293 box5674_10_gram83_run32_eq (run_from_eq row5674Orientation.signs 8 14 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184 box5674_10_gram83_run40_eq (run_from_eq row5674Orientation.signs 8 6 0x62b1b26121906130b18490636072b162b4326032b291429142302130 box5674_10_gram83_run48_eq (box5674_10_gram83_run56_eq)))))))

def box5674_10_gram83 : Tree 12 := .close 62 0x62b1b26121906130b18490636072b162b4326032b291429142302130321032a7a297b39672a5a2958194b184a29142919261759021909870b4307293b07395a2b0625062b9326032a291326180413210b796b396a2958194a173804395a26592b932a29140919261403121909870a3977693b2939073906380434391
private theorem box5674_10_gram83_checked : box5674_10_gram83.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram82_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram83_run (by decide +kernel)

private def box5674_10_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram82_right.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b1847193906395a25062b932b4326032a29142913291409192619031403142907190987021304310b3963296b2939173b93240919031))).map Grid.toRows)
private def box5674_10_gram84_run0 : Option (Grid 12) := box5674_10_gram84_run0Rows.map Grid.ofRows
private theorem box5674_10_gram84_run0_eq : (box5674_10_gram82_right.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b1847193906395a25062b932b4326032a29142913291409192619031403142907190987021304310b3963296b2939173b93240919031)) = box5674_10_gram84_run0 := by decide +kernel

private def box5674_10_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram84_run0.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b1847193906395a25062b932b4326032a2914291329140919261903140314290719098702130))).map Grid.toRows)
private def box5674_10_gram84_run8 : Option (Grid 12) := box5674_10_gram84_run8Rows.map Grid.ofRows
private theorem box5674_10_gram84_run8_eq : (box5674_10_gram84_run0.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b1847193906395a25062b932b4326032a2914291329140919261903140314290719098702130)) = box5674_10_gram84_run8 := by decide +kernel

private def box5674_10_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram84_run8.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b1847193906395a25062b932b4326032a29142913291))).map Grid.toRows)
private def box5674_10_gram84_run16 : Option (Grid 12) := box5674_10_gram84_run16Rows.map Grid.ofRows
private theorem box5674_10_gram84_run16_eq : (box5674_10_gram84_run8.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b1847193906395a25062b932b4326032a29142913291)) = box5674_10_gram84_run16 := by decide +kernel

private def box5674_10_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram84_run16.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b18471939063))).map Grid.toRows)
private def box5674_10_gram84_run24 : Option (Grid 12) := box5674_10_gram84_run24Rows.map Grid.ofRows
private theorem box5674_10_gram84_run24_eq : (box5674_10_gram84_run16.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b18471939063)) = box5674_10_gram84_run24 := by decide +kernel

private def box5674_10_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram84_run24.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a291429132919261759042302130))).map Grid.toRows)
private def box5674_10_gram84_run32 : Option (Grid 12) := box5674_10_gram84_run32Rows.map Grid.ofRows
private theorem box5674_10_gram84_run32_eq : (box5674_10_gram84_run24.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a291429132919261759042302130)) = box5674_10_gram84_run32 := by decide +kernel

private def box5674_10_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram84_run32.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432))).map Grid.toRows)
private def box5674_10_gram84_run40 : Option (Grid 12) := box5674_10_gram84_run40Rows.map Grid.ofRows
private theorem box5674_10_gram84_run40_eq : (box5674_10_gram84_run32.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432)) = box5674_10_gram84_run40 := by decide +kernel

private def box5674_10_gram84_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram84_run40.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b396))).map Grid.toRows)
private def box5674_10_gram84_run48 : Option (Grid 12) := box5674_10_gram84_run48Rows.map Grid.ofRows
private theorem box5674_10_gram84_run48_eq : (box5674_10_gram84_run40.bind (run row5674Orientation.signs 8 0x973292b132b1b961b23121303210b396)) = box5674_10_gram84_run48 := by decide +kernel

private theorem box5674_10_gram84_run : box5674_10_gram82_right.bind (run row5674Orientation.signs 56 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b1847193906395a25062b932b4326032a29142913291409192619031403142907190987021304310b3963296b2939173b93240919031) = box5674_10_gram84_run48 :=
  run_from_eq row5674Orientation.signs 8 48 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b1847193906395a25062b932b4326032a29142913291409192619031403142907190987021304310b3963296b2939173b93240919031 box5674_10_gram84_run0_eq (run_from_eq row5674Orientation.signs 8 40 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b1847193906395a25062b932b4326032a2914291329140919261903140314290719098702130 box5674_10_gram84_run8_eq (run_from_eq row5674Orientation.signs 8 32 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b1847193906395a25062b932b4326032a29142913291 box5674_10_gram84_run16_eq (run_from_eq row5674Orientation.signs 8 24 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b18471939063 box5674_10_gram84_run24_eq (run_from_eq row5674Orientation.signs 8 16 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a291429132919261759042302130 box5674_10_gram84_run32_eq (run_from_eq row5674Orientation.signs 8 8 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432 box5674_10_gram84_run40_eq (box5674_10_gram84_run48_eq))))))

def box5674_10_gram84 : Tree 12 := .close 56 0x973292b132b1b961b23121303210b39672a5a295b184729395a2b162b932b432b291a29142913291926175904230213043103210a197b3968194b1847193906395a25062b932b4326032a29142913291409192619031403142907190987021304310b3963296b2939173b93240919031
private theorem box5674_10_gram84_checked : box5674_10_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram82_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram84_run (by decide +kernel)

def box5674_10_gram82 : Tree 12 := .split 19 0x321080412190a295819495a2a291926121909870a295a1739261804140318043439140917190 3 9 (-148663832876677) box5674_10_gram83 box5674_10_gram84
private theorem box5674_10_gram82_checked : box5674_10_gram82.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram81_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram82_run box5674_10_gram82_left_eq box5674_10_gram82_right_eq box5674_10_gram83_checked box5674_10_gram84_checked

private theorem box5674_10_gram85_run : box5674_10_gram81_right.bind (run row5674Orientation.signs 0 0x0) = box5674_10_gram81_right :=
  run_from_zero row5674Orientation.signs 0 box5674_10_gram81_right

private def box5674_10_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram81_right 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5674_10_gram85_left : Option (Grid 12) := box5674_10_gram85_leftRows.map Grid.ofRows
private theorem box5674_10_gram85_left_eq : splitChild? row5674Orientation.signs box5674_10_gram81_right 0 0 3 9 (-148663832876677) false = box5674_10_gram85_left := by decide +kernel

private def box5674_10_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram81_right 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5674_10_gram85_right : Option (Grid 12) := box5674_10_gram85_rightRows.map Grid.ofRows
private theorem box5674_10_gram85_right_eq : splitChild? row5674Orientation.signs box5674_10_gram81_right 0 0 3 9 (-148663832876677) true = box5674_10_gram85_right := by decide +kernel

private def box5674_10_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram85_left.bind (run row5674Orientation.signs 8 0xb073b243b062b796b396a2958194b243b932429098703210a163a063b2438043429140913261804142902190a697b3967693b293a19391739063b932439140919031))).map Grid.toRows)
private def box5674_10_gram86_run0 : Option (Grid 12) := box5674_10_gram86_run0Rows.map Grid.ofRows
private theorem box5674_10_gram86_run0_eq : (box5674_10_gram85_left.bind (run row5674Orientation.signs 8 0xb073b243b062b796b396a2958194b243b932429098703210a163a063b2438043429140913261804142902190a697b3967693b293a19391739063b932439140919031)) = box5674_10_gram86_run0 := by decide +kernel

private def box5674_10_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram86_run0.bind (run row5674Orientation.signs 8 0xb073b243b062b796b396a2958194b243b932429098703210a163a063b2438043429140913261804142902190a697b3967693))).map Grid.toRows)
private def box5674_10_gram86_run8 : Option (Grid 12) := box5674_10_gram86_run8Rows.map Grid.ofRows
private theorem box5674_10_gram86_run8_eq : (box5674_10_gram86_run0.bind (run row5674Orientation.signs 8 0xb073b243b062b796b396a2958194b243b932429098703210a163a063b2438043429140913261804142902190a697b3967693)) = box5674_10_gram86_run8 := by decide +kernel

private def box5674_10_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram86_run8.bind (run row5674Orientation.signs 8 0xb073b243b062b796b396a2958194b243b932429098703210a163a063b24380434291))).map Grid.toRows)
private def box5674_10_gram86_run16 : Option (Grid 12) := box5674_10_gram86_run16Rows.map Grid.ofRows
private theorem box5674_10_gram86_run16_eq : (box5674_10_gram86_run8.bind (run row5674Orientation.signs 8 0xb073b243b062b796b396a2958194b243b932429098703210a163a063b24380434291)) = box5674_10_gram86_run16 := by decide +kernel

private def box5674_10_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram86_run16.bind (run row5674Orientation.signs 8 0xb073b243b062b796b396a2958194b243b932))).map Grid.toRows)
private def box5674_10_gram86_run24 : Option (Grid 12) := box5674_10_gram86_run24Rows.map Grid.ofRows
private theorem box5674_10_gram86_run24_eq : (box5674_10_gram86_run16.bind (run row5674Orientation.signs 8 0xb073b243b062b796b396a2958194b243b932)) = box5674_10_gram86_run24 := by decide +kernel

private def box5674_10_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram86_run24.bind (run row5674Orientation.signs 1 0xb073))).map Grid.toRows)
private def box5674_10_gram86_run32 : Option (Grid 12) := box5674_10_gram86_run32Rows.map Grid.ofRows
private theorem box5674_10_gram86_run32_eq : (box5674_10_gram86_run24.bind (run row5674Orientation.signs 1 0xb073)) = box5674_10_gram86_run32 := by decide +kernel

private theorem box5674_10_gram86_run : box5674_10_gram85_left.bind (run row5674Orientation.signs 33 0xb073b243b062b796b396a2958194b243b932429098703210a163a063b2438043429140913261804142902190a697b3967693b293a19391739063b932439140919031) = box5674_10_gram86_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0xb073b243b062b796b396a2958194b243b932429098703210a163a063b2438043429140913261804142902190a697b3967693b293a19391739063b932439140919031 box5674_10_gram86_run0_eq (run_from_eq row5674Orientation.signs 8 17 0xb073b243b062b796b396a2958194b243b932429098703210a163a063b2438043429140913261804142902190a697b3967693 box5674_10_gram86_run8_eq (run_from_eq row5674Orientation.signs 8 9 0xb073b243b062b796b396a2958194b243b932429098703210a163a063b24380434291 box5674_10_gram86_run16_eq (run_from_eq row5674Orientation.signs 8 1 0xb073b243b062b796b396a2958194b243b932 box5674_10_gram86_run24_eq (box5674_10_gram86_run32_eq))))

private def box5674_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram86_run32 0 0 7 9 (-104663326036355) false).map Grid.toRows)
private def box5674_10_gram86_left : Option (Grid 12) := box5674_10_gram86_leftRows.map Grid.ofRows
private theorem box5674_10_gram86_left_eq : splitChild? row5674Orientation.signs box5674_10_gram86_run32 0 0 7 9 (-104663326036355) false = box5674_10_gram86_left := by decide +kernel

private def box5674_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram86_run32 0 0 7 9 (-104663326036355) true).map Grid.toRows)
private def box5674_10_gram86_right : Option (Grid 12) := box5674_10_gram86_rightRows.map Grid.ofRows
private theorem box5674_10_gram86_right_eq : splitChild? row5674Orientation.signs box5674_10_gram86_run32 0 0 7 9 (-104663326036355) true = box5674_10_gram86_right := by decide +kernel

private def box5674_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram86_left.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295b184a193a1737163a06395a2b062b9324391b291a291409190312190a697a397a09760978194b184769391739870b430))).map Grid.toRows)
private def box5674_10_gram87_run0 : Option (Grid 12) := box5674_10_gram87_run0Rows.map Grid.ofRows
private theorem box5674_10_gram87_run0_eq : (box5674_10_gram86_left.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295b184a193a1737163a06395a2b062b9324391b291a291409190312190a697a397a09760978194b184769391739870b430)) = box5674_10_gram87_run0 := by decide +kernel

private def box5674_10_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram87_run0.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295b184a193a1737163a06395a2b062b9324391b291a291409190312190a697a397))).map Grid.toRows)
private def box5674_10_gram87_run8 : Option (Grid 12) := box5674_10_gram87_run8Rows.map Grid.ofRows
private theorem box5674_10_gram87_run8_eq : (box5674_10_gram87_run0.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295b184a193a1737163a06395a2b062b9324391b291a291409190312190a697a397)) = box5674_10_gram87_run8 := by decide +kernel

private def box5674_10_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram87_run8.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295b184a193a1737163a06395a2b062b932))).map Grid.toRows)
private def box5674_10_gram87_run16 : Option (Grid 12) := box5674_10_gram87_run16Rows.map Grid.ofRows
private theorem box5674_10_gram87_run16_eq : (box5674_10_gram87_run8.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295b184a193a1737163a06395a2b062b932)) = box5674_10_gram87_run16 := by decide +kernel

private def box5674_10_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram87_run16.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295))).map Grid.toRows)
private def box5674_10_gram87_run24 : Option (Grid 12) := box5674_10_gram87_run24Rows.map Grid.ofRows
private theorem box5674_10_gram87_run24_eq : (box5674_10_gram87_run16.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295)) = box5674_10_gram87_run24 := by decide +kernel

private def box5674_10_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram87_run24.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291))).map Grid.toRows)
private def box5674_10_gram87_run32 : Option (Grid 12) := box5674_10_gram87_run32Rows.map Grid.ofRows
private theorem box5674_10_gram87_run32_eq : (box5674_10_gram87_run24.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291)) = box5674_10_gram87_run32 := by decide +kernel

private def box5674_10_gram87_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram87_run32.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184))).map Grid.toRows)
private def box5674_10_gram87_run40 : Option (Grid 12) := box5674_10_gram87_run40Rows.map Grid.ofRows
private theorem box5674_10_gram87_run40_eq : (box5674_10_gram87_run32.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184)) = box5674_10_gram87_run40 := by decide +kernel

private def box5674_10_gram87_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram87_run40.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932))).map Grid.toRows)
private def box5674_10_gram87_run48 : Option (Grid 12) := box5674_10_gram87_run48Rows.map Grid.ofRows
private theorem box5674_10_gram87_run48_eq : (box5674_10_gram87_run40.bind (run row5674Orientation.signs 8 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932)) = box5674_10_gram87_run48 := by decide +kernel

private def box5674_10_gram87_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram87_run48.bind (run row5674Orientation.signs 7 0x713232b1b230b13021303297b396))).map Grid.toRows)
private def box5674_10_gram87_run56 : Option (Grid 12) := box5674_10_gram87_run56Rows.map Grid.ofRows
private theorem box5674_10_gram87_run56_eq : (box5674_10_gram87_run48.bind (run row5674Orientation.signs 7 0x713232b1b230b13021303297b396)) = box5674_10_gram87_run56 := by decide +kernel

private theorem box5674_10_gram87_run : box5674_10_gram86_left.bind (run row5674Orientation.signs 63 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295b184a193a1737163a06395a2b062b9324391b291a291409190312190a697a397a09760978194b184769391739870b430) = box5674_10_gram87_run56 :=
  run_from_eq row5674Orientation.signs 8 55 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295b184a193a1737163a06395a2b062b9324391b291a291409190312190a697a397a09760978194b184769391739870b430 box5674_10_gram87_run0_eq (run_from_eq row5674Orientation.signs 8 47 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295b184a193a1737163a06395a2b062b9324391b291a291409190312190a697a397 box5674_10_gram87_run8_eq (run_from_eq row5674Orientation.signs 8 39 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295b184a193a1737163a06395a2b062b932 box5674_10_gram87_run16_eq (run_from_eq row5674Orientation.signs 8 31 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295 box5674_10_gram87_run24_eq (run_from_eq row5674Orientation.signs 8 23 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291 box5674_10_gram87_run32_eq (run_from_eq row5674Orientation.signs 8 15 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184 box5674_10_gram87_run40_eq (run_from_eq row5674Orientation.signs 8 7 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932 box5674_10_gram87_run48_eq (box5674_10_gram87_run56_eq)))))))

def box5674_10_gram87 : Tree 12 := .close 63 0x713232b1b230b13021303297b396927672a5a295b18481747293b043b932b0317590b430321074b8b796b396b184b24395a250a2b162b062b932b291a291429142902190b4303210b0a6b396a295b184a193a1737163a06395a2b062b9324391b291a291409190312190a697a397a09760978194b184769391739870b430
private theorem box5674_10_gram87_checked : box5674_10_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram86_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram87_run (by decide +kernel)

private def box5674_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram86_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210b0a6b396b18481747163b0624391b291409132612190b43074b8a697a0976097b796b184769391739073b062b932b430))).map Grid.toRows)
private def box5674_10_gram88_run0 : Option (Grid 12) := box5674_10_gram88_run0Rows.map Grid.ofRows
private theorem box5674_10_gram88_run0_eq : (box5674_10_gram86_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210b0a6b396b18481747163b0624391b291409132612190b43074b8a697a0976097b796b184769391739073b062b932b430)) = box5674_10_gram88_run0 := by decide +kernel

private def box5674_10_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram88_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210b0a6b396b18481747163b0624391b291409132612190b43074b8a697a0976097))).map Grid.toRows)
private def box5674_10_gram88_run8 : Option (Grid 12) := box5674_10_gram88_run8Rows.map Grid.ofRows
private theorem box5674_10_gram88_run8_eq : (box5674_10_gram88_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210b0a6b396b18481747163b0624391b291409132612190b43074b8a697a0976097)) = box5674_10_gram88_run8 := by decide +kernel

private def box5674_10_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram88_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210b0a6b396b18481747163b0624391b291))).map Grid.toRows)
private def box5674_10_gram88_run16 : Option (Grid 12) := box5674_10_gram88_run16Rows.map Grid.ofRows
private theorem box5674_10_gram88_run16_eq : (box5674_10_gram88_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210b0a6b396b18481747163b0624391b291)) = box5674_10_gram88_run16 := by decide +kernel

private def box5674_10_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram88_run16.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210))).map Grid.toRows)
private def box5674_10_gram88_run24 : Option (Grid 12) := box5674_10_gram88_run24Rows.map Grid.ofRows
private theorem box5674_10_gram88_run24_eq : (box5674_10_gram88_run16.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210)) = box5674_10_gram88_run24 := by decide +kernel

private def box5674_10_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram88_run24.bind (run row5674Orientation.signs 5 0x321021b6b1848174b430))).map Grid.toRows)
private def box5674_10_gram88_run32 : Option (Grid 12) := box5674_10_gram88_run32Rows.map Grid.ofRows
private theorem box5674_10_gram88_run32_eq : (box5674_10_gram88_run24.bind (run row5674Orientation.signs 5 0x321021b6b1848174b430)) = box5674_10_gram88_run32 := by decide +kernel

private theorem box5674_10_gram88_run : box5674_10_gram86_right.bind (run row5674Orientation.signs 37 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210b0a6b396b18481747163b0624391b291409132612190b43074b8a697a0976097b796b184769391739073b062b932b430) = box5674_10_gram88_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210b0a6b396b18481747163b0624391b291409132612190b43074b8a697a0976097b796b184769391739073b062b932b430 box5674_10_gram88_run0_eq (run_from_eq row5674Orientation.signs 8 21 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210b0a6b396b18481747163b0624391b291409132612190b43074b8a697a0976097 box5674_10_gram88_run8_eq (run_from_eq row5674Orientation.signs 8 13 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210b0a6b396b18481747163b0624391b291 box5674_10_gram88_run16_eq (run_from_eq row5674Orientation.signs 8 5 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210 box5674_10_gram88_run24_eq (box5674_10_gram88_run32_eq))))

def box5674_10_gram88 : Tree 12 := .close 37 0x321021b6b1848174b43074b8b796b396b062b932b291b4303210b0a6b396b18481747163b0624391b291409132612190b43074b8a697a0976097b796b184769391739073b062b932b430
private theorem box5674_10_gram88_checked : box5674_10_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram86_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram88_run (by decide +kernel)

def box5674_10_gram86 : Tree 12 := .split 33 0xb073b243b062b796b396a2958194b243b932429098703210a163a063b2438043429140913261804142902190a697b3967693b293a19391739063b932439140919031 7 9 (-104663326036355) box5674_10_gram87 box5674_10_gram88
private theorem box5674_10_gram86_checked : box5674_10_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram85_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram86_run box5674_10_gram86_left_eq box5674_10_gram86_right_eq box5674_10_gram87_checked box5674_10_gram88_checked

private def box5674_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram85_right.bind (run row5674Orientation.signs 8 0xb9323210b396a2957293906395a25062b932603221303210a295b293a29395a221303210a2952130a3973296a293))).map Grid.toRows)
private def box5674_10_gram89_run0 : Option (Grid 12) := box5674_10_gram89_run0Rows.map Grid.ofRows
private theorem box5674_10_gram89_run0_eq : (box5674_10_gram85_right.bind (run row5674Orientation.signs 8 0xb9323210b396a2957293906395a25062b932603221303210a295b293a29395a221303210a2952130a3973296a293)) = box5674_10_gram89_run0 := by decide +kernel

private def box5674_10_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram89_run0.bind (run row5674Orientation.signs 8 0xb9323210b396a2957293906395a25062b932603221303210a295b293a293))).map Grid.toRows)
private def box5674_10_gram89_run8 : Option (Grid 12) := box5674_10_gram89_run8Rows.map Grid.ofRows
private theorem box5674_10_gram89_run8_eq : (box5674_10_gram89_run0.bind (run row5674Orientation.signs 8 0xb9323210b396a2957293906395a25062b932603221303210a295b293a293)) = box5674_10_gram89_run8 := by decide +kernel

private def box5674_10_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram89_run8.bind (run row5674Orientation.signs 7 0xb9323210b396a2957293906395a2))).map Grid.toRows)
private def box5674_10_gram89_run16 : Option (Grid 12) := box5674_10_gram89_run16Rows.map Grid.ofRows
private theorem box5674_10_gram89_run16_eq : (box5674_10_gram89_run8.bind (run row5674Orientation.signs 7 0xb9323210b396a2957293906395a2)) = box5674_10_gram89_run16 := by decide +kernel

private theorem box5674_10_gram89_run : box5674_10_gram85_right.bind (run row5674Orientation.signs 23 0xb9323210b396a2957293906395a25062b932603221303210a295b293a29395a221303210a2952130a3973296a293) = box5674_10_gram89_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0xb9323210b396a2957293906395a25062b932603221303210a295b293a29395a221303210a2952130a3973296a293 box5674_10_gram89_run0_eq (run_from_eq row5674Orientation.signs 8 7 0xb9323210b396a2957293906395a25062b932603221303210a295b293a293 box5674_10_gram89_run8_eq (box5674_10_gram89_run16_eq))

private def box5674_10_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram89_run16 0 0 7 9 (-104663326036355) false).map Grid.toRows)
private def box5674_10_gram89_left : Option (Grid 12) := box5674_10_gram89_leftRows.map Grid.ofRows
private theorem box5674_10_gram89_left_eq : splitChild? row5674Orientation.signs box5674_10_gram89_run16 0 0 7 9 (-104663326036355) false = box5674_10_gram89_left := by decide +kernel

private def box5674_10_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram89_run16 0 0 7 9 (-104663326036355) true).map Grid.toRows)
private def box5674_10_gram89_right : Option (Grid 12) := box5674_10_gram89_rightRows.map Grid.ofRows
private theorem box5674_10_gram89_right_eq : splitChild? row5674Orientation.signs box5674_10_gram89_run16 0 0 7 9 (-104663326036355) true = box5674_10_gram89_right := by decide +kernel

private def box5674_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram89_left.bind (run row5674Orientation.signs 8 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130a297329772a5a295a2b3b2a3ba9395a2b9327590a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a063a697a3977693))).map Grid.toRows)
private def box5674_10_gram90_run0 : Option (Grid 12) := box5674_10_gram90_run0Rows.map Grid.ofRows
private theorem box5674_10_gram90_run0_eq : (box5674_10_gram89_left.bind (run row5674Orientation.signs 8 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130a297329772a5a295a2b3b2a3ba9395a2b9327590a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a063a697a3977693)) = box5674_10_gram90_run0 := by decide +kernel

private def box5674_10_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram90_run0.bind (run row5674Orientation.signs 8 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130a297329772a5a295a2b3b2a3ba9395a2b9327590a295a2b3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_10_gram90_run8 : Option (Grid 12) := box5674_10_gram90_run8Rows.map Grid.ofRows
private theorem box5674_10_gram90_run8_eq : (box5674_10_gram90_run0.bind (run row5674Orientation.signs 8 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130a297329772a5a295a2b3b2a3ba9395a2b9327590a295a2b3b2a3ba9395a2b932)) = box5674_10_gram90_run8 := by decide +kernel

private def box5674_10_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram90_run8.bind (run row5674Orientation.signs 8 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130a297329772a5a295a2b3b2a3ba9395a2))).map Grid.toRows)
private def box5674_10_gram90_run16 : Option (Grid 12) := box5674_10_gram90_run16Rows.map Grid.ofRows
private theorem box5674_10_gram90_run16_eq : (box5674_10_gram90_run8.bind (run row5674Orientation.signs 8 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130a297329772a5a295a2b3b2a3ba9395a2)) = box5674_10_gram90_run16 := by decide +kernel

private def box5674_10_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram90_run16.bind (run row5674Orientation.signs 8 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130))).map Grid.toRows)
private def box5674_10_gram90_run24 : Option (Grid 12) := box5674_10_gram90_run24Rows.map Grid.ofRows
private theorem box5674_10_gram90_run24_eq : (box5674_10_gram90_run16.bind (run row5674Orientation.signs 8 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130)) = box5674_10_gram90_run24 := by decide +kernel

private def box5674_10_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram90_run24.bind (run row5674Orientation.signs 8 0x97323210329772a5759021303210a297329772a5))).map Grid.toRows)
private def box5674_10_gram90_run32 : Option (Grid 12) := box5674_10_gram90_run32Rows.map Grid.ofRows
private theorem box5674_10_gram90_run32_eq : (box5674_10_gram90_run24.bind (run row5674Orientation.signs 8 0x97323210329772a5759021303210a297329772a5)) = box5674_10_gram90_run32 := by decide +kernel

private def box5674_10_gram90_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram90_run32.bind (run row5674Orientation.signs 2 0x97323210))).map Grid.toRows)
private def box5674_10_gram90_run40 : Option (Grid 12) := box5674_10_gram90_run40Rows.map Grid.ofRows
private theorem box5674_10_gram90_run40_eq : (box5674_10_gram90_run32.bind (run row5674Orientation.signs 2 0x97323210)) = box5674_10_gram90_run40 := by decide +kernel

private theorem box5674_10_gram90_run : box5674_10_gram89_left.bind (run row5674Orientation.signs 42 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130a297329772a5a295a2b3b2a3ba9395a2b9327590a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a063a697a3977693) = box5674_10_gram90_run40 :=
  run_from_eq row5674Orientation.signs 8 34 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130a297329772a5a295a2b3b2a3ba9395a2b9327590a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a063a697a3977693 box5674_10_gram90_run0_eq (run_from_eq row5674Orientation.signs 8 26 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130a297329772a5a295a2b3b2a3ba9395a2b9327590a295a2b3b2a3ba9395a2b932 box5674_10_gram90_run8_eq (run_from_eq row5674Orientation.signs 8 18 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130a297329772a5a295a2b3b2a3ba9395a2 box5674_10_gram90_run16_eq (run_from_eq row5674Orientation.signs 8 10 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130 box5674_10_gram90_run24_eq (run_from_eq row5674Orientation.signs 8 2 0x97323210329772a5759021303210a297329772a5 box5674_10_gram90_run32_eq (box5674_10_gram90_run40_eq)))))

def box5674_10_gram90 : Tree 12 := .close 42 0x97323210329772a5759021303210a297329772a5a2957293906395a250a2603275902130a297329772a5a295a2b3b2a3ba9395a2b9327590a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a063a697a3977693
private theorem box5674_10_gram90_checked : box5674_10_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram89_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram90_run (by decide +kernel)

private def box5674_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram89_right.bind (run row5674Orientation.signs 8 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297329772a5a295b2a3ba9395a27590a29772a595a27590a29772a595a27590a29595a2a293a063a697a397769372939073))).map Grid.toRows)
private def box5674_10_gram91_run0 : Option (Grid 12) := box5674_10_gram91_run0Rows.map Grid.ofRows
private theorem box5674_10_gram91_run0_eq : (box5674_10_gram89_right.bind (run row5674Orientation.signs 8 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297329772a5a295b2a3ba9395a27590a29772a595a27590a29772a595a27590a29595a2a293a063a697a397769372939073)) = box5674_10_gram91_run0 := by decide +kernel

private def box5674_10_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram91_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297329772a5a295b2a3ba9395a27590a29772a595a27590a29772a595a27590a295))).map Grid.toRows)
private def box5674_10_gram91_run8 : Option (Grid 12) := box5674_10_gram91_run8Rows.map Grid.ofRows
private theorem box5674_10_gram91_run8_eq : (box5674_10_gram91_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297329772a5a295b2a3ba9395a27590a29772a595a27590a29772a595a27590a295)) = box5674_10_gram91_run8 := by decide +kernel

private def box5674_10_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram91_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297329772a5a295b2a3ba9395a27590a297))).map Grid.toRows)
private def box5674_10_gram91_run16 : Option (Grid 12) := box5674_10_gram91_run16Rows.map Grid.ofRows
private theorem box5674_10_gram91_run16_eq : (box5674_10_gram91_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297329772a5a295b2a3ba9395a27590a297)) = box5674_10_gram91_run16 := by decide +kernel

private def box5674_10_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram91_run16.bind (run row5674Orientation.signs 8 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297))).map Grid.toRows)
private def box5674_10_gram91_run24 : Option (Grid 12) := box5674_10_gram91_run24Rows.map Grid.ofRows
private theorem box5674_10_gram91_run24_eq : (box5674_10_gram91_run16.bind (run row5674Orientation.signs 8 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297)) = box5674_10_gram91_run24 := by decide +kernel

private def box5674_10_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram91_run24.bind (run row5674Orientation.signs 8 0x72a5a29595b37293b93275905320321053a7a29732975097))).map Grid.toRows)
private def box5674_10_gram91_run32 : Option (Grid 12) := box5674_10_gram91_run32Rows.map Grid.ofRows
private theorem box5674_10_gram91_run32_eq : (box5674_10_gram91_run24.bind (run row5674Orientation.signs 8 0x72a5a29595b37293b93275905320321053a7a29732975097)) = box5674_10_gram91_run32 := by decide +kernel

private def box5674_10_gram91_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram91_run32.bind (run row5674Orientation.signs 4 0x72a5a29595b37293))).map Grid.toRows)
private def box5674_10_gram91_run40 : Option (Grid 12) := box5674_10_gram91_run40Rows.map Grid.ofRows
private theorem box5674_10_gram91_run40_eq : (box5674_10_gram91_run32.bind (run row5674Orientation.signs 4 0x72a5a29595b37293)) = box5674_10_gram91_run40 := by decide +kernel

private theorem box5674_10_gram91_run : box5674_10_gram89_right.bind (run row5674Orientation.signs 44 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297329772a5a295b2a3ba9395a27590a29772a595a27590a29772a595a27590a29595a2a293a063a697a397769372939073) = box5674_10_gram91_run40 :=
  run_from_eq row5674Orientation.signs 8 36 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297329772a5a295b2a3ba9395a27590a29772a595a27590a29772a595a27590a29595a2a293a063a697a397769372939073 box5674_10_gram91_run0_eq (run_from_eq row5674Orientation.signs 8 28 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297329772a5a295b2a3ba9395a27590a29772a595a27590a29772a595a27590a295 box5674_10_gram91_run8_eq (run_from_eq row5674Orientation.signs 8 20 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297329772a5a295b2a3ba9395a27590a297 box5674_10_gram91_run16_eq (run_from_eq row5674Orientation.signs 8 12 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297 box5674_10_gram91_run24_eq (run_from_eq row5674Orientation.signs 8 4 0x72a5a29595b37293b93275905320321053a7a29732975097 box5674_10_gram91_run32_eq (box5674_10_gram91_run40_eq)))))

def box5674_10_gram91 : Tree 12 := .close 44 0x72a5a29595b37293b93275905320321053a7a29732975097b39672a595a250a2b93275902130a297329772a5a295b2a3ba9395a27590a29772a595a27590a29772a595a27590a29595a2a293a063a697a397769372939073
private theorem box5674_10_gram91_checked : box5674_10_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram89_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram91_run (by decide +kernel)

def box5674_10_gram89 : Tree 12 := .split 23 0xb9323210b396a2957293906395a25062b932603221303210a295b293a29395a221303210a2952130a3973296a293 7 9 (-104663326036355) box5674_10_gram90 box5674_10_gram91
private theorem box5674_10_gram89_checked : box5674_10_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram85_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram89_run box5674_10_gram89_left_eq box5674_10_gram89_right_eq box5674_10_gram90_checked box5674_10_gram91_checked

def box5674_10_gram85 : Tree 12 := .split 0 0x0 3 9 (-148663832876677) box5674_10_gram86 box5674_10_gram89
private theorem box5674_10_gram85_checked : box5674_10_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram81_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram85_run box5674_10_gram85_left_eq box5674_10_gram85_right_eq box5674_10_gram86_checked box5674_10_gram89_checked

def box5674_10_gram81 : Tree 12 := .split 1 0xa397 1 9 (45260457447350) box5674_10_gram82 box5674_10_gram85
private theorem box5674_10_gram81_checked : box5674_10_gram81.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram80_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram81_run box5674_10_gram81_left_eq box5674_10_gram81_right_eq box5674_10_gram82_checked box5674_10_gram85_checked

private def box5674_10_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram80_right.bind (run row5674Orientation.signs 3 0xa39776939073))).map Grid.toRows)
private def box5674_10_gram92_run0 : Option (Grid 12) := box5674_10_gram92_run0Rows.map Grid.ofRows
private theorem box5674_10_gram92_run0_eq : (box5674_10_gram80_right.bind (run row5674Orientation.signs 3 0xa39776939073)) = box5674_10_gram92_run0 := by decide +kernel

private theorem box5674_10_gram92_run : box5674_10_gram80_right.bind (run row5674Orientation.signs 3 0xa39776939073) = box5674_10_gram92_run0 :=
  box5674_10_gram92_run0_eq

private def box5674_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram92_run0 0 0 1 9 (45260457447350) false).map Grid.toRows)
private def box5674_10_gram92_left : Option (Grid 12) := box5674_10_gram92_leftRows.map Grid.ofRows
private theorem box5674_10_gram92_left_eq : splitChild? row5674Orientation.signs box5674_10_gram92_run0 0 0 1 9 (45260457447350) false = box5674_10_gram92_left := by decide +kernel

private def box5674_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram92_run0 0 0 1 9 (45260457447350) true).map Grid.toRows)
private def box5674_10_gram92_right : Option (Grid 12) := box5674_10_gram92_rightRows.map Grid.ofRows
private theorem box5674_10_gram92_right_eq : splitChild? row5674Orientation.signs box5674_10_gram92_run0 0 0 1 9 (45260457447350) true = box5674_10_gram92_right := by decide +kernel

private def box5674_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram92_left.bind (run row5674Orientation.signs 8 0x95a2a29595a2659250626032a29192613210a1977196a295a17371902190))).map Grid.toRows)
private def box5674_10_gram93_run0 : Option (Grid 12) := box5674_10_gram93_run0Rows.map Grid.ofRows
private theorem box5674_10_gram93_run0_eq : (box5674_10_gram92_left.bind (run row5674Orientation.signs 8 0x95a2a29595a2659250626032a29192613210a1977196a295a17371902190)) = box5674_10_gram93_run0 := by decide +kernel

private def box5674_10_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram93_run0.bind (run row5674Orientation.signs 7 0x95a2a29595a2659250626032a291))).map Grid.toRows)
private def box5674_10_gram93_run8 : Option (Grid 12) := box5674_10_gram93_run8Rows.map Grid.ofRows
private theorem box5674_10_gram93_run8_eq : (box5674_10_gram93_run0.bind (run row5674Orientation.signs 7 0x95a2a29595a2659250626032a291)) = box5674_10_gram93_run8 := by decide +kernel

private theorem box5674_10_gram93_run : box5674_10_gram92_left.bind (run row5674Orientation.signs 15 0x95a2a29595a2659250626032a29192613210a1977196a295a17371902190) = box5674_10_gram93_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x95a2a29595a2659250626032a29192613210a1977196a295a17371902190 box5674_10_gram93_run0_eq (box5674_10_gram93_run8_eq)

private def box5674_10_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram93_run8 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5674_10_gram93_left : Option (Grid 12) := box5674_10_gram93_leftRows.map Grid.ofRows
private theorem box5674_10_gram93_left_eq : splitChild? row5674Orientation.signs box5674_10_gram93_run8 0 0 3 9 (-148663832876677) false = box5674_10_gram93_left := by decide +kernel

private def box5674_10_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram93_run8 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5674_10_gram93_right : Option (Grid 12) := box5674_10_gram93_rightRows.map Grid.ofRows
private theorem box5674_10_gram93_right_eq : splitChild? row5674Orientation.signs box5674_10_gram93_run8 0 0 3 9 (-148663832876677) true = box5674_10_gram93_right := by decide +kernel

private def box5674_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram93_left.bind (run row5674Orientation.signs 8 0x972072a5759095a25062a29192612190609390739063))).map Grid.toRows)
private def box5674_10_gram94_run0 : Option (Grid 12) := box5674_10_gram94_run0Rows.map Grid.ofRows
private theorem box5674_10_gram94_run0_eq : (box5674_10_gram93_left.bind (run row5674Orientation.signs 8 0x972072a5759095a25062a29192612190609390739063)) = box5674_10_gram94_run0 := by decide +kernel

private def box5674_10_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram94_run0.bind (run row5674Orientation.signs 3 0x972072a57590))).map Grid.toRows)
private def box5674_10_gram94_run8 : Option (Grid 12) := box5674_10_gram94_run8Rows.map Grid.ofRows
private theorem box5674_10_gram94_run8_eq : (box5674_10_gram94_run0.bind (run row5674Orientation.signs 3 0x972072a57590)) = box5674_10_gram94_run8 := by decide +kernel

private theorem box5674_10_gram94_run : box5674_10_gram93_left.bind (run row5674Orientation.signs 11 0x972072a5759095a25062a29192612190609390739063) = box5674_10_gram94_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x972072a5759095a25062a29192612190609390739063 box5674_10_gram94_run0_eq (box5674_10_gram94_run8_eq)

def box5674_10_gram94 : Tree 12 := .close 11 0x972072a5759095a25062a29192612190609390739063
private theorem box5674_10_gram94_checked : box5674_10_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram93_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram94_run (by decide +kernel)

private def box5674_10_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram93_right.bind (run row5674Orientation.signs 8 0x32103297219772a5a295a291729192617590219091739031))).map Grid.toRows)
private def box5674_10_gram95_run0 : Option (Grid 12) := box5674_10_gram95_run0Rows.map Grid.ofRows
private theorem box5674_10_gram95_run0_eq : (box5674_10_gram93_right.bind (run row5674Orientation.signs 8 0x32103297219772a5a295a291729192617590219091739031)) = box5674_10_gram95_run0 := by decide +kernel

private def box5674_10_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram95_run0.bind (run row5674Orientation.signs 4 0x32103297219772a5))).map Grid.toRows)
private def box5674_10_gram95_run8 : Option (Grid 12) := box5674_10_gram95_run8Rows.map Grid.ofRows
private theorem box5674_10_gram95_run8_eq : (box5674_10_gram95_run0.bind (run row5674Orientation.signs 4 0x32103297219772a5)) = box5674_10_gram95_run8 := by decide +kernel

private theorem box5674_10_gram95_run : box5674_10_gram93_right.bind (run row5674Orientation.signs 12 0x32103297219772a5a295a291729192617590219091739031) = box5674_10_gram95_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x32103297219772a5a295a291729192617590219091739031 box5674_10_gram95_run0_eq (box5674_10_gram95_run8_eq)

def box5674_10_gram95 : Tree 12 := .close 12 0x32103297219772a5a295a291729192617590219091739031
private theorem box5674_10_gram95_checked : box5674_10_gram95.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram93_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram95_run (by decide +kernel)

def box5674_10_gram93 : Tree 12 := .split 15 0x95a2a29595a2659250626032a29192613210a1977196a295a17371902190 3 9 (-148663832876677) box5674_10_gram94 box5674_10_gram95
private theorem box5674_10_gram93_checked : box5674_10_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram92_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram93_run box5674_10_gram93_left_eq box5674_10_gram93_right_eq box5674_10_gram94_checked box5674_10_gram95_checked

private def box5674_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram92_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_10_gram96_run0 : Option (Grid 12) := box5674_10_gram96_run0Rows.map Grid.ofRows
private theorem box5674_10_gram96_run0_eq : (box5674_10_gram92_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_10_gram96_run0 := by decide +kernel

private theorem box5674_10_gram96_run : box5674_10_gram92_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_10_gram96_run0 :=
  box5674_10_gram96_run0_eq

private def box5674_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram96_run0 0 0 3 9 (-148663832876677) false).map Grid.toRows)
private def box5674_10_gram96_left : Option (Grid 12) := box5674_10_gram96_leftRows.map Grid.ofRows
private theorem box5674_10_gram96_left_eq : splitChild? row5674Orientation.signs box5674_10_gram96_run0 0 0 3 9 (-148663832876677) false = box5674_10_gram96_left := by decide +kernel

private def box5674_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_10_gram96_run0 0 0 3 9 (-148663832876677) true).map Grid.toRows)
private def box5674_10_gram96_right : Option (Grid 12) := box5674_10_gram96_rightRows.map Grid.ofRows
private theorem box5674_10_gram96_right_eq : splitChild? row5674Orientation.signs box5674_10_gram96_run0 0 0 3 9 (-148663832876677) true = box5674_10_gram96_right := by decide +kernel

private def box5674_10_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram96_left.bind (run row5674Orientation.signs 8 0x312021b6b1848174b243b43074b8b796b396b062b93242914290b4303210b0737163b243b06242914091326142902190b796b3967693b29390739063b932439140919031))).map Grid.toRows)
private def box5674_10_gram97_run0 : Option (Grid 12) := box5674_10_gram97_run0Rows.map Grid.ofRows
private theorem box5674_10_gram97_run0_eq : (box5674_10_gram96_left.bind (run row5674Orientation.signs 8 0x312021b6b1848174b243b43074b8b796b396b062b93242914290b4303210b0737163b243b06242914091326142902190b796b3967693b29390739063b932439140919031)) = box5674_10_gram97_run0 := by decide +kernel

private def box5674_10_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram97_run0.bind (run row5674Orientation.signs 8 0x312021b6b1848174b243b43074b8b796b396b062b93242914290b4303210b0737163b243b06242914091326142902190b796b396))).map Grid.toRows)
private def box5674_10_gram97_run8 : Option (Grid 12) := box5674_10_gram97_run8Rows.map Grid.ofRows
private theorem box5674_10_gram97_run8_eq : (box5674_10_gram97_run0.bind (run row5674Orientation.signs 8 0x312021b6b1848174b243b43074b8b796b396b062b93242914290b4303210b0737163b243b06242914091326142902190b796b396)) = box5674_10_gram97_run8 := by decide +kernel

private def box5674_10_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram97_run8.bind (run row5674Orientation.signs 8 0x312021b6b1848174b243b43074b8b796b396b062b93242914290b4303210b0737163b243))).map Grid.toRows)
private def box5674_10_gram97_run16 : Option (Grid 12) := box5674_10_gram97_run16Rows.map Grid.ofRows
private theorem box5674_10_gram97_run16_eq : (box5674_10_gram97_run8.bind (run row5674Orientation.signs 8 0x312021b6b1848174b243b43074b8b796b396b062b93242914290b4303210b0737163b243)) = box5674_10_gram97_run16 := by decide +kernel

private def box5674_10_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram97_run16.bind (run row5674Orientation.signs 8 0x312021b6b1848174b243b43074b8b796b396b062))).map Grid.toRows)
private def box5674_10_gram97_run24 : Option (Grid 12) := box5674_10_gram97_run24Rows.map Grid.ofRows
private theorem box5674_10_gram97_run24_eq : (box5674_10_gram97_run16.bind (run row5674Orientation.signs 8 0x312021b6b1848174b243b43074b8b796b396b062)) = box5674_10_gram97_run24 := by decide +kernel

private def box5674_10_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram97_run24.bind (run row5674Orientation.signs 2 0x312021b6))).map Grid.toRows)
private def box5674_10_gram97_run32 : Option (Grid 12) := box5674_10_gram97_run32Rows.map Grid.ofRows
private theorem box5674_10_gram97_run32_eq : (box5674_10_gram97_run24.bind (run row5674Orientation.signs 2 0x312021b6)) = box5674_10_gram97_run32 := by decide +kernel

private theorem box5674_10_gram97_run : box5674_10_gram96_left.bind (run row5674Orientation.signs 34 0x312021b6b1848174b243b43074b8b796b396b062b93242914290b4303210b0737163b243b06242914091326142902190b796b3967693b29390739063b932439140919031) = box5674_10_gram97_run32 :=
  run_from_eq row5674Orientation.signs 8 26 0x312021b6b1848174b243b43074b8b796b396b062b93242914290b4303210b0737163b243b06242914091326142902190b796b3967693b29390739063b932439140919031 box5674_10_gram97_run0_eq (run_from_eq row5674Orientation.signs 8 18 0x312021b6b1848174b243b43074b8b796b396b062b93242914290b4303210b0737163b243b06242914091326142902190b796b396 box5674_10_gram97_run8_eq (run_from_eq row5674Orientation.signs 8 10 0x312021b6b1848174b243b43074b8b796b396b062b93242914290b4303210b0737163b243 box5674_10_gram97_run16_eq (run_from_eq row5674Orientation.signs 8 2 0x312021b6b1848174b243b43074b8b796b396b062 box5674_10_gram97_run24_eq (box5674_10_gram97_run32_eq))))

def box5674_10_gram97 : Tree 12 := .close 34 0x312021b6b1848174b243b43074b8b796b396b062b93242914290b4303210b0737163b243b06242914091326142902190b796b3967693b29390739063b932439140919031
private theorem box5674_10_gram97_checked : box5674_10_gram97.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram96_left = true :=
  Tree.checkToFrom_close_eq box5674_10_gram97_run (by decide +kernel)

private def box5674_10_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram96_right.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162b062b932b430321074b8b293b073b43021303210b796b396b0737163b062b93240912130b79632967693b2939063b932))).map Grid.toRows)
private def box5674_10_gram98_run0 : Option (Grid 12) := box5674_10_gram98_run0Rows.map Grid.ofRows
private theorem box5674_10_gram98_run0_eq : (box5674_10_gram96_right.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162b062b932b430321074b8b293b073b43021303210b796b396b0737163b062b93240912130b79632967693b2939063b932)) = box5674_10_gram98_run0 := by decide +kernel

private def box5674_10_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram98_run0.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162b062b932b430321074b8b293b073b43021303210b796b396b0737163b062b932))).map Grid.toRows)
private def box5674_10_gram98_run8 : Option (Grid 12) := box5674_10_gram98_run8Rows.map Grid.ofRows
private theorem box5674_10_gram98_run8_eq : (box5674_10_gram98_run0.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162b062b932b430321074b8b293b073b43021303210b796b396b0737163b062b932)) = box5674_10_gram98_run8 := by decide +kernel

private def box5674_10_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram98_run8.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162b062b932b430321074b8b293b073b430))).map Grid.toRows)
private def box5674_10_gram98_run16 : Option (Grid 12) := box5674_10_gram98_run16Rows.map Grid.ofRows
private theorem box5674_10_gram98_run16_eq : (box5674_10_gram98_run8.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162b062b932b430321074b8b293b073b430)) = box5674_10_gram98_run16 := by decide +kernel

private def box5674_10_gram98_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram98_run16.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162))).map Grid.toRows)
private def box5674_10_gram98_run24 : Option (Grid 12) := box5674_10_gram98_run24Rows.map Grid.ofRows
private theorem box5674_10_gram98_run24_eq : (box5674_10_gram98_run16.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162)) = box5674_10_gram98_run24 := by decide +kernel

private def box5674_10_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_10_gram98_run24.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b79640b3))).map Grid.toRows)
private def box5674_10_gram98_run32 : Option (Grid 12) := box5674_10_gram98_run32Rows.map Grid.ofRows
private theorem box5674_10_gram98_run32_eq : (box5674_10_gram98_run24.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b79640b3)) = box5674_10_gram98_run32 := by decide +kernel

private theorem box5674_10_gram98_run : box5674_10_gram96_right.bind (run row5674Orientation.signs 40 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162b062b932b430321074b8b293b073b43021303210b796b396b0737163b062b93240912130b79632967693b2939063b932) = box5674_10_gram98_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162b062b932b430321074b8b293b073b43021303210b796b396b0737163b062b93240912130b79632967693b2939063b932 box5674_10_gram98_run0_eq (run_from_eq row5674Orientation.signs 8 24 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162b062b932b430321074b8b293b073b43021303210b796b396b0737163b062b932 box5674_10_gram98_run8_eq (run_from_eq row5674Orientation.signs 8 16 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162b062b932b430321074b8b293b073b430 box5674_10_gram98_run16_eq (run_from_eq row5674Orientation.signs 8 8 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162 box5674_10_gram98_run24_eq (box5674_10_gram98_run32_eq))))

def box5674_10_gram98 : Tree 12 := .close 40 0x312021b6b1848174b43074b8b79640b3b062b291b031b430b396b1848174b162b062b932b430321074b8b293b073b43021303210b796b396b0737163b062b93240912130b79632967693b2939063b932
private theorem box5674_10_gram98_checked : box5674_10_gram98.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram96_right = true :=
  Tree.checkToFrom_close_eq box5674_10_gram98_run (by decide +kernel)

def box5674_10_gram96 : Tree 12 := .split 1 0x4391 3 9 (-148663832876677) box5674_10_gram97 box5674_10_gram98
private theorem box5674_10_gram96_checked : box5674_10_gram96.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram92_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram96_run box5674_10_gram96_left_eq box5674_10_gram96_right_eq box5674_10_gram97_checked box5674_10_gram98_checked

def box5674_10_gram92 : Tree 12 := .split 3 0xa39776939073 1 9 (45260457447350) box5674_10_gram93 box5674_10_gram96
private theorem box5674_10_gram92_checked : box5674_10_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram80_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram92_run box5674_10_gram92_left_eq box5674_10_gram92_right_eq box5674_10_gram93_checked box5674_10_gram96_checked

def box5674_10_gram80 : Tree 12 := .split 1 0x9063 7 9 (-93197953583197) box5674_10_gram81 box5674_10_gram92
private theorem box5674_10_gram80_checked : box5674_10_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram74_right = true :=
  Tree.checkToFrom_split_eq box5674_10_gram80_run box5674_10_gram80_left_eq box5674_10_gram80_right_eq box5674_10_gram81_checked box5674_10_gram92_checked

def box5674_10_gram74 : Tree 12 := .split 0 0x0 3 9 (-168393114622709) box5674_10_gram75 box5674_10_gram80
theorem box5674_10_gram74_checked : box5674_10_gram74.checkToFrom row5674Orientation.signs (fun _ => false) box5674_10_gram73_left = true :=
  Tree.checkToFrom_split_eq box5674_10_gram74_run box5674_10_gram74_left_eq box5674_10_gram74_right_eq box5674_10_gram75_checked box5674_10_gram80_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
