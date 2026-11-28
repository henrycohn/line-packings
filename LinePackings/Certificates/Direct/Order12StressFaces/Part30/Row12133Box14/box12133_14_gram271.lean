module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box14.Bounds

/-! # Gram checks for row 12133 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_14_gram271_run : box12133_14_gram270_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram270_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram270_left

private def box12133_14_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram270_left 0 0 4 8 (103904103528703) false).map Grid.toRows)
private def box12133_14_gram271_left : Option (Grid 12) := box12133_14_gram271_leftRows.map Grid.ofRows
private theorem box12133_14_gram271_left_eq : splitChild? row12133Orientation.signs box12133_14_gram270_left 0 0 4 8 (103904103528703) false = box12133_14_gram271_left := by decide +kernel

private def box12133_14_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram270_left 0 0 4 8 (103904103528703) true).map Grid.toRows)
private def box12133_14_gram271_right : Option (Grid 12) := box12133_14_gram271_rightRows.map Grid.ofRows
private theorem box12133_14_gram271_right_eq : splitChild? row12133Orientation.signs box12133_14_gram270_left 0 0 4 8 (103904103528703) true = box12133_14_gram271_right := by decide +kernel

private theorem box12133_14_gram272_run : box12133_14_gram271_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram271_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram271_left

private def box12133_14_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram271_left 0 0 1 10 (164191656871557) false).map Grid.toRows)
private def box12133_14_gram272_left : Option (Grid 12) := box12133_14_gram272_leftRows.map Grid.ofRows
private theorem box12133_14_gram272_left_eq : splitChild? row12133Orientation.signs box12133_14_gram271_left 0 0 1 10 (164191656871557) false = box12133_14_gram272_left := by decide +kernel

private def box12133_14_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram271_left 0 0 1 10 (164191656871557) true).map Grid.toRows)
private def box12133_14_gram272_right : Option (Grid 12) := box12133_14_gram272_rightRows.map Grid.ofRows
private theorem box12133_14_gram272_right_eq : splitChild? row12133Orientation.signs box12133_14_gram271_left 0 0 1 10 (164191656871557) true = box12133_14_gram272_right := by decide +kernel

private theorem box12133_14_gram273_run : box12133_14_gram272_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram272_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram272_left

private def box12133_14_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram272_left 0 0 1 8 (76870494558632) false).map Grid.toRows)
private def box12133_14_gram273_left : Option (Grid 12) := box12133_14_gram273_leftRows.map Grid.ofRows
private theorem box12133_14_gram273_left_eq : splitChild? row12133Orientation.signs box12133_14_gram272_left 0 0 1 8 (76870494558632) false = box12133_14_gram273_left := by decide +kernel

private def box12133_14_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram272_left 0 0 1 8 (76870494558632) true).map Grid.toRows)
private def box12133_14_gram273_right : Option (Grid 12) := box12133_14_gram273_rightRows.map Grid.ofRows
private theorem box12133_14_gram273_right_eq : splitChild? row12133Orientation.signs box12133_14_gram272_left 0 0 1 8 (76870494558632) true = box12133_14_gram273_right := by decide +kernel

private def box12133_14_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram273_left.bind (run row12133Orientation.signs 8 0xa0414310618380734381708140818731))).map Grid.toRows)
private def box12133_14_gram274_run0 : Option (Grid 12) := box12133_14_gram274_run0Rows.map Grid.ofRows
private theorem box12133_14_gram274_run0_eq : (box12133_14_gram273_left.bind (run row12133Orientation.signs 8 0xa0414310618380734381708140818731)) = box12133_14_gram274_run0 := by decide +kernel

private theorem box12133_14_gram274_run : box12133_14_gram273_left.bind (run row12133Orientation.signs 8 0xa0414310618380734381708140818731) = box12133_14_gram274_run0 :=
  box12133_14_gram274_run0_eq

private def box12133_14_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram274_run0 0 0 4 8 (66341232893706) false).map Grid.toRows)
private def box12133_14_gram274_left : Option (Grid 12) := box12133_14_gram274_leftRows.map Grid.ofRows
private theorem box12133_14_gram274_left_eq : splitChild? row12133Orientation.signs box12133_14_gram274_run0 0 0 4 8 (66341232893706) false = box12133_14_gram274_left := by decide +kernel

private def box12133_14_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram274_run0 0 0 4 8 (66341232893706) true).map Grid.toRows)
private def box12133_14_gram274_right : Option (Grid 12) := box12133_14_gram274_rightRows.map Grid.ofRows
private theorem box12133_14_gram274_right_eq : splitChild? row12133Orientation.signs box12133_14_gram274_run0 0 0 4 8 (66341232893706) true = box12133_14_gram274_right := by decide +kernel

private def box12133_14_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram274_left.bind (run row12133Orientation.signs 5 0x64a774834310b4984081))).map Grid.toRows)
private def box12133_14_gram275_run0 : Option (Grid 12) := box12133_14_gram275_run0Rows.map Grid.ofRows
private theorem box12133_14_gram275_run0_eq : (box12133_14_gram274_left.bind (run row12133Orientation.signs 5 0x64a774834310b4984081)) = box12133_14_gram275_run0 := by decide +kernel

private theorem box12133_14_gram275_run : box12133_14_gram274_left.bind (run row12133Orientation.signs 5 0x64a774834310b4984081) = box12133_14_gram275_run0 :=
  box12133_14_gram275_run0_eq

private def box12133_14_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram275_run0 0 0 1 10 (141622774436082) false).map Grid.toRows)
private def box12133_14_gram275_left : Option (Grid 12) := box12133_14_gram275_leftRows.map Grid.ofRows
private theorem box12133_14_gram275_left_eq : splitChild? row12133Orientation.signs box12133_14_gram275_run0 0 0 1 10 (141622774436082) false = box12133_14_gram275_left := by decide +kernel

private def box12133_14_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram275_run0 0 0 1 10 (141622774436082) true).map Grid.toRows)
private def box12133_14_gram275_right : Option (Grid 12) := box12133_14_gram275_rightRows.map Grid.ofRows
private theorem box12133_14_gram275_right_eq : splitChild? row12133Orientation.signs box12133_14_gram275_run0 0 0 1 10 (141622774436082) true = box12133_14_gram275_right := by decide +kernel

private def box12133_14_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram275_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_14_gram276_run0 : Option (Grid 12) := box12133_14_gram276_run0Rows.map Grid.ofRows
private theorem box12133_14_gram276_run0_eq : (box12133_14_gram275_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_14_gram276_run0 := by decide +kernel

private theorem box12133_14_gram276_run : box12133_14_gram275_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_14_gram276_run0 :=
  box12133_14_gram276_run0_eq

private def box12133_14_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram276_run0 0 0 1 8 (54794006694653) false).map Grid.toRows)
private def box12133_14_gram276_left : Option (Grid 12) := box12133_14_gram276_leftRows.map Grid.ofRows
private theorem box12133_14_gram276_left_eq : splitChild? row12133Orientation.signs box12133_14_gram276_run0 0 0 1 8 (54794006694653) false = box12133_14_gram276_left := by decide +kernel

private def box12133_14_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram276_run0 0 0 1 8 (54794006694653) true).map Grid.toRows)
private def box12133_14_gram276_right : Option (Grid 12) := box12133_14_gram276_rightRows.map Grid.ofRows
private theorem box12133_14_gram276_right_eq : splitChild? row12133Orientation.signs box12133_14_gram276_run0 0 0 1 8 (54794006694653) true = box12133_14_gram276_right := by decide +kernel

private def box12133_14_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram276_left.bind (run row12133Orientation.signs 23 0x40b3b043b06260818671b271213061204310321072b1b78121a06084b18361834381a08140818671a84180418731))).map Grid.toRows)
private def box12133_14_gram277_run0 : Option (Grid 12) := box12133_14_gram277_run0Rows.map Grid.ofRows
private theorem box12133_14_gram277_run0_eq : (box12133_14_gram276_left.bind (run row12133Orientation.signs 23 0x40b3b043b06260818671b271213061204310321072b1b78121a06084b18361834381a08140818671a84180418731)) = box12133_14_gram277_run0 := by decide +kernel

private theorem box12133_14_gram277_run : box12133_14_gram276_left.bind (run row12133Orientation.signs 23 0x40b3b043b06260818671b271213061204310321072b1b78121a06084b18361834381a08140818671a84180418731) = box12133_14_gram277_run0 :=
  box12133_14_gram277_run0_eq

def box12133_14_gram277 : Tree 12 := .close 23 0x40b3b043b06260818671b271213061204310321072b1b78121a06084b18361834381a08140818671a84180418731
private theorem box12133_14_gram277_checked : box12133_14_gram277.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram276_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram277_run (by decide +kernel)

private def box12133_14_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram276_right.bind (run row12133Orientation.signs 32 0x608486713240642061204210213032404210213032404210213092a4324042a0b580a940ba81a341a041904143104210b198b084908443814081a84187318031))).map Grid.toRows)
private def box12133_14_gram278_run0 : Option (Grid 12) := box12133_14_gram278_run0Rows.map Grid.ofRows
private theorem box12133_14_gram278_run0_eq : (box12133_14_gram276_right.bind (run row12133Orientation.signs 32 0x608486713240642061204210213032404210213032404210213092a4324042a0b580a940ba81a341a041904143104210b198b084908443814081a84187318031)) = box12133_14_gram278_run0 := by decide +kernel

private theorem box12133_14_gram278_run : box12133_14_gram276_right.bind (run row12133Orientation.signs 32 0x608486713240642061204210213032404210213032404210213092a4324042a0b580a940ba81a341a041904143104210b198b084908443814081a84187318031) = box12133_14_gram278_run0 :=
  box12133_14_gram278_run0_eq

private def box12133_14_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram278_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram278_left : Option (Grid 12) := box12133_14_gram278_leftRows.map Grid.ofRows
private theorem box12133_14_gram278_left_eq : splitChild? row12133Orientation.signs box12133_14_gram278_run0 0 0 4 8 (47559797576208) false = box12133_14_gram278_left := by decide +kernel

private def box12133_14_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram278_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram278_right : Option (Grid 12) := box12133_14_gram278_rightRows.map Grid.ofRows
private theorem box12133_14_gram278_right_eq : splitChild? row12133Orientation.signs box12133_14_gram278_run0 0 0 4 8 (47559797576208) true = box12133_14_gram278_right := by decide +kernel

private def box12133_14_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram278_left.bind (run row12133Orientation.signs 32 0x821021ba82b992b882a58295a2b3ba32b2a192a1ba402130321021baba85a285b062b2a1b580ba4050a98295b184b0846084b062b2a192a1ba40a9406420b498ba85a2859184b08490846084a841a840824021306420))).map Grid.toRows)
private def box12133_14_gram279_run0 : Option (Grid 12) := box12133_14_gram279_run0Rows.map Grid.ofRows
private theorem box12133_14_gram279_run0_eq : (box12133_14_gram278_left.bind (run row12133Orientation.signs 32 0x821021ba82b992b882a58295a2b3ba32b2a192a1ba402130321021baba85a285b062b2a1b580ba4050a98295b184b0846084b062b2a192a1ba40a9406420b498ba85a2859184b08490846084a841a840824021306420)) = box12133_14_gram279_run0 := by decide +kernel

private def box12133_14_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram279_run0.bind (run row12133Orientation.signs 11 0x821021ba82b992b882a58295a2b3ba32b2a192a1ba40))).map Grid.toRows)
private def box12133_14_gram279_run32 : Option (Grid 12) := box12133_14_gram279_run32Rows.map Grid.ofRows
private theorem box12133_14_gram279_run32_eq : (box12133_14_gram279_run0.bind (run row12133Orientation.signs 11 0x821021ba82b992b882a58295a2b3ba32b2a192a1ba40)) = box12133_14_gram279_run32 := by decide +kernel

private theorem box12133_14_gram279_run : box12133_14_gram278_left.bind (run row12133Orientation.signs 43 0x821021ba82b992b882a58295a2b3ba32b2a192a1ba402130321021baba85a285b062b2a1b580ba4050a98295b184b0846084b062b2a192a1ba40a9406420b498ba85a2859184b08490846084a841a840824021306420) = box12133_14_gram279_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0x821021ba82b992b882a58295a2b3ba32b2a192a1ba402130321021baba85a285b062b2a1b580ba4050a98295b184b0846084b062b2a192a1ba40a9406420b498ba85a2859184b08490846084a841a840824021306420 box12133_14_gram279_run0_eq (box12133_14_gram279_run32_eq)

def box12133_14_gram279 : Tree 12 := .close 43 0x821021ba82b992b882a58295a2b3ba32b2a192a1ba402130321021baba85a285b062b2a1b580ba4050a98295b184b0846084b062b2a192a1ba40a9406420b498ba85a2859184b08490846084a841a840824021306420
private theorem box12133_14_gram279_checked : box12133_14_gram279.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram278_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram279_run (by decide +kernel)

private def box12133_14_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram278_right.bind (run row12133Orientation.signs 17 0xa052a2b1a081b271b731ba40a84050a9b498b198ba85a2859184b08490844081a841))).map Grid.toRows)
private def box12133_14_gram280_run0 : Option (Grid 12) := box12133_14_gram280_run0Rows.map Grid.ofRows
private theorem box12133_14_gram280_run0_eq : (box12133_14_gram278_right.bind (run row12133Orientation.signs 17 0xa052a2b1a081b271b731ba40a84050a9b498b198ba85a2859184b08490844081a841)) = box12133_14_gram280_run0 := by decide +kernel

private theorem box12133_14_gram280_run : box12133_14_gram278_right.bind (run row12133Orientation.signs 17 0xa052a2b1a081b271b731ba40a84050a9b498b198ba85a2859184b08490844081a841) = box12133_14_gram280_run0 :=
  box12133_14_gram280_run0_eq

def box12133_14_gram280 : Tree 12 := .close 17 0xa052a2b1a081b271b731ba40a84050a9b498b198ba85a2859184b08490844081a841
private theorem box12133_14_gram280_checked : box12133_14_gram280.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram278_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram280_run (by decide +kernel)

def box12133_14_gram278 : Tree 12 := .split 32 0x608486713240642061204210213032404210213032404210213092a4324042a0b580a940ba81a341a041904143104210b198b084908443814081a84187318031 4 8 (47559797576208) box12133_14_gram279 box12133_14_gram280
private theorem box12133_14_gram278_checked : box12133_14_gram278.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram276_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram278_run box12133_14_gram278_left_eq box12133_14_gram278_right_eq box12133_14_gram279_checked box12133_14_gram280_checked

def box12133_14_gram276 : Tree 12 := .split 1 0xa041 1 8 (54794006694653) box12133_14_gram277 box12133_14_gram278
private theorem box12133_14_gram276_checked : box12133_14_gram276.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram275_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram276_run box12133_14_gram276_left_eq box12133_14_gram276_right_eq box12133_14_gram277_checked box12133_14_gram278_checked

private def box12133_14_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram275_right.bind (run row12133Orientation.signs 5 0xa840b19891a4a341a041))).map Grid.toRows)
private def box12133_14_gram281_run0 : Option (Grid 12) := box12133_14_gram281_run0Rows.map Grid.ofRows
private theorem box12133_14_gram281_run0_eq : (box12133_14_gram275_right.bind (run row12133Orientation.signs 5 0xa840b19891a4a341a041)) = box12133_14_gram281_run0 := by decide +kernel

private theorem box12133_14_gram281_run : box12133_14_gram275_right.bind (run row12133Orientation.signs 5 0xa840b19891a4a341a041) = box12133_14_gram281_run0 :=
  box12133_14_gram281_run0_eq

private def box12133_14_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram281_run0 0 0 1 8 (54794006694653) false).map Grid.toRows)
private def box12133_14_gram281_left : Option (Grid 12) := box12133_14_gram281_leftRows.map Grid.ofRows
private theorem box12133_14_gram281_left_eq : splitChild? row12133Orientation.signs box12133_14_gram281_run0 0 0 1 8 (54794006694653) false = box12133_14_gram281_left := by decide +kernel

private def box12133_14_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram281_run0 0 0 1 8 (54794006694653) true).map Grid.toRows)
private def box12133_14_gram281_right : Option (Grid 12) := box12133_14_gram281_rightRows.map Grid.ofRows
private theorem box12133_14_gram281_right_eq : splitChild? row12133Orientation.signs box12133_14_gram281_run0 0 0 1 8 (54794006694653) true = box12133_14_gram281_right := by decide +kernel

private def box12133_14_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram281_left.bind (run row12133Orientation.signs 32 0x10b3b043b062b2a1a271a2b0b4a0b1a0ba404310b498b098ba8590846084b5a3ba73a043b06272b1b7814081b271a841a341904184316480ba40a840431053a86487b076b0846084b1837183a043ba81b7814381708140818671a84180418731))).map Grid.toRows)
private def box12133_14_gram282_run0 : Option (Grid 12) := box12133_14_gram282_run0Rows.map Grid.ofRows
private theorem box12133_14_gram282_run0_eq : (box12133_14_gram281_left.bind (run row12133Orientation.signs 32 0x10b3b043b062b2a1a271a2b0b4a0b1a0ba404310b498b098ba8590846084b5a3ba73a043b06272b1b7814081b271a841a341904184316480ba40a840431053a86487b076b0846084b1837183a043ba81b7814381708140818671a84180418731)) = box12133_14_gram282_run0 := by decide +kernel

private def box12133_14_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram282_run0.bind (run row12133Orientation.signs 16 0x10b3b043b062b2a1a271a2b0b4a0b1a0ba404310b498b098ba8590846084b5a3))).map Grid.toRows)
private def box12133_14_gram282_run32 : Option (Grid 12) := box12133_14_gram282_run32Rows.map Grid.ofRows
private theorem box12133_14_gram282_run32_eq : (box12133_14_gram282_run0.bind (run row12133Orientation.signs 16 0x10b3b043b062b2a1a271a2b0b4a0b1a0ba404310b498b098ba8590846084b5a3)) = box12133_14_gram282_run32 := by decide +kernel

private theorem box12133_14_gram282_run : box12133_14_gram281_left.bind (run row12133Orientation.signs 48 0x10b3b043b062b2a1a271a2b0b4a0b1a0ba404310b498b098ba8590846084b5a3ba73a043b06272b1b7814081b271a841a341904184316480ba40a840431053a86487b076b0846084b1837183a043ba81b7814381708140818671a84180418731) = box12133_14_gram282_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0x10b3b043b062b2a1a271a2b0b4a0b1a0ba404310b498b098ba8590846084b5a3ba73a043b06272b1b7814081b271a841a341904184316480ba40a840431053a86487b076b0846084b1837183a043ba81b7814381708140818671a84180418731 box12133_14_gram282_run0_eq (box12133_14_gram282_run32_eq)

def box12133_14_gram282 : Tree 12 := .close 48 0x10b3b043b062b2a1a271a2b0b4a0b1a0ba404310b498b098ba8590846084b5a3ba73a043b06272b1b7814081b271a841a341904184316480ba40a840431053a86487b076b0846084b1837183a043ba81b7814381708140818671a84180418731
private theorem box12133_14_gram282_checked : box12133_14_gram282.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram281_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram282_run (by decide +kernel)

private def box12133_14_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram281_right.bind (run row12133Orientation.signs 21 0x50a953a8ba85b5a3a940a8405098ba85ba81a341a0419041b58053a8b198b084908443814081a8418031))).map Grid.toRows)
private def box12133_14_gram283_run0 : Option (Grid 12) := box12133_14_gram283_run0Rows.map Grid.ofRows
private theorem box12133_14_gram283_run0_eq : (box12133_14_gram281_right.bind (run row12133Orientation.signs 21 0x50a953a8ba85b5a3a940a8405098ba85ba81a341a0419041b58053a8b198b084908443814081a8418031)) = box12133_14_gram283_run0 := by decide +kernel

private theorem box12133_14_gram283_run : box12133_14_gram281_right.bind (run row12133Orientation.signs 21 0x50a953a8ba85b5a3a940a8405098ba85ba81a341a0419041b58053a8b198b084908443814081a8418031) = box12133_14_gram283_run0 :=
  box12133_14_gram283_run0_eq

private def box12133_14_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram283_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram283_left : Option (Grid 12) := box12133_14_gram283_leftRows.map Grid.ofRows
private theorem box12133_14_gram283_left_eq : splitChild? row12133Orientation.signs box12133_14_gram283_run0 0 0 4 8 (47559797576208) false = box12133_14_gram283_left := by decide +kernel

private def box12133_14_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram283_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram283_right : Option (Grid 12) := box12133_14_gram283_rightRows.map Grid.ofRows
private theorem box12133_14_gram283_right_eq : splitChild? row12133Orientation.signs box12133_14_gram283_run0 0 0 4 8 (47559797576208) true = box12133_14_gram283_right := by decide +kernel

private def box12133_14_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram283_left.bind (run row12133Orientation.signs 16 0x40b3b052b2a150a4b584b5a354a054b853a8b498a095a2859084b5a3ba81a841))).map Grid.toRows)
private def box12133_14_gram284_run0 : Option (Grid 12) := box12133_14_gram284_run0Rows.map Grid.ofRows
private theorem box12133_14_gram284_run0_eq : (box12133_14_gram283_left.bind (run row12133Orientation.signs 16 0x40b3b052b2a150a4b584b5a354a054b853a8b498a095a2859084b5a3ba81a841)) = box12133_14_gram284_run0 := by decide +kernel

private theorem box12133_14_gram284_run : box12133_14_gram283_left.bind (run row12133Orientation.signs 16 0x40b3b052b2a150a4b584b5a354a054b853a8b498a095a2859084b5a3ba81a841) = box12133_14_gram284_run0 :=
  box12133_14_gram284_run0_eq

def box12133_14_gram284 : Tree 12 := .close 16 0x40b3b052b2a150a4b584b5a354a054b853a8b498a095a2859084b5a3ba81a841
private theorem box12133_14_gram284_checked : box12133_14_gram284.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram283_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram284_run (by decide +kernel)

private def box12133_14_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram283_right.bind (run row12133Orientation.signs 13 0x431040bab498a095ba85b0849084b5a3ba8143814081a841a840))).map Grid.toRows)
private def box12133_14_gram285_run0 : Option (Grid 12) := box12133_14_gram285_run0Rows.map Grid.ofRows
private theorem box12133_14_gram285_run0_eq : (box12133_14_gram283_right.bind (run row12133Orientation.signs 13 0x431040bab498a095ba85b0849084b5a3ba8143814081a841a840)) = box12133_14_gram285_run0 := by decide +kernel

private theorem box12133_14_gram285_run : box12133_14_gram283_right.bind (run row12133Orientation.signs 13 0x431040bab498a095ba85b0849084b5a3ba8143814081a841a840) = box12133_14_gram285_run0 :=
  box12133_14_gram285_run0_eq

def box12133_14_gram285 : Tree 12 := .close 13 0x431040bab498a095ba85b0849084b5a3ba8143814081a841a840
private theorem box12133_14_gram285_checked : box12133_14_gram285.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram283_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram285_run (by decide +kernel)

def box12133_14_gram283 : Tree 12 := .split 21 0x50a953a8ba85b5a3a940a8405098ba85ba81a341a0419041b58053a8b198b084908443814081a8418031 4 8 (47559797576208) box12133_14_gram284 box12133_14_gram285
private theorem box12133_14_gram283_checked : box12133_14_gram283.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram281_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram283_run box12133_14_gram283_left_eq box12133_14_gram283_right_eq box12133_14_gram284_checked box12133_14_gram285_checked

def box12133_14_gram281 : Tree 12 := .split 5 0xa840b19891a4a341a041 1 8 (54794006694653) box12133_14_gram282 box12133_14_gram283
private theorem box12133_14_gram281_checked : box12133_14_gram281.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram275_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram281_run box12133_14_gram281_left_eq box12133_14_gram281_right_eq box12133_14_gram282_checked box12133_14_gram283_checked

def box12133_14_gram275 : Tree 12 := .split 5 0x64a774834310b4984081 1 10 (141622774436082) box12133_14_gram276 box12133_14_gram281
private theorem box12133_14_gram275_checked : box12133_14_gram275.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram274_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram275_run box12133_14_gram275_left_eq box12133_14_gram275_right_eq box12133_14_gram276_checked box12133_14_gram281_checked

private def box12133_14_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram274_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a27121b0ba40b198b076ba859184814372b1a081b27170314031b580a8404310b08471b372b1ba31b73140314310b498b1989184a043438140818041))).map Grid.toRows)
private def box12133_14_gram286_run0 : Option (Grid 12) := box12133_14_gram286_run0Rows.map Grid.ofRows
private theorem box12133_14_gram286_run0_eq : (box12133_14_gram274_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a27121b0ba40b198b076ba859184814372b1a081b27170314031b580a8404310b08471b372b1ba31b73140314310b498b1989184a043438140818041)) = box12133_14_gram286_run0 := by decide +kernel

private theorem box12133_14_gram286_run : box12133_14_gram274_right.bind (run row12133Orientation.signs 32 0xa2b1b2a1a27121b0ba40b198b076ba859184814372b1a081b27170314031b580a8404310b08471b372b1ba31b73140314310b498b1989184a043438140818041) = box12133_14_gram286_run0 :=
  box12133_14_gram286_run0_eq

def box12133_14_gram286 : Tree 12 := .close 32 0xa2b1b2a1a27121b0ba40b198b076ba859184814372b1a081b27170314031b580a8404310b08471b372b1ba31b73140314310b498b1989184a043438140818041
private theorem box12133_14_gram286_checked : box12133_14_gram286.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram274_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram286_run (by decide +kernel)

def box12133_14_gram274 : Tree 12 := .split 8 0xa0414310618380734381708140818731 4 8 (66341232893706) box12133_14_gram275 box12133_14_gram286
private theorem box12133_14_gram274_checked : box12133_14_gram274.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram273_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram274_run box12133_14_gram274_left_eq box12133_14_gram274_right_eq box12133_14_gram275_checked box12133_14_gram286_checked

private def box12133_14_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram273_right.bind (run row12133Orientation.signs 3 0x904140818031))).map Grid.toRows)
private def box12133_14_gram287_run0 : Option (Grid 12) := box12133_14_gram287_run0Rows.map Grid.ofRows
private theorem box12133_14_gram287_run0_eq : (box12133_14_gram273_right.bind (run row12133Orientation.signs 3 0x904140818031)) = box12133_14_gram287_run0 := by decide +kernel

private theorem box12133_14_gram287_run : box12133_14_gram273_right.bind (run row12133Orientation.signs 3 0x904140818031) = box12133_14_gram287_run0 :=
  box12133_14_gram287_run0_eq

private def box12133_14_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram287_run0 0 0 4 8 (66341232893706) false).map Grid.toRows)
private def box12133_14_gram287_left : Option (Grid 12) := box12133_14_gram287_leftRows.map Grid.ofRows
private theorem box12133_14_gram287_left_eq : splitChild? row12133Orientation.signs box12133_14_gram287_run0 0 0 4 8 (66341232893706) false = box12133_14_gram287_left := by decide +kernel

private def box12133_14_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram287_run0 0 0 4 8 (66341232893706) true).map Grid.toRows)
private def box12133_14_gram287_right : Option (Grid 12) := box12133_14_gram287_rightRows.map Grid.ofRows
private theorem box12133_14_gram287_right_eq : splitChild? row12133Orientation.signs box12133_14_gram287_run0 0 0 4 8 (66341232893706) true = box12133_14_gram287_right := by decide +kernel

private def box12133_14_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram287_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_14_gram288_run0 : Option (Grid 12) := box12133_14_gram288_run0Rows.map Grid.ofRows
private theorem box12133_14_gram288_run0_eq : (box12133_14_gram287_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_14_gram288_run0 := by decide +kernel

private theorem box12133_14_gram288_run : box12133_14_gram287_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_14_gram288_run0 :=
  box12133_14_gram288_run0_eq

private def box12133_14_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram288_run0 0 0 1 10 (141622774436082) false).map Grid.toRows)
private def box12133_14_gram288_left : Option (Grid 12) := box12133_14_gram288_leftRows.map Grid.ofRows
private theorem box12133_14_gram288_left_eq : splitChild? row12133Orientation.signs box12133_14_gram288_run0 0 0 1 10 (141622774436082) false = box12133_14_gram288_left := by decide +kernel

private def box12133_14_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram288_run0 0 0 1 10 (141622774436082) true).map Grid.toRows)
private def box12133_14_gram288_right : Option (Grid 12) := box12133_14_gram288_rightRows.map Grid.ofRows
private theorem box12133_14_gram288_right_eq : splitChild? row12133Orientation.signs box12133_14_gram288_run0 0 0 1 10 (141622774436082) true = box12133_14_gram288_right := by decide +kernel

private theorem box12133_14_gram289_run : box12133_14_gram288_left.bind (run row12133Orientation.signs 0 0x0) = box12133_14_gram288_left :=
  run_from_zero row12133Orientation.signs 0 box12133_14_gram288_left

private def box12133_14_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram288_left 0 0 1 8 (98946982422611) false).map Grid.toRows)
private def box12133_14_gram289_left : Option (Grid 12) := box12133_14_gram289_leftRows.map Grid.ofRows
private theorem box12133_14_gram289_left_eq : splitChild? row12133Orientation.signs box12133_14_gram288_left 0 0 1 8 (98946982422611) false = box12133_14_gram289_left := by decide +kernel

private def box12133_14_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram288_left 0 0 1 8 (98946982422611) true).map Grid.toRows)
private def box12133_14_gram289_right : Option (Grid 12) := box12133_14_gram289_rightRows.map Grid.ofRows
private theorem box12133_14_gram289_right_eq : splitChild? row12133Orientation.signs box12133_14_gram288_left 0 0 1 8 (98946982422611) true = box12133_14_gram289_right := by decide +kernel

private def box12133_14_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram289_left.bind (run row12133Orientation.signs 7 0xa041b5805098b084908140818031))).map Grid.toRows)
private def box12133_14_gram290_run0 : Option (Grid 12) := box12133_14_gram290_run0Rows.map Grid.ofRows
private theorem box12133_14_gram290_run0_eq : (box12133_14_gram289_left.bind (run row12133Orientation.signs 7 0xa041b5805098b084908140818031)) = box12133_14_gram290_run0 := by decide +kernel

private theorem box12133_14_gram290_run : box12133_14_gram289_left.bind (run row12133Orientation.signs 7 0xa041b5805098b084908140818031) = box12133_14_gram290_run0 :=
  box12133_14_gram290_run0_eq

private def box12133_14_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram290_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram290_left : Option (Grid 12) := box12133_14_gram290_leftRows.map Grid.ofRows
private theorem box12133_14_gram290_left_eq : splitChild? row12133Orientation.signs box12133_14_gram290_run0 0 0 4 8 (47559797576208) false = box12133_14_gram290_left := by decide +kernel

private def box12133_14_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram290_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram290_right : Option (Grid 12) := box12133_14_gram290_rightRows.map Grid.ofRows
private theorem box12133_14_gram290_right_eq : splitChild? row12133Orientation.signs box12133_14_gram290_run0 0 0 4 8 (47559797576208) true = box12133_14_gram290_right := by decide +kernel

private def box12133_14_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram290_left.bind (run row12133Orientation.signs 11 0x42a554b8b58050a9b084a941b498b198918490844381))).map Grid.toRows)
private def box12133_14_gram291_run0 : Option (Grid 12) := box12133_14_gram291_run0Rows.map Grid.ofRows
private theorem box12133_14_gram291_run0_eq : (box12133_14_gram290_left.bind (run row12133Orientation.signs 11 0x42a554b8b58050a9b084a941b498b198918490844381)) = box12133_14_gram291_run0 := by decide +kernel

private theorem box12133_14_gram291_run : box12133_14_gram290_left.bind (run row12133Orientation.signs 11 0x42a554b8b58050a9b084a941b498b198918490844381) = box12133_14_gram291_run0 :=
  box12133_14_gram291_run0_eq

private def box12133_14_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram291_run0 0 0 1 10 (130338333218345) false).map Grid.toRows)
private def box12133_14_gram291_left : Option (Grid 12) := box12133_14_gram291_leftRows.map Grid.ofRows
private theorem box12133_14_gram291_left_eq : splitChild? row12133Orientation.signs box12133_14_gram291_run0 0 0 1 10 (130338333218345) false = box12133_14_gram291_left := by decide +kernel

private def box12133_14_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram291_run0 0 0 1 10 (130338333218345) true).map Grid.toRows)
private def box12133_14_gram291_right : Option (Grid 12) := box12133_14_gram291_rightRows.map Grid.ofRows
private theorem box12133_14_gram291_right_eq : splitChild? row12133Orientation.signs box12133_14_gram291_run0 0 0 1 10 (130338333218345) true = box12133_14_gram291_right := by decide +kernel

private def box12133_14_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram291_left.bind (run row12133Orientation.signs 29 0x43b2b432b2a142a12130321021baa285829592a12130a2858240324042a592a4421054b8ba85b580a840213050a9ba81a941a841a04132404210))).map Grid.toRows)
private def box12133_14_gram292_run0 : Option (Grid 12) := box12133_14_gram292_run0Rows.map Grid.ofRows
private theorem box12133_14_gram292_run0_eq : (box12133_14_gram291_left.bind (run row12133Orientation.signs 29 0x43b2b432b2a142a12130321021baa285829592a12130a2858240324042a592a4421054b8ba85b580a840213050a9ba81a941a841a04132404210)) = box12133_14_gram292_run0 := by decide +kernel

private theorem box12133_14_gram292_run : box12133_14_gram291_left.bind (run row12133Orientation.signs 29 0x43b2b432b2a142a12130321021baa285829592a12130a2858240324042a592a4421054b8ba85b580a840213050a9ba81a941a841a04132404210) = box12133_14_gram292_run0 :=
  box12133_14_gram292_run0_eq

def box12133_14_gram292 : Tree 12 := .close 29 0x43b2b432b2a142a12130321021baa285829592a12130a2858240324042a592a4421054b8ba85b580a840213050a9ba81a941a841a04132404210
private theorem box12133_14_gram292_checked : box12133_14_gram292.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram291_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram292_run (by decide +kernel)

private def box12133_14_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram291_right.bind (run row12133Orientation.signs 32 0x50a450b2b052a052a2b154a1b2a1a2b0b1a0a250ba40213050a9a095ba8551a4b052b2a1b580a8403240421050a954b8b0985098a095ba85ba819081a941b580213050a9b19891a4a941a841a04132404210))).map Grid.toRows)
private def box12133_14_gram293_run0 : Option (Grid 12) := box12133_14_gram293_run0Rows.map Grid.ofRows
private theorem box12133_14_gram293_run0_eq : (box12133_14_gram291_right.bind (run row12133Orientation.signs 32 0x50a450b2b052a052a2b154a1b2a1a2b0b1a0a250ba40213050a9a095ba8551a4b052b2a1b580a8403240421050a954b8b0985098a095ba85ba819081a941b580213050a9b19891a4a941a841a04132404210)) = box12133_14_gram293_run0 := by decide +kernel

private def box12133_14_gram293_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram293_run0.bind (run row12133Orientation.signs 9 0x50a450b2b052a052a2b154a1b2a1a2b0b1a0))).map Grid.toRows)
private def box12133_14_gram293_run32 : Option (Grid 12) := box12133_14_gram293_run32Rows.map Grid.ofRows
private theorem box12133_14_gram293_run32_eq : (box12133_14_gram293_run0.bind (run row12133Orientation.signs 9 0x50a450b2b052a052a2b154a1b2a1a2b0b1a0)) = box12133_14_gram293_run32 := by decide +kernel

private theorem box12133_14_gram293_run : box12133_14_gram291_right.bind (run row12133Orientation.signs 41 0x50a450b2b052a052a2b154a1b2a1a2b0b1a0a250ba40213050a9a095ba8551a4b052b2a1b580a8403240421050a954b8b0985098a095ba85ba819081a941b580213050a9b19891a4a941a841a04132404210) = box12133_14_gram293_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x50a450b2b052a052a2b154a1b2a1a2b0b1a0a250ba40213050a9a095ba8551a4b052b2a1b580a8403240421050a954b8b0985098a095ba85ba819081a941b580213050a9b19891a4a941a841a04132404210 box12133_14_gram293_run0_eq (box12133_14_gram293_run32_eq)

def box12133_14_gram293 : Tree 12 := .close 41 0x50a450b2b052a052a2b154a1b2a1a2b0b1a0a250ba40213050a9a095ba8551a4b052b2a1b580a8403240421050a954b8b0985098a095ba85ba819081a941b580213050a9b19891a4a941a841a04132404210
private theorem box12133_14_gram293_checked : box12133_14_gram293.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram291_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram293_run (by decide +kernel)

def box12133_14_gram291 : Tree 12 := .split 11 0x42a554b8b58050a9b084a941b498b198918490844381 1 10 (130338333218345) box12133_14_gram292 box12133_14_gram293
private theorem box12133_14_gram291_checked : box12133_14_gram291.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram290_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram291_run box12133_14_gram291_left_eq box12133_14_gram291_right_eq box12133_14_gram292_checked box12133_14_gram293_checked

private def box12133_14_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram290_right.bind (run row12133Orientation.signs 29 0xba21a2b0b2a021a0b280a250ba40824050a942a590a5a095ba85b1a450a4b084a940a840b540421054b8b498b0985098ba85b08490844081a840))).map Grid.toRows)
private def box12133_14_gram294_run0 : Option (Grid 12) := box12133_14_gram294_run0Rows.map Grid.ofRows
private theorem box12133_14_gram294_run0_eq : (box12133_14_gram290_right.bind (run row12133Orientation.signs 29 0xba21a2b0b2a021a0b280a250ba40824050a942a590a5a095ba85b1a450a4b084a940a840b540421054b8b498b0985098ba85b08490844081a840)) = box12133_14_gram294_run0 := by decide +kernel

private theorem box12133_14_gram294_run : box12133_14_gram290_right.bind (run row12133Orientation.signs 29 0xba21a2b0b2a021a0b280a250ba40824050a942a590a5a095ba85b1a450a4b084a940a840b540421054b8b498b0985098ba85b08490844081a840) = box12133_14_gram294_run0 :=
  box12133_14_gram294_run0_eq

def box12133_14_gram294 : Tree 12 := .close 29 0xba21a2b0b2a021a0b280a250ba40824050a942a590a5a095ba85b1a450a4b084a940a840b540421054b8b498b0985098ba85b08490844081a840
private theorem box12133_14_gram294_checked : box12133_14_gram294.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram290_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram294_run (by decide +kernel)

def box12133_14_gram290 : Tree 12 := .split 7 0xa041b5805098b084908140818031 4 8 (47559797576208) box12133_14_gram291 box12133_14_gram294
private theorem box12133_14_gram290_checked : box12133_14_gram290.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram289_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram290_run box12133_14_gram290_left_eq box12133_14_gram290_right_eq box12133_14_gram291_checked box12133_14_gram294_checked

private def box12133_14_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram289_right.bind (run row12133Orientation.signs 9 0xa041b580b198b09850989084908140818031))).map Grid.toRows)
private def box12133_14_gram295_run0 : Option (Grid 12) := box12133_14_gram295_run0Rows.map Grid.ofRows
private theorem box12133_14_gram295_run0_eq : (box12133_14_gram289_right.bind (run row12133Orientation.signs 9 0xa041b580b198b09850989084908140818031)) = box12133_14_gram295_run0 := by decide +kernel

private theorem box12133_14_gram295_run : box12133_14_gram289_right.bind (run row12133Orientation.signs 9 0xa041b580b198b09850989084908140818031) = box12133_14_gram295_run0 :=
  box12133_14_gram295_run0_eq

private def box12133_14_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram295_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram295_left : Option (Grid 12) := box12133_14_gram295_leftRows.map Grid.ofRows
private theorem box12133_14_gram295_left_eq : splitChild? row12133Orientation.signs box12133_14_gram295_run0 0 0 4 8 (47559797576208) false = box12133_14_gram295_left := by decide +kernel

private def box12133_14_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram295_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram295_right : Option (Grid 12) := box12133_14_gram295_rightRows.map Grid.ofRows
private theorem box12133_14_gram295_right_eq : splitChild? row12133Orientation.signs box12133_14_gram295_run0 0 0 4 8 (47559797576208) true = box12133_14_gram295_right := by decide +kernel

private def box12133_14_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram295_left.bind (run row12133Orientation.signs 32 0xba41ba21a2b021b0b490b18090b8b098ba85b052b2a1b581213050a990b8a09551a4b052b2a1b581a251a051324054b842a5ba8551a4b581425154b851a454a1b58050a954b851a4a941b58054b851b8b498b198b09891849084ba814381a841))).map Grid.toRows)
private def box12133_14_gram296_run0 : Option (Grid 12) := box12133_14_gram296_run0Rows.map Grid.ofRows
private theorem box12133_14_gram296_run0_eq : (box12133_14_gram295_left.bind (run row12133Orientation.signs 32 0xba41ba21a2b021b0b490b18090b8b098ba85b052b2a1b581213050a990b8a09551a4b052b2a1b581a251a051324054b842a5ba8551a4b581425154b851a454a1b58050a954b851a4a941b58054b851b8b498b198b09891849084ba814381a841)) = box12133_14_gram296_run0 := by decide +kernel

private def box12133_14_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram296_run0.bind (run row12133Orientation.signs 16 0xba41ba21a2b021b0b490b18090b8b098ba85b052b2a1b581213050a990b8a095))).map Grid.toRows)
private def box12133_14_gram296_run32 : Option (Grid 12) := box12133_14_gram296_run32Rows.map Grid.ofRows
private theorem box12133_14_gram296_run32_eq : (box12133_14_gram296_run0.bind (run row12133Orientation.signs 16 0xba41ba21a2b021b0b490b18090b8b098ba85b052b2a1b581213050a990b8a095)) = box12133_14_gram296_run32 := by decide +kernel

private theorem box12133_14_gram296_run : box12133_14_gram295_left.bind (run row12133Orientation.signs 48 0xba41ba21a2b021b0b490b18090b8b098ba85b052b2a1b581213050a990b8a09551a4b052b2a1b581a251a051324054b842a5ba8551a4b581425154b851a454a1b58050a954b851a4a941b58054b851b8b498b198b09891849084ba814381a841) = box12133_14_gram296_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0xba41ba21a2b021b0b490b18090b8b098ba85b052b2a1b581213050a990b8a09551a4b052b2a1b581a251a051324054b842a5ba8551a4b581425154b851a454a1b58050a954b851a4a941b58054b851b8b498b198b09891849084ba814381a841 box12133_14_gram296_run0_eq (box12133_14_gram296_run32_eq)

def box12133_14_gram296 : Tree 12 := .close 48 0xba41ba21a2b021b0b490b18090b8b098ba85b052b2a1b581213050a990b8a09551a4b052b2a1b581a251a051324054b842a5ba8551a4b581425154b851a454a1b58050a954b851a4a941b58054b851b8b498b198b09891849084ba814381a841
private theorem box12133_14_gram296_checked : box12133_14_gram296.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram295_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram296_run (by decide +kernel)

private def box12133_14_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram295_right.bind (run row12133Orientation.signs 7 0xb581b1a451a454b8b498ba85a841))).map Grid.toRows)
private def box12133_14_gram297_run0 : Option (Grid 12) := box12133_14_gram297_run0Rows.map Grid.ofRows
private theorem box12133_14_gram297_run0_eq : (box12133_14_gram295_right.bind (run row12133Orientation.signs 7 0xb581b1a451a454b8b498ba85a841)) = box12133_14_gram297_run0 := by decide +kernel

private theorem box12133_14_gram297_run : box12133_14_gram295_right.bind (run row12133Orientation.signs 7 0xb581b1a451a454b8b498ba85a841) = box12133_14_gram297_run0 :=
  box12133_14_gram297_run0_eq

def box12133_14_gram297 : Tree 12 := .close 7 0xb581b1a451a454b8b498ba85a841
private theorem box12133_14_gram297_checked : box12133_14_gram297.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram295_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram297_run (by decide +kernel)

def box12133_14_gram295 : Tree 12 := .split 9 0xa041b580b198b09850989084908140818031 4 8 (47559797576208) box12133_14_gram296 box12133_14_gram297
private theorem box12133_14_gram295_checked : box12133_14_gram295.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram289_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram295_run box12133_14_gram295_left_eq box12133_14_gram295_right_eq box12133_14_gram296_checked box12133_14_gram297_checked

def box12133_14_gram289 : Tree 12 := .split 0 0x0 1 8 (98946982422611) box12133_14_gram290 box12133_14_gram295
private theorem box12133_14_gram289_checked : box12133_14_gram289.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram288_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram289_run box12133_14_gram289_left_eq box12133_14_gram289_right_eq box12133_14_gram290_checked box12133_14_gram295_checked

private def box12133_14_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram288_right.bind (run row12133Orientation.signs 2 0x91a4a041))).map Grid.toRows)
private def box12133_14_gram298_run0 : Option (Grid 12) := box12133_14_gram298_run0Rows.map Grid.ofRows
private theorem box12133_14_gram298_run0_eq : (box12133_14_gram288_right.bind (run row12133Orientation.signs 2 0x91a4a041)) = box12133_14_gram298_run0 := by decide +kernel

private theorem box12133_14_gram298_run : box12133_14_gram288_right.bind (run row12133Orientation.signs 2 0x91a4a041) = box12133_14_gram298_run0 :=
  box12133_14_gram298_run0_eq

private def box12133_14_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram298_run0 0 0 1 8 (98946982422611) false).map Grid.toRows)
private def box12133_14_gram298_left : Option (Grid 12) := box12133_14_gram298_leftRows.map Grid.ofRows
private theorem box12133_14_gram298_left_eq : splitChild? row12133Orientation.signs box12133_14_gram298_run0 0 0 1 8 (98946982422611) false = box12133_14_gram298_left := by decide +kernel

private def box12133_14_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram298_run0 0 0 1 8 (98946982422611) true).map Grid.toRows)
private def box12133_14_gram298_right : Option (Grid 12) := box12133_14_gram298_rightRows.map Grid.ofRows
private theorem box12133_14_gram298_right_eq : splitChild? row12133Orientation.signs box12133_14_gram298_run0 0 0 1 8 (98946982422611) true = box12133_14_gram298_right := by decide +kernel

private def box12133_14_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram298_left.bind (run row12133Orientation.signs 10 0xb58151a4a3415490b19850989084908140818031))).map Grid.toRows)
private def box12133_14_gram299_run0 : Option (Grid 12) := box12133_14_gram299_run0Rows.map Grid.ofRows
private theorem box12133_14_gram299_run0_eq : (box12133_14_gram298_left.bind (run row12133Orientation.signs 10 0xb58151a4a3415490b19850989084908140818031)) = box12133_14_gram299_run0 := by decide +kernel

private theorem box12133_14_gram299_run : box12133_14_gram298_left.bind (run row12133Orientation.signs 10 0xb58151a4a3415490b19850989084908140818031) = box12133_14_gram299_run0 :=
  box12133_14_gram299_run0_eq

private def box12133_14_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram299_run0 0 0 4 8 (47559797576208) false).map Grid.toRows)
private def box12133_14_gram299_left : Option (Grid 12) := box12133_14_gram299_leftRows.map Grid.ofRows
private theorem box12133_14_gram299_left_eq : splitChild? row12133Orientation.signs box12133_14_gram299_run0 0 0 4 8 (47559797576208) false = box12133_14_gram299_left := by decide +kernel

private def box12133_14_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram299_run0 0 0 4 8 (47559797576208) true).map Grid.toRows)
private def box12133_14_gram299_right : Option (Grid 12) := box12133_14_gram299_rightRows.map Grid.ofRows
private theorem box12133_14_gram299_right_eq : splitChild? row12133Orientation.signs box12133_14_gram299_run0 0 0 4 8 (47559797576208) true = box12133_14_gram299_right := by decide +kernel

private def box12133_14_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram299_left.bind (run row12133Orientation.signs 4 0x108551a454b8b481))).map Grid.toRows)
private def box12133_14_gram300_run0 : Option (Grid 12) := box12133_14_gram300_run0Rows.map Grid.ofRows
private theorem box12133_14_gram300_run0_eq : (box12133_14_gram299_left.bind (run row12133Orientation.signs 4 0x108551a454b8b481)) = box12133_14_gram300_run0 := by decide +kernel

private theorem box12133_14_gram300_run : box12133_14_gram299_left.bind (run row12133Orientation.signs 4 0x108551a454b8b481) = box12133_14_gram300_run0 :=
  box12133_14_gram300_run0_eq

def box12133_14_gram300 : Tree 12 := .close 4 0x108551a454b8b481
private theorem box12133_14_gram300_checked : box12133_14_gram300.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram299_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram300_run (by decide +kernel)

private def box12133_14_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram299_right.bind (run row12133Orientation.signs 10 0xa054a04154a054b8b49850989084a04343814081))).map Grid.toRows)
private def box12133_14_gram301_run0 : Option (Grid 12) := box12133_14_gram301_run0Rows.map Grid.ofRows
private theorem box12133_14_gram301_run0_eq : (box12133_14_gram299_right.bind (run row12133Orientation.signs 10 0xa054a04154a054b8b49850989084a04343814081)) = box12133_14_gram301_run0 := by decide +kernel

private theorem box12133_14_gram301_run : box12133_14_gram299_right.bind (run row12133Orientation.signs 10 0xa054a04154a054b8b49850989084a04343814081) = box12133_14_gram301_run0 :=
  box12133_14_gram301_run0_eq

def box12133_14_gram301 : Tree 12 := .close 10 0xa054a04154a054b8b49850989084a04343814081
private theorem box12133_14_gram301_checked : box12133_14_gram301.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram299_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram301_run (by decide +kernel)

def box12133_14_gram299 : Tree 12 := .split 10 0xb58151a4a3415490b19850989084908140818031 4 8 (47559797576208) box12133_14_gram300 box12133_14_gram301
private theorem box12133_14_gram299_checked : box12133_14_gram299.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram298_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram299_run box12133_14_gram299_left_eq box12133_14_gram299_right_eq box12133_14_gram300_checked box12133_14_gram301_checked

private def box12133_14_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram298_right.bind (run row12133Orientation.signs 26 0xb09890a5a095b052b2a1b5815081a251a05151a9ba8551a4ba81a9415490b580b1985198b09850989184908490814081a8418031))).map Grid.toRows)
private def box12133_14_gram302_run0 : Option (Grid 12) := box12133_14_gram302_run0Rows.map Grid.ofRows
private theorem box12133_14_gram302_run0_eq : (box12133_14_gram298_right.bind (run row12133Orientation.signs 26 0xb09890a5a095b052b2a1b5815081a251a05151a9ba8551a4ba81a9415490b580b1985198b09850989184908490814081a8418031)) = box12133_14_gram302_run0 := by decide +kernel

private theorem box12133_14_gram302_run : box12133_14_gram298_right.bind (run row12133Orientation.signs 26 0xb09890a5a095b052b2a1b5815081a251a05151a9ba8551a4ba81a9415490b580b1985198b09850989184908490814081a8418031) = box12133_14_gram302_run0 :=
  box12133_14_gram302_run0_eq

def box12133_14_gram302 : Tree 12 := .close 26 0xb09890a5a095b052b2a1b5815081a251a05151a9ba8551a4ba81a9415490b580b1985198b09850989184908490814081a8418031
private theorem box12133_14_gram302_checked : box12133_14_gram302.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram298_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram302_run (by decide +kernel)

def box12133_14_gram298 : Tree 12 := .split 2 0x91a4a041 1 8 (98946982422611) box12133_14_gram299 box12133_14_gram302
private theorem box12133_14_gram298_checked : box12133_14_gram298.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram288_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram298_run box12133_14_gram298_left_eq box12133_14_gram298_right_eq box12133_14_gram299_checked box12133_14_gram302_checked

def box12133_14_gram288 : Tree 12 := .split 2 0xb4989184 1 10 (141622774436082) box12133_14_gram289 box12133_14_gram298
private theorem box12133_14_gram288_checked : box12133_14_gram288.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram287_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram288_run box12133_14_gram288_left_eq box12133_14_gram288_right_eq box12133_14_gram289_checked box12133_14_gram298_checked

private def box12133_14_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram287_right.bind (run row12133Orientation.signs 8 0xb580ba84b0849041b49891844081a841))).map Grid.toRows)
private def box12133_14_gram303_run0 : Option (Grid 12) := box12133_14_gram303_run0Rows.map Grid.ofRows
private theorem box12133_14_gram303_run0_eq : (box12133_14_gram287_right.bind (run row12133Orientation.signs 8 0xb580ba84b0849041b49891844081a841)) = box12133_14_gram303_run0 := by decide +kernel

private theorem box12133_14_gram303_run : box12133_14_gram287_right.bind (run row12133Orientation.signs 8 0xb580ba84b0849041b49891844081a841) = box12133_14_gram303_run0 :=
  box12133_14_gram303_run0_eq

private def box12133_14_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram303_run0 0 0 1 10 (141622774436082) false).map Grid.toRows)
private def box12133_14_gram303_left : Option (Grid 12) := box12133_14_gram303_leftRows.map Grid.ofRows
private theorem box12133_14_gram303_left_eq : splitChild? row12133Orientation.signs box12133_14_gram303_run0 0 0 1 10 (141622774436082) false = box12133_14_gram303_left := by decide +kernel

private def box12133_14_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram303_run0 0 0 1 10 (141622774436082) true).map Grid.toRows)
private def box12133_14_gram303_right : Option (Grid 12) := box12133_14_gram303_rightRows.map Grid.ofRows
private theorem box12133_14_gram303_right_eq : splitChild? row12133Orientation.signs box12133_14_gram303_run0 0 0 1 10 (141622774436082) true = box12133_14_gram303_right := by decide +kernel

private def box12133_14_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram303_left.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_14_gram304_run0 : Option (Grid 12) := box12133_14_gram304_run0Rows.map Grid.ofRows
private theorem box12133_14_gram304_run0_eq : (box12133_14_gram303_left.bind (run row12133Orientation.signs 1 0xa041)) = box12133_14_gram304_run0 := by decide +kernel

private theorem box12133_14_gram304_run : box12133_14_gram303_left.bind (run row12133Orientation.signs 1 0xa041) = box12133_14_gram304_run0 :=
  box12133_14_gram304_run0_eq

private def box12133_14_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram304_run0 0 0 1 8 (98946982422611) false).map Grid.toRows)
private def box12133_14_gram304_left : Option (Grid 12) := box12133_14_gram304_leftRows.map Grid.ofRows
private theorem box12133_14_gram304_left_eq : splitChild? row12133Orientation.signs box12133_14_gram304_run0 0 0 1 8 (98946982422611) false = box12133_14_gram304_left := by decide +kernel

private def box12133_14_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_14_gram304_run0 0 0 1 8 (98946982422611) true).map Grid.toRows)
private def box12133_14_gram304_right : Option (Grid 12) := box12133_14_gram304_rightRows.map Grid.ofRows
private theorem box12133_14_gram304_right_eq : splitChild? row12133Orientation.signs box12133_14_gram304_run0 0 0 1 8 (98946982422611) true = box12133_14_gram304_right := by decide +kernel

private def box12133_14_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram304_left.bind (run row12133Orientation.signs 32 0xba2121b02150ba40b240a2105098a0b451a49054b052b271b73154a0425054b8b598ba85a081b5809580b280a8404210b19850989184b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_14_gram305_run0 : Option (Grid 12) := box12133_14_gram305_run0Rows.map Grid.ofRows
private theorem box12133_14_gram305_run0_eq : (box12133_14_gram304_left.bind (run row12133Orientation.signs 32 0xba2121b02150ba40b240a2105098a0b451a49054b052b271b73154a0425054b8b598ba85a081b5809580b280a8404210b19850989184b0849084a0814081a8418031)) = box12133_14_gram305_run0 := by decide +kernel

private def box12133_14_gram305_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram305_run0.bind (run row12133Orientation.signs 1 0xba21))).map Grid.toRows)
private def box12133_14_gram305_run32 : Option (Grid 12) := box12133_14_gram305_run32Rows.map Grid.ofRows
private theorem box12133_14_gram305_run32_eq : (box12133_14_gram305_run0.bind (run row12133Orientation.signs 1 0xba21)) = box12133_14_gram305_run32 := by decide +kernel

private theorem box12133_14_gram305_run : box12133_14_gram304_left.bind (run row12133Orientation.signs 33 0xba2121b02150ba40b240a2105098a0b451a49054b052b271b73154a0425054b8b598ba85a081b5809580b280a8404210b19850989184b0849084a0814081a8418031) = box12133_14_gram305_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xba2121b02150ba40b240a2105098a0b451a49054b052b271b73154a0425054b8b598ba85a081b5809580b280a8404210b19850989184b0849084a0814081a8418031 box12133_14_gram305_run0_eq (box12133_14_gram305_run32_eq)

def box12133_14_gram305 : Tree 12 := .close 33 0xba2121b02150ba40b240a2105098a0b451a49054b052b271b73154a0425054b8b598ba85a081b5809580b280a8404210b19850989184b0849084a0814081a8418031
private theorem box12133_14_gram305_checked : box12133_14_gram305.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram304_left = true :=
  Tree.checkToFrom_close_eq box12133_14_gram305_run (by decide +kernel)

private def box12133_14_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram304_right.bind (run row12133Orientation.signs 26 0xa2b1a25121b02150ba40b1a451a4b052b271ba41b73154b8b5985198ba85b1a4b5809580b2805098ba85b08490844081a8418031))).map Grid.toRows)
private def box12133_14_gram306_run0 : Option (Grid 12) := box12133_14_gram306_run0Rows.map Grid.ofRows
private theorem box12133_14_gram306_run0_eq : (box12133_14_gram304_right.bind (run row12133Orientation.signs 26 0xa2b1a25121b02150ba40b1a451a4b052b271ba41b73154b8b5985198ba85b1a4b5809580b2805098ba85b08490844081a8418031)) = box12133_14_gram306_run0 := by decide +kernel

private theorem box12133_14_gram306_run : box12133_14_gram304_right.bind (run row12133Orientation.signs 26 0xa2b1a25121b02150ba40b1a451a4b052b271ba41b73154b8b5985198ba85b1a4b5809580b2805098ba85b08490844081a8418031) = box12133_14_gram306_run0 :=
  box12133_14_gram306_run0_eq

def box12133_14_gram306 : Tree 12 := .close 26 0xa2b1a25121b02150ba40b1a451a4b052b271ba41b73154b8b5985198ba85b1a4b5809580b2805098ba85b08490844081a8418031
private theorem box12133_14_gram306_checked : box12133_14_gram306.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram304_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram306_run (by decide +kernel)

def box12133_14_gram304 : Tree 12 := .split 1 0xa041 1 8 (98946982422611) box12133_14_gram305 box12133_14_gram306
private theorem box12133_14_gram304_checked : box12133_14_gram304.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram303_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram304_run box12133_14_gram304_left_eq box12133_14_gram304_right_eq box12133_14_gram305_checked box12133_14_gram306_checked

private def box12133_14_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram303_right.bind (run row12133Orientation.signs 18 0xa2b1b2a1a2712130321021a771b372b1ba41b731b1a471b3ba85b1a4a840ba85a841a041))).map Grid.toRows)
private def box12133_14_gram307_run0 : Option (Grid 12) := box12133_14_gram307_run0Rows.map Grid.ofRows
private theorem box12133_14_gram307_run0_eq : (box12133_14_gram303_right.bind (run row12133Orientation.signs 18 0xa2b1b2a1a2712130321021a771b372b1ba41b731b1a471b3ba85b1a4a840ba85a841a041)) = box12133_14_gram307_run0 := by decide +kernel

private theorem box12133_14_gram307_run : box12133_14_gram303_right.bind (run row12133Orientation.signs 18 0xa2b1b2a1a2712130321021a771b372b1ba41b731b1a471b3ba85b1a4a840ba85a841a041) = box12133_14_gram307_run0 :=
  box12133_14_gram307_run0_eq

def box12133_14_gram307 : Tree 12 := .close 18 0xa2b1b2a1a2712130321021a771b372b1ba41b731b1a471b3ba85b1a4a840ba85a841a041
private theorem box12133_14_gram307_checked : box12133_14_gram307.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram303_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram307_run (by decide +kernel)

def box12133_14_gram303 : Tree 12 := .split 8 0xb580ba84b0849041b49891844081a841 1 10 (141622774436082) box12133_14_gram304 box12133_14_gram307
private theorem box12133_14_gram303_checked : box12133_14_gram303.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram287_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram303_run box12133_14_gram303_left_eq box12133_14_gram303_right_eq box12133_14_gram304_checked box12133_14_gram307_checked

def box12133_14_gram287 : Tree 12 := .split 3 0x904140818031 4 8 (66341232893706) box12133_14_gram288 box12133_14_gram303
private theorem box12133_14_gram287_checked : box12133_14_gram287.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram273_right = true :=
  Tree.checkToFrom_split_eq box12133_14_gram287_run box12133_14_gram287_left_eq box12133_14_gram287_right_eq box12133_14_gram288_checked box12133_14_gram303_checked

def box12133_14_gram273 : Tree 12 := .split 0 0x0 1 8 (76870494558632) box12133_14_gram274 box12133_14_gram287
private theorem box12133_14_gram273_checked : box12133_14_gram273.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram272_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram273_run box12133_14_gram273_left_eq box12133_14_gram273_right_eq box12133_14_gram274_checked box12133_14_gram287_checked

private def box12133_14_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram272_right.bind (run row12133Orientation.signs 32 0xb731b721b32121303210b19821b791a472a371a38173b17287b1a371b271a941b7312130321091b8b19821b791a4a1b372a371a3b172ba71a371b271a941b7312130321091b8b19891a4a1b372a3b1a371a3ba71a371a9412130321091b891a4a1b371a3b173ba71a371a9412130321091b8b19891a4a1b371a3b173ba71a371a1b371a3b173ba71a371a1b371a3b173ba71a37171a3b173a371ba3171a3a371b19821a791a471a3a371))).map Grid.toRows)
private def box12133_14_gram308_run0 : Option (Grid 12) := box12133_14_gram308_run0Rows.map Grid.ofRows
private theorem box12133_14_gram308_run0_eq : (box12133_14_gram272_right.bind (run row12133Orientation.signs 32 0xb731b721b32121303210b19821b791a472a371a38173b17287b1a371b271a941b7312130321091b8b19821b791a4a1b372a371a3b172ba71a371b271a941b7312130321091b8b19891a4a1b372a3b1a371a3ba71a371a9412130321091b891a4a1b371a3b173ba71a371a9412130321091b8b19891a4a1b371a3b173ba71a371a1b371a3b173ba71a371a1b371a3b173ba71a37171a3b173a371ba3171a3a371b19821a791a471a3a371)) = box12133_14_gram308_run0 := by decide +kernel

private def box12133_14_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram308_run0.bind (run row12133Orientation.signs 32 0xb731b721b32121303210b19821b791a472a371a38173b17287b1a371b271a941b7312130321091b8b19821b791a4a1b372a371a3b172ba71a371b271a941b7312130321091b8b19891a4a1b372a3b1a371a3ba71a371a9412130321091b891a4a1b371a3b173ba71a371))).map Grid.toRows)
private def box12133_14_gram308_run32 : Option (Grid 12) := box12133_14_gram308_run32Rows.map Grid.ofRows
private theorem box12133_14_gram308_run32_eq : (box12133_14_gram308_run0.bind (run row12133Orientation.signs 32 0xb731b721b32121303210b19821b791a472a371a38173b17287b1a371b271a941b7312130321091b8b19821b791a4a1b372a371a3b172ba71a371b271a941b7312130321091b8b19891a4a1b372a3b1a371a3ba71a371a9412130321091b891a4a1b371a3b173ba71a371)) = box12133_14_gram308_run32 := by decide +kernel

private def box12133_14_gram308_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram308_run32.bind (run row12133Orientation.signs 21 0xb731b721b32121303210b19821b791a472a371a38173b17287b1a371b271a941b7312130321091b8b198))).map Grid.toRows)
private def box12133_14_gram308_run64 : Option (Grid 12) := box12133_14_gram308_run64Rows.map Grid.ofRows
private theorem box12133_14_gram308_run64_eq : (box12133_14_gram308_run32.bind (run row12133Orientation.signs 21 0xb731b721b32121303210b19821b791a472a371a38173b17287b1a371b271a941b7312130321091b8b198)) = box12133_14_gram308_run64 := by decide +kernel

private theorem box12133_14_gram308_run : box12133_14_gram272_right.bind (run row12133Orientation.signs 85 0xb731b721b32121303210b19821b791a472a371a38173b17287b1a371b271a941b7312130321091b8b19821b791a4a1b372a371a3b172ba71a371b271a941b7312130321091b8b19891a4a1b372a3b1a371a3ba71a371a9412130321091b891a4a1b371a3b173ba71a371a9412130321091b8b19891a4a1b371a3b173ba71a371a1b371a3b173ba71a371a1b371a3b173ba71a37171a3b173a371ba3171a3a371b19821a791a471a3a371) = box12133_14_gram308_run64 :=
  run_from_eq row12133Orientation.signs 32 53 0xb731b721b32121303210b19821b791a472a371a38173b17287b1a371b271a941b7312130321091b8b19821b791a4a1b372a371a3b172ba71a371b271a941b7312130321091b8b19891a4a1b372a3b1a371a3ba71a371a9412130321091b891a4a1b371a3b173ba71a371a9412130321091b8b19891a4a1b371a3b173ba71a371a1b371a3b173ba71a371a1b371a3b173ba71a37171a3b173a371ba3171a3a371b19821a791a471a3a371 box12133_14_gram308_run0_eq (run_from_eq row12133Orientation.signs 32 21 0xb731b721b32121303210b19821b791a472a371a38173b17287b1a371b271a941b7312130321091b8b19821b791a4a1b372a371a3b172ba71a371b271a941b7312130321091b8b19891a4a1b372a3b1a371a3ba71a371a9412130321091b891a4a1b371a3b173ba71a371 box12133_14_gram308_run32_eq (box12133_14_gram308_run64_eq))

def box12133_14_gram308 : Tree 12 := .close 85 0xb731b721b32121303210b19821b791a472a371a38173b17287b1a371b271a941b7312130321091b8b19821b791a4a1b372a371a3b172ba71a371b271a941b7312130321091b8b19891a4a1b372a3b1a371a3ba71a371a9412130321091b891a4a1b371a3b173ba71a371a9412130321091b8b19891a4a1b371a3b173ba71a371a1b371a3b173ba71a371a1b371a3b173ba71a37171a3b173a371ba3171a3a371b19821a791a471a3a371
private theorem box12133_14_gram308_checked : box12133_14_gram308.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram272_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram308_run (by decide +kernel)

def box12133_14_gram272 : Tree 12 := .split 0 0x0 1 10 (164191656871557) box12133_14_gram273 box12133_14_gram308
private theorem box12133_14_gram272_checked : box12133_14_gram272.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram271_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram272_run box12133_14_gram272_left_eq box12133_14_gram272_right_eq box12133_14_gram273_checked box12133_14_gram308_checked

private def box12133_14_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_14_gram271_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_14_gram309_run0 : Option (Grid 12) := box12133_14_gram309_run0Rows.map Grid.ofRows
private theorem box12133_14_gram309_run0_eq : (box12133_14_gram271_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498)) = box12133_14_gram309_run0 := by decide +kernel

private theorem box12133_14_gram309_run : box12133_14_gram271_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498) = box12133_14_gram309_run0 :=
  box12133_14_gram309_run0_eq

def box12133_14_gram309 : Tree 12 := .close 8 0x84b9b49884b9b49884b9b49884b9b498
private theorem box12133_14_gram309_checked : box12133_14_gram309.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram271_right = true :=
  Tree.checkToFrom_close_eq box12133_14_gram309_run (by decide +kernel)

def box12133_14_gram271 : Tree 12 := .split 0 0x0 4 8 (103904103528703) box12133_14_gram272 box12133_14_gram309
theorem box12133_14_gram271_checked : box12133_14_gram271.checkToFrom row12133Orientation.signs (fun _ => false) box12133_14_gram270_left = true :=
  Tree.checkToFrom_split_eq box12133_14_gram271_run box12133_14_gram271_left_eq box12133_14_gram271_right_eq box12133_14_gram272_checked box12133_14_gram309_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
