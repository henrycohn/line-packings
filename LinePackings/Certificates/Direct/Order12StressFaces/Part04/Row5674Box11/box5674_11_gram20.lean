module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box11.Bounds

/-! # Gram checks for row 5674 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_11_gram20_run : box5674_11_gram19_left.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram19_left :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram19_left

private def box5674_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram19_left 0 0 3 9 (-168729372241423) false).map Grid.toRows)
private def box5674_11_gram20_left : Option (Grid 12) := box5674_11_gram20_leftRows.map Grid.ofRows
private theorem box5674_11_gram20_left_eq : splitChild? row5674Orientation.signs box5674_11_gram19_left 0 0 3 9 (-168729372241423) false = box5674_11_gram20_left := by decide +kernel

private def box5674_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram19_left 0 0 3 9 (-168729372241423) true).map Grid.toRows)
private def box5674_11_gram20_right : Option (Grid 12) := box5674_11_gram20_rightRows.map Grid.ofRows
private theorem box5674_11_gram20_right_eq : splitChild? row5674Orientation.signs box5674_11_gram19_left 0 0 3 9 (-168729372241423) true = box5674_11_gram20_right := by decide +kernel

private def box5674_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram20_left.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173b24371439043804343914291926183418041403142304210917381437143839143914031409391739063814371434391))).map Grid.toRows)
private def box5674_11_gram21_run0 : Option (Grid 12) := box5674_11_gram21_run0Rows.map Grid.ofRows
private theorem box5674_11_gram21_run0_eq : (box5674_11_gram20_left.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173b24371439043804343914291926183418041403142304210917381437143839143914031409391739063814371434391)) = box5674_11_gram21_run0 := by decide +kernel

private def box5674_11_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram21_run0.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173b243714390438043439142919261834180414031423042109173814371438391))).map Grid.toRows)
private def box5674_11_gram21_run8 : Option (Grid 12) := box5674_11_gram21_run8Rows.map Grid.ofRows
private theorem box5674_11_gram21_run8_eq : (box5674_11_gram21_run0.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173b243714390438043439142919261834180414031423042109173814371438391)) = box5674_11_gram21_run8 := by decide +kernel

private def box5674_11_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram21_run8.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173b2437143904380434391429192618341))).map Grid.toRows)
private def box5674_11_gram21_run16 : Option (Grid 12) := box5674_11_gram21_run16Rows.map Grid.ofRows
private theorem box5674_11_gram21_run16_eq : (box5674_11_gram21_run8.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173b2437143904380434391429192618341)) = box5674_11_gram21_run16 := by decide +kernel

private def box5674_11_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram21_run16.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173))).map Grid.toRows)
private def box5674_11_gram21_run24 : Option (Grid 12) := box5674_11_gram21_run24Rows.map Grid.ofRows
private theorem box5674_11_gram21_run24_eq : (box5674_11_gram21_run16.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173)) = box5674_11_gram21_run24 := by decide +kernel

private def box5674_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram21_run24.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b0624391))).map Grid.toRows)
private def box5674_11_gram21_run32 : Option (Grid 12) := box5674_11_gram21_run32Rows.map Grid.ofRows
private theorem box5674_11_gram21_run32_eq : (box5674_11_gram21_run24.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b0624391)) = box5674_11_gram21_run32 := by decide +kernel

private def box5674_11_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram21_run32.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b4308194))).map Grid.toRows)
private def box5674_11_gram21_run40 : Option (Grid 12) := box5674_11_gram21_run40Rows.map Grid.ofRows
private theorem box5674_11_gram21_run40_eq : (box5674_11_gram21_run32.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b4308194)) = box5674_11_gram21_run40 := by decide +kernel

private def box5674_11_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram21_run40.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162))).map Grid.toRows)
private def box5674_11_gram21_run48 : Option (Grid 12) := box5674_11_gram21_run48Rows.map Grid.ofRows
private theorem box5674_11_gram21_run48_eq : (box5674_11_gram21_run40.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162)) = box5674_11_gram21_run48 := by decide +kernel

private def box5674_11_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram21_run48.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190))).map Grid.toRows)
private def box5674_11_gram21_run56 : Option (Grid 12) := box5674_11_gram21_run56Rows.map Grid.ofRows
private theorem box5674_11_gram21_run56_eq : (box5674_11_gram21_run48.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190)) = box5674_11_gram21_run56 := by decide +kernel

private def box5674_11_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram21_run56.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6))).map Grid.toRows)
private def box5674_11_gram21_run64 : Option (Grid 12) := box5674_11_gram21_run64Rows.map Grid.ofRows
private theorem box5674_11_gram21_run64_eq : (box5674_11_gram21_run56.bind (run row5674Orientation.signs 8 0xb184b1626132b291b4302130321081b921b6)) = box5674_11_gram21_run64 := by decide +kernel

private def box5674_11_gram21_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram21_run64.bind (run row5674Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5674_11_gram21_run72 : Option (Grid 12) := box5674_11_gram21_run72Rows.map Grid.ofRows
private theorem box5674_11_gram21_run72_eq : (box5674_11_gram21_run64.bind (run row5674Orientation.signs 1 0xb184)) = box5674_11_gram21_run72 := by decide +kernel

private theorem box5674_11_gram21_run : box5674_11_gram20_left.bind (run row5674Orientation.signs 73 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173b24371439043804343914291926183418041403142304210917381437143839143914031409391739063814371434391) = box5674_11_gram21_run72 :=
  run_from_eq row5674Orientation.signs 8 65 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173b24371439043804343914291926183418041403142304210917381437143839143914031409391739063814371434391 box5674_11_gram21_run0_eq (run_from_eq row5674Orientation.signs 8 57 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173b243714390438043439142919261834180414031423042109173814371438391 box5674_11_gram21_run8_eq (run_from_eq row5674Orientation.signs 8 49 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173b2437143904380434391429192618341 box5674_11_gram21_run16_eq (run_from_eq row5674Orientation.signs 8 41 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173 box5674_11_gram21_run24_eq (run_from_eq row5674Orientation.signs 8 33 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b0624391 box5674_11_gram21_run32_eq (run_from_eq row5674Orientation.signs 8 25 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b4308194 box5674_11_gram21_run40_eq (run_from_eq row5674Orientation.signs 8 17 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162 box5674_11_gram21_run48_eq (run_from_eq row5674Orientation.signs 8 9 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190 box5674_11_gram21_run56_eq (run_from_eq row5674Orientation.signs 8 1 0xb184b1626132b291b4302130321081b921b6 box5674_11_gram21_run64_eq (box5674_11_gram21_run72_eq)))))))))

def box5674_11_gram21 : Tree 12 := .close 73 0xb184b1626132b291b4302130321081b921b6b396b184b062b291b961926132612190b4308194b18491739063b9437143b162b06243916091934121909870b430819491739063b243714390438043b062439142916091926193414031987042309173b24371439043804343914291926183418041403142304210917381437143839143914031409391739063814371434391
private theorem box5674_11_gram21_checked : box5674_11_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram20_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram21_run (by decide +kernel)

private def box5674_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram20_right.bind (run row5674Orientation.signs 2 0x76939063))).map Grid.toRows)
private def box5674_11_gram22_run0 : Option (Grid 12) := box5674_11_gram22_run0Rows.map Grid.ofRows
private theorem box5674_11_gram22_run0_eq : (box5674_11_gram20_right.bind (run row5674Orientation.signs 2 0x76939063)) = box5674_11_gram22_run0 := by decide +kernel

private theorem box5674_11_gram22_run : box5674_11_gram20_right.bind (run row5674Orientation.signs 2 0x76939063) = box5674_11_gram22_run0 :=
  box5674_11_gram22_run0_eq

private def box5674_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram22_run0 0 0 7 9 (-139699185165479) false).map Grid.toRows)
private def box5674_11_gram22_left : Option (Grid 12) := box5674_11_gram22_leftRows.map Grid.ofRows
private theorem box5674_11_gram22_left_eq : splitChild? row5674Orientation.signs box5674_11_gram22_run0 0 0 7 9 (-139699185165479) false = box5674_11_gram22_left := by decide +kernel

private def box5674_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram22_run0 0 0 7 9 (-139699185165479) true).map Grid.toRows)
private def box5674_11_gram22_right : Option (Grid 12) := box5674_11_gram22_rightRows.map Grid.ofRows
private theorem box5674_11_gram22_right_eq : splitChild? row5674Orientation.signs box5674_11_gram22_run0 0 0 7 9 (-139699185165479) true = box5674_11_gram22_right := by decide +kernel

private def box5674_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram22_left.bind (run row5674Orientation.signs 3 0xa063a697a397))).map Grid.toRows)
private def box5674_11_gram23_run0 : Option (Grid 12) := box5674_11_gram23_run0Rows.map Grid.ofRows
private theorem box5674_11_gram23_run0_eq : (box5674_11_gram22_left.bind (run row5674Orientation.signs 3 0xa063a697a397)) = box5674_11_gram23_run0 := by decide +kernel

private theorem box5674_11_gram23_run : box5674_11_gram22_left.bind (run row5674Orientation.signs 3 0xa063a697a397) = box5674_11_gram23_run0 :=
  box5674_11_gram23_run0_eq

private def box5674_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram23_run0 0 0 1 9 (46168416962190) false).map Grid.toRows)
private def box5674_11_gram23_left : Option (Grid 12) := box5674_11_gram23_leftRows.map Grid.ofRows
private theorem box5674_11_gram23_left_eq : splitChild? row5674Orientation.signs box5674_11_gram23_run0 0 0 1 9 (46168416962190) false = box5674_11_gram23_left := by decide +kernel

private def box5674_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram23_run0 0 0 1 9 (46168416962190) true).map Grid.toRows)
private def box5674_11_gram23_right : Option (Grid 12) := box5674_11_gram23_rightRows.map Grid.ofRows
private theorem box5674_11_gram23_right_eq : splitChild? row5674Orientation.signs box5674_11_gram23_run0 0 0 1 9 (46168416962190) true = box5674_11_gram23_right := by decide +kernel

private def box5674_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram23_left.bind (run row5674Orientation.signs 8 0x95b8987080919870819480919870819480919870819480919870b93280418031403181947194b2934391409192619870))).map Grid.toRows)
private def box5674_11_gram24_run0 : Option (Grid 12) := box5674_11_gram24_run0Rows.map Grid.ofRows
private theorem box5674_11_gram24_run0_eq : (box5674_11_gram23_left.bind (run row5674Orientation.signs 8 0x95b8987080919870819480919870819480919870819480919870b93280418031403181947194b2934391409192619870)) = box5674_11_gram24_run0 := by decide +kernel

private def box5674_11_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram24_run0.bind (run row5674Orientation.signs 8 0x95b8987080919870819480919870819480919870819480919870b93280418031))).map Grid.toRows)
private def box5674_11_gram24_run8 : Option (Grid 12) := box5674_11_gram24_run8Rows.map Grid.ofRows
private theorem box5674_11_gram24_run8_eq : (box5674_11_gram24_run0.bind (run row5674Orientation.signs 8 0x95b8987080919870819480919870819480919870819480919870b93280418031)) = box5674_11_gram24_run8 := by decide +kernel

private def box5674_11_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram24_run8.bind (run row5674Orientation.signs 8 0x95b89870809198708194809198708194))).map Grid.toRows)
private def box5674_11_gram24_run16 : Option (Grid 12) := box5674_11_gram24_run16Rows.map Grid.ofRows
private theorem box5674_11_gram24_run16_eq : (box5674_11_gram24_run8.bind (run row5674Orientation.signs 8 0x95b89870809198708194809198708194)) = box5674_11_gram24_run16 := by decide +kernel

private theorem box5674_11_gram24_run : box5674_11_gram23_left.bind (run row5674Orientation.signs 24 0x95b8987080919870819480919870819480919870819480919870b93280418031403181947194b2934391409192619870) = box5674_11_gram24_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x95b8987080919870819480919870819480919870819480919870b93280418031403181947194b2934391409192619870 box5674_11_gram24_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x95b8987080919870819480919870819480919870819480919870b93280418031 box5674_11_gram24_run8_eq (box5674_11_gram24_run16_eq))

private def box5674_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram24_run16 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5674_11_gram24_left : Option (Grid 12) := box5674_11_gram24_leftRows.map Grid.ofRows
private theorem box5674_11_gram24_left_eq : splitChild? row5674Orientation.signs box5674_11_gram24_run16 0 0 3 9 (-148983501351281) false = box5674_11_gram24_left := by decide +kernel

private def box5674_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram24_run16 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5674_11_gram24_right : Option (Grid 12) := box5674_11_gram24_rightRows.map Grid.ofRows
private theorem box5674_11_gram24_right_eq : splitChild? row5674Orientation.signs box5674_11_gram24_run16 0 0 3 9 (-148983501351281) true = box5674_11_gram24_right := by decide +kernel

private def box5674_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram24_left.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210b396a2b3b2a3ba93a693b263b932a29140919261326140312190a397a097b396a176a2957693b293a193906343919031))).map Grid.toRows)
private def box5674_11_gram25_run0 : Option (Grid 12) := box5674_11_gram25_run0Rows.map Grid.ofRows
private theorem box5674_11_gram25_run0_eq : (box5674_11_gram24_left.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210b396a2b3b2a3ba93a693b263b932a29140919261326140312190a397a097b396a176a2957693b293a193906343919031)) = box5674_11_gram25_run0 := by decide +kernel

private def box5674_11_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram25_run0.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210b396a2b3b2a3ba93a693b263b932a29140919261326140312190a397a097b396))).map Grid.toRows)
private def box5674_11_gram25_run8 : Option (Grid 12) := box5674_11_gram25_run8Rows.map Grid.ofRows
private theorem box5674_11_gram25_run8_eq : (box5674_11_gram25_run0.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210b396a2b3b2a3ba93a693b263b932a29140919261326140312190a397a097b396)) = box5674_11_gram25_run8 := by decide +kernel

private def box5674_11_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram25_run8.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210b396a2b3b2a3ba93a693b263b932a291))).map Grid.toRows)
private def box5674_11_gram25_run16 : Option (Grid 12) := box5674_11_gram25_run16Rows.map Grid.ofRows
private theorem box5674_11_gram25_run16_eq : (box5674_11_gram25_run8.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210b396a2b3b2a3ba93a693b263b932a291)) = box5674_11_gram25_run16 := by decide +kernel

private def box5674_11_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram25_run16.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210))).map Grid.toRows)
private def box5674_11_gram25_run24 : Option (Grid 12) := box5674_11_gram25_run24Rows.map Grid.ofRows
private theorem box5674_11_gram25_run24_eq : (box5674_11_gram25_run16.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210)) = box5674_11_gram25_run24 := by decide +kernel

private def box5674_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram25_run24.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2))).map Grid.toRows)
private def box5674_11_gram25_run32 : Option (Grid 12) := box5674_11_gram25_run32Rows.map Grid.ofRows
private theorem box5674_11_gram25_run32_eq : (box5674_11_gram25_run24.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2)) = box5674_11_gram25_run32 := by decide +kernel

private def box5674_11_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram25_run32.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210))).map Grid.toRows)
private def box5674_11_gram25_run40 : Option (Grid 12) := box5674_11_gram25_run40Rows.map Grid.ofRows
private theorem box5674_11_gram25_run40_eq : (box5674_11_gram25_run32.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210)) = box5674_11_gram25_run40 := by decide +kernel

private def box5674_11_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram25_run40.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062))).map Grid.toRows)
private def box5674_11_gram25_run48 : Option (Grid 12) := box5674_11_gram25_run48Rows.map Grid.ofRows
private theorem box5674_11_gram25_run48_eq : (box5674_11_gram25_run40.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062)) = box5674_11_gram25_run48 := by decide +kernel

private def box5674_11_gram25_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram25_run48.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190))).map Grid.toRows)
private def box5674_11_gram25_run56 : Option (Grid 12) := box5674_11_gram25_run56Rows.map Grid.ofRows
private theorem box5674_11_gram25_run56_eq : (box5674_11_gram25_run48.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190)) = box5674_11_gram25_run56 := by decide +kernel

private def box5674_11_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram25_run56.bind (run row5674Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box5674_11_gram25_run64 : Option (Grid 12) := box5674_11_gram25_run64Rows.map Grid.ofRows
private theorem box5674_11_gram25_run64_eq : (box5674_11_gram25_run56.bind (run row5674Orientation.signs 2 0x30b1b031)) = box5674_11_gram25_run64 := by decide +kernel

private theorem box5674_11_gram25_run : box5674_11_gram24_left.bind (run row5674Orientation.signs 66 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210b396a2b3b2a3ba93a693b263b932a29140919261326140312190a397a097b396a176a2957693b293a193906343919031) = box5674_11_gram25_run64 :=
  run_from_eq row5674Orientation.signs 8 58 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210b396a2b3b2a3ba93a693b263b932a29140919261326140312190a397a097b396a176a2957693b293a193906343919031 box5674_11_gram25_run0_eq (run_from_eq row5674Orientation.signs 8 50 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210b396a2b3b2a3ba93a693b263b932a29140919261326140312190a397a097b396 box5674_11_gram25_run8_eq (run_from_eq row5674Orientation.signs 8 42 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210b396a2b3b2a3ba93a693b263b932a291 box5674_11_gram25_run16_eq (run_from_eq row5674Orientation.signs 8 34 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210 box5674_11_gram25_run24_eq (run_from_eq row5674Orientation.signs 8 26 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2 box5674_11_gram25_run32_eq (run_from_eq row5674Orientation.signs 8 18 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210 box5674_11_gram25_run40_eq (run_from_eq row5674Orientation.signs 8 10 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062 box5674_11_gram25_run48_eq (run_from_eq row5674Orientation.signs 8 2 0x30b1b031b130b396b184b062b291b961b9212190 box5674_11_gram25_run56_eq (box5674_11_gram25_run64_eq))))))))

def box5674_11_gram25 : Tree 12 := .close 66 0x30b1b031b130b396b184b062b291b961b9212190b430b396b184b2a3ba939063b162b062b9326032a291926132612190b4303210b0a6b396a295a1b3b2a3ba93906395a2b162b062b932a1326032326121903210b396a2b3b2a3ba93a693b263b932a29140919261326140312190a397a097b396a176a2957693b293a193906343919031
private theorem box5674_11_gram25_checked : box5674_11_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram25_run (by decide +kernel)

private def box5674_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram24_right.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3ba93b932329195212130321051a9b3963296a29551b3b2a3ba93b162b932a13292612130a12095b8a397a097b3963296a295b293a293b9329031))).map Grid.toRows)
private def box5674_11_gram26_run0 : Option (Grid 12) := box5674_11_gram26_run0Rows.map Grid.ofRows
private theorem box5674_11_gram26_run0_eq : (box5674_11_gram24_right.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3ba93b932329195212130321051a9b3963296a29551b3b2a3ba93b162b932a13292612130a12095b8a397a097b3963296a295b293a293b9329031)) = box5674_11_gram26_run0 := by decide +kernel

private def box5674_11_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram26_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3ba93b932329195212130321051a9b3963296a29551b3b2a3ba93b162b932a13292612130a12095b8a397))).map Grid.toRows)
private def box5674_11_gram26_run8 : Option (Grid 12) := box5674_11_gram26_run8Rows.map Grid.ofRows
private theorem box5674_11_gram26_run8_eq : (box5674_11_gram26_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3ba93b932329195212130321051a9b3963296a29551b3b2a3ba93b162b932a13292612130a12095b8a397)) = box5674_11_gram26_run8 := by decide +kernel

private def box5674_11_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram26_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3ba93b932329195212130321051a9b3963296a29551b3b2a3ba93))).map Grid.toRows)
private def box5674_11_gram26_run16 : Option (Grid 12) := box5674_11_gram26_run16Rows.map Grid.ofRows
private theorem box5674_11_gram26_run16_eq : (box5674_11_gram26_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3ba93b932329195212130321051a9b3963296a29551b3b2a3ba93)) = box5674_11_gram26_run16 := by decide +kernel

private def box5674_11_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram26_run16.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3ba93b932329195212130))).map Grid.toRows)
private def box5674_11_gram26_run24 : Option (Grid 12) := box5674_11_gram26_run24Rows.map Grid.ofRows
private theorem box5674_11_gram26_run24_eq : (box5674_11_gram26_run16.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3ba93b932329195212130)) = box5674_11_gram26_run24 := by decide +kernel

private def box5674_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram26_run24.bind (run row5674Orientation.signs 1 0x3296))).map Grid.toRows)
private def box5674_11_gram26_run32 : Option (Grid 12) := box5674_11_gram26_run32Rows.map Grid.ofRows
private theorem box5674_11_gram26_run32_eq : (box5674_11_gram26_run24.bind (run row5674Orientation.signs 1 0x3296)) = box5674_11_gram26_run32 := by decide +kernel

private theorem box5674_11_gram26_run : box5674_11_gram24_right.bind (run row5674Orientation.signs 33 0x329692a5a2b3b2a3ba93b932329195212130321051a9b3963296a29551b3b2a3ba93b162b932a13292612130a12095b8a397a097b3963296a295b293a293b9329031) = box5674_11_gram26_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0x329692a5a2b3b2a3ba93b932329195212130321051a9b3963296a29551b3b2a3ba93b162b932a13292612130a12095b8a397a097b3963296a295b293a293b9329031 box5674_11_gram26_run0_eq (run_from_eq row5674Orientation.signs 8 17 0x329692a5a2b3b2a3ba93b932329195212130321051a9b3963296a29551b3b2a3ba93b162b932a13292612130a12095b8a397 box5674_11_gram26_run8_eq (run_from_eq row5674Orientation.signs 8 9 0x329692a5a2b3b2a3ba93b932329195212130321051a9b3963296a29551b3b2a3ba93 box5674_11_gram26_run16_eq (run_from_eq row5674Orientation.signs 8 1 0x329692a5a2b3b2a3ba93b932329195212130 box5674_11_gram26_run24_eq (box5674_11_gram26_run32_eq))))

def box5674_11_gram26 : Tree 12 := .close 33 0x329692a5a2b3b2a3ba93b932329195212130321051a9b3963296a29551b3b2a3ba93b162b932a13292612130a12095b8a397a097b3963296a295b293a293b9329031
private theorem box5674_11_gram26_checked : box5674_11_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram26_run (by decide +kernel)

def box5674_11_gram24 : Tree 12 := .split 24 0x95b8987080919870819480919870819480919870819480919870b93280418031403181947194b2934391409192619870 3 9 (-148983501351281) box5674_11_gram25 box5674_11_gram26
private theorem box5674_11_gram24_checked : box5674_11_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram24_run box5674_11_gram24_left_eq box5674_11_gram24_right_eq box5674_11_gram25_checked box5674_11_gram26_checked

private def box5674_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram23_right.bind (run row5674Orientation.signs 4 0x80414031a2954391))).map Grid.toRows)
private def box5674_11_gram27_run0 : Option (Grid 12) := box5674_11_gram27_run0Rows.map Grid.ofRows
private theorem box5674_11_gram27_run0_eq : (box5674_11_gram23_right.bind (run row5674Orientation.signs 4 0x80414031a2954391)) = box5674_11_gram27_run0 := by decide +kernel

private theorem box5674_11_gram27_run : box5674_11_gram23_right.bind (run row5674Orientation.signs 4 0x80414031a2954391) = box5674_11_gram27_run0 :=
  box5674_11_gram27_run0_eq

private def box5674_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram27_run0 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5674_11_gram27_left : Option (Grid 12) := box5674_11_gram27_leftRows.map Grid.ofRows
private theorem box5674_11_gram27_left_eq : splitChild? row5674Orientation.signs box5674_11_gram27_run0 0 0 3 9 (-148983501351281) false = box5674_11_gram27_left := by decide +kernel

private def box5674_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram27_run0 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5674_11_gram27_right : Option (Grid 12) := box5674_11_gram27_rightRows.map Grid.ofRows
private theorem box5674_11_gram27_right_eq : splitChild? row5674Orientation.signs box5674_11_gram27_run0 0 0 3 9 (-148983501351281) true = box5674_11_gram27_right := by decide +kernel

private def box5674_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram27_left.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6b3968194b243b062b9324291409132618041429021909870a697a097b3967693b293609390638043b932439140919031))).map Grid.toRows)
private def box5674_11_gram28_run0 : Option (Grid 12) := box5674_11_gram28_run0Rows.map Grid.ofRows
private theorem box5674_11_gram28_run0_eq : (box5674_11_gram27_left.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6b3968194b243b062b9324291409132618041429021909870a697a097b3967693b293609390638043b932439140919031)) = box5674_11_gram28_run0 := by decide +kernel

private def box5674_11_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram28_run0.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6b3968194b243b062b9324291409132618041429021909870a697a097b3967693))).map Grid.toRows)
private def box5674_11_gram28_run8 : Option (Grid 12) := box5674_11_gram28_run8Rows.map Grid.ofRows
private theorem box5674_11_gram28_run8_eq : (box5674_11_gram28_run0.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6b3968194b243b062b9324291409132618041429021909870a697a097b3967693)) = box5674_11_gram28_run8 := by decide +kernel

private def box5674_11_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram28_run8.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6b3968194b243b062b932429140913261))).map Grid.toRows)
private def box5674_11_gram28_run16 : Option (Grid 12) := box5674_11_gram28_run16Rows.map Grid.ofRows
private theorem box5674_11_gram28_run16_eq : (box5674_11_gram28_run8.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6b3968194b243b062b932429140913261)) = box5674_11_gram28_run16 := by decide +kernel

private def box5674_11_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram28_run16.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6))).map Grid.toRows)
private def box5674_11_gram28_run24 : Option (Grid 12) := box5674_11_gram28_run24Rows.map Grid.ofRows
private theorem box5674_11_gram28_run24_eq : (box5674_11_gram28_run16.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6)) = box5674_11_gram28_run24 := by decide +kernel

private def box5674_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram28_run24.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430))).map Grid.toRows)
private def box5674_11_gram28_run32 : Option (Grid 12) := box5674_11_gram28_run32Rows.map Grid.ofRows
private theorem box5674_11_gram28_run32_eq : (box5674_11_gram28_run24.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430)) = box5674_11_gram28_run32 := by decide +kernel

private def box5674_11_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram28_run32.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b396))).map Grid.toRows)
private def box5674_11_gram28_run40 : Option (Grid 12) := box5674_11_gram28_run40Rows.map Grid.ofRows
private theorem box5674_11_gram28_run40_eq : (box5674_11_gram28_run32.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b396)) = box5674_11_gram28_run40 := by decide +kernel

private def box5674_11_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram28_run40.bind (run row5674Orientation.signs 7 0x62b1b261b1302130321021b6b396))).map Grid.toRows)
private def box5674_11_gram28_run48 : Option (Grid 12) := box5674_11_gram28_run48Rows.map Grid.ofRows
private theorem box5674_11_gram28_run48_eq : (box5674_11_gram28_run40.bind (run row5674Orientation.signs 7 0x62b1b261b1302130321021b6b396)) = box5674_11_gram28_run48 := by decide +kernel

private theorem box5674_11_gram28_run : box5674_11_gram27_left.bind (run row5674Orientation.signs 55 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6b3968194b243b062b9324291409132618041429021909870a697a097b3967693b293609390638043b932439140919031) = box5674_11_gram28_run48 :=
  run_from_eq row5674Orientation.signs 8 47 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6b3968194b243b062b9324291409132618041429021909870a697a097b3967693b293609390638043b932439140919031 box5674_11_gram28_run0_eq (run_from_eq row5674Orientation.signs 8 39 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6b3968194b243b062b9324291409132618041429021909870a697a097b3967693 box5674_11_gram28_run8_eq (run_from_eq row5674Orientation.signs 8 31 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6b3968194b243b062b932429140913261 box5674_11_gram28_run16_eq (run_from_eq row5674Orientation.signs 8 23 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6 box5674_11_gram28_run24_eq (run_from_eq row5674Orientation.signs 8 15 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430 box5674_11_gram28_run32_eq (run_from_eq row5674Orientation.signs 8 7 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b396 box5674_11_gram28_run40_eq (box5674_11_gram28_run48_eq))))))

def box5674_11_gram28 : Tree 12 := .close 55 0x62b1b261b1302130321021b6b396b184b062b291b961b031b921b430b3968194b184b162b062b932b2919870b430b396b184b062b9326032b4303210b0a6b3968194b243b062b9324291409132618041429021909870a697a097b3967693b293609390638043b932439140919031
private theorem box5674_11_gram28_checked : box5674_11_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram28_run (by decide +kernel)

private def box5674_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram27_right.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b93221303210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932213053a9a397b3963296b293b932))).map Grid.toRows)
private def box5674_11_gram29_run0 : Option (Grid 12) := box5674_11_gram29_run0Rows.map Grid.ofRows
private theorem box5674_11_gram29_run0_eq : (box5674_11_gram27_right.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b93221303210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932213053a9a397b3963296b293b932)) = box5674_11_gram29_run0 := by decide +kernel

private def box5674_11_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram29_run0.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b93221303210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93))).map Grid.toRows)
private def box5674_11_gram29_run8 : Option (Grid 12) := box5674_11_gram29_run8Rows.map Grid.ofRows
private theorem box5674_11_gram29_run8_eq : (box5674_11_gram29_run0.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b93221303210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93)) = box5674_11_gram29_run8 := by decide +kernel

private def box5674_11_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram29_run8.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b93221303210a295a2b3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_11_gram29_run16 : Option (Grid 12) := box5674_11_gram29_run16Rows.map Grid.ofRows
private theorem box5674_11_gram29_run16_eq : (box5674_11_gram29_run8.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b93221303210a295a2b3b2a3ba9395a2b932)) = box5674_11_gram29_run16 := by decide +kernel

private def box5674_11_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram29_run16.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b932))).map Grid.toRows)
private def box5674_11_gram29_run24 : Option (Grid 12) := box5674_11_gram29_run24Rows.map Grid.ofRows
private theorem box5674_11_gram29_run24_eq : (box5674_11_gram29_run16.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b932)) = box5674_11_gram29_run24 := by decide +kernel

private def box5674_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram29_run24.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2ba32))).map Grid.toRows)
private def box5674_11_gram29_run32 : Option (Grid 12) := box5674_11_gram29_run32Rows.map Grid.ofRows
private theorem box5674_11_gram29_run32_eq : (box5674_11_gram29_run24.bind (run row5674Orientation.signs 8 0x72a992a5a295a2b3b2a3729395a2ba32)) = box5674_11_gram29_run32 := by decide +kernel

private theorem box5674_11_gram29_run : box5674_11_gram27_right.bind (run row5674Orientation.signs 40 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b93221303210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932213053a9a397b3963296b293b932) = box5674_11_gram29_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b93221303210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932213053a9a397b3963296b293b932 box5674_11_gram29_run0_eq (run_from_eq row5674Orientation.signs 8 24 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b93221303210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93 box5674_11_gram29_run8_eq (run_from_eq row5674Orientation.signs 8 16 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b93221303210a295a2b3b2a3ba9395a2b932 box5674_11_gram29_run16_eq (run_from_eq row5674Orientation.signs 8 8 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b932 box5674_11_gram29_run24_eq (box5674_11_gram29_run32_eq))))

def box5674_11_gram29 : Tree 12 := .close 40 0x72a992a5a295a2b3b2a3729395a2ba323210a295a2b3b2a3ba9395a2b3a2b93221303210a295a2b3b2a3ba9395a2b93221303210b396a29595b3a2b3b2a3ba93b932213053a9a397b3963296b293b932
private theorem box5674_11_gram29_checked : box5674_11_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram29_run (by decide +kernel)

def box5674_11_gram27 : Tree 12 := .split 4 0x80414031a2954391 3 9 (-148983501351281) box5674_11_gram28 box5674_11_gram29
private theorem box5674_11_gram27_checked : box5674_11_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram27_run box5674_11_gram27_left_eq box5674_11_gram27_right_eq box5674_11_gram28_checked box5674_11_gram29_checked

def box5674_11_gram23 : Tree 12 := .split 3 0xa063a697a397 1 9 (46168416962190) box5674_11_gram24 box5674_11_gram27
private theorem box5674_11_gram23_checked : box5674_11_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram23_run box5674_11_gram23_left_eq box5674_11_gram23_right_eq box5674_11_gram24_checked box5674_11_gram27_checked

private def box5674_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram22_right.bind (run row5674Orientation.signs 3 0xa063a697a397))).map Grid.toRows)
private def box5674_11_gram30_run0 : Option (Grid 12) := box5674_11_gram30_run0Rows.map Grid.ofRows
private theorem box5674_11_gram30_run0_eq : (box5674_11_gram22_right.bind (run row5674Orientation.signs 3 0xa063a697a397)) = box5674_11_gram30_run0 := by decide +kernel

private theorem box5674_11_gram30_run : box5674_11_gram22_right.bind (run row5674Orientation.signs 3 0xa063a697a397) = box5674_11_gram30_run0 :=
  box5674_11_gram30_run0_eq

private def box5674_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram30_run0 0 0 1 9 (46168416962190) false).map Grid.toRows)
private def box5674_11_gram30_left : Option (Grid 12) := box5674_11_gram30_leftRows.map Grid.ofRows
private theorem box5674_11_gram30_left_eq : splitChild? row5674Orientation.signs box5674_11_gram30_run0 0 0 1 9 (46168416962190) false = box5674_11_gram30_left := by decide +kernel

private def box5674_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram30_run0 0 0 1 9 (46168416962190) true).map Grid.toRows)
private def box5674_11_gram30_right : Option (Grid 12) := box5674_11_gram30_rightRows.map Grid.ofRows
private theorem box5674_11_gram30_right_eq : splitChild? row5674Orientation.signs box5674_11_gram30_run0 0 0 1 9 (46168416962190) true = box5674_11_gram30_right := by decide +kernel

private def box5674_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram30_left.bind (run row5674Orientation.signs 8 0x80418194b93240319870b293439140919261))).map Grid.toRows)
private def box5674_11_gram31_run0 : Option (Grid 12) := box5674_11_gram31_run0Rows.map Grid.ofRows
private theorem box5674_11_gram31_run0_eq : (box5674_11_gram30_left.bind (run row5674Orientation.signs 8 0x80418194b93240319870b293439140919261)) = box5674_11_gram31_run0 := by decide +kernel

private def box5674_11_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram31_run0.bind (run row5674Orientation.signs 1 0x8041))).map Grid.toRows)
private def box5674_11_gram31_run8 : Option (Grid 12) := box5674_11_gram31_run8Rows.map Grid.ofRows
private theorem box5674_11_gram31_run8_eq : (box5674_11_gram31_run0.bind (run row5674Orientation.signs 1 0x8041)) = box5674_11_gram31_run8 := by decide +kernel

private theorem box5674_11_gram31_run : box5674_11_gram30_left.bind (run row5674Orientation.signs 9 0x80418194b93240319870b293439140919261) = box5674_11_gram31_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x80418194b93240319870b293439140919261 box5674_11_gram31_run0_eq (box5674_11_gram31_run8_eq)

private def box5674_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram31_run8 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5674_11_gram31_left : Option (Grid 12) := box5674_11_gram31_leftRows.map Grid.ofRows
private theorem box5674_11_gram31_left_eq : splitChild? row5674Orientation.signs box5674_11_gram31_run8 0 0 3 9 (-148983501351281) false = box5674_11_gram31_left := by decide +kernel

private def box5674_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram31_run8 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5674_11_gram31_right : Option (Grid 12) := box5674_11_gram31_rightRows.map Grid.ofRows
private theorem box5674_11_gram31_right_eq : splitChild? row5674Orientation.signs box5674_11_gram31_run8 0 0 3 9 (-148983501351281) true = box5674_11_gram31_right := by decide +kernel

private def box5674_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram31_left.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190b4303210b0a6b3968194b263b062b9326032409192613261403121909870a697a097b3967693b2939063804343919031))).map Grid.toRows)
private def box5674_11_gram32_run0 : Option (Grid 12) := box5674_11_gram32_run0Rows.map Grid.ofRows
private theorem box5674_11_gram32_run0_eq : (box5674_11_gram31_left.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190b4303210b0a6b3968194b263b062b9326032409192613261403121909870a697a097b3967693b2939063804343919031)) = box5674_11_gram32_run0 := by decide +kernel

private def box5674_11_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram32_run0.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190b4303210b0a6b3968194b263b062b9326032409192613261403121909870a697))).map Grid.toRows)
private def box5674_11_gram32_run8 : Option (Grid 12) := box5674_11_gram32_run8Rows.map Grid.ofRows
private theorem box5674_11_gram32_run8_eq : (box5674_11_gram32_run0.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190b4303210b0a6b3968194b263b062b9326032409192613261403121909870a697)) = box5674_11_gram32_run8 := by decide +kernel

private def box5674_11_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram32_run8.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190b4303210b0a6b3968194b263b062b932))).map Grid.toRows)
private def box5674_11_gram32_run16 : Option (Grid 12) := box5674_11_gram32_run16Rows.map Grid.ofRows
private theorem box5674_11_gram32_run16_eq : (box5674_11_gram32_run8.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190b4303210b0a6b3968194b263b062b932)) = box5674_11_gram32_run16 := by decide +kernel

private def box5674_11_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram32_run16.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190))).map Grid.toRows)
private def box5674_11_gram32_run24 : Option (Grid 12) := box5674_11_gram32_run24Rows.map Grid.ofRows
private theorem box5674_11_gram32_run24_eq : (box5674_11_gram32_run16.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190)) = box5674_11_gram32_run24 := by decide +kernel

private def box5674_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram32_run24.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6))).map Grid.toRows)
private def box5674_11_gram32_run32 : Option (Grid 12) := box5674_11_gram32_run32Rows.map Grid.ofRows
private theorem box5674_11_gram32_run32_eq : (box5674_11_gram32_run24.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6)) = box5674_11_gram32_run32 := by decide +kernel

private def box5674_11_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram32_run32.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b932))).map Grid.toRows)
private def box5674_11_gram32_run40 : Option (Grid 12) := box5674_11_gram32_run40Rows.map Grid.ofRows
private theorem box5674_11_gram32_run40_eq : (box5674_11_gram32_run32.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b932)) = box5674_11_gram32_run40 := by decide +kernel

private def box5674_11_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram32_run40.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261))).map Grid.toRows)
private def box5674_11_gram32_run48 : Option (Grid 12) := box5674_11_gram32_run48Rows.map Grid.ofRows
private theorem box5674_11_gram32_run48_eq : (box5674_11_gram32_run40.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261)) = box5674_11_gram32_run48 := by decide +kernel

private def box5674_11_gram32_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram32_run48.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396))).map Grid.toRows)
private def box5674_11_gram32_run56 : Option (Grid 12) := box5674_11_gram32_run56Rows.map Grid.ofRows
private theorem box5674_11_gram32_run56_eq : (box5674_11_gram32_run48.bind (run row5674Orientation.signs 8 0xb310b396b184b062b961b261b231b031b9212190b430b396)) = box5674_11_gram32_run56 := by decide +kernel

private def box5674_11_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram32_run56.bind (run row5674Orientation.signs 4 0xb310b396b184b062))).map Grid.toRows)
private def box5674_11_gram32_run64 : Option (Grid 12) := box5674_11_gram32_run64Rows.map Grid.ofRows
private theorem box5674_11_gram32_run64_eq : (box5674_11_gram32_run56.bind (run row5674Orientation.signs 4 0xb310b396b184b062)) = box5674_11_gram32_run64 := by decide +kernel

private theorem box5674_11_gram32_run : box5674_11_gram31_left.bind (run row5674Orientation.signs 68 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190b4303210b0a6b3968194b263b062b9326032409192613261403121909870a697a097b3967693b2939063804343919031) = box5674_11_gram32_run64 :=
  run_from_eq row5674Orientation.signs 8 60 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190b4303210b0a6b3968194b263b062b9326032409192613261403121909870a697a097b3967693b2939063804343919031 box5674_11_gram32_run0_eq (run_from_eq row5674Orientation.signs 8 52 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190b4303210b0a6b3968194b263b062b9326032409192613261403121909870a697 box5674_11_gram32_run8_eq (run_from_eq row5674Orientation.signs 8 44 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190b4303210b0a6b3968194b263b062b932 box5674_11_gram32_run16_eq (run_from_eq row5674Orientation.signs 8 36 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190 box5674_11_gram32_run24_eq (run_from_eq row5674Orientation.signs 8 28 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6 box5674_11_gram32_run32_eq (run_from_eq row5674Orientation.signs 8 20 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b932 box5674_11_gram32_run40_eq (run_from_eq row5674Orientation.signs 8 12 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261 box5674_11_gram32_run48_eq (run_from_eq row5674Orientation.signs 8 4 0xb310b396b184b062b961b261b231b031b9212190b430b396 box5674_11_gram32_run56_eq (box5674_11_gram32_run64_eq))))))))

def box5674_11_gram32 : Tree 12 := .close 68 0xb310b396b184b062b961b261b231b031b9212190b430b396b1849063b162b062b9326032b2913261b4303210b0a6b3968194b184b062b9326032b29121909870b4303210a097b0a6b396b1849063b062b932603280912190b4303210b0a6b3968194b263b062b9326032409192613261403121909870a697a097b3967693b2939063804343919031
private theorem box5674_11_gram32_checked : box5674_11_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram32_run (by decide +kernel)

private def box5674_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram31_right.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062b932b43260324291329140314290213043103210a09732968194a693b29392614031987021304310a397329640919031))).map Grid.toRows)
private def box5674_11_gram33_run0 : Option (Grid 12) := box5674_11_gram33_run0Rows.map Grid.ofRows
private theorem box5674_11_gram33_run0_eq : (box5674_11_gram31_right.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062b932b43260324291329140314290213043103210a09732968194a693b29392614031987021304310a397329640919031)) = box5674_11_gram33_run0 := by decide +kernel

private def box5674_11_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram33_run0.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062b932b43260324291329140314290213043103210a09732968194a693b2939261))).map Grid.toRows)
private def box5674_11_gram33_run8 : Option (Grid 12) := box5674_11_gram33_run8Rows.map Grid.ofRows
private theorem box5674_11_gram33_run8_eq : (box5674_11_gram33_run0.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062b932b43260324291329140314290213043103210a09732968194a693b2939261)) = box5674_11_gram33_run8 := by decide +kernel

private def box5674_11_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram33_run8.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062b932b432603242913291403142902130))).map Grid.toRows)
private def box5674_11_gram33_run16 : Option (Grid 12) := box5674_11_gram33_run16Rows.map Grid.ofRows
private theorem box5674_11_gram33_run16_eq : (box5674_11_gram33_run8.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062b932b432603242913291403142902130)) = box5674_11_gram33_run16 := by decide +kernel

private def box5674_11_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram33_run16.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062))).map Grid.toRows)
private def box5674_11_gram33_run24 : Option (Grid 12) := box5674_11_gram33_run24Rows.map Grid.ofRows
private theorem box5674_11_gram33_run24_eq : (box5674_11_gram33_run16.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062)) = box5674_11_gram33_run24 := by decide +kernel

private def box5674_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram33_run24.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b92121309210321021b6b184b162b291))).map Grid.toRows)
private def box5674_11_gram33_run32 : Option (Grid 12) := box5674_11_gram33_run32Rows.map Grid.ofRows
private theorem box5674_11_gram33_run32_eq : (box5674_11_gram33_run24.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b92121309210321021b6b184b162b291)) = box5674_11_gram33_run32 := by decide +kernel

private def box5674_11_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram33_run32.bind (run row5674Orientation.signs 4 0x62b1b291b9619231))).map Grid.toRows)
private def box5674_11_gram33_run40 : Option (Grid 12) := box5674_11_gram33_run40Rows.map Grid.ofRows
private theorem box5674_11_gram33_run40_eq : (box5674_11_gram33_run32.bind (run row5674Orientation.signs 4 0x62b1b291b9619231)) = box5674_11_gram33_run40 := by decide +kernel

private theorem box5674_11_gram33_run : box5674_11_gram31_right.bind (run row5674Orientation.signs 44 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062b932b43260324291329140314290213043103210a09732968194a693b29392614031987021304310a397329640919031) = box5674_11_gram33_run40 :=
  run_from_eq row5674Orientation.signs 8 36 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062b932b43260324291329140314290213043103210a09732968194a693b29392614031987021304310a397329640919031 box5674_11_gram33_run0_eq (run_from_eq row5674Orientation.signs 8 28 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062b932b43260324291329140314290213043103210a09732968194a693b2939261 box5674_11_gram33_run8_eq (run_from_eq row5674Orientation.signs 8 20 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062b932b432603242913291403142902130 box5674_11_gram33_run16_eq (run_from_eq row5674Orientation.signs 8 12 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062 box5674_11_gram33_run24_eq (run_from_eq row5674Orientation.signs 8 4 0x62b1b291b9619231b92121309210321021b6b184b162b291 box5674_11_gram33_run32_eq (box5674_11_gram33_run40_eq)))))

def box5674_11_gram33 : Tree 12 := .close 44 0x62b1b291b9619231b92121309210321021b6b184b162b291b430213043103210b0a6b396b184b062b932b43260324291329140314290213043103210a09732968194a693b29392614031987021304310a397329640919031
private theorem box5674_11_gram33_checked : box5674_11_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram33_run (by decide +kernel)

def box5674_11_gram31 : Tree 12 := .split 9 0x80418194b93240319870b293439140919261 3 9 (-148983501351281) box5674_11_gram32 box5674_11_gram33
private theorem box5674_11_gram31_checked : box5674_11_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram31_run box5674_11_gram31_left_eq box5674_11_gram31_right_eq box5674_11_gram32_checked box5674_11_gram33_checked

private theorem box5674_11_gram34_run : box5674_11_gram30_right.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram30_right :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram30_right

private def box5674_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram30_right 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5674_11_gram34_left : Option (Grid 12) := box5674_11_gram34_leftRows.map Grid.ofRows
private theorem box5674_11_gram34_left_eq : splitChild? row5674Orientation.signs box5674_11_gram30_right 0 0 3 9 (-148983501351281) false = box5674_11_gram34_left := by decide +kernel

private def box5674_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram30_right 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5674_11_gram34_right : Option (Grid 12) := box5674_11_gram34_rightRows.map Grid.ofRows
private theorem box5674_11_gram34_right_eq : splitChild? row5674Orientation.signs box5674_11_gram30_right 0 0 3 9 (-148983501351281) true = box5674_11_gram34_right := by decide +kernel

private def box5674_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram34_left.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396a176a29591737163b243b93242914091804142902190a697a397a097b3967693b293a19390638043b932439140919031))).map Grid.toRows)
private def box5674_11_gram35_run0 : Option (Grid 12) := box5674_11_gram35_run0Rows.map Grid.ofRows
private theorem box5674_11_gram35_run0_eq : (box5674_11_gram34_left.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396a176a29591737163b243b93242914091804142902190a697a397a097b3967693b293a19390638043b932439140919031)) = box5674_11_gram35_run0 := by decide +kernel

private def box5674_11_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram35_run0.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396a176a29591737163b243b93242914091804142902190a697a397a097b3967693))).map Grid.toRows)
private def box5674_11_gram35_run8 : Option (Grid 12) := box5674_11_gram35_run8Rows.map Grid.ofRows
private theorem box5674_11_gram35_run8_eq : (box5674_11_gram35_run0.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396a176a29591737163b243b93242914091804142902190a697a397a097b3967693)) = box5674_11_gram35_run8 := by decide +kernel

private def box5674_11_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram35_run8.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396a176a29591737163b243b93242914091))).map Grid.toRows)
private def box5674_11_gram35_run16 : Option (Grid 12) := box5674_11_gram35_run16Rows.map Grid.ofRows
private theorem box5674_11_gram35_run16_eq : (box5674_11_gram35_run8.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396a176a29591737163b243b93242914091)) = box5674_11_gram35_run16 := by decide +kernel

private def box5674_11_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram35_run16.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396))).map Grid.toRows)
private def box5674_11_gram35_run24 : Option (Grid 12) := box5674_11_gram35_run24Rows.map Grid.ofRows
private theorem box5674_11_gram35_run24_eq : (box5674_11_gram35_run16.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396)) = box5674_11_gram35_run24 := by decide +kernel

private def box5674_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram35_run24.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a2914291))).map Grid.toRows)
private def box5674_11_gram35_run32 : Option (Grid 12) := box5674_11_gram35_run32Rows.map Grid.ofRows
private theorem box5674_11_gram35_run32_eq : (box5674_11_gram35_run24.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a2914291)) = box5674_11_gram35_run32 := by decide +kernel

private def box5674_11_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram35_run32.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243))).map Grid.toRows)
private def box5674_11_gram35_run40 : Option (Grid 12) := box5674_11_gram35_run40Rows.map Grid.ofRows
private theorem box5674_11_gram35_run40_eq : (box5674_11_gram35_run32.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243)) = box5674_11_gram35_run40 := by decide +kernel

private def box5674_11_gram35_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram35_run40.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870))).map Grid.toRows)
private def box5674_11_gram35_run48 : Option (Grid 12) := box5674_11_gram35_run48Rows.map Grid.ofRows
private theorem box5674_11_gram35_run48_eq : (box5674_11_gram35_run40.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870)) = box5674_11_gram35_run48 := by decide +kernel

private def box5674_11_gram35_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram35_run48.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b37293))).map Grid.toRows)
private def box5674_11_gram35_run56 : Option (Grid 12) := box5674_11_gram35_run56Rows.map Grid.ofRows
private theorem box5674_11_gram35_run56_eq : (box5674_11_gram35_run48.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b37293)) = box5674_11_gram35_run56 := by decide +kernel

private def box5674_11_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram35_run56.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b921))).map Grid.toRows)
private def box5674_11_gram35_run64 : Option (Grid 12) := box5674_11_gram35_run64Rows.map Grid.ofRows
private theorem box5674_11_gram35_run64_eq : (box5674_11_gram35_run56.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184a291b961b921)) = box5674_11_gram35_run64 := by decide +kernel

private def box5674_11_gram35_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram35_run64.bind (run row5674Orientation.signs 2 0x32103297))).map Grid.toRows)
private def box5674_11_gram35_run72 : Option (Grid 12) := box5674_11_gram35_run72Rows.map Grid.ofRows
private theorem box5674_11_gram35_run72_eq : (box5674_11_gram35_run64.bind (run row5674Orientation.signs 2 0x32103297)) = box5674_11_gram35_run72 := by decide +kernel

private theorem box5674_11_gram35_run : box5674_11_gram34_left.bind (run row5674Orientation.signs 74 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396a176a29591737163b243b93242914091804142902190a697a397a097b3967693b293a19390638043b932439140919031) = box5674_11_gram35_run72 :=
  run_from_eq row5674Orientation.signs 8 66 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396a176a29591737163b243b93242914091804142902190a697a397a097b3967693b293a19390638043b932439140919031 box5674_11_gram35_run0_eq (run_from_eq row5674Orientation.signs 8 58 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396a176a29591737163b243b93242914091804142902190a697a397a097b3967693 box5674_11_gram35_run8_eq (run_from_eq row5674Orientation.signs 8 50 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396a176a29591737163b243b93242914091 box5674_11_gram35_run16_eq (run_from_eq row5674Orientation.signs 8 42 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396 box5674_11_gram35_run24_eq (run_from_eq row5674Orientation.signs 8 34 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a2914291 box5674_11_gram35_run32_eq (run_from_eq row5674Orientation.signs 8 26 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243 box5674_11_gram35_run40_eq (run_from_eq row5674Orientation.signs 8 18 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870 box5674_11_gram35_run48_eq (run_from_eq row5674Orientation.signs 8 10 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b37293 box5674_11_gram35_run56_eq (run_from_eq row5674Orientation.signs 8 2 0x3210329792b621b672a5a295b184a291b961b921 box5674_11_gram35_run64_eq (box5674_11_gram35_run72_eq)))))))))

def box5674_11_gram35 : Tree 12 := .close 74 0x3210329792b621b672a5a295b184a291b961b9217590b430b3968194b184a1b340b3729395a2b162b0625062b932a29121909870b4303210b0a6b396a29581946093b243804395a2b062b932b4324391a29142914091326190314290219098703210b396a176a29591737163b243b93242914091804142902190a697a397a097b3967693b293a19390638043b932439140919031
private theorem box5674_11_gram35_checked : box5674_11_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram35_run (by decide +kernel)

private def box5674_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram34_right.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295b9322130a3973296b293a293))).map Grid.toRows)
private def box5674_11_gram36_run0 : Option (Grid 12) := box5674_11_gram36_run0Rows.map Grid.ofRows
private theorem box5674_11_gram36_run0_eq : (box5674_11_gram34_right.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295b9322130a3973296b293a293)) = box5674_11_gram36_run0 := by decide +kernel

private def box5674_11_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram36_run0.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210))).map Grid.toRows)
private def box5674_11_gram36_run8 : Option (Grid 12) := box5674_11_gram36_run8Rows.map Grid.ofRows
private theorem box5674_11_gram36_run8_eq : (box5674_11_gram36_run0.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210)) = box5674_11_gram36_run8 := by decide +kernel

private def box5674_11_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram36_run8.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396))).map Grid.toRows)
private def box5674_11_gram36_run16 : Option (Grid 12) := box5674_11_gram36_run16Rows.map Grid.ofRows
private theorem box5674_11_gram36_run16_eq : (box5674_11_gram36_run8.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396)) = box5674_11_gram36_run16 := by decide +kernel

private def box5674_11_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram36_run16.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295))).map Grid.toRows)
private def box5674_11_gram36_run24 : Option (Grid 12) := box5674_11_gram36_run24Rows.map Grid.ofRows
private theorem box5674_11_gram36_run24_eq : (box5674_11_gram36_run16.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295)) = box5674_11_gram36_run24 := by decide +kernel

private def box5674_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram36_run24.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3))).map Grid.toRows)
private def box5674_11_gram36_run32 : Option (Grid 12) := box5674_11_gram36_run32Rows.map Grid.ofRows
private theorem box5674_11_gram36_run32_eq : (box5674_11_gram36_run24.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3)) = box5674_11_gram36_run32 := by decide +kernel

private def box5674_11_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram36_run32.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba939063))).map Grid.toRows)
private def box5674_11_gram36_run40 : Option (Grid 12) := box5674_11_gram36_run40Rows.map Grid.ofRows
private theorem box5674_11_gram36_run40_eq : (box5674_11_gram36_run32.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba939063)) = box5674_11_gram36_run40 := by decide +kernel

private def box5674_11_gram36_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram36_run40.bind (run row5674Orientation.signs 4 0xb396a295a2b3b2a3))).map Grid.toRows)
private def box5674_11_gram36_run48 : Option (Grid 12) := box5674_11_gram36_run48Rows.map Grid.ofRows
private theorem box5674_11_gram36_run48_eq : (box5674_11_gram36_run40.bind (run row5674Orientation.signs 4 0xb396a295a2b3b2a3)) = box5674_11_gram36_run48 := by decide +kernel

private theorem box5674_11_gram36_run : box5674_11_gram34_right.bind (run row5674Orientation.signs 52 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295b9322130a3973296b293a293) = box5674_11_gram36_run48 :=
  run_from_eq row5674Orientation.signs 8 44 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295b9322130a3973296b293a293 box5674_11_gram36_run0_eq (run_from_eq row5674Orientation.signs 8 36 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210 box5674_11_gram36_run8_eq (run_from_eq row5674Orientation.signs 8 28 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396 box5674_11_gram36_run16_eq (run_from_eq row5674Orientation.signs 8 20 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295 box5674_11_gram36_run24_eq (run_from_eq row5674Orientation.signs 8 12 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3 box5674_11_gram36_run32_eq (run_from_eq row5674Orientation.signs 8 4 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba939063 box5674_11_gram36_run40_eq (box5674_11_gram36_run48_eq))))))

private def box5674_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram36_run48 0 0 7 9 (-128278863689441) false).map Grid.toRows)
private def box5674_11_gram36_left : Option (Grid 12) := box5674_11_gram36_leftRows.map Grid.ofRows
private theorem box5674_11_gram36_left_eq : splitChild? row5674Orientation.signs box5674_11_gram36_run48 0 0 7 9 (-128278863689441) false = box5674_11_gram36_left := by decide +kernel

private def box5674_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram36_run48 0 0 7 9 (-128278863689441) true).map Grid.toRows)
private def box5674_11_gram36_right : Option (Grid 12) := box5674_11_gram36_rightRows.map Grid.ofRows
private theorem box5674_11_gram36_right_eq : splitChild? row5674Orientation.signs box5674_11_gram36_run48 0 0 7 9 (-128278863689441) true = box5674_11_gram36_right := by decide +kernel

private def box5674_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram36_left.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a395a2b3a2ba32b396a2b3b9a3b2a3ba93a397))).map Grid.toRows)
private def box5674_11_gram37_run0 : Option (Grid 12) := box5674_11_gram37_run0Rows.map Grid.ofRows
private theorem box5674_11_gram37_run0_eq : (box5674_11_gram36_left.bind (run row5674Orientation.signs 8 0x32a992a5a295a2b3b2a395a2b3a2ba32b396a2b3b9a3b2a3ba93a397)) = box5674_11_gram37_run0 := by decide +kernel

private def box5674_11_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram37_run0.bind (run row5674Orientation.signs 6 0x32a992a5a295a2b3b2a395a2))).map Grid.toRows)
private def box5674_11_gram37_run8 : Option (Grid 12) := box5674_11_gram37_run8Rows.map Grid.ofRows
private theorem box5674_11_gram37_run8_eq : (box5674_11_gram37_run0.bind (run row5674Orientation.signs 6 0x32a992a5a295a2b3b2a395a2)) = box5674_11_gram37_run8 := by decide +kernel

private theorem box5674_11_gram37_run : box5674_11_gram36_left.bind (run row5674Orientation.signs 14 0x32a992a5a295a2b3b2a395a2b3a2ba32b396a2b3b9a3b2a3ba93a397) = box5674_11_gram37_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x32a992a5a295a2b3b2a395a2b3a2ba32b396a2b3b9a3b2a3ba93a397 box5674_11_gram37_run0_eq (box5674_11_gram37_run8_eq)

def box5674_11_gram37 : Tree 12 := .close 14 0x32a992a5a295a2b3b2a395a2b3a2ba32b396a2b3b9a3b2a3ba93a397
private theorem box5674_11_gram37_checked : box5674_11_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram37_run (by decide +kernel)

private def box5674_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram36_right.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295a2b3b9a3b2a3ba937293a063906395a25062b932603275902130a397a297329772a5a295a2b3b2a3ba93729395a27590))).map Grid.toRows)
private def box5674_11_gram38_run0 : Option (Grid 12) := box5674_11_gram38_run0Rows.map Grid.ofRows
private theorem box5674_11_gram38_run0_eq : (box5674_11_gram36_right.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295a2b3b9a3b2a3ba937293a063906395a25062b932603275902130a397a297329772a5a295a2b3b2a3ba93729395a27590)) = box5674_11_gram38_run0 := by decide +kernel

private def box5674_11_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram38_run0.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295a2b3b9a3b2a3ba937293a063906395a25062b932603275902130a397a2973297))).map Grid.toRows)
private def box5674_11_gram38_run8 : Option (Grid 12) := box5674_11_gram38_run8Rows.map Grid.ofRows
private theorem box5674_11_gram38_run8_eq : (box5674_11_gram38_run0.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295a2b3b9a3b2a3ba937293a063906395a25062b932603275902130a397a2973297)) = box5674_11_gram38_run8 := by decide +kernel

private def box5674_11_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram38_run8.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295a2b3b9a3b2a3ba937293a063906395a2))).map Grid.toRows)
private def box5674_11_gram38_run16 : Option (Grid 12) := box5674_11_gram38_run16Rows.map Grid.ofRows
private theorem box5674_11_gram38_run16_eq : (box5674_11_gram38_run8.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295a2b3b9a3b2a3ba937293a063906395a2)) = box5674_11_gram38_run16 := by decide +kernel

private def box5674_11_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram38_run16.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295))).map Grid.toRows)
private def box5674_11_gram38_run24 : Option (Grid 12) := box5674_11_gram38_run24Rows.map Grid.ofRows
private theorem box5674_11_gram38_run24_eq : (box5674_11_gram38_run16.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295)) = box5674_11_gram38_run24 := by decide +kernel

private def box5674_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram38_run24.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032))).map Grid.toRows)
private def box5674_11_gram38_run32 : Option (Grid 12) := box5674_11_gram38_run32Rows.map Grid.ofRows
private theorem box5674_11_gram38_run32_eq : (box5674_11_gram38_run24.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032)) = box5674_11_gram38_run32 := by decide +kernel

private def box5674_11_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram38_run32.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3))).map Grid.toRows)
private def box5674_11_gram38_run40 : Option (Grid 12) := box5674_11_gram38_run40Rows.map Grid.ofRows
private theorem box5674_11_gram38_run40_eq : (box5674_11_gram38_run32.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3)) = box5674_11_gram38_run40 := by decide +kernel

private def box5674_11_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram38_run40.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba327590))).map Grid.toRows)
private def box5674_11_gram38_run48 : Option (Grid 12) := box5674_11_gram38_run48Rows.map Grid.ofRows
private theorem box5674_11_gram38_run48_eq : (box5674_11_gram38_run40.bind (run row5674Orientation.signs 8 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba327590)) = box5674_11_gram38_run48 := by decide +kernel

private def box5674_11_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram38_run48.bind (run row5674Orientation.signs 4 0x3210329792a572a5))).map Grid.toRows)
private def box5674_11_gram38_run56 : Option (Grid 12) := box5674_11_gram38_run56Rows.map Grid.ofRows
private theorem box5674_11_gram38_run56_eq : (box5674_11_gram38_run48.bind (run row5674Orientation.signs 4 0x3210329792a572a5)) = box5674_11_gram38_run56 := by decide +kernel

private theorem box5674_11_gram38_run : box5674_11_gram36_right.bind (run row5674Orientation.signs 60 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295a2b3b9a3b2a3ba937293a063906395a25062b932603275902130a397a297329772a5a295a2b3b2a3ba93729395a27590) = box5674_11_gram38_run56 :=
  run_from_eq row5674Orientation.signs 8 52 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295a2b3b9a3b2a3ba937293a063906395a25062b932603275902130a397a297329772a5a295a2b3b2a3ba93729395a27590 box5674_11_gram38_run0_eq (run_from_eq row5674Orientation.signs 8 44 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295a2b3b9a3b2a3ba937293a063906395a25062b932603275902130a397a2973297 box5674_11_gram38_run8_eq (run_from_eq row5674Orientation.signs 8 36 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295a2b3b9a3b2a3ba937293a063906395a2 box5674_11_gram38_run16_eq (run_from_eq row5674Orientation.signs 8 28 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295 box5674_11_gram38_run24_eq (run_from_eq row5674Orientation.signs 8 20 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032 box5674_11_gram38_run32_eq (run_from_eq row5674Orientation.signs 8 12 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3 box5674_11_gram38_run40_eq (run_from_eq row5674Orientation.signs 8 4 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba327590 box5674_11_gram38_run48_eq (box5674_11_gram38_run56_eq)))))))

def box5674_11_gram38 : Tree 12 := .close 60 0x3210329792a572a5a295a2b3b2a3729395a2b3a2ba32759021303210329792b672a5a295a2b3b9a3b2a3ba937293906395a250a2b9326032759021303210329792b6b39672a5a295a2b3b9a3b2a3ba937293a063906395a25062b932603275902130a397a297329772a5a295a2b3b2a3ba93729395a27590
private theorem box5674_11_gram38_checked : box5674_11_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram38_run (by decide +kernel)

def box5674_11_gram36 : Tree 12 := .split 52 0xb396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93906395a25062b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295b9322130a3973296b293a293 7 9 (-128278863689441) box5674_11_gram37 box5674_11_gram38
private theorem box5674_11_gram36_checked : box5674_11_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram36_run box5674_11_gram36_left_eq box5674_11_gram36_right_eq box5674_11_gram37_checked box5674_11_gram38_checked

def box5674_11_gram34 : Tree 12 := .split 0 0x0 3 9 (-148983501351281) box5674_11_gram35 box5674_11_gram36
private theorem box5674_11_gram34_checked : box5674_11_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram34_run box5674_11_gram34_left_eq box5674_11_gram34_right_eq box5674_11_gram35_checked box5674_11_gram36_checked

def box5674_11_gram30 : Tree 12 := .split 3 0xa063a697a397 1 9 (46168416962190) box5674_11_gram31 box5674_11_gram34
private theorem box5674_11_gram30_checked : box5674_11_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram30_run box5674_11_gram30_left_eq box5674_11_gram30_right_eq box5674_11_gram31_checked box5674_11_gram34_checked

def box5674_11_gram22 : Tree 12 := .split 2 0x76939063 7 9 (-139699185165479) box5674_11_gram23 box5674_11_gram30
private theorem box5674_11_gram22_checked : box5674_11_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram22_run box5674_11_gram22_left_eq box5674_11_gram22_right_eq box5674_11_gram23_checked box5674_11_gram30_checked

def box5674_11_gram20 : Tree 12 := .split 0 0x0 3 9 (-168729372241423) box5674_11_gram21 box5674_11_gram22
theorem box5674_11_gram20_checked : box5674_11_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram20_run box5674_11_gram20_left_eq box5674_11_gram20_right_eq box5674_11_gram21_checked box5674_11_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
