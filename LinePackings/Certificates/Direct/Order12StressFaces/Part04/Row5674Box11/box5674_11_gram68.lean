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
private theorem box5674_11_gram68_run : box5674_11_gram67_left.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram67_left :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram67_left

private def box5674_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram67_left 0 0 3 9 (-168729372241423) false).map Grid.toRows)
private def box5674_11_gram68_left : Option (Grid 12) := box5674_11_gram68_leftRows.map Grid.ofRows
private theorem box5674_11_gram68_left_eq : splitChild? row5674Orientation.signs box5674_11_gram67_left 0 0 3 9 (-168729372241423) false = box5674_11_gram68_left := by decide +kernel

private def box5674_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram67_left 0 0 3 9 (-168729372241423) true).map Grid.toRows)
private def box5674_11_gram68_right : Option (Grid 12) := box5674_11_gram68_rightRows.map Grid.ofRows
private theorem box5674_11_gram68_right_eq : splitChild? row5674Orientation.signs box5674_11_gram67_left 0 0 3 9 (-168729372241423) true = box5674_11_gram68_right := by decide +kernel

private def box5674_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram68_left.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b06243914031423060979076b243914390434391403142304210609742934093914390434391403190767693914343919031))).map Grid.toRows)
private def box5674_11_gram69_run0 : Option (Grid 12) := box5674_11_gram69_run0Rows.map Grid.ofRows
private theorem box5674_11_gram69_run0_eq : (box5674_11_gram68_left.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b06243914031423060979076b243914390434391403142304210609742934093914390434391403190767693914343919031)) = box5674_11_gram69_run0 := by decide +kernel

private def box5674_11_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram69_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b06243914031423060979076b2439143904343914031423042106097429340939143))).map Grid.toRows)
private def box5674_11_gram69_run8 : Option (Grid 12) := box5674_11_gram69_run8Rows.map Grid.ofRows
private theorem box5674_11_gram69_run8_eq : (box5674_11_gram69_run0.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b06243914031423060979076b2439143904343914031423042106097429340939143)) = box5674_11_gram69_run8 := by decide +kernel

private def box5674_11_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram69_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b06243914031423060979076b24391439043))).map Grid.toRows)
private def box5674_11_gram69_run16 : Option (Grid 12) := box5674_11_gram69_run16Rows.map Grid.ofRows
private theorem box5674_11_gram69_run16_eq : (box5674_11_gram69_run8.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b06243914031423060979076b24391439043)) = box5674_11_gram69_run16 := by decide +kernel

private def box5674_11_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram69_run16.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b062))).map Grid.toRows)
private def box5674_11_gram69_run24 : Option (Grid 12) := box5674_11_gram69_run24Rows.map Grid.ofRows
private theorem box5674_11_gram69_run24_eq : (box5674_11_gram69_run16.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b062)) = box5674_11_gram69_run24 := by decide +kernel

private def box5674_11_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram69_run24.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b0624391))).map Grid.toRows)
private def box5674_11_gram69_run32 : Option (Grid 12) := box5674_11_gram69_run32Rows.map Grid.ofRows
private theorem box5674_11_gram69_run32_eq : (box5674_11_gram69_run24.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b0624391)) = box5674_11_gram69_run32 := by decide +kernel

private def box5674_11_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram69_run32.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b4306097))).map Grid.toRows)
private def box5674_11_gram69_run40 : Option (Grid 12) := box5674_11_gram69_run40Rows.map Grid.ofRows
private theorem box5674_11_gram69_run40_eq : (box5674_11_gram69_run32.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b4306097)) = box5674_11_gram69_run40 := by decide +kernel

private def box5674_11_gram69_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram69_run40.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b9439143))).map Grid.toRows)
private def box5674_11_gram69_run48 : Option (Grid 12) := box5674_11_gram69_run48Rows.map Grid.ofRows
private theorem box5674_11_gram69_run48_eq : (box5674_11_gram69_run40.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b9439143)) = box5674_11_gram69_run48 := by decide +kernel

private def box5674_11_gram69_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram69_run48.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162))).map Grid.toRows)
private def box5674_11_gram69_run56 : Option (Grid 12) := box5674_11_gram69_run56Rows.map Grid.ofRows
private theorem box5674_11_gram69_run56_eq : (box5674_11_gram69_run48.bind (run row5674Orientation.signs 8 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162)) = box5674_11_gram69_run56 := by decide +kernel

private def box5674_11_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram69_run56.bind (run row5674Orientation.signs 6 0x321021b6b184b43081b998b4))).map Grid.toRows)
private def box5674_11_gram69_run64 : Option (Grid 12) := box5674_11_gram69_run64Rows.map Grid.ofRows
private theorem box5674_11_gram69_run64_eq : (box5674_11_gram69_run56.bind (run row5674Orientation.signs 6 0x321021b6b184b43081b998b4)) = box5674_11_gram69_run64 := by decide +kernel

private theorem box5674_11_gram69_run : box5674_11_gram68_left.bind (run row5674Orientation.signs 70 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b06243914031423060979076b243914390434391403142304210609742934093914390434391403190767693914343919031) = box5674_11_gram69_run64 :=
  run_from_eq row5674Orientation.signs 8 62 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b06243914031423060979076b243914390434391403142304210609742934093914390434391403190767693914343919031 box5674_11_gram69_run0_eq (run_from_eq row5674Orientation.signs 8 54 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b06243914031423060979076b2439143904343914031423042106097429340939143 box5674_11_gram69_run8_eq (run_from_eq row5674Orientation.signs 8 46 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b06243914031423060979076b24391439043 box5674_11_gram69_run16_eq (run_from_eq row5674Orientation.signs 8 38 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b062 box5674_11_gram69_run24_eq (run_from_eq row5674Orientation.signs 8 30 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b0624391 box5674_11_gram69_run32_eq (run_from_eq row5674Orientation.signs 8 22 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b4306097 box5674_11_gram69_run40_eq (run_from_eq row5674Orientation.signs 8 14 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b9439143 box5674_11_gram69_run48_eq (run_from_eq row5674Orientation.signs 8 6 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162 box5674_11_gram69_run56_eq (box5674_11_gram69_run64_eq))))))))

def box5674_11_gram69 : Tree 12 := .close 70 0x321021b6b184b43081b998b4b091b961b430b184b94391438143b162b0624391b2918341b430b184b94391438143b0624391b29192614031b43060979076b184b943914381439043b062439183414031b4306097b24391439043b06243914031423060979076b243914390434391403142304210609742934093914390434391403190767693914343919031
private theorem box5674_11_gram69_checked : box5674_11_gram69.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram69_run (by decide +kernel)

private def box5674_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram68_right.bind (run row5674Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5674_11_gram70_run0 : Option (Grid 12) := box5674_11_gram70_run0Rows.map Grid.ofRows
private theorem box5674_11_gram70_run0_eq : (box5674_11_gram68_right.bind (run row5674Orientation.signs 1 0x9063)) = box5674_11_gram70_run0 := by decide +kernel

private theorem box5674_11_gram70_run : box5674_11_gram68_right.bind (run row5674Orientation.signs 1 0x9063) = box5674_11_gram70_run0 :=
  box5674_11_gram70_run0_eq

private def box5674_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram70_run0 0 0 7 9 (-94017899261327) false).map Grid.toRows)
private def box5674_11_gram70_left : Option (Grid 12) := box5674_11_gram70_leftRows.map Grid.ofRows
private theorem box5674_11_gram70_left_eq : splitChild? row5674Orientation.signs box5674_11_gram70_run0 0 0 7 9 (-94017899261327) false = box5674_11_gram70_left := by decide +kernel

private def box5674_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram70_run0 0 0 7 9 (-94017899261327) true).map Grid.toRows)
private def box5674_11_gram70_right : Option (Grid 12) := box5674_11_gram70_rightRows.map Grid.ofRows
private theorem box5674_11_gram70_right_eq : splitChild? row5674Orientation.signs box5674_11_gram70_run0 0 0 7 9 (-94017899261327) true = box5674_11_gram70_right := by decide +kernel

private def box5674_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram70_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5674_11_gram71_run0 : Option (Grid 12) := box5674_11_gram71_run0Rows.map Grid.ofRows
private theorem box5674_11_gram71_run0_eq : (box5674_11_gram70_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693)) = box5674_11_gram71_run0 := by decide +kernel

private theorem box5674_11_gram71_run : box5674_11_gram70_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693) = box5674_11_gram71_run0 :=
  box5674_11_gram71_run0_eq

private def box5674_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram71_run0 0 0 1 9 (46168416962190) false).map Grid.toRows)
private def box5674_11_gram71_left : Option (Grid 12) := box5674_11_gram71_leftRows.map Grid.ofRows
private theorem box5674_11_gram71_left_eq : splitChild? row5674Orientation.signs box5674_11_gram71_run0 0 0 1 9 (46168416962190) false = box5674_11_gram71_left := by decide +kernel

private def box5674_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram71_run0 0 0 1 9 (46168416962190) true).map Grid.toRows)
private def box5674_11_gram71_right : Option (Grid 12) := box5674_11_gram71_rightRows.map Grid.ofRows
private theorem box5674_11_gram71_right_eq : splitChild? row5674Orientation.signs box5674_11_gram71_run0 0 0 1 9 (46168416962190) true = box5674_11_gram71_right := by decide +kernel

private def box5674_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram71_left.bind (run row5674Orientation.signs 8 0x8194a295a173b9328041403198704391409192617190))).map Grid.toRows)
private def box5674_11_gram72_run0 : Option (Grid 12) := box5674_11_gram72_run0Rows.map Grid.ofRows
private theorem box5674_11_gram72_run0_eq : (box5674_11_gram71_left.bind (run row5674Orientation.signs 8 0x8194a295a173b9328041403198704391409192617190)) = box5674_11_gram72_run0 := by decide +kernel

private def box5674_11_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram72_run0.bind (run row5674Orientation.signs 3 0x8194a295a173))).map Grid.toRows)
private def box5674_11_gram72_run8 : Option (Grid 12) := box5674_11_gram72_run8Rows.map Grid.ofRows
private theorem box5674_11_gram72_run8_eq : (box5674_11_gram72_run0.bind (run row5674Orientation.signs 3 0x8194a295a173)) = box5674_11_gram72_run8 := by decide +kernel

private theorem box5674_11_gram72_run : box5674_11_gram71_left.bind (run row5674Orientation.signs 11 0x8194a295a173b9328041403198704391409192617190) = box5674_11_gram72_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x8194a295a173b9328041403198704391409192617190 box5674_11_gram72_run0_eq (box5674_11_gram72_run8_eq)

private def box5674_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram72_run8 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5674_11_gram72_left : Option (Grid 12) := box5674_11_gram72_leftRows.map Grid.ofRows
private theorem box5674_11_gram72_left_eq : splitChild? row5674Orientation.signs box5674_11_gram72_run8 0 0 3 9 (-148983501351281) false = box5674_11_gram72_left := by decide +kernel

private def box5674_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram72_run8 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5674_11_gram72_right : Option (Grid 12) := box5674_11_gram72_rightRows.map Grid.ofRows
private theorem box5674_11_gram72_right_eq : splitChild? row5674Orientation.signs box5674_11_gram72_run8 0 0 3 9 (-148983501351281) true = box5674_11_gram72_right := by decide +kernel

private def box5674_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram72_left.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210b3968194b073b2638043b062b9324091926132618041403121909870a697a097b796b3967693b2939073906380434391))).map Grid.toRows)
private def box5674_11_gram73_run0 : Option (Grid 12) := box5674_11_gram73_run0Rows.map Grid.ofRows
private theorem box5674_11_gram73_run0_eq : (box5674_11_gram72_left.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210b3968194b073b2638043b062b9324091926132618041403121909870a697a097b796b3967693b2939073906380434391)) = box5674_11_gram73_run0 := by decide +kernel

private def box5674_11_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram73_run0.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210b3968194b073b2638043b062b9324091926132618041403121909870a697a097))).map Grid.toRows)
private def box5674_11_gram73_run8 : Option (Grid 12) := box5674_11_gram73_run8Rows.map Grid.ofRows
private theorem box5674_11_gram73_run8_eq : (box5674_11_gram73_run0.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210b3968194b073b2638043b062b9324091926132618041403121909870a697a097)) = box5674_11_gram73_run8 := by decide +kernel

private def box5674_11_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram73_run8.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210b3968194b073b2638043b062b9324091))).map Grid.toRows)
private def box5674_11_gram73_run16 : Option (Grid 12) := box5674_11_gram73_run16Rows.map Grid.ofRows
private theorem box5674_11_gram73_run16_eq : (box5674_11_gram73_run8.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210b3968194b073b2638043b062b9324091)) = box5674_11_gram73_run16 := by decide +kernel

private def box5674_11_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram73_run16.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210))).map Grid.toRows)
private def box5674_11_gram73_run24 : Option (Grid 12) := box5674_11_gram73_run24Rows.map Grid.ofRows
private theorem box5674_11_gram73_run24_eq : (box5674_11_gram73_run16.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210)) = box5674_11_gram73_run24 := by decide +kernel

private def box5674_11_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram73_run24.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062))).map Grid.toRows)
private def box5674_11_gram73_run32 : Option (Grid 12) := box5674_11_gram73_run32Rows.map Grid.ofRows
private theorem box5674_11_gram73_run32_eq : (box5674_11_gram73_run24.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062)) = box5674_11_gram73_run32 := by decide +kernel

private def box5674_11_gram73_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram73_run32.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870))).map Grid.toRows)
private def box5674_11_gram73_run40 : Option (Grid 12) := box5674_11_gram73_run40Rows.map Grid.ofRows
private theorem box5674_11_gram73_run40_eq : (box5674_11_gram73_run32.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870)) = box5674_11_gram73_run40 := by decide +kernel

private def box5674_11_gram73_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram73_run40.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b396))).map Grid.toRows)
private def box5674_11_gram73_run48 : Option (Grid 12) := box5674_11_gram73_run48Rows.map Grid.ofRows
private theorem box5674_11_gram73_run48_eq : (box5674_11_gram73_run40.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b396)) = box5674_11_gram73_run48 := by decide +kernel

private def box5674_11_gram73_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram73_run48.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184))).map Grid.toRows)
private def box5674_11_gram73_run56 : Option (Grid 12) := box5674_11_gram73_run56Rows.map Grid.ofRows
private theorem box5674_11_gram73_run56_eq : (box5674_11_gram73_run48.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184)) = box5674_11_gram73_run56 := by decide +kernel

private def box5674_11_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram73_run56.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396))).map Grid.toRows)
private def box5674_11_gram73_run64 : Option (Grid 12) := box5674_11_gram73_run64Rows.map Grid.ofRows
private theorem box5674_11_gram73_run64_eq : (box5674_11_gram73_run56.bind (run row5674Orientation.signs 8 0x30b1b396b184b162b062b291b961b921b430b130b396)) = box5674_11_gram73_run64 := by decide +kernel

private def box5674_11_gram73_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram73_run64.bind (run row5674Orientation.signs 3 0x30b1b396b184))).map Grid.toRows)
private def box5674_11_gram73_run72 : Option (Grid 12) := box5674_11_gram73_run72Rows.map Grid.ofRows
private theorem box5674_11_gram73_run72_eq : (box5674_11_gram73_run64.bind (run row5674Orientation.signs 3 0x30b1b396b184)) = box5674_11_gram73_run72 := by decide +kernel

private theorem box5674_11_gram73_run : box5674_11_gram72_left.bind (run row5674Orientation.signs 75 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210b3968194b073b2638043b062b9324091926132618041403121909870a697a097b796b3967693b2939073906380434391) = box5674_11_gram73_run72 :=
  run_from_eq row5674Orientation.signs 8 67 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210b3968194b073b2638043b062b9324091926132618041403121909870a697a097b796b3967693b2939073906380434391 box5674_11_gram73_run0_eq (run_from_eq row5674Orientation.signs 8 59 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210b3968194b073b2638043b062b9324091926132618041403121909870a697a097 box5674_11_gram73_run8_eq (run_from_eq row5674Orientation.signs 8 51 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210b3968194b073b2638043b062b9324091 box5674_11_gram73_run16_eq (run_from_eq row5674Orientation.signs 8 43 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210 box5674_11_gram73_run24_eq (run_from_eq row5674Orientation.signs 8 35 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062 box5674_11_gram73_run32_eq (run_from_eq row5674Orientation.signs 8 27 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870 box5674_11_gram73_run40_eq (run_from_eq row5674Orientation.signs 8 19 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b396 box5674_11_gram73_run48_eq (run_from_eq row5674Orientation.signs 8 11 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184 box5674_11_gram73_run56_eq (run_from_eq row5674Orientation.signs 8 3 0x30b1b396b184b162b062b291b961b921b430b130b396 box5674_11_gram73_run64_eq (box5674_11_gram73_run72_eq)))))))))

def box5674_11_gram73 : Tree 12 := .close 75 0x30b1b396b184b162b062b291b961b921b430b130b396b184b062b291b031b921b430b396b184b162b062b9326032b291b4303210b3968194b184b073b062b932b29121909870b4303210b0a6b796b3968194b184b062b93260329261804121909870b4303210b3968194b073b2638043b062b9324091926132618041403121909870a697a097b796b3967693b2939073906380434391
private theorem box5674_11_gram73_checked : box5674_11_gram73.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram73_run (by decide +kernel)

private def box5674_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram72_right.bind (run row5674Orientation.signs 8 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032a29132919261403198702130431032103296a295b293a17395a26592a29192618041403121304310a397329640919031))).map Grid.toRows)
private def box5674_11_gram74_run0 : Option (Grid 12) := box5674_11_gram74_run0Rows.map Grid.ofRows
private theorem box5674_11_gram74_run0_eq : (box5674_11_gram72_right.bind (run row5674Orientation.signs 8 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032a29132919261403198702130431032103296a295b293a17395a26592a29192618041403121304310a397329640919031)) = box5674_11_gram74_run0 := by decide +kernel

private def box5674_11_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram74_run0.bind (run row5674Orientation.signs 8 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032a29132919261403198702130431032103296a295b293a17395a26592a2919261))).map Grid.toRows)
private def box5674_11_gram74_run8 : Option (Grid 12) := box5674_11_gram74_run8Rows.map Grid.ofRows
private theorem box5674_11_gram74_run8_eq : (box5674_11_gram74_run0.bind (run row5674Orientation.signs 8 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032a29132919261403198702130431032103296a295b293a17395a26592a2919261)) = box5674_11_gram74_run8 := by decide +kernel

private def box5674_11_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram74_run8.bind (run row5674Orientation.signs 8 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032a2913291926140319870213043103210))).map Grid.toRows)
private def box5674_11_gram74_run16 : Option (Grid 12) := box5674_11_gram74_run16Rows.map Grid.ofRows
private theorem box5674_11_gram74_run16_eq : (box5674_11_gram74_run8.bind (run row5674Orientation.signs 8 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032a2913291926140319870213043103210)) = box5674_11_gram74_run16 := by decide +kernel

private def box5674_11_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram74_run16.bind (run row5674Orientation.signs 8 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032))).map Grid.toRows)
private def box5674_11_gram74_run24 : Option (Grid 12) := box5674_11_gram74_run24Rows.map Grid.ofRows
private theorem box5674_11_gram74_run24_eq : (box5674_11_gram74_run16.bind (run row5674Orientation.signs 8 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032)) = box5674_11_gram74_run24 := by decide +kernel

private def box5674_11_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram74_run24.bind (run row5674Orientation.signs 8 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210))).map Grid.toRows)
private def box5674_11_gram74_run32 : Option (Grid 12) := box5674_11_gram74_run32Rows.map Grid.ofRows
private theorem box5674_11_gram74_run32_eq : (box5674_11_gram74_run24.bind (run row5674Orientation.signs 8 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210)) = box5674_11_gram74_run32 := by decide +kernel

private def box5674_11_gram74_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram74_run32.bind (run row5674Orientation.signs 8 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162))).map Grid.toRows)
private def box5674_11_gram74_run40 : Option (Grid 12) := box5674_11_gram74_run40Rows.map Grid.ofRows
private theorem box5674_11_gram74_run40_eq : (box5674_11_gram74_run32.bind (run row5674Orientation.signs 8 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162)) = box5674_11_gram74_run40 := by decide +kernel

private def box5674_11_gram74_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram74_run40.bind (run row5674Orientation.signs 6 0x973232b1b261b23121303210))).map Grid.toRows)
private def box5674_11_gram74_run48 : Option (Grid 12) := box5674_11_gram74_run48Rows.map Grid.ofRows
private theorem box5674_11_gram74_run48_eq : (box5674_11_gram74_run40.bind (run row5674Orientation.signs 6 0x973232b1b261b23121303210)) = box5674_11_gram74_run48 := by decide +kernel

private theorem box5674_11_gram74_run : box5674_11_gram72_right.bind (run row5674Orientation.signs 54 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032a29132919261403198702130431032103296a295b293a17395a26592a29192618041403121304310a397329640919031) = box5674_11_gram74_run48 :=
  run_from_eq row5674Orientation.signs 8 46 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032a29132919261403198702130431032103296a295b293a17395a26592a29192618041403121304310a397329640919031 box5674_11_gram74_run0_eq (run_from_eq row5674Orientation.signs 8 38 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032a29132919261403198702130431032103296a295b293a17395a26592a2919261 box5674_11_gram74_run8_eq (run_from_eq row5674Orientation.signs 8 30 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032a2913291926140319870213043103210 box5674_11_gram74_run16_eq (run_from_eq row5674Orientation.signs 8 22 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032 box5674_11_gram74_run24_eq (run_from_eq row5674Orientation.signs 8 14 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210 box5674_11_gram74_run32_eq (run_from_eq row5674Orientation.signs 8 6 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162 box5674_11_gram74_run40_eq (box5674_11_gram74_run48_eq))))))

def box5674_11_gram74 : Tree 12 := .close 54 0x973232b1b261b231213032103297b39672a5a295b184729395a2b162b932a29192617590b430213043103210b3968194906395a2b0625062b9326032a29132919261403198702130431032103296a295b293a17395a26592a29192618041403121304310a397329640919031
private theorem box5674_11_gram74_checked : box5674_11_gram74.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram74_run (by decide +kernel)

def box5674_11_gram72 : Tree 12 := .split 11 0x8194a295a173b9328041403198704391409192617190 3 9 (-148983501351281) box5674_11_gram73 box5674_11_gram74
private theorem box5674_11_gram72_checked : box5674_11_gram72.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram72_run box5674_11_gram72_left_eq box5674_11_gram72_right_eq box5674_11_gram73_checked box5674_11_gram74_checked

private theorem box5674_11_gram75_run : box5674_11_gram71_right.bind (run row5674Orientation.signs 0 0x0) = box5674_11_gram71_right :=
  run_from_zero row5674Orientation.signs 0 box5674_11_gram71_right

private def box5674_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram71_right 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5674_11_gram75_left : Option (Grid 12) := box5674_11_gram75_leftRows.map Grid.ofRows
private theorem box5674_11_gram75_left_eq : splitChild? row5674Orientation.signs box5674_11_gram71_right 0 0 3 9 (-148983501351281) false = box5674_11_gram75_left := by decide +kernel

private def box5674_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram71_right 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5674_11_gram75_right : Option (Grid 12) := box5674_11_gram75_rightRows.map Grid.ofRows
private theorem box5674_11_gram75_right_eq : splitChild? row5674Orientation.signs box5674_11_gram71_right 0 0 3 9 (-148983501351281) true = box5674_11_gram75_right := by decide +kernel

private def box5674_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram75_left.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b4324291326142902190321060977163b243439142914091903142902190a697a097b3967693b29391739063b93240919031))).map Grid.toRows)
private def box5674_11_gram76_run0 : Option (Grid 12) := box5674_11_gram76_run0Rows.map Grid.ofRows
private theorem box5674_11_gram76_run0_eq : (box5674_11_gram75_left.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b4324291326142902190321060977163b243439142914091903142902190a697a097b3967693b29391739063b93240919031)) = box5674_11_gram76_run0 := by decide +kernel

private def box5674_11_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram76_run0.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b4324291326142902190321060977163b243439142914091903142902190a697a097))).map Grid.toRows)
private def box5674_11_gram76_run8 : Option (Grid 12) := box5674_11_gram76_run8Rows.map Grid.ofRows
private theorem box5674_11_gram76_run8_eq : (box5674_11_gram76_run0.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b4324291326142902190321060977163b243439142914091903142902190a697a097)) = box5674_11_gram76_run8 := by decide +kernel

private def box5674_11_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram76_run8.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b4324291326142902190321060977163b243))).map Grid.toRows)
private def box5674_11_gram76_run16 : Option (Grid 12) := box5674_11_gram76_run16Rows.map Grid.ofRows
private theorem box5674_11_gram76_run16_eq : (box5674_11_gram76_run8.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b4324291326142902190321060977163b243)) = box5674_11_gram76_run16 := by decide +kernel

private def box5674_11_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram76_run16.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b432))).map Grid.toRows)
private def box5674_11_gram76_run24 : Option (Grid 12) := box5674_11_gram76_run24Rows.map Grid.ofRows
private theorem box5674_11_gram76_run24_eq : (box5674_11_gram76_run16.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b432)) = box5674_11_gram76_run24 := by decide +kernel

private def box5674_11_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram76_run24.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062))).map Grid.toRows)
private def box5674_11_gram76_run32 : Option (Grid 12) := box5674_11_gram76_run32Rows.map Grid.ofRows
private theorem box5674_11_gram76_run32_eq : (box5674_11_gram76_run24.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062)) = box5674_11_gram76_run32 := by decide +kernel

private def box5674_11_gram76_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram76_run32.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8))).map Grid.toRows)
private def box5674_11_gram76_run40 : Option (Grid 12) := box5674_11_gram76_run40Rows.map Grid.ofRows
private theorem box5674_11_gram76_run40_eq : (box5674_11_gram76_run32.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8)) = box5674_11_gram76_run40 := by decide +kernel

private def box5674_11_gram76_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram76_run40.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796))).map Grid.toRows)
private def box5674_11_gram76_run48 : Option (Grid 12) := box5674_11_gram76_run48Rows.map Grid.ofRows
private theorem box5674_11_gram76_run48_eq : (box5674_11_gram76_run40.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796)) = box5674_11_gram76_run48 := by decide +kernel

private def box5674_11_gram76_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram76_run48.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b184))).map Grid.toRows)
private def box5674_11_gram76_run56 : Option (Grid 12) := box5674_11_gram76_run56Rows.map Grid.ofRows
private theorem box5674_11_gram76_run56_eq : (box5674_11_gram76_run48.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b184)) = box5674_11_gram76_run56 := by decide +kernel

private def box5674_11_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram76_run56.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291))).map Grid.toRows)
private def box5674_11_gram76_run64 : Option (Grid 12) := box5674_11_gram76_run64Rows.map Grid.ofRows
private theorem box5674_11_gram76_run64_eq : (box5674_11_gram76_run56.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291)) = box5674_11_gram76_run64 := by decide +kernel

private def box5674_11_gram76_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram76_run64.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130))).map Grid.toRows)
private def box5674_11_gram76_run72 : Option (Grid 12) := box5674_11_gram76_run72Rows.map Grid.ofRows
private theorem box5674_11_gram76_run72_eq : (box5674_11_gram76_run64.bind (run row5674Orientation.signs 8 0xb1848192b162613298b192b1b961b2618241b921b1302130)) = box5674_11_gram76_run72 := by decide +kernel

private def box5674_11_gram76_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram76_run72.bind (run row5674Orientation.signs 4 0xb1848192b1626132))).map Grid.toRows)
private def box5674_11_gram76_run80 : Option (Grid 12) := box5674_11_gram76_run80Rows.map Grid.ofRows
private theorem box5674_11_gram76_run80_eq : (box5674_11_gram76_run72.bind (run row5674Orientation.signs 4 0xb1848192b1626132)) = box5674_11_gram76_run80 := by decide +kernel

private theorem box5674_11_gram76_run : box5674_11_gram75_left.bind (run row5674Orientation.signs 84 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b4324291326142902190321060977163b243439142914091903142902190a697a097b3967693b29391739063b93240919031) = box5674_11_gram76_run80 :=
  run_from_eq row5674Orientation.signs 8 76 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b4324291326142902190321060977163b243439142914091903142902190a697a097b3967693b29391739063b93240919031 box5674_11_gram76_run0_eq (run_from_eq row5674Orientation.signs 8 68 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b4324291326142902190321060977163b243439142914091903142902190a697a097 box5674_11_gram76_run8_eq (run_from_eq row5674Orientation.signs 8 60 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b4324291326142902190321060977163b243 box5674_11_gram76_run16_eq (run_from_eq row5674Orientation.signs 8 52 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b432 box5674_11_gram76_run24_eq (run_from_eq row5674Orientation.signs 8 44 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062 box5674_11_gram76_run32_eq (run_from_eq row5674Orientation.signs 8 36 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8 box5674_11_gram76_run40_eq (run_from_eq row5674Orientation.signs 8 28 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796 box5674_11_gram76_run48_eq (run_from_eq row5674Orientation.signs 8 20 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b184 box5674_11_gram76_run56_eq (run_from_eq row5674Orientation.signs 8 12 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291 box5674_11_gram76_run64_eq (run_from_eq row5674Orientation.signs 8 4 0xb1848192b162613298b192b1b961b2618241b921b1302130 box5674_11_gram76_run72_eq (box5674_11_gram76_run80_eq))))))))))

def box5674_11_gram76 : Tree 12 := .close 84 0xb1848192b162613298b192b1b961b2618241b921b1302130321021b6b39698b4b1848174b062b291b961b921b430b13074b8b796b396b1848174b043b062b031b921b43074b8b796b1848174b243b162b062b932b43074b8b796b396b243b062b932b430b243b062b4303210b0a6b396b243b062b932b4324291326142902190321060977163b243439142914091903142902190a697a097b3967693b29391739063b93240919031
private theorem box5674_11_gram76_checked : box5674_11_gram76.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram76_run (by decide +kernel)

private def box5674_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram75_right.bind (run row5674Orientation.signs 8 0xb062a295b2937293906395a25062b93260323210b396a295a29395a2b93221303210a295b293a29395a221303210a295a293213032102130a3973296))).map Grid.toRows)
private def box5674_11_gram77_run0 : Option (Grid 12) := box5674_11_gram77_run0Rows.map Grid.ofRows
private theorem box5674_11_gram77_run0_eq : (box5674_11_gram75_right.bind (run row5674Orientation.signs 8 0xb062a295b2937293906395a25062b93260323210b396a295a29395a2b93221303210a295b293a29395a221303210a295a293213032102130a3973296)) = box5674_11_gram77_run0 := by decide +kernel

private def box5674_11_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram77_run0.bind (run row5674Orientation.signs 8 0xb062a295b2937293906395a25062b93260323210b396a295a29395a2b93221303210a295b293a29395a22130))).map Grid.toRows)
private def box5674_11_gram77_run8 : Option (Grid 12) := box5674_11_gram77_run8Rows.map Grid.ofRows
private theorem box5674_11_gram77_run8_eq : (box5674_11_gram77_run0.bind (run row5674Orientation.signs 8 0xb062a295b2937293906395a25062b93260323210b396a295a29395a2b93221303210a295b293a29395a22130)) = box5674_11_gram77_run8 := by decide +kernel

private def box5674_11_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram77_run8.bind (run row5674Orientation.signs 8 0xb062a295b2937293906395a25062b93260323210b396a295a29395a2))).map Grid.toRows)
private def box5674_11_gram77_run16 : Option (Grid 12) := box5674_11_gram77_run16Rows.map Grid.ofRows
private theorem box5674_11_gram77_run16_eq : (box5674_11_gram77_run8.bind (run row5674Orientation.signs 8 0xb062a295b2937293906395a25062b93260323210b396a295a29395a2)) = box5674_11_gram77_run16 := by decide +kernel

private def box5674_11_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram77_run16.bind (run row5674Orientation.signs 6 0xb062a295b2937293906395a2))).map Grid.toRows)
private def box5674_11_gram77_run24 : Option (Grid 12) := box5674_11_gram77_run24Rows.map Grid.ofRows
private theorem box5674_11_gram77_run24_eq : (box5674_11_gram77_run16.bind (run row5674Orientation.signs 6 0xb062a295b2937293906395a2)) = box5674_11_gram77_run24 := by decide +kernel

private theorem box5674_11_gram77_run : box5674_11_gram75_right.bind (run row5674Orientation.signs 30 0xb062a295b2937293906395a25062b93260323210b396a295a29395a2b93221303210a295b293a29395a221303210a295a293213032102130a3973296) = box5674_11_gram77_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0xb062a295b2937293906395a25062b93260323210b396a295a29395a2b93221303210a295b293a29395a221303210a295a293213032102130a3973296 box5674_11_gram77_run0_eq (run_from_eq row5674Orientation.signs 8 14 0xb062a295b2937293906395a25062b93260323210b396a295a29395a2b93221303210a295b293a29395a22130 box5674_11_gram77_run8_eq (run_from_eq row5674Orientation.signs 8 6 0xb062a295b2937293906395a25062b93260323210b396a295a29395a2 box5674_11_gram77_run16_eq (box5674_11_gram77_run24_eq)))

private def box5674_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram77_run24 0 0 7 9 (-105438220737365) false).map Grid.toRows)
private def box5674_11_gram77_left : Option (Grid 12) := box5674_11_gram77_leftRows.map Grid.ofRows
private theorem box5674_11_gram77_left_eq : splitChild? row5674Orientation.signs box5674_11_gram77_run24 0 0 7 9 (-105438220737365) false = box5674_11_gram77_left := by decide +kernel

private def box5674_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram77_run24 0 0 7 9 (-105438220737365) true).map Grid.toRows)
private def box5674_11_gram77_right : Option (Grid 12) := box5674_11_gram77_rightRows.map Grid.ofRows
private theorem box5674_11_gram77_right_eq : splitChild? row5674Orientation.signs box5674_11_gram77_run24 0 0 7 9 (-105438220737365) true = box5674_11_gram77_right := by decide +kernel

private def box5674_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram77_left.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a297329772a5a29595a27590a29772a5a295a2b3b2a395a27590b396a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a063a397))).map Grid.toRows)
private def box5674_11_gram78_run0 : Option (Grid 12) := box5674_11_gram78_run0Rows.map Grid.ofRows
private theorem box5674_11_gram78_run0_eq : (box5674_11_gram77_left.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a297329772a5a29595a27590a29772a5a295a2b3b2a395a27590b396a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a063a397)) = box5674_11_gram78_run0 := by decide +kernel

private def box5674_11_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram78_run0.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a297329772a5a29595a27590a29772a5a295a2b3b2a395a27590b396a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_11_gram78_run8 : Option (Grid 12) := box5674_11_gram78_run8Rows.map Grid.ofRows
private theorem box5674_11_gram78_run8_eq : (box5674_11_gram78_run0.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a297329772a5a29595a27590a29772a5a295a2b3b2a395a27590b396a295a2b3b2a3ba93)) = box5674_11_gram78_run8 := by decide +kernel

private def box5674_11_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram78_run8.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a297329772a5a29595a27590a29772a5a295a2b3))).map Grid.toRows)
private def box5674_11_gram78_run16 : Option (Grid 12) := box5674_11_gram78_run16Rows.map Grid.ofRows
private theorem box5674_11_gram78_run16_eq : (box5674_11_gram78_run8.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a297329772a5a29595a27590a29772a5a295a2b3)) = box5674_11_gram78_run16 := by decide +kernel

private def box5674_11_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram78_run16.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a2973297))).map Grid.toRows)
private def box5674_11_gram78_run24 : Option (Grid 12) := box5674_11_gram78_run24Rows.map Grid.ofRows
private theorem box5674_11_gram78_run24_eq : (box5674_11_gram78_run16.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a2973297)) = box5674_11_gram78_run24 := by decide +kernel

private def box5674_11_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram78_run24.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293))).map Grid.toRows)
private def box5674_11_gram78_run32 : Option (Grid 12) := box5674_11_gram78_run32Rows.map Grid.ofRows
private theorem box5674_11_gram78_run32_eq : (box5674_11_gram78_run24.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293)) = box5674_11_gram78_run32 := by decide +kernel

private def box5674_11_gram78_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram78_run32.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032))).map Grid.toRows)
private def box5674_11_gram78_run40 : Option (Grid 12) := box5674_11_gram78_run40Rows.map Grid.ofRows
private theorem box5674_11_gram78_run40_eq : (box5674_11_gram78_run32.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032)) = box5674_11_gram78_run40 := by decide +kernel

private def box5674_11_gram78_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram78_run40.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297))).map Grid.toRows)
private def box5674_11_gram78_run48 : Option (Grid 12) := box5674_11_gram78_run48Rows.map Grid.ofRows
private theorem box5674_11_gram78_run48_eq : (box5674_11_gram78_run40.bind (run row5674Orientation.signs 8 0x937297323210329772a5a295729395a2759021303210a297)) = box5674_11_gram78_run48 := by decide +kernel

private def box5674_11_gram78_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram78_run48.bind (run row5674Orientation.signs 4 0x9372973232103297))).map Grid.toRows)
private def box5674_11_gram78_run56 : Option (Grid 12) := box5674_11_gram78_run56Rows.map Grid.ofRows
private theorem box5674_11_gram78_run56_eq : (box5674_11_gram78_run48.bind (run row5674Orientation.signs 4 0x9372973232103297)) = box5674_11_gram78_run56 := by decide +kernel

private theorem box5674_11_gram78_run : box5674_11_gram77_left.bind (run row5674Orientation.signs 60 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a297329772a5a29595a27590a29772a5a295a2b3b2a395a27590b396a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a063a397) = box5674_11_gram78_run56 :=
  run_from_eq row5674Orientation.signs 8 52 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a297329772a5a29595a27590a29772a5a295a2b3b2a395a27590b396a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a063a397 box5674_11_gram78_run0_eq (run_from_eq row5674Orientation.signs 8 44 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a297329772a5a29595a27590a29772a5a295a2b3b2a395a27590b396a295a2b3b2a3ba93 box5674_11_gram78_run8_eq (run_from_eq row5674Orientation.signs 8 36 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a297329772a5a29595a27590a29772a5a295a2b3 box5674_11_gram78_run16_eq (run_from_eq row5674Orientation.signs 8 28 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a2973297 box5674_11_gram78_run24_eq (run_from_eq row5674Orientation.signs 8 20 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293 box5674_11_gram78_run32_eq (run_from_eq row5674Orientation.signs 8 12 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032 box5674_11_gram78_run40_eq (run_from_eq row5674Orientation.signs 8 4 0x937297323210329772a5a295729395a2759021303210a297 box5674_11_gram78_run48_eq (box5674_11_gram78_run56_eq)))))))

def box5674_11_gram78 : Tree 12 := .close 60 0x937297323210329772a5a295729395a2759021303210a297329772a5a2957293906395a250a26032759021303210a297329772a5a2957293906395a25062603275902130a297329772a5a29595a27590a29772a5a295a2b3b2a395a27590b396a295a2b3b2a3ba9395a2b932a2b3b2a3ba93a293a063a397
private theorem box5674_11_gram78_checked : box5674_11_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram77_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram78_run (by decide +kernel)

private def box5674_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram77_right.bind (run row5674Orientation.signs 8 0xa29595a2a293a173b0737163a397b79676939073))).map Grid.toRows)
private def box5674_11_gram79_run0 : Option (Grid 12) := box5674_11_gram79_run0Rows.map Grid.ofRows
private theorem box5674_11_gram79_run0_eq : (box5674_11_gram77_right.bind (run row5674Orientation.signs 8 0xa29595a2a293a173b0737163a397b79676939073)) = box5674_11_gram79_run0 := by decide +kernel

private def box5674_11_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram79_run0.bind (run row5674Orientation.signs 2 0xa29595a2))).map Grid.toRows)
private def box5674_11_gram79_run8 : Option (Grid 12) := box5674_11_gram79_run8Rows.map Grid.ofRows
private theorem box5674_11_gram79_run8_eq : (box5674_11_gram79_run0.bind (run row5674Orientation.signs 2 0xa29595a2)) = box5674_11_gram79_run8 := by decide +kernel

private theorem box5674_11_gram79_run : box5674_11_gram77_right.bind (run row5674Orientation.signs 10 0xa29595a2a293a173b0737163a397b79676939073) = box5674_11_gram79_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xa29595a2a293a173b0737163a397b79676939073 box5674_11_gram79_run0_eq (box5674_11_gram79_run8_eq)

private def box5674_11_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram79_run8 0 0 1 9 (56504640240736) false).map Grid.toRows)
private def box5674_11_gram79_left : Option (Grid 12) := box5674_11_gram79_leftRows.map Grid.ofRows
private theorem box5674_11_gram79_left_eq : splitChild? row5674Orientation.signs box5674_11_gram79_run8 0 0 1 9 (56504640240736) false = box5674_11_gram79_left := by decide +kernel

private def box5674_11_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram79_run8 0 0 1 9 (56504640240736) true).map Grid.toRows)
private def box5674_11_gram79_right : Option (Grid 12) := box5674_11_gram79_rightRows.map Grid.ofRows
private theorem box5674_11_gram79_right_eq : splitChild? row5674Orientation.signs box5674_11_gram79_run8 0 0 1 9 (56504640240736) true = box5674_11_gram79_right := by decide +kernel

private def box5674_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram79_left.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b9326032759098703210a297329672a5a295b293729395a2a291429192618041759021303296a295804395a265924391a29140919261))).map Grid.toRows)
private def box5674_11_gram80_run0 : Option (Grid 12) := box5674_11_gram80_run0Rows.map Grid.ofRows
private theorem box5674_11_gram80_run0_eq : (box5674_11_gram79_left.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b9326032759098703210a297329672a5a295b293729395a2a291429192618041759021303296a295804395a265924391a29140919261)) = box5674_11_gram80_run0 := by decide +kernel

private def box5674_11_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram80_run0.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b9326032759098703210a297329672a5a295b293729395a2a291429192618041759021303296))).map Grid.toRows)
private def box5674_11_gram80_run8 : Option (Grid 12) := box5674_11_gram80_run8Rows.map Grid.ofRows
private theorem box5674_11_gram80_run8_eq : (box5674_11_gram80_run0.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b9326032759098703210a297329672a5a295b293729395a2a291429192618041759021303296)) = box5674_11_gram80_run8 := by decide +kernel

private def box5674_11_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram80_run8.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b9326032759098703210a297329672a5a295b2937293))).map Grid.toRows)
private def box5674_11_gram80_run16 : Option (Grid 12) := box5674_11_gram80_run16Rows.map Grid.ofRows
private theorem box5674_11_gram80_run16_eq : (box5674_11_gram80_run8.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b9326032759098703210a297329672a5a295b2937293)) = box5674_11_gram80_run16 := by decide +kernel

private def box5674_11_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram80_run16.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b93260327590))).map Grid.toRows)
private def box5674_11_gram80_run24 : Option (Grid 12) := box5674_11_gram80_run24Rows.map Grid.ofRows
private theorem box5674_11_gram80_run24_eq : (box5674_11_gram80_run16.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b93260327590)) = box5674_11_gram80_run24 := by decide +kernel

private def box5674_11_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram80_run24.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a295))).map Grid.toRows)
private def box5674_11_gram80_run32 : Option (Grid 12) := box5674_11_gram80_run32Rows.map Grid.ofRows
private theorem box5674_11_gram80_run32_eq : (box5674_11_gram80_run24.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a295)) = box5674_11_gram80_run32 := by decide +kernel

private def box5674_11_gram80_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram80_run32.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a29261))).map Grid.toRows)
private def box5674_11_gram80_run40 : Option (Grid 12) := box5674_11_gram80_run40Rows.map Grid.ofRows
private theorem box5674_11_gram80_run40_eq : (box5674_11_gram80_run32.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a29261)) = box5674_11_gram80_run40 := by decide +kernel

private def box5674_11_gram80_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram80_run40.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8))).map Grid.toRows)
private def box5674_11_gram80_run48 : Option (Grid 12) := box5674_11_gram80_run48Rows.map Grid.ofRows
private theorem box5674_11_gram80_run48_eq : (box5674_11_gram80_run40.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8)) = box5674_11_gram80_run48 := by decide +kernel

private def box5674_11_gram80_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram80_run48.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432))).map Grid.toRows)
private def box5674_11_gram80_run56 : Option (Grid 12) := box5674_11_gram80_run56Rows.map Grid.ofRows
private theorem box5674_11_gram80_run56_eq : (box5674_11_gram80_run48.bind (run row5674Orientation.signs 8 0x3210329721b672a5a295b1848174729395a274927192b432)) = box5674_11_gram80_run56 := by decide +kernel

private def box5674_11_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram80_run56.bind (run row5674Orientation.signs 4 0x3210329721b672a5))).map Grid.toRows)
private def box5674_11_gram80_run64 : Option (Grid 12) := box5674_11_gram80_run64Rows.map Grid.ofRows
private theorem box5674_11_gram80_run64_eq : (box5674_11_gram80_run56.bind (run row5674Orientation.signs 4 0x3210329721b672a5)) = box5674_11_gram80_run64 := by decide +kernel

private theorem box5674_11_gram80_run : box5674_11_gram79_left.bind (run row5674Orientation.signs 68 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b9326032759098703210a297329672a5a295b293729395a2a291429192618041759021303296a295804395a265924391a29140919261) = box5674_11_gram80_run64 :=
  run_from_eq row5674Orientation.signs 8 60 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b9326032759098703210a297329672a5a295b293729395a2a291429192618041759021303296a295804395a265924391a29140919261 box5674_11_gram80_run0_eq (run_from_eq row5674Orientation.signs 8 52 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b9326032759098703210a297329672a5a295b293729395a2a291429192618041759021303296 box5674_11_gram80_run8_eq (run_from_eq row5674Orientation.signs 8 44 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b9326032759098703210a297329672a5a295b2937293 box5674_11_gram80_run16_eq (run_from_eq row5674Orientation.signs 8 36 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b93260327590 box5674_11_gram80_run24_eq (run_from_eq row5674Orientation.signs 8 28 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a295 box5674_11_gram80_run32_eq (run_from_eq row5674Orientation.signs 8 20 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a29261 box5674_11_gram80_run40_eq (run_from_eq row5674Orientation.signs 8 12 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8 box5674_11_gram80_run48_eq (run_from_eq row5674Orientation.signs 8 4 0x3210329721b672a5a295b1848174729395a274927192b432 box5674_11_gram80_run56_eq (box5674_11_gram80_run64_eq))))))))

def box5674_11_gram80 : Tree 12 := .close 68 0x3210329721b672a5a295b1848174729395a274927192b432b29142919261759042302130321074b8a297329772a5a295b184729395a292617590b4302130a2973297b39672a5a2958194729395a2b0625062b9326032759098703210a297329672a5a295b293729395a2a291429192618041759021303296a295804395a265924391a29140919261
private theorem box5674_11_gram80_checked : box5674_11_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram79_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram80_run (by decide +kernel)

private def box5674_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram79_right.bind (run row5674Orientation.signs 8 0xba32b261321021b6b1848174b43074b840b3ba93b062b291b031b430b396b184b162b062b932b291b430b396b1848174b93274b8b430439140919031))).map Grid.toRows)
private def box5674_11_gram81_run0 : Option (Grid 12) := box5674_11_gram81_run0Rows.map Grid.ofRows
private theorem box5674_11_gram81_run0_eq : (box5674_11_gram79_right.bind (run row5674Orientation.signs 8 0xba32b261321021b6b1848174b43074b840b3ba93b062b291b031b430b396b184b162b062b932b291b430b396b1848174b93274b8b430439140919031)) = box5674_11_gram81_run0 := by decide +kernel

private def box5674_11_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram81_run0.bind (run row5674Orientation.signs 8 0xba32b261321021b6b1848174b43074b840b3ba93b062b291b031b430b396b184b162b062b932b291b430b396))).map Grid.toRows)
private def box5674_11_gram81_run8 : Option (Grid 12) := box5674_11_gram81_run8Rows.map Grid.ofRows
private theorem box5674_11_gram81_run8_eq : (box5674_11_gram81_run0.bind (run row5674Orientation.signs 8 0xba32b261321021b6b1848174b43074b840b3ba93b062b291b031b430b396b184b162b062b932b291b430b396)) = box5674_11_gram81_run8 := by decide +kernel

private def box5674_11_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram81_run8.bind (run row5674Orientation.signs 8 0xba32b261321021b6b1848174b43074b840b3ba93b062b291b031b430))).map Grid.toRows)
private def box5674_11_gram81_run16 : Option (Grid 12) := box5674_11_gram81_run16Rows.map Grid.ofRows
private theorem box5674_11_gram81_run16_eq : (box5674_11_gram81_run8.bind (run row5674Orientation.signs 8 0xba32b261321021b6b1848174b43074b840b3ba93b062b291b031b430)) = box5674_11_gram81_run16 := by decide +kernel

private def box5674_11_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram81_run16.bind (run row5674Orientation.signs 6 0xba32b261321021b6b1848174))).map Grid.toRows)
private def box5674_11_gram81_run24 : Option (Grid 12) := box5674_11_gram81_run24Rows.map Grid.ofRows
private theorem box5674_11_gram81_run24_eq : (box5674_11_gram81_run16.bind (run row5674Orientation.signs 6 0xba32b261321021b6b1848174)) = box5674_11_gram81_run24 := by decide +kernel

private theorem box5674_11_gram81_run : box5674_11_gram79_right.bind (run row5674Orientation.signs 30 0xba32b261321021b6b1848174b43074b840b3ba93b062b291b031b430b396b184b162b062b932b291b430b396b1848174b93274b8b430439140919031) = box5674_11_gram81_run24 :=
  run_from_eq row5674Orientation.signs 8 22 0xba32b261321021b6b1848174b43074b840b3ba93b062b291b031b430b396b184b162b062b932b291b430b396b1848174b93274b8b430439140919031 box5674_11_gram81_run0_eq (run_from_eq row5674Orientation.signs 8 14 0xba32b261321021b6b1848174b43074b840b3ba93b062b291b031b430b396b184b162b062b932b291b430b396 box5674_11_gram81_run8_eq (run_from_eq row5674Orientation.signs 8 6 0xba32b261321021b6b1848174b43074b840b3ba93b062b291b031b430 box5674_11_gram81_run16_eq (box5674_11_gram81_run24_eq)))

def box5674_11_gram81 : Tree 12 := .close 30 0xba32b261321021b6b1848174b43074b840b3ba93b062b291b031b430b396b184b162b062b932b291b430b396b1848174b93274b8b430439140919031
private theorem box5674_11_gram81_checked : box5674_11_gram81.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram79_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram81_run (by decide +kernel)

def box5674_11_gram79 : Tree 12 := .split 10 0xa29595a2a293a173b0737163a397b79676939073 1 9 (56504640240736) box5674_11_gram80 box5674_11_gram81
private theorem box5674_11_gram79_checked : box5674_11_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram77_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram79_run box5674_11_gram79_left_eq box5674_11_gram79_right_eq box5674_11_gram80_checked box5674_11_gram81_checked

def box5674_11_gram77 : Tree 12 := .split 30 0xb062a295b2937293906395a25062b93260323210b396a295a29395a2b93221303210a295b293a29395a221303210a295a293213032102130a3973296 7 9 (-105438220737365) box5674_11_gram78 box5674_11_gram79
private theorem box5674_11_gram77_checked : box5674_11_gram77.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram75_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram77_run box5674_11_gram77_left_eq box5674_11_gram77_right_eq box5674_11_gram78_checked box5674_11_gram79_checked

def box5674_11_gram75 : Tree 12 := .split 0 0x0 3 9 (-148983501351281) box5674_11_gram76 box5674_11_gram77
private theorem box5674_11_gram75_checked : box5674_11_gram75.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram71_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram75_run box5674_11_gram75_left_eq box5674_11_gram75_right_eq box5674_11_gram76_checked box5674_11_gram77_checked

def box5674_11_gram71 : Tree 12 := .split 4 0xa063a697a3977693 1 9 (46168416962190) box5674_11_gram72 box5674_11_gram75
private theorem box5674_11_gram71_checked : box5674_11_gram71.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram71_run box5674_11_gram71_left_eq box5674_11_gram71_right_eq box5674_11_gram72_checked box5674_11_gram75_checked

private def box5674_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram70_right.bind (run row5674Orientation.signs 3 0xa39776939073))).map Grid.toRows)
private def box5674_11_gram82_run0 : Option (Grid 12) := box5674_11_gram82_run0Rows.map Grid.ofRows
private theorem box5674_11_gram82_run0_eq : (box5674_11_gram70_right.bind (run row5674Orientation.signs 3 0xa39776939073)) = box5674_11_gram82_run0 := by decide +kernel

private theorem box5674_11_gram82_run : box5674_11_gram70_right.bind (run row5674Orientation.signs 3 0xa39776939073) = box5674_11_gram82_run0 :=
  box5674_11_gram82_run0_eq

private def box5674_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram82_run0 0 0 1 9 (46168416962190) false).map Grid.toRows)
private def box5674_11_gram82_left : Option (Grid 12) := box5674_11_gram82_leftRows.map Grid.ofRows
private theorem box5674_11_gram82_left_eq : splitChild? row5674Orientation.signs box5674_11_gram82_run0 0 0 1 9 (46168416962190) false = box5674_11_gram82_left := by decide +kernel

private def box5674_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram82_run0 0 0 1 9 (46168416962190) true).map Grid.toRows)
private def box5674_11_gram82_right : Option (Grid 12) := box5674_11_gram82_rightRows.map Grid.ofRows
private theorem box5674_11_gram82_right_eq : splitChild? row5674Orientation.signs box5674_11_gram82_run0 0 0 1 9 (46168416962190) true = box5674_11_gram82_right := by decide +kernel

private def box5674_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram82_left.bind (run row5674Orientation.signs 8 0xa29595a2659250623210a295b29395a2a29192613261403121903210a1977196a295a1734391926171902190))).map Grid.toRows)
private def box5674_11_gram83_run0 : Option (Grid 12) := box5674_11_gram83_run0Rows.map Grid.ofRows
private theorem box5674_11_gram83_run0_eq : (box5674_11_gram82_left.bind (run row5674Orientation.signs 8 0xa29595a2659250623210a295b29395a2a29192613261403121903210a1977196a295a1734391926171902190)) = box5674_11_gram83_run0 := by decide +kernel

private def box5674_11_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram83_run0.bind (run row5674Orientation.signs 8 0xa29595a2659250623210a295b29395a2a29192613261403121903210))).map Grid.toRows)
private def box5674_11_gram83_run8 : Option (Grid 12) := box5674_11_gram83_run8Rows.map Grid.ofRows
private theorem box5674_11_gram83_run8_eq : (box5674_11_gram83_run0.bind (run row5674Orientation.signs 8 0xa29595a2659250623210a295b29395a2a29192613261403121903210)) = box5674_11_gram83_run8 := by decide +kernel

private def box5674_11_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram83_run8.bind (run row5674Orientation.signs 6 0xa29595a2659250623210a295))).map Grid.toRows)
private def box5674_11_gram83_run16 : Option (Grid 12) := box5674_11_gram83_run16Rows.map Grid.ofRows
private theorem box5674_11_gram83_run16_eq : (box5674_11_gram83_run8.bind (run row5674Orientation.signs 6 0xa29595a2659250623210a295)) = box5674_11_gram83_run16 := by decide +kernel

private theorem box5674_11_gram83_run : box5674_11_gram82_left.bind (run row5674Orientation.signs 22 0xa29595a2659250623210a295b29395a2a29192613261403121903210a1977196a295a1734391926171902190) = box5674_11_gram83_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0xa29595a2659250623210a295b29395a2a29192613261403121903210a1977196a295a1734391926171902190 box5674_11_gram83_run0_eq (run_from_eq row5674Orientation.signs 8 6 0xa29595a2659250623210a295b29395a2a29192613261403121903210 box5674_11_gram83_run8_eq (box5674_11_gram83_run16_eq))

private def box5674_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram83_run16 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5674_11_gram83_left : Option (Grid 12) := box5674_11_gram83_leftRows.map Grid.ofRows
private theorem box5674_11_gram83_left_eq : splitChild? row5674Orientation.signs box5674_11_gram83_run16 0 0 3 9 (-148983501351281) false = box5674_11_gram83_left := by decide +kernel

private def box5674_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram83_run16 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5674_11_gram83_right : Option (Grid 12) := box5674_11_gram83_rightRows.map Grid.ofRows
private theorem box5674_11_gram83_right_eq : splitChild? row5674Orientation.signs box5674_11_gram83_run16 0 0 3 9 (-148983501351281) true = box5674_11_gram83_right := by decide +kernel

private def box5674_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram83_left.bind (run row5674Orientation.signs 8 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190b4303210a173b073b26395a2b0625062a29140919261326140312190a3976097b796b3967693b29390739063b9324391))).map Grid.toRows)
private def box5674_11_gram84_run0 : Option (Grid 12) := box5674_11_gram84_run0Rows.map Grid.ofRows
private theorem box5674_11_gram84_run0_eq : (box5674_11_gram83_left.bind (run row5674Orientation.signs 8 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190b4303210a173b073b26395a2b0625062a29140919261326140312190a3976097b796b3967693b29390739063b9324391)) = box5674_11_gram84_run0 := by decide +kernel

private def box5674_11_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram84_run0.bind (run row5674Orientation.signs 8 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190b4303210a173b073b26395a2b0625062a29140919261326140312190a3976097))).map Grid.toRows)
private def box5674_11_gram84_run8 : Option (Grid 12) := box5674_11_gram84_run8Rows.map Grid.ofRows
private theorem box5674_11_gram84_run8_eq : (box5674_11_gram84_run0.bind (run row5674Orientation.signs 8 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190b4303210a173b073b26395a2b0625062a29140919261326140312190a3976097)) = box5674_11_gram84_run8 := by decide +kernel

private def box5674_11_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram84_run8.bind (run row5674Orientation.signs 8 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190b4303210a173b073b26395a2b0625062))).map Grid.toRows)
private def box5674_11_gram84_run16 : Option (Grid 12) := box5674_11_gram84_run16Rows.map Grid.ofRows
private theorem box5674_11_gram84_run16_eq : (box5674_11_gram84_run8.bind (run row5674Orientation.signs 8 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190b4303210a173b073b26395a2b0625062)) = box5674_11_gram84_run16 := by decide +kernel

private def box5674_11_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram84_run16.bind (run row5674Orientation.signs 8 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190))).map Grid.toRows)
private def box5674_11_gram84_run24 : Option (Grid 12) := box5674_11_gram84_run24Rows.map Grid.ofRows
private theorem box5674_11_gram84_run24_eq : (box5674_11_gram84_run16.bind (run row5674Orientation.signs 8 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190)) = box5674_11_gram84_run24 := by decide +kernel

private def box5674_11_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram84_run24.bind (run row5674Orientation.signs 8 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295))).map Grid.toRows)
private def box5674_11_gram84_run32 : Option (Grid 12) := box5674_11_gram84_run32Rows.map Grid.ofRows
private theorem box5674_11_gram84_run32_eq : (box5674_11_gram84_run24.bind (run row5674Orientation.signs 8 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295)) = box5674_11_gram84_run32 := by decide +kernel

private def box5674_11_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram84_run32.bind (run row5674Orientation.signs 8 0x921021b6b1848174b2437192907242919261219092704270b4304230))).map Grid.toRows)
private def box5674_11_gram84_run40 : Option (Grid 12) := box5674_11_gram84_run40Rows.map Grid.ofRows
private theorem box5674_11_gram84_run40_eq : (box5674_11_gram84_run32.bind (run row5674Orientation.signs 8 0x921021b6b1848174b2437192907242919261219092704270b4304230)) = box5674_11_gram84_run40 := by decide +kernel

private def box5674_11_gram84_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram84_run40.bind (run row5674Orientation.signs 6 0x921021b6b1848174b2437192))).map Grid.toRows)
private def box5674_11_gram84_run48 : Option (Grid 12) := box5674_11_gram84_run48Rows.map Grid.ofRows
private theorem box5674_11_gram84_run48_eq : (box5674_11_gram84_run40.bind (run row5674Orientation.signs 6 0x921021b6b1848174b2437192)) = box5674_11_gram84_run48 := by decide +kernel

private theorem box5674_11_gram84_run : box5674_11_gram83_left.bind (run row5674Orientation.signs 54 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190b4303210a173b073b26395a2b0625062a29140919261326140312190a3976097b796b3967693b29390739063b9324391) = box5674_11_gram84_run48 :=
  run_from_eq row5674Orientation.signs 8 46 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190b4303210a173b073b26395a2b0625062a29140919261326140312190a3976097b796b3967693b29390739063b9324391 box5674_11_gram84_run0_eq (run_from_eq row5674Orientation.signs 8 38 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190b4303210a173b073b26395a2b0625062a29140919261326140312190a3976097 box5674_11_gram84_run8_eq (run_from_eq row5674Orientation.signs 8 30 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190b4303210a173b073b26395a2b0625062 box5674_11_gram84_run16_eq (run_from_eq row5674Orientation.signs 8 22 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190 box5674_11_gram84_run24_eq (run_from_eq row5674Orientation.signs 8 14 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295 box5674_11_gram84_run32_eq (run_from_eq row5674Orientation.signs 8 6 0x921021b6b1848174b2437192907242919261219092704270b4304230 box5674_11_gram84_run40_eq (box5674_11_gram84_run48_eq))))))

def box5674_11_gram84 : Tree 12 := .close 54 0x921021b6b1848174b2437192907242919261219092704270b4304230321074b832a7a297b796b39672a5a295b062b932a29142919261759072902190b4303210a173b073b26395a2b0625062a29140919261326140312190a3976097b796b3967693b29390739063b9324391
private theorem box5674_11_gram84_checked : box5674_11_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram83_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram84_run (by decide +kernel)

private def box5674_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram83_right.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796b39672a5b07395a2b062b932b432a2914291329140919261759042902190a197b796b39632967693b2939173b9329031))).map Grid.toRows)
private def box5674_11_gram85_run0 : Option (Grid 12) := box5674_11_gram85_run0Rows.map Grid.ofRows
private theorem box5674_11_gram85_run0_eq : (box5674_11_gram83_right.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796b39672a5b07395a2b062b932b432a2914291329140919261759042902190a197b796b39632967693b2939173b9329031)) = box5674_11_gram85_run0 := by decide +kernel

private def box5674_11_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram85_run0.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796b39672a5b07395a2b062b932b432a2914291329140919261759042902190a197))).map Grid.toRows)
private def box5674_11_gram85_run8 : Option (Grid 12) := box5674_11_gram85_run8Rows.map Grid.ofRows
private theorem box5674_11_gram85_run8_eq : (box5674_11_gram85_run0.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796b39672a5b07395a2b062b932b432a2914291329140919261759042902190a197)) = box5674_11_gram85_run8 := by decide +kernel

private def box5674_11_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram85_run8.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796b39672a5b07395a2b062b932b432a291))).map Grid.toRows)
private def box5674_11_gram85_run16 : Option (Grid 12) := box5674_11_gram85_run16Rows.map Grid.ofRows
private theorem box5674_11_gram85_run16_eq : (box5674_11_gram85_run8.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796b39672a5b07395a2b062b932b432a291)) = box5674_11_gram85_run16 := by decide +kernel

private def box5674_11_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram85_run16.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796))).map Grid.toRows)
private def box5674_11_gram85_run24 : Option (Grid 12) := box5674_11_gram85_run24Rows.map Grid.ofRows
private theorem box5674_11_gram85_run24_eq : (box5674_11_gram85_run16.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796)) = box5674_11_gram85_run24 := by decide +kernel

private def box5674_11_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram85_run24.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848174b293729371937192))).map Grid.toRows)
private def box5674_11_gram85_run32 : Option (Grid 12) := box5674_11_gram85_run32Rows.map Grid.ofRows
private theorem box5674_11_gram85_run32_eq : (box5674_11_gram85_run24.bind (run row5674Orientation.signs 8 0x3210329721b672a5b1848174b293729371937192)) = box5674_11_gram85_run32 := by decide +kernel

private def box5674_11_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram85_run32.bind (run row5674Orientation.signs 2 0x32103297))).map Grid.toRows)
private def box5674_11_gram85_run40 : Option (Grid 12) := box5674_11_gram85_run40Rows.map Grid.ofRows
private theorem box5674_11_gram85_run40_eq : (box5674_11_gram85_run32.bind (run row5674Orientation.signs 2 0x32103297)) = box5674_11_gram85_run40 := by decide +kernel

private theorem box5674_11_gram85_run : box5674_11_gram83_right.bind (run row5674Orientation.signs 42 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796b39672a5b07395a2b062b932b432a2914291329140919261759042902190a197b796b39632967693b2939173b9329031) = box5674_11_gram85_run40 :=
  run_from_eq row5674Orientation.signs 8 34 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796b39672a5b07395a2b062b932b432a2914291329140919261759042902190a197b796b39632967693b2939173b9329031 box5674_11_gram85_run0_eq (run_from_eq row5674Orientation.signs 8 26 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796b39672a5b07395a2b062b932b432a2914291329140919261759042902190a197 box5674_11_gram85_run8_eq (run_from_eq row5674Orientation.signs 8 18 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796b39672a5b07395a2b062b932b432a291 box5674_11_gram85_run16_eq (run_from_eq row5674Orientation.signs 8 10 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796 box5674_11_gram85_run24_eq (run_from_eq row5674Orientation.signs 8 2 0x3210329721b672a5b1848174b293729371937192 box5674_11_gram85_run32_eq (box5674_11_gram85_run40_eq)))))

def box5674_11_gram85 : Tree 12 := .close 42 0x3210329721b672a5b1848174b29372937193719292617590b43021304310321074b8b796b39672a5b07395a2b062b932b432a2914291329140919261759042902190a197b796b39632967693b2939173b9329031
private theorem box5674_11_gram85_checked : box5674_11_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram83_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram85_run (by decide +kernel)

def box5674_11_gram83 : Tree 12 := .split 22 0xa29595a2659250623210a295b29395a2a29192613261403121903210a1977196a295a1734391926171902190 3 9 (-148983501351281) box5674_11_gram84 box5674_11_gram85
private theorem box5674_11_gram83_checked : box5674_11_gram83.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram82_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram83_run box5674_11_gram83_left_eq box5674_11_gram83_right_eq box5674_11_gram84_checked box5674_11_gram85_checked

private def box5674_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram82_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_11_gram86_run0 : Option (Grid 12) := box5674_11_gram86_run0Rows.map Grid.ofRows
private theorem box5674_11_gram86_run0_eq : (box5674_11_gram82_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_11_gram86_run0 := by decide +kernel

private theorem box5674_11_gram86_run : box5674_11_gram82_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_11_gram86_run0 :=
  box5674_11_gram86_run0_eq

private def box5674_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram86_run0 0 0 3 9 (-148983501351281) false).map Grid.toRows)
private def box5674_11_gram86_left : Option (Grid 12) := box5674_11_gram86_leftRows.map Grid.ofRows
private theorem box5674_11_gram86_left_eq : splitChild? row5674Orientation.signs box5674_11_gram86_run0 0 0 3 9 (-148983501351281) false = box5674_11_gram86_left := by decide +kernel

private def box5674_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_11_gram86_run0 0 0 3 9 (-148983501351281) true).map Grid.toRows)
private def box5674_11_gram86_right : Option (Grid 12) := box5674_11_gram86_rightRows.map Grid.ofRows
private theorem box5674_11_gram86_right_eq : splitChild? row5674Orientation.signs box5674_11_gram86_run0 0 0 3 9 (-148983501351281) true = box5674_11_gram86_right := by decide +kernel

private def box5674_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram86_left.bind (run row5674Orientation.signs 8 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b932429174904290b4303210b796b0737163b243b062b9324291409142902190b796b3967693b29390739063b932439140919031))).map Grid.toRows)
private def box5674_11_gram87_run0 : Option (Grid 12) := box5674_11_gram87_run0Rows.map Grid.ofRows
private theorem box5674_11_gram87_run0_eq : (box5674_11_gram86_left.bind (run row5674Orientation.signs 8 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b932429174904290b4303210b796b0737163b243b062b9324291409142902190b796b3967693b29390739063b932439140919031)) = box5674_11_gram87_run0 := by decide +kernel

private def box5674_11_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram87_run0.bind (run row5674Orientation.signs 8 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b932429174904290b4303210b796b0737163b243b062b9324291409142902190b796b396))).map Grid.toRows)
private def box5674_11_gram87_run8 : Option (Grid 12) := box5674_11_gram87_run8Rows.map Grid.ofRows
private theorem box5674_11_gram87_run8_eq : (box5674_11_gram87_run0.bind (run row5674Orientation.signs 8 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b932429174904290b4303210b796b0737163b243b062b9324291409142902190b796b396)) = box5674_11_gram87_run8 := by decide +kernel

private def box5674_11_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram87_run8.bind (run row5674Orientation.signs 8 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b932429174904290b4303210b796b0737163b243))).map Grid.toRows)
private def box5674_11_gram87_run16 : Option (Grid 12) := box5674_11_gram87_run16Rows.map Grid.ofRows
private theorem box5674_11_gram87_run16_eq : (box5674_11_gram87_run8.bind (run row5674Orientation.signs 8 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b932429174904290b4303210b796b0737163b243)) = box5674_11_gram87_run16 := by decide +kernel

private def box5674_11_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram87_run16.bind (run row5674Orientation.signs 8 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b9324291))).map Grid.toRows)
private def box5674_11_gram87_run24 : Option (Grid 12) := box5674_11_gram87_run24Rows.map Grid.ofRows
private theorem box5674_11_gram87_run24_eq : (box5674_11_gram87_run16.bind (run row5674Orientation.signs 8 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b9324291)) = box5674_11_gram87_run24 := by decide +kernel

private def box5674_11_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram87_run24.bind (run row5674Orientation.signs 8 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8))).map Grid.toRows)
private def box5674_11_gram87_run32 : Option (Grid 12) := box5674_11_gram87_run32Rows.map Grid.ofRows
private theorem box5674_11_gram87_run32_eq : (box5674_11_gram87_run24.bind (run row5674Orientation.signs 8 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8)) = box5674_11_gram87_run32 := by decide +kernel

private def box5674_11_gram87_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram87_run32.bind (run row5674Orientation.signs 8 0xb1848174b162b43261324291b2613261b231))).map Grid.toRows)
private def box5674_11_gram87_run40 : Option (Grid 12) := box5674_11_gram87_run40Rows.map Grid.ofRows
private theorem box5674_11_gram87_run40_eq : (box5674_11_gram87_run32.bind (run row5674Orientation.signs 8 0xb1848174b162b43261324291b2613261b231)) = box5674_11_gram87_run40 := by decide +kernel

private def box5674_11_gram87_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram87_run40.bind (run row5674Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5674_11_gram87_run48 : Option (Grid 12) := box5674_11_gram87_run48Rows.map Grid.ofRows
private theorem box5674_11_gram87_run48_eq : (box5674_11_gram87_run40.bind (run row5674Orientation.signs 1 0xb184)) = box5674_11_gram87_run48 := by decide +kernel

private theorem box5674_11_gram87_run : box5674_11_gram86_left.bind (run row5674Orientation.signs 49 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b932429174904290b4303210b796b0737163b243b062b9324291409142902190b796b3967693b29390739063b932439140919031) = box5674_11_gram87_run48 :=
  run_from_eq row5674Orientation.signs 8 41 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b932429174904290b4303210b796b0737163b243b062b9324291409142902190b796b3967693b29390739063b932439140919031 box5674_11_gram87_run0_eq (run_from_eq row5674Orientation.signs 8 33 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b932429174904290b4303210b796b0737163b243b062b9324291409142902190b796b396 box5674_11_gram87_run8_eq (run_from_eq row5674Orientation.signs 8 25 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b932429174904290b4303210b796b0737163b243 box5674_11_gram87_run16_eq (run_from_eq row5674Orientation.signs 8 17 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b9324291 box5674_11_gram87_run24_eq (run_from_eq row5674Orientation.signs 8 9 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8 box5674_11_gram87_run32_eq (run_from_eq row5674Orientation.signs 8 1 0xb1848174b162b43261324291b2613261b231 box5674_11_gram87_run40_eq (box5674_11_gram87_run48_eq))))))

def box5674_11_gram87 : Tree 12 := .close 49 0xb1848174b162b43261324291b2613261b2312130321074b821b6b1848174b43074b8b796b396b073b243b162b062b932429174904290b4303210b796b0737163b243b062b9324291409142902190b796b3967693b29390739063b932439140919031
private theorem box5674_11_gram87_checked : box5674_11_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram86_left = true :=
  Tree.checkToFrom_close_eq box5674_11_gram87_run (by decide +kernel)

private def box5674_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram86_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8b796b396b293b073b062b932b43021303210b796b396b293b0737163b062b93240912130b79632967693b2939063b932))).map Grid.toRows)
private def box5674_11_gram88_run0 : Option (Grid 12) := box5674_11_gram88_run0Rows.map Grid.ofRows
private theorem box5674_11_gram88_run0_eq : (box5674_11_gram86_right.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8b796b396b293b073b062b932b43021303210b796b396b293b0737163b062b93240912130b79632967693b2939063b932)) = box5674_11_gram88_run0 := by decide +kernel

private def box5674_11_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram88_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8b796b396b293b073b062b932b43021303210b796b396b293b0737163b062b932))).map Grid.toRows)
private def box5674_11_gram88_run8 : Option (Grid 12) := box5674_11_gram88_run8Rows.map Grid.ofRows
private theorem box5674_11_gram88_run8_eq : (box5674_11_gram88_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8b796b396b293b073b062b932b43021303210b796b396b293b0737163b062b932)) = box5674_11_gram88_run8 := by decide +kernel

private def box5674_11_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram88_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8b796b396b293b073b062b932b4302130))).map Grid.toRows)
private def box5674_11_gram88_run16 : Option (Grid 12) := box5674_11_gram88_run16Rows.map Grid.ofRows
private theorem box5674_11_gram88_run16_eq : (box5674_11_gram88_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8b796b396b293b073b062b932b4302130)) = box5674_11_gram88_run16 := by decide +kernel

private def box5674_11_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram88_run16.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8))).map Grid.toRows)
private def box5674_11_gram88_run24 : Option (Grid 12) := box5674_11_gram88_run24Rows.map Grid.ofRows
private theorem box5674_11_gram88_run24_eq : (box5674_11_gram88_run16.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8)) = box5674_11_gram88_run24 := by decide +kernel

private def box5674_11_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram88_run24.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b184))).map Grid.toRows)
private def box5674_11_gram88_run32 : Option (Grid 12) := box5674_11_gram88_run32Rows.map Grid.ofRows
private theorem box5674_11_gram88_run32_eq : (box5674_11_gram88_run24.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b184)) = box5674_11_gram88_run32 := by decide +kernel

private def box5674_11_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram88_run32.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b840b3b062b291b031b430))).map Grid.toRows)
private def box5674_11_gram88_run40 : Option (Grid 12) := box5674_11_gram88_run40Rows.map Grid.ofRows
private theorem box5674_11_gram88_run40_eq : (box5674_11_gram88_run32.bind (run row5674Orientation.signs 8 0x321021b6b1848174b43074b840b3b062b291b031b430)) = box5674_11_gram88_run40 := by decide +kernel

private def box5674_11_gram88_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_11_gram88_run40.bind (run row5674Orientation.signs 3 0x321021b6b184))).map Grid.toRows)
private def box5674_11_gram88_run48 : Option (Grid 12) := box5674_11_gram88_run48Rows.map Grid.ofRows
private theorem box5674_11_gram88_run48_eq : (box5674_11_gram88_run40.bind (run row5674Orientation.signs 3 0x321021b6b184)) = box5674_11_gram88_run48 := by decide +kernel

private theorem box5674_11_gram88_run : box5674_11_gram86_right.bind (run row5674Orientation.signs 51 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8b796b396b293b073b062b932b43021303210b796b396b293b0737163b062b93240912130b79632967693b2939063b932) = box5674_11_gram88_run48 :=
  run_from_eq row5674Orientation.signs 8 43 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8b796b396b293b073b062b932b43021303210b796b396b293b0737163b062b93240912130b79632967693b2939063b932 box5674_11_gram88_run0_eq (run_from_eq row5674Orientation.signs 8 35 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8b796b396b293b073b062b932b43021303210b796b396b293b0737163b062b932 box5674_11_gram88_run8_eq (run_from_eq row5674Orientation.signs 8 27 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8b796b396b293b073b062b932b4302130 box5674_11_gram88_run16_eq (run_from_eq row5674Orientation.signs 8 19 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8 box5674_11_gram88_run24_eq (run_from_eq row5674Orientation.signs 8 11 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b184 box5674_11_gram88_run32_eq (run_from_eq row5674Orientation.signs 8 3 0x321021b6b1848174b43074b840b3b062b291b031b430 box5674_11_gram88_run40_eq (box5674_11_gram88_run48_eq))))))

def box5674_11_gram88 : Tree 12 := .close 51 0x321021b6b1848174b43074b840b3b062b291b031b4302130b1848174b091b43074b8b396b1848174b073b162b062b932b430321074b8b796b396b293b073b062b932b43021303210b796b396b293b0737163b062b93240912130b79632967693b2939063b932
private theorem box5674_11_gram88_checked : box5674_11_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram86_right = true :=
  Tree.checkToFrom_close_eq box5674_11_gram88_run (by decide +kernel)

def box5674_11_gram86 : Tree 12 := .split 1 0x4391 3 9 (-148983501351281) box5674_11_gram87 box5674_11_gram88
private theorem box5674_11_gram86_checked : box5674_11_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram82_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram86_run box5674_11_gram86_left_eq box5674_11_gram86_right_eq box5674_11_gram87_checked box5674_11_gram88_checked

def box5674_11_gram82 : Tree 12 := .split 3 0xa39776939073 1 9 (46168416962190) box5674_11_gram83 box5674_11_gram86
private theorem box5674_11_gram82_checked : box5674_11_gram82.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram70_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram82_run box5674_11_gram82_left_eq box5674_11_gram82_right_eq box5674_11_gram83_checked box5674_11_gram86_checked

def box5674_11_gram70 : Tree 12 := .split 1 0x9063 7 9 (-94017899261327) box5674_11_gram71 box5674_11_gram82
private theorem box5674_11_gram70_checked : box5674_11_gram70.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram68_right = true :=
  Tree.checkToFrom_split_eq box5674_11_gram70_run box5674_11_gram70_left_eq box5674_11_gram70_right_eq box5674_11_gram71_checked box5674_11_gram82_checked

def box5674_11_gram68 : Tree 12 := .split 0 0x0 3 9 (-168729372241423) box5674_11_gram69 box5674_11_gram70
theorem box5674_11_gram68_checked : box5674_11_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_11_gram67_left = true :=
  Tree.checkToFrom_split_eq box5674_11_gram68_run box5674_11_gram68_left_eq box5674_11_gram68_right_eq box5674_11_gram69_checked box5674_11_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
