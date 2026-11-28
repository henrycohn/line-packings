module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

/-! # Gram checks for row 5674 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_9_gram76_run : box5674_9_gram75_left.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram75_left :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram75_left

private def box5674_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram75_left 0 0 3 9 (-168056585588213) false).map Grid.toRows)
private def box5674_9_gram76_left : Option (Grid 12) := box5674_9_gram76_leftRows.map Grid.ofRows
private theorem box5674_9_gram76_left_eq : splitChild? row5674Orientation.signs box5674_9_gram75_left 0 0 3 9 (-168056585588213) false = box5674_9_gram76_left := by decide +kernel

private def box5674_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram75_left 0 0 3 9 (-168056585588213) true).map Grid.toRows)
private def box5674_9_gram76_right : Option (Grid 12) := box5674_9_gram76_rightRows.map Grid.ofRows
private theorem box5674_9_gram76_right_eq : splitChild? row5674Orientation.signs box5674_9_gram75_left 0 0 3 9 (-168056585588213) true = box5674_9_gram76_right := by decide +kernel

private def box5674_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram76_left.bind (run row5674Orientation.signs 8 0x40314290439140319073916390634391))).map Grid.toRows)
private def box5674_9_gram77_run0 : Option (Grid 12) := box5674_9_gram77_run0Rows.map Grid.ofRows
private theorem box5674_9_gram77_run0_eq : (box5674_9_gram76_left.bind (run row5674Orientation.signs 8 0x40314290439140319073916390634391)) = box5674_9_gram77_run0 := by decide +kernel

private theorem box5674_9_gram77_run : box5674_9_gram76_left.bind (run row5674Orientation.signs 8 0x40314290439140319073916390634391) = box5674_9_gram77_run0 :=
  box5674_9_gram77_run0_eq

private def box5674_9_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram77_run0 0 0 7 9 (-92379220116637) false).map Grid.toRows)
private def box5674_9_gram77_left : Option (Grid 12) := box5674_9_gram77_leftRows.map Grid.ofRows
private theorem box5674_9_gram77_left_eq : splitChild? row5674Orientation.signs box5674_9_gram77_run0 0 0 7 9 (-92379220116637) false = box5674_9_gram77_left := by decide +kernel

private def box5674_9_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram77_run0 0 0 7 9 (-92379220116637) true).map Grid.toRows)
private def box5674_9_gram77_right : Option (Grid 12) := box5674_9_gram77_rightRows.map Grid.ofRows
private theorem box5674_9_gram77_right_eq : splitChild? row5674Orientation.signs box5674_9_gram77_run0 0 0 7 9 (-92379220116637) true = box5674_9_gram77_right := by decide +kernel

private def box5674_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram77_left.bind (run row5674Orientation.signs 8 0xa29595a24230a29772a5a295409340319076a173a063814343917290a697a39760977196907676939173))).map Grid.toRows)
private def box5674_9_gram78_run0 : Option (Grid 12) := box5674_9_gram78_run0Rows.map Grid.ofRows
private theorem box5674_9_gram78_run0_eq : (box5674_9_gram77_left.bind (run row5674Orientation.signs 8 0xa29595a24230a29772a5a295409340319076a173a063814343917290a697a39760977196907676939173)) = box5674_9_gram78_run0 := by decide +kernel

private def box5674_9_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram78_run0.bind (run row5674Orientation.signs 8 0xa29595a24230a29772a5a295409340319076a173a06381434391))).map Grid.toRows)
private def box5674_9_gram78_run8 : Option (Grid 12) := box5674_9_gram78_run8Rows.map Grid.ofRows
private theorem box5674_9_gram78_run8_eq : (box5674_9_gram78_run0.bind (run row5674Orientation.signs 8 0xa29595a24230a29772a5a295409340319076a173a06381434391)) = box5674_9_gram78_run8 := by decide +kernel

private def box5674_9_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram78_run8.bind (run row5674Orientation.signs 5 0xa29595a24230a29772a5))).map Grid.toRows)
private def box5674_9_gram78_run16 : Option (Grid 12) := box5674_9_gram78_run16Rows.map Grid.ofRows
private theorem box5674_9_gram78_run16_eq : (box5674_9_gram78_run8.bind (run row5674Orientation.signs 5 0xa29595a24230a29772a5)) = box5674_9_gram78_run16 := by decide +kernel

private theorem box5674_9_gram78_run : box5674_9_gram77_left.bind (run row5674Orientation.signs 21 0xa29595a24230a29772a5a295409340319076a173a063814343917290a697a39760977196907676939173) = box5674_9_gram78_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0xa29595a24230a29772a5a295409340319076a173a063814343917290a697a39760977196907676939173 box5674_9_gram78_run0_eq (run_from_eq row5674Orientation.signs 8 5 0xa29595a24230a29772a5a295409340319076a173a06381434391 box5674_9_gram78_run8_eq (box5674_9_gram78_run16_eq))

private def box5674_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram78_run16 0 0 3 9 (-187769413898027) false).map Grid.toRows)
private def box5674_9_gram78_left : Option (Grid 12) := box5674_9_gram78_leftRows.map Grid.ofRows
private theorem box5674_9_gram78_left_eq : splitChild? row5674Orientation.signs box5674_9_gram78_run16 0 0 3 9 (-187769413898027) false = box5674_9_gram78_left := by decide +kernel

private def box5674_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram78_run16 0 0 3 9 (-187769413898027) true).map Grid.toRows)
private def box5674_9_gram78_right : Option (Grid 12) := box5674_9_gram78_rightRows.map Grid.ofRows
private theorem box5674_9_gram78_right_eq : splitChild? row5674Orientation.signs box5674_9_gram78_run16 0 0 3 9 (-187769413898027) true = box5674_9_gram78_right := by decide +kernel

private def box5674_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram78_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram79_run0 : Option (Grid 12) := box5674_9_gram79_run0Rows.map Grid.ofRows
private theorem box5674_9_gram79_run0_eq : (box5674_9_gram78_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram79_run0 := by decide +kernel

private theorem box5674_9_gram79_run : box5674_9_gram78_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram79_run0 :=
  box5674_9_gram79_run0_eq

def box5674_9_gram79 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram79_checked : box5674_9_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram79_run (by decide +kernel)

private def box5674_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram78_right.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a295649342937163b243804395a265924391a29142919261326180412190a697a397a0976097b276a17676937193409391739063))).map Grid.toRows)
private def box5674_9_gram80_run0 : Option (Grid 12) := box5674_9_gram80_run0Rows.map Grid.ofRows
private theorem box5674_9_gram80_run0_eq : (box5674_9_gram78_right.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a295649342937163b243804395a265924391a29142919261326180412190a697a397a0976097b276a17676937193409391739063)) = box5674_9_gram80_run0 := by decide +kernel

private def box5674_9_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram80_run0.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a295649342937163b243804395a265924391a29142919261326180412190a697a397a097))).map Grid.toRows)
private def box5674_9_gram80_run8 : Option (Grid 12) := box5674_9_gram80_run8Rows.map Grid.ofRows
private theorem box5674_9_gram80_run8_eq : (box5674_9_gram80_run0.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a295649342937163b243804395a265924391a29142919261326180412190a697a397a097)) = box5674_9_gram80_run8 := by decide +kernel

private def box5674_9_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram80_run8.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a295649342937163b243804395a265924391a291))).map Grid.toRows)
private def box5674_9_gram80_run16 : Option (Grid 12) := box5674_9_gram80_run16Rows.map Grid.ofRows
private theorem box5674_9_gram80_run16_eq : (box5674_9_gram80_run8.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a295649342937163b243804395a265924391a291)) = box5674_9_gram80_run16 := by decide +kernel

private def box5674_9_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram80_run16.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a2956493))).map Grid.toRows)
private def box5674_9_gram80_run24 : Option (Grid 12) := box5674_9_gram80_run24Rows.map Grid.ofRows
private theorem box5674_9_gram80_run24_eq : (box5674_9_gram80_run16.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a2956493)) = box5674_9_gram80_run24 := by decide +kernel

private def box5674_9_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram80_run24.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a2919261326140312190))).map Grid.toRows)
private def box5674_9_gram80_run32 : Option (Grid 12) := box5674_9_gram80_run32Rows.map Grid.ofRows
private theorem box5674_9_gram80_run32_eq : (box5674_9_gram80_run24.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a2919261326140312190)) = box5674_9_gram80_run32 := by decide +kernel

private def box5674_9_gram80_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram80_run32.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b062))).map Grid.toRows)
private def box5674_9_gram80_run40 : Option (Grid 12) := box5674_9_gram80_run40Rows.map Grid.ofRows
private theorem box5674_9_gram80_run40_eq : (box5674_9_gram80_run32.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b062)) = box5674_9_gram80_run40 := by decide +kernel

private def box5674_9_gram80_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram80_run40.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b430423032106097))).map Grid.toRows)
private def box5674_9_gram80_run48 : Option (Grid 12) := box5674_9_gram80_run48Rows.map Grid.ofRows
private theorem box5674_9_gram80_run48_eq : (box5674_9_gram80_run40.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b430423032106097)) = box5674_9_gram80_run48 := by decide +kernel

private def box5674_9_gram80_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram80_run48.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a291))).map Grid.toRows)
private def box5674_9_gram80_run56 : Option (Grid 12) := box5674_9_gram80_run56Rows.map Grid.ofRows
private theorem box5674_9_gram80_run56_eq : (box5674_9_gram80_run48.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a291)) = box5674_9_gram80_run56 := by decide +kernel

private def box5674_9_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram80_run56.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295))).map Grid.toRows)
private def box5674_9_gram80_run64 : Option (Grid 12) := box5674_9_gram80_run64Rows.map Grid.ofRows
private theorem box5674_9_gram80_run64_eq : (box5674_9_gram80_run56.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295)) = box5674_9_gram80_run64 := by decide +kernel

private def box5674_9_gram80_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram80_run64.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b921))).map Grid.toRows)
private def box5674_9_gram80_run72 : Option (Grid 12) := box5674_9_gram80_run72Rows.map Grid.ofRows
private theorem box5674_9_gram80_run72_eq : (box5674_9_gram80_run64.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b921)) = box5674_9_gram80_run72 := by decide +kernel

private def box5674_9_gram80_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram80_run72.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796))).map Grid.toRows)
private def box5674_9_gram80_run80 : Option (Grid 12) := box5674_9_gram80_run80Rows.map Grid.ofRows
private theorem box5674_9_gram80_run80_eq : (box5674_9_gram80_run72.bind (run row5674Orientation.signs 8 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796)) = box5674_9_gram80_run80 := by decide +kernel

private def box5674_9_gram80_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram80_run80.bind (run row5674Orientation.signs 6 0x312032a7a29721b672a5a295))).map Grid.toRows)
private def box5674_9_gram80_run88 : Option (Grid 12) := box5674_9_gram80_run88Rows.map Grid.ofRows
private theorem box5674_9_gram80_run88_eq : (box5674_9_gram80_run80.bind (run row5674Orientation.signs 6 0x312032a7a29721b672a5a295)) = box5674_9_gram80_run88 := by decide +kernel

private theorem box5674_9_gram80_run : box5674_9_gram78_right.bind (run row5674Orientation.signs 94 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a295649342937163b243804395a265924391a29142919261326180412190a697a397a0976097b276a17676937193409391739063) = box5674_9_gram80_run88 :=
  run_from_eq row5674Orientation.signs 8 86 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a295649342937163b243804395a265924391a29142919261326180412190a697a397a0976097b276a17676937193409391739063 box5674_9_gram80_run0_eq (run_from_eq row5674Orientation.signs 8 78 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a295649342937163b243804395a265924391a29142919261326180412190a697a397a097 box5674_9_gram80_run8_eq (run_from_eq row5674Orientation.signs 8 70 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a295649342937163b243804395a265924391a291 box5674_9_gram80_run16_eq (run_from_eq row5674Orientation.signs 8 62 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a2956493 box5674_9_gram80_run24_eq (run_from_eq row5674Orientation.signs 8 54 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a2919261326140312190 box5674_9_gram80_run32_eq (run_from_eq row5674Orientation.signs 8 46 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b062 box5674_9_gram80_run40_eq (run_from_eq row5674Orientation.signs 8 38 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b430423032106097 box5674_9_gram80_run48_eq (run_from_eq row5674Orientation.signs 8 30 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a291 box5674_9_gram80_run56_eq (run_from_eq row5674Orientation.signs 8 22 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295 box5674_9_gram80_run64_eq (run_from_eq row5674Orientation.signs 8 14 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b921 box5674_9_gram80_run72_eq (run_from_eq row5674Orientation.signs 8 6 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796 box5674_9_gram80_run80_eq (box5674_9_gram80_run88_eq)))))))))))

def box5674_9_gram80 : Tree 12 := .close 94 0x312032a7a29721b672a5a295b184817495a27590b43074b8a297b796b39672a5a29595a2b0625062b291b92175902190b430a297b0a6b39672a5a295b184b24395a26592b162b062b932a2919261759072902190b43042303210609742b6b396a2958194b243904395a2b0625062b932b432a29192613261403121909870643042303210b0a6a176a295649342937163b243804395a265924391a29142919261326180412190a697a397a0976097b276a17676937193409391739063
private theorem box5674_9_gram80_checked : box5674_9_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram78_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram80_run (by decide +kernel)

def box5674_9_gram78 : Tree 12 := .split 21 0xa29595a24230a29772a5a295409340319076a173a063814343917290a697a39760977196907676939173 3 9 (-187769413898027) box5674_9_gram79 box5674_9_gram80
private theorem box5674_9_gram78_checked : box5674_9_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram77_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram78_run box5674_9_gram78_left_eq box5674_9_gram78_right_eq box5674_9_gram79_checked box5674_9_gram80_checked

private def box5674_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram77_right.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a091926132614290219042306130931032106097907676934093a173b26391633261219091306130931083a7a897a39760979076769371939073))).map Grid.toRows)
private def box5674_9_gram81_run0 : Option (Grid 12) := box5674_9_gram81_run0Rows.map Grid.ofRows
private theorem box5674_9_gram81_run0_eq : (box5674_9_gram77_right.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a091926132614290219042306130931032106097907676934093a173b26391633261219091306130931083a7a897a39760979076769371939073)) = box5674_9_gram81_run0 := by decide +kernel

private def box5674_9_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram81_run0.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a091926132614290219042306130931032106097907676934093a173b263916332612190913061309310))).map Grid.toRows)
private def box5674_9_gram81_run8 : Option (Grid 12) := box5674_9_gram81_run8Rows.map Grid.ofRows
private theorem box5674_9_gram81_run8_eq : (box5674_9_gram81_run0.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a091926132614290219042306130931032106097907676934093a173b263916332612190913061309310)) = box5674_9_gram81_run8 := by decide +kernel

private def box5674_9_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram81_run8.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a091926132614290219042306130931032106097907676934093))).map Grid.toRows)
private def box5674_9_gram81_run16 : Option (Grid 12) := box5674_9_gram81_run16Rows.map Grid.ofRows
private theorem box5674_9_gram81_run16_eq : (box5674_9_gram81_run8.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a091926132614290219042306130931032106097907676934093)) = box5674_9_gram81_run16 := by decide +kernel

private def box5674_9_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram81_run16.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a0919261326142902190))).map Grid.toRows)
private def box5674_9_gram81_run24 : Option (Grid 12) := box5674_9_gram81_run24Rows.map Grid.ofRows
private theorem box5674_9_gram81_run24_eq : (box5674_9_gram81_run16.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a0919261326142902190)) = box5674_9_gram81_run24 := by decide +kernel

private def box5674_9_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram81_run24.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a097907676934093))).map Grid.toRows)
private def box5674_9_gram81_run32 : Option (Grid 12) := box5674_9_gram81_run32Rows.map Grid.ofRows
private theorem box5674_9_gram81_run32_eq : (box5674_9_gram81_run24.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a097907676934093)) = box5674_9_gram81_run32 := by decide +kernel

private def box5674_9_gram81_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram81_run32.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190))).map Grid.toRows)
private def box5674_9_gram81_run40 : Option (Grid 12) := box5674_9_gram81_run40Rows.map Grid.ofRows
private theorem box5674_9_gram81_run40_eq : (box5674_9_gram81_run32.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190)) = box5674_9_gram81_run40 := by decide +kernel

private def box5674_9_gram81_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram81_run40.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b243))).map Grid.toRows)
private def box5674_9_gram81_run48 : Option (Grid 12) := box5674_9_gram81_run48Rows.map Grid.ofRows
private theorem box5674_9_gram81_run48_eq : (box5674_9_gram81_run40.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b243)) = box5674_9_gram81_run48 := by decide +kernel

private def box5674_9_gram81_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram81_run48.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b43061309310))).map Grid.toRows)
private def box5674_9_gram81_run56 : Option (Grid 12) := box5674_9_gram81_run56Rows.map Grid.ofRows
private theorem box5674_9_gram81_run56_eq : (box5674_9_gram81_run48.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b43061309310)) = box5674_9_gram81_run56 := by decide +kernel

private def box5674_9_gram81_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram81_run56.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076))).map Grid.toRows)
private def box5674_9_gram81_run64 : Option (Grid 12) := box5674_9_gram81_run64Rows.map Grid.ofRows
private theorem box5674_9_gram81_run64_eq : (box5674_9_gram81_run56.bind (run row5674Orientation.signs 8 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076)) = box5674_9_gram81_run64 := by decide +kernel

private def box5674_9_gram81_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram81_run64.bind (run row5674Orientation.signs 7 0x312021b6b1848174b29192613261))).map Grid.toRows)
private def box5674_9_gram81_run72 : Option (Grid 12) := box5674_9_gram81_run72Rows.map Grid.ofRows
private theorem box5674_9_gram81_run72_eq : (box5674_9_gram81_run64.bind (run row5674Orientation.signs 7 0x312021b6b1848174b29192613261)) = box5674_9_gram81_run72 := by decide +kernel

private theorem box5674_9_gram81_run : box5674_9_gram77_right.bind (run row5674Orientation.signs 79 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a091926132614290219042306130931032106097907676934093a173b26391633261219091306130931083a7a897a39760979076769371939073) = box5674_9_gram81_run72 :=
  run_from_eq row5674Orientation.signs 8 71 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a091926132614290219042306130931032106097907676934093a173b26391633261219091306130931083a7a897a39760979076769371939073 box5674_9_gram81_run0_eq (run_from_eq row5674Orientation.signs 8 63 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a091926132614290219042306130931032106097907676934093a173b263916332612190913061309310 box5674_9_gram81_run8_eq (run_from_eq row5674Orientation.signs 8 55 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a091926132614290219042306130931032106097907676934093 box5674_9_gram81_run16_eq (run_from_eq row5674Orientation.signs 8 47 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a0919261326142902190 box5674_9_gram81_run24_eq (run_from_eq row5674Orientation.signs 8 39 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a097907676934093 box5674_9_gram81_run32_eq (run_from_eq row5674Orientation.signs 8 31 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190 box5674_9_gram81_run40_eq (run_from_eq row5674Orientation.signs 8 23 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b243 box5674_9_gram81_run48_eq (run_from_eq row5674Orientation.signs 8 15 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b43061309310 box5674_9_gram81_run56_eq (run_from_eq row5674Orientation.signs 8 7 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076 box5674_9_gram81_run64_eq (box5674_9_gram81_run72_eq)))))))))

def box5674_9_gram81 : Tree 12 := .close 79 0x312021b6b1848174b29192613261b9212190b43074b8b0a6b79671969076b18476939163b062b932b430613093103210a0976097b0a6907676937093b2438143b162b06243913261403142902190423093103210a697a0979076769340939163b2434391a091926132614290219042306130931032106097907676934093a173b26391633261219091306130931083a7a897a39760979076769371939073
private theorem box5674_9_gram81_checked : box5674_9_gram81.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram77_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram81_run (by decide +kernel)

def box5674_9_gram77 : Tree 12 := .split 8 0x40314290439140319073916390634391 7 9 (-92379220116637) box5674_9_gram78 box5674_9_gram81
private theorem box5674_9_gram77_checked : box5674_9_gram77.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram76_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram77_run box5674_9_gram77_left_eq box5674_9_gram77_right_eq box5674_9_gram78_checked box5674_9_gram81_checked

private def box5674_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram76_right.bind (run row5674Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5674_9_gram82_run0 : Option (Grid 12) := box5674_9_gram82_run0Rows.map Grid.ofRows
private theorem box5674_9_gram82_run0_eq : (box5674_9_gram76_right.bind (run row5674Orientation.signs 1 0x9063)) = box5674_9_gram82_run0 := by decide +kernel

private theorem box5674_9_gram82_run : box5674_9_gram76_right.bind (run row5674Orientation.signs 1 0x9063) = box5674_9_gram82_run0 :=
  box5674_9_gram82_run0_eq

private def box5674_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram82_run0 0 0 7 9 (-92379220116637) false).map Grid.toRows)
private def box5674_9_gram82_left : Option (Grid 12) := box5674_9_gram82_leftRows.map Grid.ofRows
private theorem box5674_9_gram82_left_eq : splitChild? row5674Orientation.signs box5674_9_gram82_run0 0 0 7 9 (-92379220116637) false = box5674_9_gram82_left := by decide +kernel

private def box5674_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram82_run0 0 0 7 9 (-92379220116637) true).map Grid.toRows)
private def box5674_9_gram82_right : Option (Grid 12) := box5674_9_gram82_rightRows.map Grid.ofRows
private theorem box5674_9_gram82_right_eq : splitChild? row5674Orientation.signs box5674_9_gram82_run0 0 0 7 9 (-92379220116637) true = box5674_9_gram82_right := by decide +kernel

private def box5674_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram82_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5674_9_gram83_run0 : Option (Grid 12) := box5674_9_gram83_run0Rows.map Grid.ofRows
private theorem box5674_9_gram83_run0_eq : (box5674_9_gram82_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693)) = box5674_9_gram83_run0 := by decide +kernel

private theorem box5674_9_gram83_run : box5674_9_gram82_left.bind (run row5674Orientation.signs 4 0xa063a697a3977693) = box5674_9_gram83_run0 :=
  box5674_9_gram83_run0_eq

private def box5674_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram83_run0 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5674_9_gram83_left : Option (Grid 12) := box5674_9_gram83_leftRows.map Grid.ofRows
private theorem box5674_9_gram83_left_eq : splitChild? row5674Orientation.signs box5674_9_gram83_run0 0 0 1 9 (44353861350717) false = box5674_9_gram83_left := by decide +kernel

private def box5674_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram83_run0 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5674_9_gram83_right : Option (Grid 12) := box5674_9_gram83_rightRows.map Grid.ofRows
private theorem box5674_9_gram83_right_eq : splitChild? row5674Orientation.signs box5674_9_gram83_run0 0 0 1 9 (44353861350717) true = box5674_9_gram83_right := by decide +kernel

private def box5674_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram83_left.bind (run row5674Orientation.signs 8 0xa2958194b26395a2a29180419870b396a29581948041403198707196a1738043b9324391409192617190))).map Grid.toRows)
private def box5674_9_gram84_run0 : Option (Grid 12) := box5674_9_gram84_run0Rows.map Grid.ofRows
private theorem box5674_9_gram84_run0_eq : (box5674_9_gram83_left.bind (run row5674Orientation.signs 8 0xa2958194b26395a2a29180419870b396a29581948041403198707196a1738043b9324391409192617190)) = box5674_9_gram84_run0 := by decide +kernel

private def box5674_9_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram84_run0.bind (run row5674Orientation.signs 8 0xa2958194b26395a2a29180419870b396a2958194804140319870))).map Grid.toRows)
private def box5674_9_gram84_run8 : Option (Grid 12) := box5674_9_gram84_run8Rows.map Grid.ofRows
private theorem box5674_9_gram84_run8_eq : (box5674_9_gram84_run0.bind (run row5674Orientation.signs 8 0xa2958194b26395a2a29180419870b396a2958194804140319870)) = box5674_9_gram84_run8 := by decide +kernel

private def box5674_9_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram84_run8.bind (run row5674Orientation.signs 5 0xa2958194b26395a2a291))).map Grid.toRows)
private def box5674_9_gram84_run16 : Option (Grid 12) := box5674_9_gram84_run16Rows.map Grid.ofRows
private theorem box5674_9_gram84_run16_eq : (box5674_9_gram84_run8.bind (run row5674Orientation.signs 5 0xa2958194b26395a2a291)) = box5674_9_gram84_run16 := by decide +kernel

private theorem box5674_9_gram84_run : box5674_9_gram83_left.bind (run row5674Orientation.signs 21 0xa2958194b26395a2a29180419870b396a29581948041403198707196a1738043b9324391409192617190) = box5674_9_gram84_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0xa2958194b26395a2a29180419870b396a29581948041403198707196a1738043b9324391409192617190 box5674_9_gram84_run0_eq (run_from_eq row5674Orientation.signs 8 5 0xa2958194b26395a2a29180419870b396a2958194804140319870 box5674_9_gram84_run8_eq (box5674_9_gram84_run16_eq))

private def box5674_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram84_run16 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5674_9_gram84_left : Option (Grid 12) := box5674_9_gram84_leftRows.map Grid.ofRows
private theorem box5674_9_gram84_left_eq : splitChild? row5674Orientation.signs box5674_9_gram84_run16 0 0 3 9 (-148343757278399) false = box5674_9_gram84_left := by decide +kernel

private def box5674_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram84_run16 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5674_9_gram84_right : Option (Grid 12) := box5674_9_gram84_rightRows.map Grid.ofRows
private theorem box5674_9_gram84_right_eq : splitChild? row5674Orientation.signs box5674_9_gram84_run16 0 0 3 9 (-148343757278399) true = box5674_9_gram84_right := by decide +kernel

private def box5674_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram84_left.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592b062b932a2914091926132618041403121909870a697a397a097b796b396a176a6937693b293907390638043b9324391))).map Grid.toRows)
private def box5674_9_gram85_run0 : Option (Grid 12) := box5674_9_gram85_run0Rows.map Grid.ofRows
private theorem box5674_9_gram85_run0_eq : (box5674_9_gram84_left.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592b062b932a2914091926132618041403121909870a697a397a097b796b396a176a6937693b293907390638043b9324391)) = box5674_9_gram85_run0 := by decide +kernel

private def box5674_9_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram85_run0.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592b062b932a2914091926132618041403121909870a697a397a097b796b396a176))).map Grid.toRows)
private def box5674_9_gram85_run8 : Option (Grid 12) := box5674_9_gram85_run8Rows.map Grid.ofRows
private theorem box5674_9_gram85_run8_eq : (box5674_9_gram85_run0.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592b062b932a2914091926132618041403121909870a697a397a097b796b396a176)) = box5674_9_gram85_run8 := by decide +kernel

private def box5674_9_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram85_run8.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592b062b932a29140919261326180414031))).map Grid.toRows)
private def box5674_9_gram85_run16 : Option (Grid 12) := box5674_9_gram85_run16Rows.map Grid.ofRows
private theorem box5674_9_gram85_run16_eq : (box5674_9_gram85_run8.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592b062b932a29140919261326180414031)) = box5674_9_gram85_run16 := by decide +kernel

private def box5674_9_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram85_run16.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592))).map Grid.toRows)
private def box5674_9_gram85_run24 : Option (Grid 12) := box5674_9_gram85_run24Rows.map Grid.ofRows
private theorem box5674_9_gram85_run24_eq : (box5674_9_gram85_run16.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592)) = box5674_9_gram85_run24 := by decide +kernel

private def box5674_9_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram85_run24.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396))).map Grid.toRows)
private def box5674_9_gram85_run32 : Option (Grid 12) := box5674_9_gram85_run32Rows.map Grid.ofRows
private theorem box5674_9_gram85_run32_eq : (box5674_9_gram85_run24.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396)) = box5674_9_gram85_run32 := by decide +kernel

private def box5674_9_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram85_run32.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032))).map Grid.toRows)
private def box5674_9_gram85_run40 : Option (Grid 12) := box5674_9_gram85_run40Rows.map Grid.ofRows
private theorem box5674_9_gram85_run40_eq : (box5674_9_gram85_run32.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032)) = box5674_9_gram85_run40 := by decide +kernel

private def box5674_9_gram85_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram85_run40.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396))).map Grid.toRows)
private def box5674_9_gram85_run48 : Option (Grid 12) := box5674_9_gram85_run48Rows.map Grid.ofRows
private theorem box5674_9_gram85_run48_eq : (box5674_9_gram85_run40.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396)) = box5674_9_gram85_run48 := by decide +kernel

private def box5674_9_gram85_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram85_run48.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162))).map Grid.toRows)
private def box5674_9_gram85_run56 : Option (Grid 12) := box5674_9_gram85_run56Rows.map Grid.ofRows
private theorem box5674_9_gram85_run56_eq : (box5674_9_gram85_run48.bind (run row5674Orientation.signs 8 0x713232b1b261b23121303297b39672a5a295b184729395a2b162)) = box5674_9_gram85_run56 := by decide +kernel

private def box5674_9_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram85_run56.bind (run row5674Orientation.signs 5 0x713232b1b261b2312130))).map Grid.toRows)
private def box5674_9_gram85_run64 : Option (Grid 12) := box5674_9_gram85_run64Rows.map Grid.ofRows
private theorem box5674_9_gram85_run64_eq : (box5674_9_gram85_run56.bind (run row5674Orientation.signs 5 0x713232b1b261b2312130)) = box5674_9_gram85_run64 := by decide +kernel

private theorem box5674_9_gram85_run : box5674_9_gram84_left.bind (run row5674Orientation.signs 69 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592b062b932a2914091926132618041403121909870a697a397a097b796b396a176a6937693b293907390638043b9324391) = box5674_9_gram85_run64 :=
  run_from_eq row5674Orientation.signs 8 61 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592b062b932a2914091926132618041403121909870a697a397a097b796b396a176a6937693b293907390638043b9324391 box5674_9_gram85_run0_eq (run_from_eq row5674Orientation.signs 8 53 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592b062b932a2914091926132618041403121909870a697a397a097b796b396a176 box5674_9_gram85_run8_eq (run_from_eq row5674Orientation.signs 8 45 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592b062b932a29140919261326180414031 box5674_9_gram85_run16_eq (run_from_eq row5674Orientation.signs 8 37 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592 box5674_9_gram85_run24_eq (run_from_eq row5674Orientation.signs 8 29 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396 box5674_9_gram85_run32_eq (run_from_eq row5674Orientation.signs 8 21 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032 box5674_9_gram85_run40_eq (run_from_eq row5674Orientation.signs 8 13 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396 box5674_9_gram85_run48_eq (run_from_eq row5674Orientation.signs 8 5 0x713232b1b261b23121303297b39672a5a295b184729395a2b162 box5674_9_gram85_run56_eq (box5674_9_gram85_run64_eq))))))))

def box5674_9_gram85 : Tree 12 := .close 69 0x713232b1b261b23121303297b39672a5a295b184729395a2b162b932b29175902190b4303210b0a6b396a2958194b18495a2b0625062b9326032a2919261326121909870b4303210b396a2958194a173b073b263804395a26592b062b932a2914091926132618041403121909870a697a397a097b796b396a176a6937693b293907390638043b9324391
private theorem box5674_9_gram85_checked : box5674_9_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram84_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram85_run (by decide +kernel)

private def box5674_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram84_right.bind (run row5674Orientation.signs 8 0x72a5a295729375903210906395a250626032a2913291926190312130a19732967193))).map Grid.toRows)
private def box5674_9_gram86_run0 : Option (Grid 12) := box5674_9_gram86_run0Rows.map Grid.ofRows
private theorem box5674_9_gram86_run0_eq : (box5674_9_gram84_right.bind (run row5674Orientation.signs 8 0x72a5a295729375903210906395a250626032a2913291926190312130a19732967193)) = box5674_9_gram86_run0 := by decide +kernel

private def box5674_9_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram86_run0.bind (run row5674Orientation.signs 8 0x72a5a295729375903210906395a250626032))).map Grid.toRows)
private def box5674_9_gram86_run8 : Option (Grid 12) := box5674_9_gram86_run8Rows.map Grid.ofRows
private theorem box5674_9_gram86_run8_eq : (box5674_9_gram86_run0.bind (run row5674Orientation.signs 8 0x72a5a295729375903210906395a250626032)) = box5674_9_gram86_run8 := by decide +kernel

private def box5674_9_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram86_run8.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_9_gram86_run16 : Option (Grid 12) := box5674_9_gram86_run16Rows.map Grid.ofRows
private theorem box5674_9_gram86_run16_eq : (box5674_9_gram86_run8.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_9_gram86_run16 := by decide +kernel

private theorem box5674_9_gram86_run : box5674_9_gram84_right.bind (run row5674Orientation.signs 17 0x72a5a295729375903210906395a250626032a2913291926190312130a19732967193) = box5674_9_gram86_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x72a5a295729375903210906395a250626032a2913291926190312130a19732967193 box5674_9_gram86_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a295729375903210906395a250626032 box5674_9_gram86_run8_eq (box5674_9_gram86_run16_eq))

def box5674_9_gram86 : Tree 12 := .close 17 0x72a5a295729375903210906395a250626032a2913291926190312130a19732967193
private theorem box5674_9_gram86_checked : box5674_9_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram84_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram86_run (by decide +kernel)

def box5674_9_gram84 : Tree 12 := .split 21 0xa2958194b26395a2a29180419870b396a29581948041403198707196a1738043b9324391409192617190 3 9 (-148343757278399) box5674_9_gram85 box5674_9_gram86
private theorem box5674_9_gram84_checked : box5674_9_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram83_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram84_run box5674_9_gram84_left_eq box5674_9_gram84_right_eq box5674_9_gram85_checked box5674_9_gram86_checked

private theorem box5674_9_gram87_run : box5674_9_gram83_right.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram83_right :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram83_right

private def box5674_9_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram83_right 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5674_9_gram87_left : Option (Grid 12) := box5674_9_gram87_leftRows.map Grid.ofRows
private theorem box5674_9_gram87_left_eq : splitChild? row5674Orientation.signs box5674_9_gram83_right 0 0 3 9 (-148343757278399) false = box5674_9_gram87_left := by decide +kernel

private def box5674_9_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram83_right 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5674_9_gram87_right : Option (Grid 12) := box5674_9_gram87_rightRows.map Grid.ofRows
private theorem box5674_9_gram87_right_eq : splitChild? row5674Orientation.signs box5674_9_gram83_right 0 0 3 9 (-148343757278399) true = box5674_9_gram87_right := by decide +kernel

private def box5674_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram87_left.bind (run row5674Orientation.signs 8 0xb796b184b062b932b291b430b396b184b932b430b073b062b796b39672a5a2958194b243b932429098703210b396429140913261804121907693b29390638043b932439140919031))).map Grid.toRows)
private def box5674_9_gram88_run0 : Option (Grid 12) := box5674_9_gram88_run0Rows.map Grid.ofRows
private theorem box5674_9_gram88_run0_eq : (box5674_9_gram87_left.bind (run row5674Orientation.signs 8 0xb796b184b062b932b291b430b396b184b932b430b073b062b796b39672a5a2958194b243b932429098703210b396429140913261804121907693b29390638043b932439140919031)) = box5674_9_gram88_run0 := by decide +kernel

private def box5674_9_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram88_run0.bind (run row5674Orientation.signs 8 0xb796b184b062b932b291b430b396b184b932b430b073b062b796b39672a5a2958194b243b932429098703210b39642914091326180412190))).map Grid.toRows)
private def box5674_9_gram88_run8 : Option (Grid 12) := box5674_9_gram88_run8Rows.map Grid.ofRows
private theorem box5674_9_gram88_run8_eq : (box5674_9_gram88_run0.bind (run row5674Orientation.signs 8 0xb796b184b062b932b291b430b396b184b932b430b073b062b796b39672a5a2958194b243b932429098703210b39642914091326180412190)) = box5674_9_gram88_run8 := by decide +kernel

private def box5674_9_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram88_run8.bind (run row5674Orientation.signs 8 0xb796b184b062b932b291b430b396b184b932b430b073b062b796b39672a5a2958194b243b9324290))).map Grid.toRows)
private def box5674_9_gram88_run16 : Option (Grid 12) := box5674_9_gram88_run16Rows.map Grid.ofRows
private theorem box5674_9_gram88_run16_eq : (box5674_9_gram88_run8.bind (run row5674Orientation.signs 8 0xb796b184b062b932b291b430b396b184b932b430b073b062b796b39672a5a2958194b243b9324290)) = box5674_9_gram88_run16 := by decide +kernel

private def box5674_9_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram88_run16.bind (run row5674Orientation.signs 8 0xb796b184b062b932b291b430b396b184b932b430b073b062))).map Grid.toRows)
private def box5674_9_gram88_run24 : Option (Grid 12) := box5674_9_gram88_run24Rows.map Grid.ofRows
private theorem box5674_9_gram88_run24_eq : (box5674_9_gram88_run16.bind (run row5674Orientation.signs 8 0xb796b184b062b932b291b430b396b184b932b430b073b062)) = box5674_9_gram88_run24 := by decide +kernel

private def box5674_9_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram88_run24.bind (run row5674Orientation.signs 4 0xb796b184b062b932))).map Grid.toRows)
private def box5674_9_gram88_run32 : Option (Grid 12) := box5674_9_gram88_run32Rows.map Grid.ofRows
private theorem box5674_9_gram88_run32_eq : (box5674_9_gram88_run24.bind (run row5674Orientation.signs 4 0xb796b184b062b932)) = box5674_9_gram88_run32 := by decide +kernel

private theorem box5674_9_gram88_run : box5674_9_gram87_left.bind (run row5674Orientation.signs 36 0xb796b184b062b932b291b430b396b184b932b430b073b062b796b39672a5a2958194b243b932429098703210b396429140913261804121907693b29390638043b932439140919031) = box5674_9_gram88_run32 :=
  run_from_eq row5674Orientation.signs 8 28 0xb796b184b062b932b291b430b396b184b932b430b073b062b796b39672a5a2958194b243b932429098703210b396429140913261804121907693b29390638043b932439140919031 box5674_9_gram88_run0_eq (run_from_eq row5674Orientation.signs 8 20 0xb796b184b062b932b291b430b396b184b932b430b073b062b796b39672a5a2958194b243b932429098703210b39642914091326180412190 box5674_9_gram88_run8_eq (run_from_eq row5674Orientation.signs 8 12 0xb796b184b062b932b291b430b396b184b932b430b073b062b796b39672a5a2958194b243b9324290 box5674_9_gram88_run16_eq (run_from_eq row5674Orientation.signs 8 4 0xb796b184b062b932b291b430b396b184b932b430b073b062 box5674_9_gram88_run24_eq (box5674_9_gram88_run32_eq))))

private def box5674_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram88_run32 0 0 7 9 (-103889522325758) false).map Grid.toRows)
private def box5674_9_gram88_left : Option (Grid 12) := box5674_9_gram88_leftRows.map Grid.ofRows
private theorem box5674_9_gram88_left_eq : splitChild? row5674Orientation.signs box5674_9_gram88_run32 0 0 7 9 (-103889522325758) false = box5674_9_gram88_left := by decide +kernel

private def box5674_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram88_run32 0 0 7 9 (-103889522325758) true).map Grid.toRows)
private def box5674_9_gram88_right : Option (Grid 12) := box5674_9_gram88_rightRows.map Grid.ofRows
private theorem box5674_9_gram88_right_eq : splitChild? row5674Orientation.signs box5674_9_gram88_run32 0 0 7 9 (-103889522325758) true = box5674_9_gram88_right := by decide +kernel

private def box5674_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram88_left.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932b291a29121909870b4306097b0a6a295b184a1936073a16395a2439140919031a697a397a297a0978194769372939173))).map Grid.toRows)
private def box5674_9_gram89_run0 : Option (Grid 12) := box5674_9_gram89_run0Rows.map Grid.ofRows
private theorem box5674_9_gram89_run0_eq : (box5674_9_gram88_left.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932b291a29121909870b4306097b0a6a295b184a1936073a16395a2439140919031a697a397a297a0978194769372939173)) = box5674_9_gram89_run0 := by decide +kernel

private def box5674_9_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram89_run0.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932b291a29121909870b4306097b0a6a295b184a1936073a16395a2439140919031))).map Grid.toRows)
private def box5674_9_gram89_run8 : Option (Grid 12) := box5674_9_gram89_run8Rows.map Grid.ofRows
private theorem box5674_9_gram89_run8_eq : (box5674_9_gram89_run0.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932b291a29121909870b4306097b0a6a295b184a1936073a16395a2439140919031)) = box5674_9_gram89_run8 := by decide +kernel

private def box5674_9_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram89_run8.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932b291a29121909870b4306097b0a6a295))).map Grid.toRows)
private def box5674_9_gram89_run16 : Option (Grid 12) := box5674_9_gram89_run16Rows.map Grid.ofRows
private theorem box5674_9_gram89_run16_eq : (box5674_9_gram89_run8.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932b291a29121909870b4306097b0a6a295)) = box5674_9_gram89_run16 := by decide +kernel

private def box5674_9_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram89_run16.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932))).map Grid.toRows)
private def box5674_9_gram89_run24 : Option (Grid 12) := box5674_9_gram89_run24Rows.map Grid.ofRows
private theorem box5674_9_gram89_run24_eq : (box5674_9_gram89_run16.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932)) = box5674_9_gram89_run24 := by decide +kernel

private def box5674_9_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram89_run24.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210))).map Grid.toRows)
private def box5674_9_gram89_run32 : Option (Grid 12) := box5674_9_gram89_run32Rows.map Grid.ofRows
private theorem box5674_9_gram89_run32_eq : (box5674_9_gram89_run24.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210)) = box5674_9_gram89_run32 := by decide +kernel

private def box5674_9_gram89_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram89_run32.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184))).map Grid.toRows)
private def box5674_9_gram89_run40 : Option (Grid 12) := box5674_9_gram89_run40Rows.map Grid.ofRows
private theorem box5674_9_gram89_run40_eq : (box5674_9_gram89_run32.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184)) = box5674_9_gram89_run40 := by decide +kernel

private def box5674_9_gram89_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram89_run40.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b921759042302130))).map Grid.toRows)
private def box5674_9_gram89_run48 : Option (Grid 12) := box5674_9_gram89_run48Rows.map Grid.ofRows
private theorem box5674_9_gram89_run48_eq : (box5674_9_gram89_run40.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b921759042302130)) = box5674_9_gram89_run48 := by decide +kernel

private def box5674_9_gram89_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram89_run48.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a2))).map Grid.toRows)
private def box5674_9_gram89_run56 : Option (Grid 12) := box5674_9_gram89_run56Rows.map Grid.ofRows
private theorem box5674_9_gram89_run56_eq : (box5674_9_gram89_run48.bind (run row5674Orientation.signs 8 0x321032a7a29721b672a5a295b184817495a2)) = box5674_9_gram89_run56 := by decide +kernel

private def box5674_9_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram89_run56.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5674_9_gram89_run64 : Option (Grid 12) := box5674_9_gram89_run64Rows.map Grid.ofRows
private theorem box5674_9_gram89_run64_eq : (box5674_9_gram89_run56.bind (run row5674Orientation.signs 1 0x3210)) = box5674_9_gram89_run64 := by decide +kernel

private theorem box5674_9_gram89_run : box5674_9_gram88_left.bind (run row5674Orientation.signs 65 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932b291a29121909870b4306097b0a6a295b184a1936073a16395a2439140919031a697a397a297a0978194769372939173) = box5674_9_gram89_run64 :=
  run_from_eq row5674Orientation.signs 8 57 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932b291a29121909870b4306097b0a6a295b184a1936073a16395a2439140919031a697a397a297a0978194769372939173 box5674_9_gram89_run0_eq (run_from_eq row5674Orientation.signs 8 49 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932b291a29121909870b4306097b0a6a295b184a1936073a16395a2439140919031 box5674_9_gram89_run8_eq (run_from_eq row5674Orientation.signs 8 41 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932b291a29121909870b4306097b0a6a295 box5674_9_gram89_run16_eq (run_from_eq row5674Orientation.signs 8 33 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932 box5674_9_gram89_run24_eq (run_from_eq row5674Orientation.signs 8 25 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210 box5674_9_gram89_run32_eq (run_from_eq row5674Orientation.signs 8 17 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184 box5674_9_gram89_run40_eq (run_from_eq row5674Orientation.signs 8 9 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b921759042302130 box5674_9_gram89_run48_eq (run_from_eq row5674Orientation.signs 8 1 0x321032a7a29721b672a5a295b184817495a2 box5674_9_gram89_run56_eq (box5674_9_gram89_run64_eq))))))))

def box5674_9_gram89 : Tree 12 := .close 65 0x321032a7a29721b672a5a295b184817495a27192b432b2914291b92175904230213074b832a7a297b796b39672a5a295b184729395a2b162b932b2917590b4303210b396a2958194b18495a2b0625062b932b291a29121909870b4306097b0a6a295b184a1936073a16395a2439140919031a697a397a297a0978194769372939173
private theorem box5674_9_gram89_checked : box5674_9_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram88_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram89_run (by decide +kernel)

private def box5674_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram88_right.bind (run row5674Orientation.signs 8 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396b18481747163b162b062b932b29140912190b43074b8a697a0976097b796b396b1847693b0739073b062b932b291b430))).map Grid.toRows)
private def box5674_9_gram90_run0 : Option (Grid 12) := box5674_9_gram90_run0Rows.map Grid.ofRows
private theorem box5674_9_gram90_run0_eq : (box5674_9_gram88_right.bind (run row5674Orientation.signs 8 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396b18481747163b162b062b932b29140912190b43074b8a697a0976097b796b396b1847693b0739073b062b932b291b430)) = box5674_9_gram90_run0 := by decide +kernel

private def box5674_9_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram90_run0.bind (run row5674Orientation.signs 8 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396b18481747163b162b062b932b29140912190b43074b8a697a0976097b796b396))).map Grid.toRows)
private def box5674_9_gram90_run8 : Option (Grid 12) := box5674_9_gram90_run8Rows.map Grid.ofRows
private theorem box5674_9_gram90_run8_eq : (box5674_9_gram90_run0.bind (run row5674Orientation.signs 8 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396b18481747163b162b062b932b29140912190b43074b8a697a0976097b796b396)) = box5674_9_gram90_run8 := by decide +kernel

private def box5674_9_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram90_run8.bind (run row5674Orientation.signs 8 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396b18481747163b162b062b932b2914091))).map Grid.toRows)
private def box5674_9_gram90_run16 : Option (Grid 12) := box5674_9_gram90_run16Rows.map Grid.ofRows
private theorem box5674_9_gram90_run16_eq : (box5674_9_gram90_run8.bind (run row5674Orientation.signs 8 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396b18481747163b162b062b932b2914091)) = box5674_9_gram90_run16 := by decide +kernel

private def box5674_9_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram90_run16.bind (run row5674Orientation.signs 8 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396))).map Grid.toRows)
private def box5674_9_gram90_run24 : Option (Grid 12) := box5674_9_gram90_run24Rows.map Grid.ofRows
private theorem box5674_9_gram90_run24_eq : (box5674_9_gram90_run16.bind (run row5674Orientation.signs 8 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396)) = box5674_9_gram90_run24 := by decide +kernel

private def box5674_9_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram90_run24.bind (run row5674Orientation.signs 8 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062))).map Grid.toRows)
private def box5674_9_gram90_run32 : Option (Grid 12) := box5674_9_gram90_run32Rows.map Grid.ofRows
private theorem box5674_9_gram90_run32_eq : (box5674_9_gram90_run24.bind (run row5674Orientation.signs 8 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062)) = box5674_9_gram90_run32 := by decide +kernel

private def box5674_9_gram90_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram90_run32.bind (run row5674Orientation.signs 8 0xb1848174b1626132b2613261b430b1302130))).map Grid.toRows)
private def box5674_9_gram90_run40 : Option (Grid 12) := box5674_9_gram90_run40Rows.map Grid.ofRows
private theorem box5674_9_gram90_run40_eq : (box5674_9_gram90_run32.bind (run row5674Orientation.signs 8 0xb1848174b1626132b2613261b430b1302130)) = box5674_9_gram90_run40 := by decide +kernel

private def box5674_9_gram90_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram90_run40.bind (run row5674Orientation.signs 1 0xb184))).map Grid.toRows)
private def box5674_9_gram90_run48 : Option (Grid 12) := box5674_9_gram90_run48Rows.map Grid.ofRows
private theorem box5674_9_gram90_run48_eq : (box5674_9_gram90_run40.bind (run row5674Orientation.signs 1 0xb184)) = box5674_9_gram90_run48 := by decide +kernel

private theorem box5674_9_gram90_run : box5674_9_gram88_right.bind (run row5674Orientation.signs 49 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396b18481747163b162b062b932b29140912190b43074b8a697a0976097b796b396b1847693b0739073b062b932b291b430) = box5674_9_gram90_run48 :=
  run_from_eq row5674Orientation.signs 8 41 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396b18481747163b162b062b932b29140912190b43074b8a697a0976097b796b396b1847693b0739073b062b932b291b430 box5674_9_gram90_run0_eq (run_from_eq row5674Orientation.signs 8 33 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396b18481747163b162b062b932b29140912190b43074b8a697a0976097b796b396 box5674_9_gram90_run8_eq (run_from_eq row5674Orientation.signs 8 25 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396b18481747163b162b062b932b2914091 box5674_9_gram90_run16_eq (run_from_eq row5674Orientation.signs 8 17 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396 box5674_9_gram90_run24_eq (run_from_eq row5674Orientation.signs 8 9 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062 box5674_9_gram90_run32_eq (run_from_eq row5674Orientation.signs 8 1 0xb1848174b1626132b2613261b430b1302130 box5674_9_gram90_run40_eq (box5674_9_gram90_run48_eq))))))

def box5674_9_gram90 : Tree 12 := .close 49 0xb1848174b1626132b2613261b430b1302130321074b821b6b796b396b1848174b062b291b031b921b43074b8b0a6b796b396b18481747163b162b062b932b29140912190b43074b8a697a0976097b796b396b1847693b0739073b062b932b291b430
private theorem box5674_9_gram90_checked : box5674_9_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram88_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram90_run (by decide +kernel)

def box5674_9_gram88 : Tree 12 := .split 36 0xb796b184b062b932b291b430b396b184b932b430b073b062b796b39672a5a2958194b243b932429098703210b396429140913261804121907693b29390638043b932439140919031 7 9 (-103889522325758) box5674_9_gram89 box5674_9_gram90
private theorem box5674_9_gram88_checked : box5674_9_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram87_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram88_run box5674_9_gram88_left_eq box5674_9_gram88_right_eq box5674_9_gram89_checked box5674_9_gram90_checked

private def box5674_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram87_right.bind (run row5674Orientation.signs 8 0x906395a2b932b396a295729395a2b293a2935062b93260323210a295213032102130a3973296))).map Grid.toRows)
private def box5674_9_gram91_run0 : Option (Grid 12) := box5674_9_gram91_run0Rows.map Grid.ofRows
private theorem box5674_9_gram91_run0_eq : (box5674_9_gram87_right.bind (run row5674Orientation.signs 8 0x906395a2b932b396a295729395a2b293a2935062b93260323210a295213032102130a3973296)) = box5674_9_gram91_run0 := by decide +kernel

private def box5674_9_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram91_run0.bind (run row5674Orientation.signs 8 0x906395a2b932b396a295729395a2b293a2935062b932))).map Grid.toRows)
private def box5674_9_gram91_run8 : Option (Grid 12) := box5674_9_gram91_run8Rows.map Grid.ofRows
private theorem box5674_9_gram91_run8_eq : (box5674_9_gram91_run0.bind (run row5674Orientation.signs 8 0x906395a2b932b396a295729395a2b293a2935062b932)) = box5674_9_gram91_run8 := by decide +kernel

private def box5674_9_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram91_run8.bind (run row5674Orientation.signs 3 0x906395a2b932))).map Grid.toRows)
private def box5674_9_gram91_run16 : Option (Grid 12) := box5674_9_gram91_run16Rows.map Grid.ofRows
private theorem box5674_9_gram91_run16_eq : (box5674_9_gram91_run8.bind (run row5674Orientation.signs 3 0x906395a2b932)) = box5674_9_gram91_run16 := by decide +kernel

private theorem box5674_9_gram91_run : box5674_9_gram87_right.bind (run row5674Orientation.signs 19 0x906395a2b932b396a295729395a2b293a2935062b93260323210a295213032102130a3973296) = box5674_9_gram91_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x906395a2b932b396a295729395a2b293a2935062b93260323210a295213032102130a3973296 box5674_9_gram91_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x906395a2b932b396a295729395a2b293a2935062b932 box5674_9_gram91_run8_eq (box5674_9_gram91_run16_eq))

private def box5674_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram91_run16 0 0 7 9 (-103889522325758) false).map Grid.toRows)
private def box5674_9_gram91_left : Option (Grid 12) := box5674_9_gram91_leftRows.map Grid.ofRows
private theorem box5674_9_gram91_left_eq : splitChild? row5674Orientation.signs box5674_9_gram91_run16 0 0 7 9 (-103889522325758) false = box5674_9_gram91_left := by decide +kernel

private def box5674_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram91_run16 0 0 7 9 (-103889522325758) true).map Grid.toRows)
private def box5674_9_gram91_right : Option (Grid 12) := box5674_9_gram91_rightRows.map Grid.ofRows
private theorem box5674_9_gram91_right_eq : splitChild? row5674Orientation.signs box5674_9_gram91_run16 0 0 7 9 (-103889522325758) true = box5674_9_gram91_right := by decide +kernel

private def box5674_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram91_left.bind (run row5674Orientation.signs 8 0x72a5a29572937590321095a250a22130a297329772a5a295759095a2a2b3b2a3ba93a063a397))).map Grid.toRows)
private def box5674_9_gram92_run0 : Option (Grid 12) := box5674_9_gram92_run0Rows.map Grid.ofRows
private theorem box5674_9_gram92_run0_eq : (box5674_9_gram91_left.bind (run row5674Orientation.signs 8 0x72a5a29572937590321095a250a22130a297329772a5a295759095a2a2b3b2a3ba93a063a397)) = box5674_9_gram92_run0 := by decide +kernel

private def box5674_9_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram92_run0.bind (run row5674Orientation.signs 8 0x72a5a29572937590321095a250a22130a297329772a5))).map Grid.toRows)
private def box5674_9_gram92_run8 : Option (Grid 12) := box5674_9_gram92_run8Rows.map Grid.ofRows
private theorem box5674_9_gram92_run8_eq : (box5674_9_gram92_run0.bind (run row5674Orientation.signs 8 0x72a5a29572937590321095a250a22130a297329772a5)) = box5674_9_gram92_run8 := by decide +kernel

private def box5674_9_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram92_run8.bind (run row5674Orientation.signs 3 0x72a5a2957293))).map Grid.toRows)
private def box5674_9_gram92_run16 : Option (Grid 12) := box5674_9_gram92_run16Rows.map Grid.ofRows
private theorem box5674_9_gram92_run16_eq : (box5674_9_gram92_run8.bind (run row5674Orientation.signs 3 0x72a5a2957293)) = box5674_9_gram92_run16 := by decide +kernel

private theorem box5674_9_gram92_run : box5674_9_gram91_left.bind (run row5674Orientation.signs 19 0x72a5a29572937590321095a250a22130a297329772a5a295759095a2a2b3b2a3ba93a063a397) = box5674_9_gram92_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x72a5a29572937590321095a250a22130a297329772a5a295759095a2a2b3b2a3ba93a063a397 box5674_9_gram92_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x72a5a29572937590321095a250a22130a297329772a5 box5674_9_gram92_run8_eq (box5674_9_gram92_run16_eq))

def box5674_9_gram92 : Tree 12 := .close 19 0x72a5a29572937590321095a250a22130a297329772a5a295759095a2a2b3b2a3ba93a063a397
private theorem box5674_9_gram92_checked : box5674_9_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram91_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram92_run (by decide +kernel)

private def box5674_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram91_right.bind (run row5674Orientation.signs 8 0x72a5a295729375903210a29772a595a250a22130a297329772a5a295759095a2a29772a5a293a0637590a39772939073))).map Grid.toRows)
private def box5674_9_gram93_run0 : Option (Grid 12) := box5674_9_gram93_run0Rows.map Grid.ofRows
private theorem box5674_9_gram93_run0_eq : (box5674_9_gram91_right.bind (run row5674Orientation.signs 8 0x72a5a295729375903210a29772a595a250a22130a297329772a5a295759095a2a29772a5a293a0637590a39772939073)) = box5674_9_gram93_run0 := by decide +kernel

private def box5674_9_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram93_run0.bind (run row5674Orientation.signs 8 0x72a5a295729375903210a29772a595a250a22130a297329772a5a295759095a2))).map Grid.toRows)
private def box5674_9_gram93_run8 : Option (Grid 12) := box5674_9_gram93_run8Rows.map Grid.ofRows
private theorem box5674_9_gram93_run8_eq : (box5674_9_gram93_run0.bind (run row5674Orientation.signs 8 0x72a5a295729375903210a29772a595a250a22130a297329772a5a295759095a2)) = box5674_9_gram93_run8 := by decide +kernel

private def box5674_9_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram93_run8.bind (run row5674Orientation.signs 8 0x72a5a295729375903210a29772a595a2))).map Grid.toRows)
private def box5674_9_gram93_run16 : Option (Grid 12) := box5674_9_gram93_run16Rows.map Grid.ofRows
private theorem box5674_9_gram93_run16_eq : (box5674_9_gram93_run8.bind (run row5674Orientation.signs 8 0x72a5a295729375903210a29772a595a2)) = box5674_9_gram93_run16 := by decide +kernel

private theorem box5674_9_gram93_run : box5674_9_gram91_right.bind (run row5674Orientation.signs 24 0x72a5a295729375903210a29772a595a250a22130a297329772a5a295759095a2a29772a5a293a0637590a39772939073) = box5674_9_gram93_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x72a5a295729375903210a29772a595a250a22130a297329772a5a295759095a2a29772a5a293a0637590a39772939073 box5674_9_gram93_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x72a5a295729375903210a29772a595a250a22130a297329772a5a295759095a2 box5674_9_gram93_run8_eq (box5674_9_gram93_run16_eq))

def box5674_9_gram93 : Tree 12 := .close 24 0x72a5a295729375903210a29772a595a250a22130a297329772a5a295759095a2a29772a5a293a0637590a39772939073
private theorem box5674_9_gram93_checked : box5674_9_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram91_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram93_run (by decide +kernel)

def box5674_9_gram91 : Tree 12 := .split 19 0x906395a2b932b396a295729395a2b293a2935062b93260323210a295213032102130a3973296 7 9 (-103889522325758) box5674_9_gram92 box5674_9_gram93
private theorem box5674_9_gram91_checked : box5674_9_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram87_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram91_run box5674_9_gram91_left_eq box5674_9_gram91_right_eq box5674_9_gram92_checked box5674_9_gram93_checked

def box5674_9_gram87 : Tree 12 := .split 0 0x0 3 9 (-148343757278399) box5674_9_gram88 box5674_9_gram91
private theorem box5674_9_gram87_checked : box5674_9_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram83_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram87_run box5674_9_gram87_left_eq box5674_9_gram87_right_eq box5674_9_gram88_checked box5674_9_gram91_checked

def box5674_9_gram83 : Tree 12 := .split 4 0xa063a697a3977693 1 9 (44353861350717) box5674_9_gram84 box5674_9_gram87
private theorem box5674_9_gram83_checked : box5674_9_gram83.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram82_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram83_run box5674_9_gram83_left_eq box5674_9_gram83_right_eq box5674_9_gram84_checked box5674_9_gram87_checked

private def box5674_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram82_right.bind (run row5674Orientation.signs 7 0xa295a173a397719676939073b263))).map Grid.toRows)
private def box5674_9_gram94_run0 : Option (Grid 12) := box5674_9_gram94_run0Rows.map Grid.ofRows
private theorem box5674_9_gram94_run0_eq : (box5674_9_gram82_right.bind (run row5674Orientation.signs 7 0xa295a173a397719676939073b263)) = box5674_9_gram94_run0 := by decide +kernel

private theorem box5674_9_gram94_run : box5674_9_gram82_right.bind (run row5674Orientation.signs 7 0xa295a173a397719676939073b263) = box5674_9_gram94_run0 :=
  box5674_9_gram94_run0_eq

private def box5674_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram94_run0 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5674_9_gram94_left : Option (Grid 12) := box5674_9_gram94_leftRows.map Grid.ofRows
private theorem box5674_9_gram94_left_eq : splitChild? row5674Orientation.signs box5674_9_gram94_run0 0 0 1 9 (44353861350717) false = box5674_9_gram94_left := by decide +kernel

private def box5674_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram94_run0 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5674_9_gram94_right : Option (Grid 12) := box5674_9_gram94_rightRows.map Grid.ofRows
private theorem box5674_9_gram94_right_eq : splitChild? row5674Orientation.signs box5674_9_gram94_run0 0 0 1 9 (44353861350717) true = box5674_9_gram94_right := by decide +kernel

private def box5674_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram94_left.bind (run row5674Orientation.signs 8 0x32103297219772a5a2919261759072902190907272a57590a29595a250626032a291926132613210a29595a2a2912190a1977196a29595a2a29192612190))).map Grid.toRows)
private def box5674_9_gram95_run0 : Option (Grid 12) := box5674_9_gram95_run0Rows.map Grid.ofRows
private theorem box5674_9_gram95_run0_eq : (box5674_9_gram94_left.bind (run row5674Orientation.signs 8 0x32103297219772a5a2919261759072902190907272a57590a29595a250626032a291926132613210a29595a2a2912190a1977196a29595a2a29192612190)) = box5674_9_gram95_run0 := by decide +kernel

private def box5674_9_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram95_run0.bind (run row5674Orientation.signs 8 0x32103297219772a5a2919261759072902190907272a57590a29595a250626032a291926132613210a29595a2a291))).map Grid.toRows)
private def box5674_9_gram95_run8 : Option (Grid 12) := box5674_9_gram95_run8Rows.map Grid.ofRows
private theorem box5674_9_gram95_run8_eq : (box5674_9_gram95_run0.bind (run row5674Orientation.signs 8 0x32103297219772a5a2919261759072902190907272a57590a29595a250626032a291926132613210a29595a2a291)) = box5674_9_gram95_run8 := by decide +kernel

private def box5674_9_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram95_run8.bind (run row5674Orientation.signs 8 0x32103297219772a5a2919261759072902190907272a57590a29595a25062))).map Grid.toRows)
private def box5674_9_gram95_run16 : Option (Grid 12) := box5674_9_gram95_run16Rows.map Grid.ofRows
private theorem box5674_9_gram95_run16_eq : (box5674_9_gram95_run8.bind (run row5674Orientation.signs 8 0x32103297219772a5a2919261759072902190907272a57590a29595a25062)) = box5674_9_gram95_run16 := by decide +kernel

private def box5674_9_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram95_run16.bind (run row5674Orientation.signs 7 0x32103297219772a5a29192617590))).map Grid.toRows)
private def box5674_9_gram95_run24 : Option (Grid 12) := box5674_9_gram95_run24Rows.map Grid.ofRows
private theorem box5674_9_gram95_run24_eq : (box5674_9_gram95_run16.bind (run row5674Orientation.signs 7 0x32103297219772a5a29192617590)) = box5674_9_gram95_run24 := by decide +kernel

private theorem box5674_9_gram95_run : box5674_9_gram94_left.bind (run row5674Orientation.signs 31 0x32103297219772a5a2919261759072902190907272a57590a29595a250626032a291926132613210a29595a2a2912190a1977196a29595a2a29192612190) = box5674_9_gram95_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x32103297219772a5a2919261759072902190907272a57590a29595a250626032a291926132613210a29595a2a2912190a1977196a29595a2a29192612190 box5674_9_gram95_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x32103297219772a5a2919261759072902190907272a57590a29595a250626032a291926132613210a29595a2a291 box5674_9_gram95_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x32103297219772a5a2919261759072902190907272a57590a29595a25062 box5674_9_gram95_run16_eq (box5674_9_gram95_run24_eq)))

def box5674_9_gram95 : Tree 12 := .close 31 0x32103297219772a5a2919261759072902190907272a57590a29595a250626032a291926132613210a29595a2a2912190a1977196a29595a2a29192612190
private theorem box5674_9_gram95_checked : box5674_9_gram95.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram94_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram95_run (by decide +kernel)

private def box5674_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram94_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_9_gram96_run0 : Option (Grid 12) := box5674_9_gram96_run0Rows.map Grid.ofRows
private theorem box5674_9_gram96_run0_eq : (box5674_9_gram94_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_9_gram96_run0 := by decide +kernel

private theorem box5674_9_gram96_run : box5674_9_gram94_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_9_gram96_run0 :=
  box5674_9_gram96_run0_eq

private def box5674_9_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram96_run0 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5674_9_gram96_left : Option (Grid 12) := box5674_9_gram96_leftRows.map Grid.ofRows
private theorem box5674_9_gram96_left_eq : splitChild? row5674Orientation.signs box5674_9_gram96_run0 0 0 3 9 (-148343757278399) false = box5674_9_gram96_left := by decide +kernel

private def box5674_9_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram96_run0 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5674_9_gram96_right : Option (Grid 12) := box5674_9_gram96_rightRows.map Grid.ofRows
private theorem box5674_9_gram96_right_eq : splitChild? row5674Orientation.signs box5674_9_gram96_run0 0 0 3 9 (-148343757278399) true = box5674_9_gram96_right := by decide +kernel

private def box5674_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram96_left.bind (run row5674Orientation.signs 8 0x321021b6b1848174b243b43074b8b796b396b062b9324290b4303210b0737163b243b0624291409142902190b796b3967693b29390739063b932439140919031))).map Grid.toRows)
private def box5674_9_gram97_run0 : Option (Grid 12) := box5674_9_gram97_run0Rows.map Grid.ofRows
private theorem box5674_9_gram97_run0_eq : (box5674_9_gram96_left.bind (run row5674Orientation.signs 8 0x321021b6b1848174b243b43074b8b796b396b062b9324290b4303210b0737163b243b0624291409142902190b796b3967693b29390739063b932439140919031)) = box5674_9_gram97_run0 := by decide +kernel

private def box5674_9_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram97_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b243b43074b8b796b396b062b9324290b4303210b0737163b243b0624291409142902190b796b396))).map Grid.toRows)
private def box5674_9_gram97_run8 : Option (Grid 12) := box5674_9_gram97_run8Rows.map Grid.ofRows
private theorem box5674_9_gram97_run8_eq : (box5674_9_gram97_run0.bind (run row5674Orientation.signs 8 0x321021b6b1848174b243b43074b8b796b396b062b9324290b4303210b0737163b243b0624291409142902190b796b396)) = box5674_9_gram97_run8 := by decide +kernel

private def box5674_9_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram97_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b243b43074b8b796b396b062b9324290b4303210b0737163))).map Grid.toRows)
private def box5674_9_gram97_run16 : Option (Grid 12) := box5674_9_gram97_run16Rows.map Grid.ofRows
private theorem box5674_9_gram97_run16_eq : (box5674_9_gram97_run8.bind (run row5674Orientation.signs 8 0x321021b6b1848174b243b43074b8b796b396b062b9324290b4303210b0737163)) = box5674_9_gram97_run16 := by decide +kernel

private def box5674_9_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram97_run16.bind (run row5674Orientation.signs 8 0x321021b6b1848174b243b43074b8b796))).map Grid.toRows)
private def box5674_9_gram97_run24 : Option (Grid 12) := box5674_9_gram97_run24Rows.map Grid.ofRows
private theorem box5674_9_gram97_run24_eq : (box5674_9_gram97_run16.bind (run row5674Orientation.signs 8 0x321021b6b1848174b243b43074b8b796)) = box5674_9_gram97_run24 := by decide +kernel

private theorem box5674_9_gram97_run : box5674_9_gram96_left.bind (run row5674Orientation.signs 32 0x321021b6b1848174b243b43074b8b796b396b062b9324290b4303210b0737163b243b0624291409142902190b796b3967693b29390739063b932439140919031) = box5674_9_gram97_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0x321021b6b1848174b243b43074b8b796b396b062b9324290b4303210b0737163b243b0624291409142902190b796b3967693b29390739063b932439140919031 box5674_9_gram97_run0_eq (run_from_eq row5674Orientation.signs 8 16 0x321021b6b1848174b243b43074b8b796b396b062b9324290b4303210b0737163b243b0624291409142902190b796b396 box5674_9_gram97_run8_eq (run_from_eq row5674Orientation.signs 8 8 0x321021b6b1848174b243b43074b8b796b396b062b9324290b4303210b0737163 box5674_9_gram97_run16_eq (box5674_9_gram97_run24_eq)))

def box5674_9_gram97 : Tree 12 := .close 32 0x321021b6b1848174b243b43074b8b796b396b062b9324290b4303210b0737163b243b0624291409142902190b796b3967693b29390739063b932439140919031
private theorem box5674_9_gram97_checked : box5674_9_gram97.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram96_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram97_run (by decide +kernel)

private def box5674_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram96_right.bind (run row5674Orientation.signs 8 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b1848174b162b43074b8b396b293b073b932b43021303210b796b396b073b062b93240912190b79632967693b2939063b932))).map Grid.toRows)
private def box5674_9_gram98_run0 : Option (Grid 12) := box5674_9_gram98_run0Rows.map Grid.ofRows
private theorem box5674_9_gram98_run0_eq : (box5674_9_gram96_right.bind (run row5674Orientation.signs 8 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b1848174b162b43074b8b396b293b073b932b43021303210b796b396b073b062b93240912190b79632967693b2939063b932)) = box5674_9_gram98_run0 := by decide +kernel

private def box5674_9_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram98_run0.bind (run row5674Orientation.signs 8 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b1848174b162b43074b8b396b293b073b932b43021303210b796b396b073b062b932))).map Grid.toRows)
private def box5674_9_gram98_run8 : Option (Grid 12) := box5674_9_gram98_run8Rows.map Grid.ofRows
private theorem box5674_9_gram98_run8_eq : (box5674_9_gram98_run0.bind (run row5674Orientation.signs 8 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b1848174b162b43074b8b396b293b073b932b43021303210b796b396b073b062b932)) = box5674_9_gram98_run8 := by decide +kernel

private def box5674_9_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram98_run8.bind (run row5674Orientation.signs 8 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b1848174b162b43074b8b396b293b073b932))).map Grid.toRows)
private def box5674_9_gram98_run16 : Option (Grid 12) := box5674_9_gram98_run16Rows.map Grid.ofRows
private theorem box5674_9_gram98_run16_eq : (box5674_9_gram98_run8.bind (run row5674Orientation.signs 8 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b1848174b162b43074b8b396b293b073b932)) = box5674_9_gram98_run16 := by decide +kernel

private def box5674_9_gram98_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram98_run16.bind (run row5674Orientation.signs 8 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b184))).map Grid.toRows)
private def box5674_9_gram98_run24 : Option (Grid 12) := box5674_9_gram98_run24Rows.map Grid.ofRows
private theorem box5674_9_gram98_run24_eq : (box5674_9_gram98_run16.bind (run row5674Orientation.signs 8 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b184)) = box5674_9_gram98_run24 := by decide +kernel

private def box5674_9_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram98_run24.bind (run row5674Orientation.signs 8 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291))).map Grid.toRows)
private def box5674_9_gram98_run32 : Option (Grid 12) := box5674_9_gram98_run32Rows.map Grid.ofRows
private theorem box5674_9_gram98_run32_eq : (box5674_9_gram98_run24.bind (run row5674Orientation.signs 8 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291)) = box5674_9_gram98_run32 := by decide +kernel

private def box5674_9_gram98_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram98_run32.bind (run row5674Orientation.signs 7 0xb1848174b162b261b430b1302130))).map Grid.toRows)
private def box5674_9_gram98_run40 : Option (Grid 12) := box5674_9_gram98_run40Rows.map Grid.ofRows
private theorem box5674_9_gram98_run40_eq : (box5674_9_gram98_run32.bind (run row5674Orientation.signs 7 0xb1848174b162b261b430b1302130)) = box5674_9_gram98_run40 := by decide +kernel

private theorem box5674_9_gram98_run : box5674_9_gram96_right.bind (run row5674Orientation.signs 47 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b1848174b162b43074b8b396b293b073b932b43021303210b796b396b073b062b93240912190b79632967693b2939063b932) = box5674_9_gram98_run40 :=
  run_from_eq row5674Orientation.signs 8 39 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b1848174b162b43074b8b396b293b073b932b43021303210b796b396b073b062b93240912190b79632967693b2939063b932 box5674_9_gram98_run0_eq (run_from_eq row5674Orientation.signs 8 31 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b1848174b162b43074b8b396b293b073b932b43021303210b796b396b073b062b932 box5674_9_gram98_run8_eq (run_from_eq row5674Orientation.signs 8 23 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b1848174b162b43074b8b396b293b073b932 box5674_9_gram98_run16_eq (run_from_eq row5674Orientation.signs 8 15 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b184 box5674_9_gram98_run24_eq (run_from_eq row5674Orientation.signs 8 7 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291 box5674_9_gram98_run32_eq (box5674_9_gram98_run40_eq)))))

def box5674_9_gram98 : Tree 12 := .close 47 0xb1848174b162b261b430b1302130321074b821b6b796b1848174b062b291b961b031b4302130321074b84097b1848174b162b43074b8b396b293b073b932b43021303210b796b396b073b062b93240912190b79632967693b2939063b932
private theorem box5674_9_gram98_checked : box5674_9_gram98.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram96_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram98_run (by decide +kernel)

def box5674_9_gram96 : Tree 12 := .split 1 0x4391 3 9 (-148343757278399) box5674_9_gram97 box5674_9_gram98
private theorem box5674_9_gram96_checked : box5674_9_gram96.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram94_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram96_run box5674_9_gram96_left_eq box5674_9_gram96_right_eq box5674_9_gram97_checked box5674_9_gram98_checked

def box5674_9_gram94 : Tree 12 := .split 7 0xa295a173a397719676939073b263 1 9 (44353861350717) box5674_9_gram95 box5674_9_gram96
private theorem box5674_9_gram94_checked : box5674_9_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram82_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram94_run box5674_9_gram94_left_eq box5674_9_gram94_right_eq box5674_9_gram95_checked box5674_9_gram96_checked

def box5674_9_gram82 : Tree 12 := .split 1 0x9063 7 9 (-92379220116637) box5674_9_gram83 box5674_9_gram94
private theorem box5674_9_gram82_checked : box5674_9_gram82.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram76_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram82_run box5674_9_gram82_left_eq box5674_9_gram82_right_eq box5674_9_gram83_checked box5674_9_gram94_checked

def box5674_9_gram76 : Tree 12 := .split 0 0x0 3 9 (-168056585588213) box5674_9_gram77 box5674_9_gram82
theorem box5674_9_gram76_checked : box5674_9_gram76.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram75_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram76_run box5674_9_gram76_left_eq box5674_9_gram76_right_eq box5674_9_gram77_checked box5674_9_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
