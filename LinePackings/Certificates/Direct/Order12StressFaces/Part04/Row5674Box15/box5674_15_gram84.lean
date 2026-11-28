module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box15.Bounds

/-! # Gram checks for row 5674 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram40_right.bind (run row5674Orientation.signs 3 0x937676939073))).map Grid.toRows)
private def box5674_15_gram84_run0 : Option (Grid 12) := box5674_15_gram84_run0Rows.map Grid.ofRows
private theorem box5674_15_gram84_run0_eq : (box5674_15_gram40_right.bind (run row5674Orientation.signs 3 0x937676939073)) = box5674_15_gram84_run0 := by decide +kernel

private theorem box5674_15_gram84_run : box5674_15_gram40_right.bind (run row5674Orientation.signs 3 0x937676939073) = box5674_15_gram84_run0 :=
  box5674_15_gram84_run0_eq

private def box5674_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram84_run0 0 0 1 9 (69752964774495) false).map Grid.toRows)
private def box5674_15_gram84_left : Option (Grid 12) := box5674_15_gram84_leftRows.map Grid.ofRows
private theorem box5674_15_gram84_left_eq : splitChild? row5674Orientation.signs box5674_15_gram84_run0 0 0 1 9 (69752964774495) false = box5674_15_gram84_left := by decide +kernel

private def box5674_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram84_run0 0 0 1 9 (69752964774495) true).map Grid.toRows)
private def box5674_15_gram84_right : Option (Grid 12) := box5674_15_gram84_rightRows.map Grid.ofRows
private theorem box5674_15_gram84_right_eq : splitChild? row5674Orientation.signs box5674_15_gram84_run0 0 0 1 9 (69752964774495) true = box5674_15_gram84_right := by decide +kernel

private theorem box5674_15_gram85_run : box5674_15_gram84_left.bind (run row5674Orientation.signs 0 0x0) = box5674_15_gram84_left :=
  run_from_zero row5674Orientation.signs 0 box5674_15_gram84_left

private def box5674_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram84_left 0 0 3 9 (-163975943998938) false).map Grid.toRows)
private def box5674_15_gram85_left : Option (Grid 12) := box5674_15_gram85_leftRows.map Grid.ofRows
private theorem box5674_15_gram85_left_eq : splitChild? row5674Orientation.signs box5674_15_gram84_left 0 0 3 9 (-163975943998938) false = box5674_15_gram85_left := by decide +kernel

private def box5674_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram84_left 0 0 3 9 (-163975943998938) true).map Grid.toRows)
private def box5674_15_gram85_right : Option (Grid 12) := box5674_15_gram85_rightRows.map Grid.ofRows
private theorem box5674_15_gram85_right_eq : splitChild? row5674Orientation.signs box5674_15_gram84_left 0 0 3 9 (-163975943998938) true = box5674_15_gram85_right := by decide +kernel

private def box5674_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram85_left.bind (run row5674Orientation.signs 8 0x72a5a295a2919261759072902190613095a09130a197a0976097907676937093a1739763a06350629130931065a7a697a39760979076769371936093907397639063))).map Grid.toRows)
private def box5674_15_gram86_run0 : Option (Grid 12) := box5674_15_gram86_run0Rows.map Grid.ofRows
private theorem box5674_15_gram86_run0_eq : (box5674_15_gram85_left.bind (run row5674Orientation.signs 8 0x72a5a295a2919261759072902190613095a09130a197a0976097907676937093a1739763a06350629130931065a7a697a39760979076769371936093907397639063)) = box5674_15_gram86_run0 := by decide +kernel

private def box5674_15_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram86_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2919261759072902190613095a09130a197a0976097907676937093a1739763a06350629130931065a7a697a397))).map Grid.toRows)
private def box5674_15_gram86_run8 : Option (Grid 12) := box5674_15_gram86_run8Rows.map Grid.ofRows
private theorem box5674_15_gram86_run8_eq : (box5674_15_gram86_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2919261759072902190613095a09130a197a0976097907676937093a1739763a06350629130931065a7a697a397)) = box5674_15_gram86_run8 := by decide +kernel

private def box5674_15_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram86_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2919261759072902190613095a09130a197a0976097907676937093a173))).map Grid.toRows)
private def box5674_15_gram86_run16 : Option (Grid 12) := box5674_15_gram86_run16Rows.map Grid.ofRows
private theorem box5674_15_gram86_run16_eq : (box5674_15_gram86_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2919261759072902190613095a09130a197a0976097907676937093a173)) = box5674_15_gram86_run16 := by decide +kernel

private def box5674_15_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram86_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2919261759072902190613095a0))).map Grid.toRows)
private def box5674_15_gram86_run24 : Option (Grid 12) := box5674_15_gram86_run24Rows.map Grid.ofRows
private theorem box5674_15_gram86_run24_eq : (box5674_15_gram86_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2919261759072902190613095a0)) = box5674_15_gram86_run24 := by decide +kernel

private def box5674_15_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram86_run24.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_15_gram86_run32 : Option (Grid 12) := box5674_15_gram86_run32Rows.map Grid.ofRows
private theorem box5674_15_gram86_run32_eq : (box5674_15_gram86_run24.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_15_gram86_run32 := by decide +kernel

private theorem box5674_15_gram86_run : box5674_15_gram85_left.bind (run row5674Orientation.signs 33 0x72a5a295a2919261759072902190613095a09130a197a0976097907676937093a1739763a06350629130931065a7a697a39760979076769371936093907397639063) = box5674_15_gram86_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0x72a5a295a2919261759072902190613095a09130a197a0976097907676937093a1739763a06350629130931065a7a697a39760979076769371936093907397639063 box5674_15_gram86_run0_eq (run_from_eq row5674Orientation.signs 8 17 0x72a5a295a2919261759072902190613095a09130a197a0976097907676937093a1739763a06350629130931065a7a697a397 box5674_15_gram86_run8_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5a295a2919261759072902190613095a09130a197a0976097907676937093a173 box5674_15_gram86_run16_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5a295a2919261759072902190613095a0 box5674_15_gram86_run24_eq (box5674_15_gram86_run32_eq))))

def box5674_15_gram86 : Tree 12 := .close 33 0x72a5a295a2919261759072902190613095a09130a197a0976097907676937093a1739763a06350629130931065a7a697a39760979076769371936093907397639063
private theorem box5674_15_gram86_checked : box5674_15_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram85_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram86_run (by decide +kernel)

private def box5674_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram85_right.bind (run row5674Orientation.signs 7 0xb062b932321021907693b2939063))).map Grid.toRows)
private def box5674_15_gram87_run0 : Option (Grid 12) := box5674_15_gram87_run0Rows.map Grid.ofRows
private theorem box5674_15_gram87_run0_eq : (box5674_15_gram85_right.bind (run row5674Orientation.signs 7 0xb062b932321021907693b2939063)) = box5674_15_gram87_run0 := by decide +kernel

private theorem box5674_15_gram87_run : box5674_15_gram85_right.bind (run row5674Orientation.signs 7 0xb062b932321021907693b2939063) = box5674_15_gram87_run0 :=
  box5674_15_gram87_run0_eq

private def box5674_15_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram87_run0 0 0 7 9 (-52354182665582) false).map Grid.toRows)
private def box5674_15_gram87_left : Option (Grid 12) := box5674_15_gram87_leftRows.map Grid.ofRows
private theorem box5674_15_gram87_left_eq : splitChild? row5674Orientation.signs box5674_15_gram87_run0 0 0 7 9 (-52354182665582) false = box5674_15_gram87_left := by decide +kernel

private def box5674_15_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram87_run0 0 0 7 9 (-52354182665582) true).map Grid.toRows)
private def box5674_15_gram87_right : Option (Grid 12) := box5674_15_gram87_rightRows.map Grid.ofRows
private theorem box5674_15_gram87_right_eq : splitChild? row5674Orientation.signs box5674_15_gram87_run0 0 0 7 9 (-52354182665582) true = box5674_15_gram87_right := by decide +kernel

private def box5674_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram87_left.bind (run row5674Orientation.signs 2 0xb073b796))).map Grid.toRows)
private def box5674_15_gram88_run0 : Option (Grid 12) := box5674_15_gram88_run0Rows.map Grid.ofRows
private theorem box5674_15_gram88_run0_eq : (box5674_15_gram87_left.bind (run row5674Orientation.signs 2 0xb073b796)) = box5674_15_gram88_run0 := by decide +kernel

private theorem box5674_15_gram88_run : box5674_15_gram87_left.bind (run row5674Orientation.signs 2 0xb073b796) = box5674_15_gram88_run0 :=
  box5674_15_gram88_run0_eq

private def box5674_15_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram88_run0 0 0 1 9 (49814668364048) false).map Grid.toRows)
private def box5674_15_gram88_left : Option (Grid 12) := box5674_15_gram88_leftRows.map Grid.ofRows
private theorem box5674_15_gram88_left_eq : splitChild? row5674Orientation.signs box5674_15_gram88_run0 0 0 1 9 (49814668364048) false = box5674_15_gram88_left := by decide +kernel

private def box5674_15_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram88_run0 0 0 1 9 (49814668364048) true).map Grid.toRows)
private def box5674_15_gram88_right : Option (Grid 12) := box5674_15_gram88_rightRows.map Grid.ofRows
private theorem box5674_15_gram88_right_eq : splitChild? row5674Orientation.signs box5674_15_gram88_run0 0 0 1 9 (49814668364048) true = box5674_15_gram88_right := by decide +kernel

private def box5674_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram88_left.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b9324091926132617431703172902190321061976097b7967196b2769076b932926132617031403172902190321061976097b796b39671969076b293769143912190))).map Grid.toRows)
private def box5674_15_gram89_run0 : Option (Grid 12) := box5674_15_gram89_run0Rows.map Grid.ofRows
private theorem box5674_15_gram89_run0_eq : (box5674_15_gram88_left.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b9324091926132617431703172902190321061976097b7967196b2769076b932926132617031403172902190321061976097b796b39671969076b293769143912190)) = box5674_15_gram89_run0 := by decide +kernel

private def box5674_15_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run0.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b9324091926132617431703172902190321061976097b7967196b2769076b932926132617031403172902190321061976097))).map Grid.toRows)
private def box5674_15_gram89_run8 : Option (Grid 12) := box5674_15_gram89_run8Rows.map Grid.ofRows
private theorem box5674_15_gram89_run8_eq : (box5674_15_gram89_run0.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b9324091926132617431703172902190321061976097b7967196b2769076b932926132617031403172902190321061976097)) = box5674_15_gram89_run8 := by decide +kernel

private def box5674_15_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run8.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b9324091926132617431703172902190321061976097b7967196b2769076b9329261))).map Grid.toRows)
private def box5674_15_gram89_run16 : Option (Grid 12) := box5674_15_gram89_run16Rows.map Grid.ofRows
private theorem box5674_15_gram89_run16_eq : (box5674_15_gram89_run8.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b9324091926132617431703172902190321061976097b7967196b2769076b9329261)) = box5674_15_gram89_run16 := by decide +kernel

private def box5674_15_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run16.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b93240919261326174317031729021903210))).map Grid.toRows)
private def box5674_15_gram89_run24 : Option (Grid 12) := box5674_15_gram89_run24Rows.map Grid.ofRows
private theorem box5674_15_gram89_run24_eq : (box5674_15_gram89_run16.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b93240919261326174317031729021903210)) = box5674_15_gram89_run24 := by decide +kernel

private def box5674_15_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run24.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b932))).map Grid.toRows)
private def box5674_15_gram89_run32 : Option (Grid 12) := box5674_15_gram89_run32Rows.map Grid.ofRows
private theorem box5674_15_gram89_run32_eq : (box5674_15_gram89_run24.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b932)) = box5674_15_gram89_run32 := by decide +kernel

private def box5674_15_gram89_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run32.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b4303210))).map Grid.toRows)
private def box5674_15_gram89_run40 : Option (Grid 12) := box5674_15_gram89_run40Rows.map Grid.ofRows
private theorem box5674_15_gram89_run40_eq : (box5674_15_gram89_run32.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b4303210)) = box5674_15_gram89_run40 := by decide +kernel

private def box5674_15_gram89_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run40.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073))).map Grid.toRows)
private def box5674_15_gram89_run48 : Option (Grid 12) := box5674_15_gram89_run48Rows.map Grid.ofRows
private theorem box5674_15_gram89_run48_eq : (box5674_15_gram89_run40.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073)) = box5674_15_gram89_run48 := by decide +kernel

private def box5674_15_gram89_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run48.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190))).map Grid.toRows)
private def box5674_15_gram89_run56 : Option (Grid 12) := box5674_15_gram89_run56Rows.map Grid.ofRows
private theorem box5674_15_gram89_run56_eq : (box5674_15_gram89_run48.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190)) = box5674_15_gram89_run56 := by decide +kernel

private def box5674_15_gram89_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run56.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291))).map Grid.toRows)
private def box5674_15_gram89_run64 : Option (Grid 12) := box5674_15_gram89_run64Rows.map Grid.ofRows
private theorem box5674_15_gram89_run64_eq : (box5674_15_gram89_run56.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291)) = box5674_15_gram89_run64 := by decide +kernel

private def box5674_15_gram89_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run64.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932))).map Grid.toRows)
private def box5674_15_gram89_run72 : Option (Grid 12) := box5674_15_gram89_run72Rows.map Grid.ofRows
private theorem box5674_15_gram89_run72_eq : (box5674_15_gram89_run64.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932)) = box5674_15_gram89_run72 := by decide +kernel

private def box5674_15_gram89_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run72.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291))).map Grid.toRows)
private def box5674_15_gram89_run80 : Option (Grid 12) := box5674_15_gram89_run80Rows.map Grid.ofRows
private theorem box5674_15_gram89_run80_eq : (box5674_15_gram89_run72.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291)) = box5674_15_gram89_run80 := by decide +kernel

private def box5674_15_gram89_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run80.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031))).map Grid.toRows)
private def box5674_15_gram89_run88 : Option (Grid 12) := box5674_15_gram89_run88Rows.map Grid.ofRows
private theorem box5674_15_gram89_run88_eq : (box5674_15_gram89_run80.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031)) = box5674_15_gram89_run88 := by decide +kernel

private def box5674_15_gram89_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run88.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b8))).map Grid.toRows)
private def box5674_15_gram89_run96 : Option (Grid 12) := box5674_15_gram89_run96Rows.map Grid.ofRows
private theorem box5674_15_gram89_run96_eq : (box5674_15_gram89_run88.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b8)) = box5674_15_gram89_run96 := by decide +kernel

private def box5674_15_gram89_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run96.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691))).map Grid.toRows)
private def box5674_15_gram89_run104 : Option (Grid 12) := box5674_15_gram89_run104Rows.map Grid.ofRows
private theorem box5674_15_gram89_run104_eq : (box5674_15_gram89_run96.bind (run row5674Orientation.signs 8 0x41b881b7b487b187b7967196b7847143b162b9327691)) = box5674_15_gram89_run104 := by decide +kernel

private def box5674_15_gram89_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram89_run104.bind (run row5674Orientation.signs 3 0x41b881b7b487))).map Grid.toRows)
private def box5674_15_gram89_run112 : Option (Grid 12) := box5674_15_gram89_run112Rows.map Grid.ofRows
private theorem box5674_15_gram89_run112_eq : (box5674_15_gram89_run104.bind (run row5674Orientation.signs 3 0x41b881b7b487)) = box5674_15_gram89_run112 := by decide +kernel

private theorem box5674_15_gram89_run : box5674_15_gram88_left.bind (run row5674Orientation.signs 115 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b9324091926132617431703172902190321061976097b7967196b2769076b932926132617031403172902190321061976097b796b39671969076b293769143912190) = box5674_15_gram89_run112 :=
  run_from_eq row5674Orientation.signs 8 107 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b9324091926132617431703172902190321061976097b7967196b2769076b932926132617031403172902190321061976097b796b39671969076b293769143912190 box5674_15_gram89_run0_eq (run_from_eq row5674Orientation.signs 8 99 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b9324091926132617431703172902190321061976097b7967196b2769076b932926132617031403172902190321061976097 box5674_15_gram89_run8_eq (run_from_eq row5674Orientation.signs 8 91 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b9324091926132617431703172902190321061976097b7967196b2769076b9329261 box5674_15_gram89_run16_eq (run_from_eq row5674Orientation.signs 8 83 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b93240919261326174317031729021903210 box5674_15_gram89_run24_eq (run_from_eq row5674Orientation.signs 8 75 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b932 box5674_15_gram89_run32_eq (run_from_eq row5674Orientation.signs 8 67 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b4303210 box5674_15_gram89_run40_eq (run_from_eq row5674Orientation.signs 8 59 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073 box5674_15_gram89_run48_eq (run_from_eq row5674Orientation.signs 8 51 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190 box5674_15_gram89_run56_eq (run_from_eq row5674Orientation.signs 8 43 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291 box5674_15_gram89_run64_eq (run_from_eq row5674Orientation.signs 8 35 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932 box5674_15_gram89_run72_eq (run_from_eq row5674Orientation.signs 8 27 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291 box5674_15_gram89_run80_eq (run_from_eq row5674Orientation.signs 8 19 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031 box5674_15_gram89_run88_eq (run_from_eq row5674Orientation.signs 8 11 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b8 box5674_15_gram89_run96_eq (run_from_eq row5674Orientation.signs 8 3 0x41b881b7b487b187b7967196b7847143b162b9327691 box5674_15_gram89_run104_eq (box5674_15_gram89_run112_eq))))))))))))))

def box5674_15_gram89 : Tree 12 := .close 115 0x41b881b7b487b187b7967196b7847143b162b9327691b961b2613261b430b1302130321074b821b6b796b1847143b062b291b961b031b921b430b13074b8b1848174b062b291b031b43074b8b796b396b184b062b932b291b031b430b1848174b162b062b291b09174b8b1848174b073b162b9322190b430321074b8b796b396b2769076b073b062b9324091926172902190b43032106097b796b396b2769076b073b062b9324091926132617431703172902190321061976097b7967196b2769076b932926132617031403172902190321061976097b796b39671969076b293769143912190
private theorem box5674_15_gram89_checked : box5674_15_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram88_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram89_run (by decide +kernel)

private def box5674_15_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram88_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_15_gram90_run0 : Option (Grid 12) := box5674_15_gram90_run0Rows.map Grid.ofRows
private theorem box5674_15_gram90_run0_eq : (box5674_15_gram88_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_15_gram90_run0 := by decide +kernel

private theorem box5674_15_gram90_run : box5674_15_gram88_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_15_gram90_run0 :=
  box5674_15_gram90_run0_eq

private def box5674_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram90_run0 0 0 3 9 (-147209565876112) false).map Grid.toRows)
private def box5674_15_gram90_left : Option (Grid 12) := box5674_15_gram90_leftRows.map Grid.ofRows
private theorem box5674_15_gram90_left_eq : splitChild? row5674Orientation.signs box5674_15_gram90_run0 0 0 3 9 (-147209565876112) false = box5674_15_gram90_left := by decide +kernel

private def box5674_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_15_gram90_run0 0 0 3 9 (-147209565876112) true).map Grid.toRows)
private def box5674_15_gram90_right : Option (Grid 12) := box5674_15_gram90_rightRows.map Grid.ofRows
private theorem box5674_15_gram90_right_eq : splitChild? row5674Orientation.signs box5674_15_gram90_run0 0 0 3 9 (-147209565876112) true = box5674_15_gram90_right := by decide +kernel

private def box5674_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram90_left.bind (run row5674Orientation.signs 8 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396b073b243b062b932429140913261403142902190b430b796b3967693b29371936193709390739063b932439140919031))).map Grid.toRows)
private def box5674_15_gram91_run0 : Option (Grid 12) := box5674_15_gram91_run0Rows.map Grid.ofRows
private theorem box5674_15_gram91_run0_eq : (box5674_15_gram90_left.bind (run row5674Orientation.signs 8 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396b073b243b062b932429140913261403142902190b430b796b3967693b29371936193709390739063b932439140919031)) = box5674_15_gram91_run0 := by decide +kernel

private def box5674_15_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram91_run0.bind (run row5674Orientation.signs 8 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396b073b243b062b932429140913261403142902190b430b796b3967693b2937193))).map Grid.toRows)
private def box5674_15_gram91_run8 : Option (Grid 12) := box5674_15_gram91_run8Rows.map Grid.ofRows
private theorem box5674_15_gram91_run8_eq : (box5674_15_gram91_run0.bind (run row5674Orientation.signs 8 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396b073b243b062b932429140913261403142902190b430b796b3967693b2937193)) = box5674_15_gram91_run8 := by decide +kernel

private def box5674_15_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram91_run8.bind (run row5674Orientation.signs 8 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396b073b243b062b9324291409132614031))).map Grid.toRows)
private def box5674_15_gram91_run16 : Option (Grid 12) := box5674_15_gram91_run16Rows.map Grid.ofRows
private theorem box5674_15_gram91_run16_eq : (box5674_15_gram91_run8.bind (run row5674Orientation.signs 8 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396b073b243b062b9324291409132614031)) = box5674_15_gram91_run16 := by decide +kernel

private def box5674_15_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram91_run16.bind (run row5674Orientation.signs 8 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396))).map Grid.toRows)
private def box5674_15_gram91_run24 : Option (Grid 12) := box5674_15_gram91_run24Rows.map Grid.ofRows
private theorem box5674_15_gram91_run24_eq : (box5674_15_gram91_run16.bind (run row5674Orientation.signs 8 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396)) = box5674_15_gram91_run24 := by decide +kernel

private def box5674_15_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram91_run24.bind (run row5674Orientation.signs 8 0x749197417490974074b84097b487b796b78490747143))).map Grid.toRows)
private def box5674_15_gram91_run32 : Option (Grid 12) := box5674_15_gram91_run32Rows.map Grid.ofRows
private theorem box5674_15_gram91_run32_eq : (box5674_15_gram91_run24.bind (run row5674Orientation.signs 8 0x749197417490974074b84097b487b796b78490747143)) = box5674_15_gram91_run32 := by decide +kernel

private def box5674_15_gram91_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram91_run32.bind (run row5674Orientation.signs 3 0x749197417490))).map Grid.toRows)
private def box5674_15_gram91_run40 : Option (Grid 12) := box5674_15_gram91_run40Rows.map Grid.ofRows
private theorem box5674_15_gram91_run40_eq : (box5674_15_gram91_run32.bind (run row5674Orientation.signs 3 0x749197417490)) = box5674_15_gram91_run40 := by decide +kernel

private theorem box5674_15_gram91_run : box5674_15_gram90_left.bind (run row5674Orientation.signs 43 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396b073b243b062b932429140913261403142902190b430b796b3967693b29371936193709390739063b932439140919031) = box5674_15_gram91_run40 :=
  run_from_eq row5674Orientation.signs 8 35 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396b073b243b062b932429140913261403142902190b430b796b3967693b29371936193709390739063b932439140919031 box5674_15_gram91_run0_eq (run_from_eq row5674Orientation.signs 8 27 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396b073b243b062b932429140913261403142902190b430b796b3967693b2937193 box5674_15_gram91_run8_eq (run_from_eq row5674Orientation.signs 8 19 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396b073b243b062b9324291409132614031 box5674_15_gram91_run16_eq (run_from_eq row5674Orientation.signs 8 11 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396 box5674_15_gram91_run24_eq (run_from_eq row5674Orientation.signs 8 3 0x749197417490974074b84097b487b796b78490747143 box5674_15_gram91_run32_eq (box5674_15_gram91_run40_eq)))))

def box5674_15_gram91 : Tree 12 := .close 43 0x749197417490974074b84097b487b796b784907471437043b9327490b430321074b8b796b396b073b243b062b932429140913261403142902190b430b796b3967693b29371936193709390739063b932439140919031
private theorem box5674_15_gram91_checked : box5674_15_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box5674_15_gram91_run (by decide +kernel)

private def box5674_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram90_right.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932321074b8b7967490b4302130b073b062b9324091b796b39632967693b29370939063b932))).map Grid.toRows)
private def box5674_15_gram92_run0 : Option (Grid 12) := box5674_15_gram92_run0Rows.map Grid.ofRows
private theorem box5674_15_gram92_run0_eq : (box5674_15_gram90_right.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932321074b8b7967490b4302130b073b062b9324091b796b39632967693b29370939063b932)) = box5674_15_gram92_run0 := by decide +kernel

private def box5674_15_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram92_run0.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932321074b8b7967490b4302130b073b062b9324091))).map Grid.toRows)
private def box5674_15_gram92_run8 : Option (Grid 12) := box5674_15_gram92_run8Rows.map Grid.ofRows
private theorem box5674_15_gram92_run8_eq : (box5674_15_gram92_run0.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932321074b8b7967490b4302130b073b062b9324091)) = box5674_15_gram92_run8 := by decide +kernel

private def box5674_15_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram92_run8.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932321074b8))).map Grid.toRows)
private def box5674_15_gram92_run16 : Option (Grid 12) := box5674_15_gram92_run16Rows.map Grid.ofRows
private theorem box5674_15_gram92_run16_eq : (box5674_15_gram92_run8.bind (run row5674Orientation.signs 8 0x9074709340919041749074b84097b7969074b932321074b8)) = box5674_15_gram92_run16 := by decide +kernel

private def box5674_15_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram92_run16.bind (run row5674Orientation.signs 4 0x9074709340919041))).map Grid.toRows)
private def box5674_15_gram92_run24 : Option (Grid 12) := box5674_15_gram92_run24Rows.map Grid.ofRows
private theorem box5674_15_gram92_run24_eq : (box5674_15_gram92_run16.bind (run row5674Orientation.signs 4 0x9074709340919041)) = box5674_15_gram92_run24 := by decide +kernel

private theorem box5674_15_gram92_run : box5674_15_gram90_right.bind (run row5674Orientation.signs 28 0x9074709340919041749074b84097b7969074b932321074b8b7967490b4302130b073b062b9324091b796b39632967693b29370939063b932) = box5674_15_gram92_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0x9074709340919041749074b84097b7969074b932321074b8b7967490b4302130b073b062b9324091b796b39632967693b29370939063b932 box5674_15_gram92_run0_eq (run_from_eq row5674Orientation.signs 8 12 0x9074709340919041749074b84097b7969074b932321074b8b7967490b4302130b073b062b9324091 box5674_15_gram92_run8_eq (run_from_eq row5674Orientation.signs 8 4 0x9074709340919041749074b84097b7969074b932321074b8 box5674_15_gram92_run16_eq (box5674_15_gram92_run24_eq)))

def box5674_15_gram92 : Tree 12 := .close 28 0x9074709340919041749074b84097b7969074b932321074b8b7967490b4302130b073b062b9324091b796b39632967693b29370939063b932
private theorem box5674_15_gram92_checked : box5674_15_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram92_run (by decide +kernel)

def box5674_15_gram90 : Tree 12 := .split 1 0x4391 3 9 (-147209565876112) box5674_15_gram91 box5674_15_gram92
private theorem box5674_15_gram90_checked : box5674_15_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram88_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram90_run box5674_15_gram90_left_eq box5674_15_gram90_right_eq box5674_15_gram91_checked box5674_15_gram92_checked

def box5674_15_gram88 : Tree 12 := .split 2 0xb073b796 1 9 (49814668364048) box5674_15_gram89 box5674_15_gram90
private theorem box5674_15_gram88_checked : box5674_15_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram87_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram88_run box5674_15_gram88_left_eq box5674_15_gram88_right_eq box5674_15_gram89_checked box5674_15_gram90_checked

private def box5674_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram87_right.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b93243914031729021903210b276917690764391326172902190ba97a697a39761976097b7967196917690766093907371637691))).map Grid.toRows)
private def box5674_15_gram93_run0 : Option (Grid 12) := box5674_15_gram93_run0Rows.map Grid.ofRows
private theorem box5674_15_gram93_run0_eq : (box5674_15_gram87_right.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b93243914031729021903210b276917690764391326172902190ba97a697a39761976097b7967196917690766093907371637691)) = box5674_15_gram93_run0 := by decide +kernel

private def box5674_15_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram93_run0.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b93243914031729021903210b276917690764391326172902190ba97a697a39761976097))).map Grid.toRows)
private def box5674_15_gram93_run8 : Option (Grid 12) := box5674_15_gram93_run8Rows.map Grid.ofRows
private theorem box5674_15_gram93_run8_eq : (box5674_15_gram93_run0.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b93243914031729021903210b276917690764391326172902190ba97a697a39761976097)) = box5674_15_gram93_run8 := by decide +kernel

private def box5674_15_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram93_run8.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b93243914031729021903210b276917690764391))).map Grid.toRows)
private def box5674_15_gram93_run16 : Option (Grid 12) := box5674_15_gram93_run16Rows.map Grid.ofRows
private theorem box5674_15_gram93_run16_eq : (box5674_15_gram93_run8.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b93243914031729021903210b276917690764391)) = box5674_15_gram93_run16 := by decide +kernel

private def box5674_15_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram93_run16.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b9324391))).map Grid.toRows)
private def box5674_15_gram93_run24 : Option (Grid 12) := box5674_15_gram93_run24Rows.map Grid.ofRows
private theorem box5674_15_gram93_run24_eq : (box5674_15_gram93_run16.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b9324391)) = box5674_15_gram93_run24 := by decide +kernel

private def box5674_15_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram93_run24.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7))).map Grid.toRows)
private def box5674_15_gram93_run32 : Option (Grid 12) := box5674_15_gram93_run32Rows.map Grid.ofRows
private theorem box5674_15_gram93_run32_eq : (box5674_15_gram93_run24.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7)) = box5674_15_gram93_run32 := by decide +kernel

private def box5674_15_gram93_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram93_run32.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396))).map Grid.toRows)
private def box5674_15_gram93_run40 : Option (Grid 12) := box5674_15_gram93_run40Rows.map Grid.ofRows
private theorem box5674_15_gram93_run40_eq : (box5674_15_gram93_run32.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396)) = box5674_15_gram93_run40 := by decide +kernel

private def box5674_15_gram93_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram93_run40.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b932))).map Grid.toRows)
private def box5674_15_gram93_run48 : Option (Grid 12) := box5674_15_gram93_run48Rows.map Grid.ofRows
private theorem box5674_15_gram93_run48_eq : (box5674_15_gram93_run40.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b932)) = box5674_15_gram93_run48 := by decide +kernel

private def box5674_15_gram93_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram93_run48.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b430))).map Grid.toRows)
private def box5674_15_gram93_run56 : Option (Grid 12) := box5674_15_gram93_run56Rows.map Grid.ofRows
private theorem box5674_15_gram93_run56_eq : (box5674_15_gram93_run48.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b430)) = box5674_15_gram93_run56 := by decide +kernel

private def box5674_15_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram93_run56.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276))).map Grid.toRows)
private def box5674_15_gram93_run64 : Option (Grid 12) := box5674_15_gram93_run64Rows.map Grid.ofRows
private theorem box5674_15_gram93_run64_eq : (box5674_15_gram93_run56.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276)) = box5674_15_gram93_run64 := by decide +kernel

private def box5674_15_gram93_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram93_run64.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062))).map Grid.toRows)
private def box5674_15_gram93_run72 : Option (Grid 12) := box5674_15_gram93_run72Rows.map Grid.ofRows
private theorem box5674_15_gram93_run72_eq : (box5674_15_gram93_run64.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062)) = box5674_15_gram93_run72 := by decide +kernel

private def box5674_15_gram93_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram93_run72.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b430))).map Grid.toRows)
private def box5674_15_gram93_run80 : Option (Grid 12) := box5674_15_gram93_run80Rows.map Grid.ofRows
private theorem box5674_15_gram93_run80_eq : (box5674_15_gram93_run72.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b430)) = box5674_15_gram93_run80 := by decide +kernel

private def box5674_15_gram93_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram93_run80.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b784))).map Grid.toRows)
private def box5674_15_gram93_run88 : Option (Grid 12) := box5674_15_gram93_run88Rows.map Grid.ofRows
private theorem box5674_15_gram93_run88_eq : (box5674_15_gram93_run80.bind (run row5674Orientation.signs 8 0x974074b870b84097b487b087b79690767094b784)) = box5674_15_gram93_run88 := by decide +kernel

private def box5674_15_gram93_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram93_run88.bind (run row5674Orientation.signs 2 0x974074b8))).map Grid.toRows)
private def box5674_15_gram93_run96 : Option (Grid 12) := box5674_15_gram93_run96Rows.map Grid.ofRows
private theorem box5674_15_gram93_run96_eq : (box5674_15_gram93_run88.bind (run row5674Orientation.signs 2 0x974074b8)) = box5674_15_gram93_run96 := by decide +kernel

private theorem box5674_15_gram93_run : box5674_15_gram87_right.bind (run row5674Orientation.signs 98 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b93243914031729021903210b276917690764391326172902190ba97a697a39761976097b7967196917690766093907371637691) = box5674_15_gram93_run96 :=
  run_from_eq row5674Orientation.signs 8 90 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b93243914031729021903210b276917690764391326172902190ba97a697a39761976097b7967196917690766093907371637691 box5674_15_gram93_run0_eq (run_from_eq row5674Orientation.signs 8 82 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b93243914031729021903210b276917690764391326172902190ba97a697a39761976097 box5674_15_gram93_run8_eq (run_from_eq row5674Orientation.signs 8 74 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b93243914031729021903210b276917690764391 box5674_15_gram93_run16_eq (run_from_eq row5674Orientation.signs 8 66 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b9324391 box5674_15_gram93_run24_eq (run_from_eq row5674Orientation.signs 8 58 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7 box5674_15_gram93_run32_eq (run_from_eq row5674Orientation.signs 8 50 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396 box5674_15_gram93_run40_eq (run_from_eq row5674Orientation.signs 8 42 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b932 box5674_15_gram93_run48_eq (run_from_eq row5674Orientation.signs 8 34 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b430 box5674_15_gram93_run56_eq (run_from_eq row5674Orientation.signs 8 26 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276 box5674_15_gram93_run64_eq (run_from_eq row5674Orientation.signs 8 18 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062 box5674_15_gram93_run72_eq (run_from_eq row5674Orientation.signs 8 10 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b430 box5674_15_gram93_run80_eq (run_from_eq row5674Orientation.signs 8 2 0x974074b870b84097b487b087b79690767094b784 box5674_15_gram93_run88_eq (box5674_15_gram93_run96_eq))))))))))))

def box5674_15_gram93 : Tree 12 := .close 98 0x974074b870b84097b487b087b79690767094b78490748074b9646043804140317490b4306430431074b864974097b796b396b062b932b0314031b430431074b84097b276b18481746473b43074b840974031b43074b8b0a74097b796b396b162b062b93243913261b43074b8b0a76197b796b396b2769176b062b9324031b4303210b0a7b796b3967196b276a063b062b93243914031729021903210b276917690764391326172902190ba97a697a39761976097b7967196917690766093907371637691
private theorem box5674_15_gram93_checked : box5674_15_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram87_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram93_run (by decide +kernel)

def box5674_15_gram87 : Tree 12 := .split 7 0xb062b932321021907693b2939063 7 9 (-52354182665582) box5674_15_gram88 box5674_15_gram93
private theorem box5674_15_gram87_checked : box5674_15_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram87_run box5674_15_gram87_left_eq box5674_15_gram87_right_eq box5674_15_gram88_checked box5674_15_gram93_checked

def box5674_15_gram85 : Tree 12 := .split 0 0x0 3 9 (-163975943998938) box5674_15_gram86 box5674_15_gram87
private theorem box5674_15_gram85_checked : box5674_15_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram84_left = true :=
  Tree.checkToFrom_split_eq box5674_15_gram85_run box5674_15_gram85_left_eq box5674_15_gram85_right_eq box5674_15_gram86_checked box5674_15_gram87_checked

private def box5674_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_15_gram84_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_15_gram94_run0 : Option (Grid 12) := box5674_15_gram94_run0Rows.map Grid.ofRows
private theorem box5674_15_gram94_run0_eq : (box5674_15_gram84_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_15_gram94_run0 := by decide +kernel

private theorem box5674_15_gram94_run : box5674_15_gram84_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_15_gram94_run0 :=
  box5674_15_gram94_run0_eq

def box5674_15_gram94 : Tree 12 := .close 1 0x9031
private theorem box5674_15_gram94_checked : box5674_15_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box5674_15_gram94_run (by decide +kernel)

def box5674_15_gram84 : Tree 12 := .split 3 0x937676939073 1 9 (69752964774495) box5674_15_gram85 box5674_15_gram94
theorem box5674_15_gram84_checked : box5674_15_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box5674_15_gram84_run box5674_15_gram84_left_eq box5674_15_gram84_right_eq box5674_15_gram85_checked box5674_15_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
