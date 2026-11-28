module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

/-! # Gram checks for row 5674 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_14_gram6_run : box5674_14_gram5_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram5_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram5_left

private def box5674_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram5_left 0 0 3 9 (-169736188707576) false).map Grid.toRows)
private def box5674_14_gram6_left : Option (Grid 12) := box5674_14_gram6_leftRows.map Grid.ofRows
private theorem box5674_14_gram6_left_eq : splitChild? row5674Orientation.signs box5674_14_gram5_left 0 0 3 9 (-169736188707576) false = box5674_14_gram6_left := by decide +kernel

private def box5674_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram5_left 0 0 3 9 (-169736188707576) true).map Grid.toRows)
private def box5674_14_gram6_right : Option (Grid 12) := box5674_14_gram6_rightRows.map Grid.ofRows
private theorem box5674_14_gram6_right_eq : splitChild? row5674Orientation.signs box5674_14_gram5_left 0 0 3 9 (-169736188707576) true = box5674_14_gram6_right := by decide +kernel

private def box5674_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram6_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram7_run0 : Option (Grid 12) := box5674_14_gram7_run0Rows.map Grid.ofRows
private theorem box5674_14_gram7_run0_eq : (box5674_14_gram6_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram7_run0 := by decide +kernel

private theorem box5674_14_gram7_run : box5674_14_gram6_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram7_run0 :=
  box5674_14_gram7_run0_eq

def box5674_14_gram7 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram7_checked : box5674_14_gram7.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram7_run (by decide +kernel)

private def box5674_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram6_right.bind (run row5674Orientation.signs 4 0xb396b2939063b932))).map Grid.toRows)
private def box5674_14_gram8_run0 : Option (Grid 12) := box5674_14_gram8_run0Rows.map Grid.ofRows
private theorem box5674_14_gram8_run0_eq : (box5674_14_gram6_right.bind (run row5674Orientation.signs 4 0xb396b2939063b932)) = box5674_14_gram8_run0 := by decide +kernel

private theorem box5674_14_gram8_run : box5674_14_gram6_right.bind (run row5674Orientation.signs 4 0xb396b2939063b932) = box5674_14_gram8_run0 :=
  box5674_14_gram8_run0_eq

private def box5674_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram8_run0 0 0 7 9 (-141622774436083) false).map Grid.toRows)
private def box5674_14_gram8_left : Option (Grid 12) := box5674_14_gram8_leftRows.map Grid.ofRows
private theorem box5674_14_gram8_left_eq : splitChild? row5674Orientation.signs box5674_14_gram8_run0 0 0 7 9 (-141622774436083) false = box5674_14_gram8_left := by decide +kernel

private def box5674_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram8_run0 0 0 7 9 (-141622774436083) true).map Grid.toRows)
private def box5674_14_gram8_right : Option (Grid 12) := box5674_14_gram8_rightRows.map Grid.ofRows
private theorem box5674_14_gram8_right_eq : splitChild? row5674Orientation.signs box5674_14_gram8_run0 0 0 7 9 (-141622774436083) true = box5674_14_gram8_right := by decide +kernel

private def box5674_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram8_left.bind (run row5674Orientation.signs 4 0xa06398a7a697a397))).map Grid.toRows)
private def box5674_14_gram9_run0 : Option (Grid 12) := box5674_14_gram9_run0Rows.map Grid.ofRows
private theorem box5674_14_gram9_run0_eq : (box5674_14_gram8_left.bind (run row5674Orientation.signs 4 0xa06398a7a697a397)) = box5674_14_gram9_run0 := by decide +kernel

private theorem box5674_14_gram9_run : box5674_14_gram8_left.bind (run row5674Orientation.signs 4 0xa06398a7a697a397) = box5674_14_gram9_run0 :=
  box5674_14_gram9_run0_eq

private def box5674_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram9_run0 0 0 1 9 (48900859468590) false).map Grid.toRows)
private def box5674_14_gram9_left : Option (Grid 12) := box5674_14_gram9_leftRows.map Grid.ofRows
private theorem box5674_14_gram9_left_eq : splitChild? row5674Orientation.signs box5674_14_gram9_run0 0 0 1 9 (48900859468590) false = box5674_14_gram9_left := by decide +kernel

private def box5674_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram9_run0 0 0 1 9 (48900859468590) true).map Grid.toRows)
private def box5674_14_gram9_right : Option (Grid 12) := box5674_14_gram9_rightRows.map Grid.ofRows
private theorem box5674_14_gram9_right_eq : splitChild? row5674Orientation.signs box5674_14_gram9_run0 0 0 1 9 (48900859468590) true = box5674_14_gram9_right := by decide +kernel

private def box5674_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram9_left.bind (run row5674Orientation.signs 8 0x8091987081948091987081948091987080918194987080918031819498708091804180314031819443914091))).map Grid.toRows)
private def box5674_14_gram10_run0 : Option (Grid 12) := box5674_14_gram10_run0Rows.map Grid.ofRows
private theorem box5674_14_gram10_run0_eq : (box5674_14_gram9_left.bind (run row5674Orientation.signs 8 0x8091987081948091987081948091987080918194987080918031819498708091804180314031819443914091)) = box5674_14_gram10_run0 := by decide +kernel

private def box5674_14_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram10_run0.bind (run row5674Orientation.signs 8 0x80919870819480919870819480919870809181949870809180318194))).map Grid.toRows)
private def box5674_14_gram10_run8 : Option (Grid 12) := box5674_14_gram10_run8Rows.map Grid.ofRows
private theorem box5674_14_gram10_run8_eq : (box5674_14_gram10_run0.bind (run row5674Orientation.signs 8 0x80919870819480919870819480919870809181949870809180318194)) = box5674_14_gram10_run8 := by decide +kernel

private def box5674_14_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram10_run8.bind (run row5674Orientation.signs 6 0x809198708194809198708194))).map Grid.toRows)
private def box5674_14_gram10_run16 : Option (Grid 12) := box5674_14_gram10_run16Rows.map Grid.ofRows
private theorem box5674_14_gram10_run16_eq : (box5674_14_gram10_run8.bind (run row5674Orientation.signs 6 0x809198708194809198708194)) = box5674_14_gram10_run16 := by decide +kernel

private theorem box5674_14_gram10_run : box5674_14_gram9_left.bind (run row5674Orientation.signs 22 0x8091987081948091987081948091987080918194987080918031819498708091804180314031819443914091) = box5674_14_gram10_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x8091987081948091987081948091987080918194987080918031819498708091804180314031819443914091 box5674_14_gram10_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x80919870819480919870819480919870809181949870809180318194 box5674_14_gram10_run8_eq (box5674_14_gram10_run16_eq))

private def box5674_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram10_run16 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5674_14_gram10_left : Option (Grid 12) := box5674_14_gram10_leftRows.map Grid.ofRows
private theorem box5674_14_gram10_left_eq : splitChild? row5674Orientation.signs box5674_14_gram10_run16 0 0 3 9 (-149939572190111) false = box5674_14_gram10_left := by decide +kernel

private def box5674_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram10_run16 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5674_14_gram10_right : Option (Grid 12) := box5674_14_gram10_rightRows.map Grid.ofRows
private theorem box5674_14_gram10_right_eq : splitChild? row5674Orientation.signs box5674_14_gram10_run16 0 0 3 9 (-149939572190111) true = box5674_14_gram10_right := by decide +kernel

private def box5674_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram10_left.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261326121903210b396a295b263b9324091926132614031219095b8a697a397a097b3967693b2939063b932439190319870))).map Grid.toRows)
private def box5674_14_gram11_run0 : Option (Grid 12) := box5674_14_gram11_run0Rows.map Grid.ofRows
private theorem box5674_14_gram11_run0_eq : (box5674_14_gram10_left.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261326121903210b396a295b263b9324091926132614031219095b8a697a397a097b3967693b2939063b932439190319870)) = box5674_14_gram11_run0 := by decide +kernel

private def box5674_14_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram11_run0.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261326121903210b396a295b263b9324091926132614031219095b8a697a397a097))).map Grid.toRows)
private def box5674_14_gram11_run8 : Option (Grid 12) := box5674_14_gram11_run8Rows.map Grid.ofRows
private theorem box5674_14_gram11_run8_eq : (box5674_14_gram11_run0.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261326121903210b396a295b263b9324091926132614031219095b8a697a397a097)) = box5674_14_gram11_run8 := by decide +kernel

private def box5674_14_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram11_run8.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261326121903210b396a295b263b9324091))).map Grid.toRows)
private def box5674_14_gram11_run16 : Option (Grid 12) := box5674_14_gram11_run16Rows.map Grid.ofRows
private theorem box5674_14_gram11_run16_eq : (box5674_14_gram11_run8.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261326121903210b396a295b263b9324091)) = box5674_14_gram11_run16 := by decide +kernel

private def box5674_14_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram11_run16.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261))).map Grid.toRows)
private def box5674_14_gram11_run24 : Option (Grid 12) := box5674_14_gram11_run24Rows.map Grid.ofRows
private theorem box5674_14_gram11_run24_eq : (box5674_14_gram11_run16.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261)) = box5674_14_gram11_run24 := by decide +kernel

private def box5674_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram11_run24.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210))).map Grid.toRows)
private def box5674_14_gram11_run32 : Option (Grid 12) := box5674_14_gram11_run32Rows.map Grid.ofRows
private theorem box5674_14_gram11_run32_eq : (box5674_14_gram11_run24.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210)) = box5674_14_gram11_run32 := by decide +kernel

private def box5674_14_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram11_run32.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430))).map Grid.toRows)
private def box5674_14_gram11_run40 : Option (Grid 12) := box5674_14_gram11_run40Rows.map Grid.ofRows
private theorem box5674_14_gram11_run40_eq : (box5674_14_gram11_run32.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430)) = box5674_14_gram11_run40 := by decide +kernel

private def box5674_14_gram11_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram11_run40.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932))).map Grid.toRows)
private def box5674_14_gram11_run48 : Option (Grid 12) := box5674_14_gram11_run48Rows.map Grid.ofRows
private theorem box5674_14_gram11_run48_eq : (box5674_14_gram11_run40.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932)) = box5674_14_gram11_run48 := by decide +kernel

private def box5674_14_gram11_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram11_run48.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062))).map Grid.toRows)
private def box5674_14_gram11_run56 : Option (Grid 12) := box5674_14_gram11_run56Rows.map Grid.ofRows
private theorem box5674_14_gram11_run56_eq : (box5674_14_gram11_run48.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b062)) = box5674_14_gram11_run56 := by decide +kernel

private def box5674_14_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram11_run56.bind (run row5674Orientation.signs 4 0x30b1b031b396b184))).map Grid.toRows)
private def box5674_14_gram11_run64 : Option (Grid 12) := box5674_14_gram11_run64Rows.map Grid.ofRows
private theorem box5674_14_gram11_run64_eq : (box5674_14_gram11_run56.bind (run row5674Orientation.signs 4 0x30b1b031b396b184)) = box5674_14_gram11_run64 := by decide +kernel

private theorem box5674_14_gram11_run : box5674_14_gram10_left.bind (run row5674Orientation.signs 68 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261326121903210b396a295b263b9324091926132614031219095b8a697a397a097b3967693b2939063b932439190319870) = box5674_14_gram11_run64 :=
  run_from_eq row5674Orientation.signs 8 60 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261326121903210b396a295b263b9324091926132614031219095b8a697a397a097b3967693b2939063b932439190319870 box5674_14_gram11_run0_eq (run_from_eq row5674Orientation.signs 8 52 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261326121903210b396a295b263b9324091926132614031219095b8a697a397a097 box5674_14_gram11_run8_eq (run_from_eq row5674Orientation.signs 8 44 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261326121903210b396a295b263b9324091 box5674_14_gram11_run16_eq (run_from_eq row5674Orientation.signs 8 36 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261 box5674_14_gram11_run24_eq (run_from_eq row5674Orientation.signs 8 28 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210 box5674_14_gram11_run32_eq (run_from_eq row5674Orientation.signs 8 20 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430 box5674_14_gram11_run40_eq (run_from_eq row5674Orientation.signs 8 12 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932 box5674_14_gram11_run48_eq (run_from_eq row5674Orientation.signs 8 4 0x30b1b031b396b184b062b291b961b921b430b130b184b062 box5674_14_gram11_run56_eq (box5674_14_gram11_run64_eq))))))))

def box5674_14_gram11 : Tree 12 := .close 68 0x30b1b031b396b184b062b291b961b921b430b130b184b062b291b031b430b396b184b162b062b932b291b430b396b184b062b932b291b430b0a6b396b184b062b9326032b4303210b0a6b2a3ba93b263b062b93260329261326121903210b396a295b263b9324091926132614031219095b8a697a397a097b3967693b2939063b932439190319870
private theorem box5674_14_gram11_checked : box5674_14_gram11.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram11_run (by decide +kernel)

private def box5674_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram10_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3ba93b932926121303210b3963296a295a2b3b2a3ba93b93240919261213095b8a397b3963296a295b293a2939063b932))).map Grid.toRows)
private def box5674_14_gram12_run0 : Option (Grid 12) := box5674_14_gram12_run0Rows.map Grid.ofRows
private theorem box5674_14_gram12_run0_eq : (box5674_14_gram10_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3ba93b932926121303210b3963296a295a2b3b2a3ba93b93240919261213095b8a397b3963296a295b293a2939063b932)) = box5674_14_gram12_run0 := by decide +kernel

private def box5674_14_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram12_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3ba93b932926121303210b3963296a295a2b3b2a3ba93b93240919261213095b8))).map Grid.toRows)
private def box5674_14_gram12_run8 : Option (Grid 12) := box5674_14_gram12_run8Rows.map Grid.ofRows
private theorem box5674_14_gram12_run8_eq : (box5674_14_gram12_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3ba93b932926121303210b3963296a295a2b3b2a3ba93b93240919261213095b8)) = box5674_14_gram12_run8 := by decide +kernel

private def box5674_14_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram12_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3ba93b932926121303210b3963296a295))).map Grid.toRows)
private def box5674_14_gram12_run16 : Option (Grid 12) := box5674_14_gram12_run16Rows.map Grid.ofRows
private theorem box5674_14_gram12_run16_eq : (box5674_14_gram12_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3ba93b932926121303210b3963296a295)) = box5674_14_gram12_run16 := by decide +kernel

private def box5674_14_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram12_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3))).map Grid.toRows)
private def box5674_14_gram12_run24 : Option (Grid 12) := box5674_14_gram12_run24Rows.map Grid.ofRows
private theorem box5674_14_gram12_run24_eq : (box5674_14_gram12_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3)) = box5674_14_gram12_run24 := by decide +kernel

private def box5674_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram12_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b932))).map Grid.toRows)
private def box5674_14_gram12_run32 : Option (Grid 12) := box5674_14_gram12_run32Rows.map Grid.ofRows
private theorem box5674_14_gram12_run32_eq : (box5674_14_gram12_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b932)) = box5674_14_gram12_run32 := by decide +kernel

private def box5674_14_gram12_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram12_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295))).map Grid.toRows)
private def box5674_14_gram12_run40 : Option (Grid 12) := box5674_14_gram12_run40Rows.map Grid.ofRows
private theorem box5674_14_gram12_run40_eq : (box5674_14_gram12_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295)) = box5674_14_gram12_run40 := by decide +kernel

private def box5674_14_gram12_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram12_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062))).map Grid.toRows)
private def box5674_14_gram12_run48 : Option (Grid 12) := box5674_14_gram12_run48Rows.map Grid.ofRows
private theorem box5674_14_gram12_run48_eq : (box5674_14_gram12_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062)) = box5674_14_gram12_run48 := by decide +kernel

private def box5674_14_gram12_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram12_run48.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295))).map Grid.toRows)
private def box5674_14_gram12_run56 : Option (Grid 12) := box5674_14_gram12_run56Rows.map Grid.ofRows
private theorem box5674_14_gram12_run56_eq : (box5674_14_gram12_run48.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295)) = box5674_14_gram12_run56 := by decide +kernel

private def box5674_14_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram12_run56.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32))).map Grid.toRows)
private def box5674_14_gram12_run64 : Option (Grid 12) := box5674_14_gram12_run64Rows.map Grid.ofRows
private theorem box5674_14_gram12_run64_eq : (box5674_14_gram12_run56.bind (run row5674Orientation.signs 8 0x72a5a295a2b395a375937293a3b253b2b3a2ba32)) = box5674_14_gram12_run64 := by decide +kernel

private def box5674_14_gram12_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram12_run64.bind (run row5674Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5674_14_gram12_run72 : Option (Grid 12) := box5674_14_gram12_run72Rows.map Grid.ofRows
private theorem box5674_14_gram12_run72_eq : (box5674_14_gram12_run64.bind (run row5674Orientation.signs 2 0x72a5a295)) = box5674_14_gram12_run72 := by decide +kernel

private theorem box5674_14_gram12_run : box5674_14_gram10_right.bind (run row5674Orientation.signs 74 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3ba93b932926121303210b3963296a295a2b3b2a3ba93b93240919261213095b8a397b3963296a295b293a2939063b932) = box5674_14_gram12_run72 :=
  run_from_eq row5674Orientation.signs 8 66 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3ba93b932926121303210b3963296a295a2b3b2a3ba93b93240919261213095b8a397b3963296a295b293a2939063b932 box5674_14_gram12_run0_eq (run_from_eq row5674Orientation.signs 8 58 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3ba93b932926121303210b3963296a295a2b3b2a3ba93b93240919261213095b8 box5674_14_gram12_run8_eq (run_from_eq row5674Orientation.signs 8 50 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3ba93b932926121303210b3963296a295 box5674_14_gram12_run16_eq (run_from_eq row5674Orientation.signs 8 42 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3 box5674_14_gram12_run24_eq (run_from_eq row5674Orientation.signs 8 34 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b932 box5674_14_gram12_run32_eq (run_from_eq row5674Orientation.signs 8 26 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295 box5674_14_gram12_run40_eq (run_from_eq row5674Orientation.signs 8 18 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062 box5674_14_gram12_run48_eq (run_from_eq row5674Orientation.signs 8 10 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295 box5674_14_gram12_run56_eq (run_from_eq row5674Orientation.signs 8 2 0x72a5a295a2b395a375937293a3b253b2b3a2ba32 box5674_14_gram12_run64_eq (box5674_14_gram12_run72_eq)))))))))

def box5674_14_gram12 : Tree 12 := .close 74 0x72a5a295a2b395a375937293a3b253b2b3a2ba32b26121305320321053a9329692a5a295b184a2b3b2a3ba9395a2b3a2b1625062b9326032b43021303210b3963296a295a2b3b9a3b2a3ba9395a26592b062b9326032926121303210b3963296a2b3b2a3ba93b932926121303210b3963296a295a2b3b2a3ba93b93240919261213095b8a397b3963296a295b293a2939063b932
private theorem box5674_14_gram12_checked : box5674_14_gram12.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram12_run (by decide +kernel)

def box5674_14_gram10 : Tree 12 := .split 22 0x8091987081948091987081948091987080918194987080918031819498708091804180314031819443914091 3 9 (-149939572190111) box5674_14_gram11 box5674_14_gram12
private theorem box5674_14_gram10_checked : box5674_14_gram10.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram10_run box5674_14_gram10_left_eq box5674_14_gram10_right_eq box5674_14_gram11_checked box5674_14_gram12_checked

private def box5674_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram9_right.bind (run row5674Orientation.signs 4 0xa295804140314391))).map Grid.toRows)
private def box5674_14_gram13_run0 : Option (Grid 12) := box5674_14_gram13_run0Rows.map Grid.ofRows
private theorem box5674_14_gram13_run0_eq : (box5674_14_gram9_right.bind (run row5674Orientation.signs 4 0xa295804140314391)) = box5674_14_gram13_run0 := by decide +kernel

private theorem box5674_14_gram13_run : box5674_14_gram9_right.bind (run row5674Orientation.signs 4 0xa295804140314391) = box5674_14_gram13_run0 :=
  box5674_14_gram13_run0_eq

private def box5674_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram13_run0 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5674_14_gram13_left : Option (Grid 12) := box5674_14_gram13_leftRows.map Grid.ofRows
private theorem box5674_14_gram13_left_eq : splitChild? row5674Orientation.signs box5674_14_gram13_run0 0 0 3 9 (-149939572190111) false = box5674_14_gram13_left := by decide +kernel

private def box5674_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram13_run0 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5674_14_gram13_right : Option (Grid 12) := box5674_14_gram13_rightRows.map Grid.ofRows
private theorem box5674_14_gram13_right_eq : splitChild? row5674Orientation.signs box5674_14_gram13_run0 0 0 3 9 (-149939572190111) true = box5674_14_gram13_right := by decide +kernel

private def box5674_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram13_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram14_run0 : Option (Grid 12) := box5674_14_gram14_run0Rows.map Grid.ofRows
private theorem box5674_14_gram14_run0_eq : (box5674_14_gram13_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram14_run0 := by decide +kernel

private theorem box5674_14_gram14_run : box5674_14_gram13_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram14_run0 :=
  box5674_14_gram14_run0_eq

def box5674_14_gram14 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram14_checked : box5674_14_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram14_run (by decide +kernel)

private def box5674_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram13_right.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba93b932213095b8a3978097b3963296b2939063b932))).map Grid.toRows)
private def box5674_14_gram15_run0 : Option (Grid 12) := box5674_14_gram15_run0Rows.map Grid.ofRows
private theorem box5674_14_gram15_run0_eq : (box5674_14_gram13_right.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba93b932213095b8a3978097b3963296b2939063b932)) = box5674_14_gram15_run0 := by decide +kernel

private def box5674_14_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram15_run0.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba93b9322130))).map Grid.toRows)
private def box5674_14_gram15_run8 : Option (Grid 12) := box5674_14_gram15_run8Rows.map Grid.ofRows
private theorem box5674_14_gram15_run8_eq : (box5674_14_gram15_run0.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba93b9322130)) = box5674_14_gram15_run8 := by decide +kernel

private def box5674_14_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram15_run8.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba9395a2b9322130))).map Grid.toRows)
private def box5674_14_gram15_run16 : Option (Grid 12) := box5674_14_gram15_run16Rows.map Grid.ofRows
private theorem box5674_14_gram15_run16_eq : (box5674_14_gram15_run8.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba9395a2b9322130)) = box5674_14_gram15_run16 := by decide +kernel

private def box5674_14_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram15_run16.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210))).map Grid.toRows)
private def box5674_14_gram15_run24 : Option (Grid 12) := box5674_14_gram15_run24Rows.map Grid.ofRows
private theorem box5674_14_gram15_run24_eq : (box5674_14_gram15_run16.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210)) = box5674_14_gram15_run24 := by decide +kernel

private def box5674_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram15_run24.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3))).map Grid.toRows)
private def box5674_14_gram15_run32 : Option (Grid 12) := box5674_14_gram15_run32Rows.map Grid.ofRows
private theorem box5674_14_gram15_run32_eq : (box5674_14_gram15_run24.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3)) = box5674_14_gram15_run32 := by decide +kernel

private def box5674_14_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram15_run32.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3))).map Grid.toRows)
private def box5674_14_gram15_run40 : Option (Grid 12) := box5674_14_gram15_run40Rows.map Grid.ofRows
private theorem box5674_14_gram15_run40_eq : (box5674_14_gram15_run32.bind (run row5674Orientation.signs 8 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3)) = box5674_14_gram15_run40 := by decide +kernel

private def box5674_14_gram15_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram15_run40.bind (run row5674Orientation.signs 7 0x321032ba21b6b2a5b184a2b3b2a3))).map Grid.toRows)
private def box5674_14_gram15_run48 : Option (Grid 12) := box5674_14_gram15_run48Rows.map Grid.ofRows
private theorem box5674_14_gram15_run48_eq : (box5674_14_gram15_run40.bind (run row5674Orientation.signs 7 0x321032ba21b6b2a5b184a2b3b2a3)) = box5674_14_gram15_run48 := by decide +kernel

private theorem box5674_14_gram15_run : box5674_14_gram13_right.bind (run row5674Orientation.signs 55 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba93b932213095b8a3978097b3963296b2939063b932) = box5674_14_gram15_run48 :=
  run_from_eq row5674Orientation.signs 8 47 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba93b932213095b8a3978097b3963296b2939063b932 box5674_14_gram15_run0_eq (run_from_eq row5674Orientation.signs 8 39 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba93b9322130 box5674_14_gram15_run8_eq (run_from_eq row5674Orientation.signs 8 31 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba9395a2b9322130 box5674_14_gram15_run16_eq (run_from_eq row5674Orientation.signs 8 23 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210 box5674_14_gram15_run24_eq (run_from_eq row5674Orientation.signs 8 15 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3 box5674_14_gram15_run32_eq (run_from_eq row5674Orientation.signs 8 7 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3 box5674_14_gram15_run40_eq (box5674_14_gram15_run48_eq))))))

def box5674_14_gram15 : Tree 12 := .close 55 0x321032ba21b6b2a5b184a2b3b2a3b3a2ba32b4303210a2958194a2b3b2a3ba9395a2b3a2b062b9329870a295a2b3b2a3ba93906395a2b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba93b932213095b8a3978097b3963296b2939063b932
private theorem box5674_14_gram15_checked : box5674_14_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram15_run (by decide +kernel)

def box5674_14_gram13 : Tree 12 := .split 4 0xa295804140314391 3 9 (-149939572190111) box5674_14_gram14 box5674_14_gram15
private theorem box5674_14_gram13_checked : box5674_14_gram13.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram13_run box5674_14_gram13_left_eq box5674_14_gram13_right_eq box5674_14_gram14_checked box5674_14_gram15_checked

def box5674_14_gram9 : Tree 12 := .split 4 0xa06398a7a697a397 1 9 (48900859468590) box5674_14_gram10 box5674_14_gram13
private theorem box5674_14_gram9_checked : box5674_14_gram9.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram9_run box5674_14_gram9_left_eq box5674_14_gram9_right_eq box5674_14_gram10_checked box5674_14_gram13_checked

private def box5674_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram8_right.bind (run row5674Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5674_14_gram16_run0 : Option (Grid 12) := box5674_14_gram16_run0Rows.map Grid.ofRows
private theorem box5674_14_gram16_run0_eq : (box5674_14_gram8_right.bind (run row5674Orientation.signs 4 0xa063a697a3977693)) = box5674_14_gram16_run0 := by decide +kernel

private theorem box5674_14_gram16_run : box5674_14_gram8_right.bind (run row5674Orientation.signs 4 0xa063a697a3977693) = box5674_14_gram16_run0 :=
  box5674_14_gram16_run0_eq

private def box5674_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram16_run0 0 0 1 9 (48900859468590) false).map Grid.toRows)
private def box5674_14_gram16_left : Option (Grid 12) := box5674_14_gram16_leftRows.map Grid.ofRows
private theorem box5674_14_gram16_left_eq : splitChild? row5674Orientation.signs box5674_14_gram16_run0 0 0 1 9 (48900859468590) false = box5674_14_gram16_left := by decide +kernel

private def box5674_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram16_run0 0 0 1 9 (48900859468590) true).map Grid.toRows)
private def box5674_14_gram16_right : Option (Grid 12) := box5674_14_gram16_rightRows.map Grid.ofRows
private theorem box5674_14_gram16_right_eq : splitChild? row5674Orientation.signs box5674_14_gram16_run0 0 0 1 9 (48900859468590) true = box5674_14_gram16_right := by decide +kernel

private def box5674_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram16_left.bind (run row5674Orientation.signs 6 0x804140318194804343914091))).map Grid.toRows)
private def box5674_14_gram17_run0 : Option (Grid 12) := box5674_14_gram17_run0Rows.map Grid.ofRows
private theorem box5674_14_gram17_run0_eq : (box5674_14_gram16_left.bind (run row5674Orientation.signs 6 0x804140318194804343914091)) = box5674_14_gram17_run0 := by decide +kernel

private theorem box5674_14_gram17_run : box5674_14_gram16_left.bind (run row5674Orientation.signs 6 0x804140318194804343914091) = box5674_14_gram17_run0 :=
  box5674_14_gram17_run0_eq

private def box5674_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram17_run0 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5674_14_gram17_left : Option (Grid 12) := box5674_14_gram17_leftRows.map Grid.ofRows
private theorem box5674_14_gram17_left_eq : splitChild? row5674Orientation.signs box5674_14_gram17_run0 0 0 3 9 (-149939572190111) false = box5674_14_gram17_left := by decide +kernel

private def box5674_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram17_run0 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5674_14_gram17_right : Option (Grid 12) := box5674_14_gram17_rightRows.map Grid.ofRows
private theorem box5674_14_gram17_right_eq : splitChild? row5674Orientation.signs box5674_14_gram17_run0 0 0 3 9 (-149939572190111) true = box5674_14_gram17_right := by decide +kernel

private def box5674_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram17_left.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6b3968194b263b062b93260323210b3964091926132618041403121909870a697a0977693b29390638043b93243919031))).map Grid.toRows)
private def box5674_14_gram18_run0 : Option (Grid 12) := box5674_14_gram18_run0Rows.map Grid.ofRows
private theorem box5674_14_gram18_run0_eq : (box5674_14_gram17_left.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6b3968194b263b062b93260323210b3964091926132618041403121909870a697a0977693b29390638043b93243919031)) = box5674_14_gram18_run0 := by decide +kernel

private def box5674_14_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram18_run0.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6b3968194b263b062b93260323210b3964091926132618041403121909870a697))).map Grid.toRows)
private def box5674_14_gram18_run8 : Option (Grid 12) := box5674_14_gram18_run8Rows.map Grid.ofRows
private theorem box5674_14_gram18_run8_eq : (box5674_14_gram18_run0.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6b3968194b263b062b93260323210b3964091926132618041403121909870a697)) = box5674_14_gram18_run8 := by decide +kernel

private def box5674_14_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram18_run8.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6b3968194b263b062b93260323210b396))).map Grid.toRows)
private def box5674_14_gram18_run16 : Option (Grid 12) := box5674_14_gram18_run16Rows.map Grid.ofRows
private theorem box5674_14_gram18_run16_eq : (box5674_14_gram18_run8.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6b3968194b263b062b93260323210b396)) = box5674_14_gram18_run16 := by decide +kernel

private def box5674_14_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram18_run16.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6))).map Grid.toRows)
private def box5674_14_gram18_run24 : Option (Grid 12) := box5674_14_gram18_run24Rows.map Grid.ofRows
private theorem box5674_14_gram18_run24_eq : (box5674_14_gram18_run16.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6)) = box5674_14_gram18_run24 := by decide +kernel

private def box5674_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram18_run24.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194))).map Grid.toRows)
private def box5674_14_gram18_run32 : Option (Grid 12) := box5674_14_gram18_run32Rows.map Grid.ofRows
private theorem box5674_14_gram18_run32_eq : (box5674_14_gram18_run24.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194)) = box5674_14_gram18_run32 := by decide +kernel

private def box5674_14_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram18_run32.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430))).map Grid.toRows)
private def box5674_14_gram18_run40 : Option (Grid 12) := box5674_14_gram18_run40Rows.map Grid.ofRows
private theorem box5674_14_gram18_run40_eq : (box5674_14_gram18_run32.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430)) = box5674_14_gram18_run40 := by decide +kernel

private def box5674_14_gram18_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram18_run40.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190))).map Grid.toRows)
private def box5674_14_gram18_run48 : Option (Grid 12) := box5674_14_gram18_run48Rows.map Grid.ofRows
private theorem box5674_14_gram18_run48_eq : (box5674_14_gram18_run40.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190)) = box5674_14_gram18_run48 := by decide +kernel

private def box5674_14_gram18_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram18_run48.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031))).map Grid.toRows)
private def box5674_14_gram18_run56 : Option (Grid 12) := box5674_14_gram18_run56Rows.map Grid.ofRows
private theorem box5674_14_gram18_run56_eq : (box5674_14_gram18_run48.bind (run row5674Orientation.signs 8 0x30b1b031b396b184b062b291b961b921b430b130b184b031)) = box5674_14_gram18_run56 := by decide +kernel

private def box5674_14_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram18_run56.bind (run row5674Orientation.signs 4 0x30b1b031b396b184))).map Grid.toRows)
private def box5674_14_gram18_run64 : Option (Grid 12) := box5674_14_gram18_run64Rows.map Grid.ofRows
private theorem box5674_14_gram18_run64_eq : (box5674_14_gram18_run56.bind (run row5674Orientation.signs 4 0x30b1b031b396b184)) = box5674_14_gram18_run64 := by decide +kernel

private theorem box5674_14_gram18_run : box5674_14_gram17_left.bind (run row5674Orientation.signs 68 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6b3968194b263b062b93260323210b3964091926132618041403121909870a697a0977693b29390638043b93243919031) = box5674_14_gram18_run64 :=
  run_from_eq row5674Orientation.signs 8 60 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6b3968194b263b062b93260323210b3964091926132618041403121909870a697a0977693b29390638043b93243919031 box5674_14_gram18_run0_eq (run_from_eq row5674Orientation.signs 8 52 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6b3968194b263b062b93260323210b3964091926132618041403121909870a697 box5674_14_gram18_run8_eq (run_from_eq row5674Orientation.signs 8 44 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6b3968194b263b062b93260323210b396 box5674_14_gram18_run16_eq (run_from_eq row5674Orientation.signs 8 36 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6 box5674_14_gram18_run24_eq (run_from_eq row5674Orientation.signs 8 28 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194 box5674_14_gram18_run32_eq (run_from_eq row5674Orientation.signs 8 20 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430 box5674_14_gram18_run40_eq (run_from_eq row5674Orientation.signs 8 12 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190 box5674_14_gram18_run48_eq (run_from_eq row5674Orientation.signs 8 4 0x30b1b031b396b184b062b291b961b921b430b130b184b031 box5674_14_gram18_run56_eq (box5674_14_gram18_run64_eq))))))))

def box5674_14_gram18 : Tree 12 := .close 68 0x30b1b031b396b184b062b291b961b921b430b130b184b031b430b396b184b162b062b932b2912190b430b184b062b9326032b2919261b430b396b184b062b932b291b43032108194b184b062b932326121909870b430b0a6b3968194b263b062b93260323210b3964091926132618041403121909870a697a0977693b29390638043b93243919031
private theorem box5674_14_gram18_checked : box5674_14_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram18_run (by decide +kernel)

private def box5674_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram17_right.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3ba93a2939063b932603292612130321095b8b3963296a295b293b9324091926198702130a39795b63296b2939063b932))).map Grid.toRows)
private def box5674_14_gram19_run0 : Option (Grid 12) := box5674_14_gram19_run0Rows.map Grid.ofRows
private theorem box5674_14_gram19_run0_eq : (box5674_14_gram17_right.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3ba93a2939063b932603292612130321095b8b3963296a295b293b9324091926198702130a39795b63296b2939063b932)) = box5674_14_gram19_run0 := by decide +kernel

private def box5674_14_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram19_run0.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3ba93a2939063b932603292612130321095b8b3963296a295b293b93240919261))).map Grid.toRows)
private def box5674_14_gram19_run8 : Option (Grid 12) := box5674_14_gram19_run8Rows.map Grid.ofRows
private theorem box5674_14_gram19_run8_eq : (box5674_14_gram19_run0.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3ba93a2939063b932603292612130321095b8b3963296a295b293b93240919261)) = box5674_14_gram19_run8 := by decide +kernel

private def box5674_14_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram19_run8.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3ba93a2939063b9326032926121303210))).map Grid.toRows)
private def box5674_14_gram19_run16 : Option (Grid 12) := box5674_14_gram19_run16Rows.map Grid.ofRows
private theorem box5674_14_gram19_run16_eq : (box5674_14_gram19_run8.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3ba93a2939063b9326032926121303210)) = box5674_14_gram19_run16 := by decide +kernel

private def box5674_14_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram19_run16.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3))).map Grid.toRows)
private def box5674_14_gram19_run24 : Option (Grid 12) := box5674_14_gram19_run24Rows.map Grid.ofRows
private theorem box5674_14_gram19_run24_eq : (box5674_14_gram19_run16.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3)) = box5674_14_gram19_run24 := by decide +kernel

private def box5674_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram19_run24.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261))).map Grid.toRows)
private def box5674_14_gram19_run32 : Option (Grid 12) := box5674_14_gram19_run32Rows.map Grid.ofRows
private theorem box5674_14_gram19_run32_eq : (box5674_14_gram19_run24.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261)) = box5674_14_gram19_run32 := by decide +kernel

private def box5674_14_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram19_run32.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194))).map Grid.toRows)
private def box5674_14_gram19_run40 : Option (Grid 12) := box5674_14_gram19_run40Rows.map Grid.ofRows
private theorem box5674_14_gram19_run40_eq : (box5674_14_gram19_run32.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194)) = box5674_14_gram19_run40 := by decide +kernel

private def box5674_14_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram19_run40.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b932))).map Grid.toRows)
private def box5674_14_gram19_run48 : Option (Grid 12) := box5674_14_gram19_run48Rows.map Grid.ofRows
private theorem box5674_14_gram19_run48_eq : (box5674_14_gram19_run40.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b932)) = box5674_14_gram19_run48 := by decide +kernel

private def box5674_14_gram19_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram19_run48.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210))).map Grid.toRows)
private def box5674_14_gram19_run56 : Option (Grid 12) := box5674_14_gram19_run56Rows.map Grid.ofRows
private theorem box5674_14_gram19_run56_eq : (box5674_14_gram19_run48.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210)) = box5674_14_gram19_run56 := by decide +kernel

private def box5674_14_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram19_run56.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296))).map Grid.toRows)
private def box5674_14_gram19_run64 : Option (Grid 12) := box5674_14_gram19_run64Rows.map Grid.ofRows
private theorem box5674_14_gram19_run64_eq : (box5674_14_gram19_run56.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296)) = box5674_14_gram19_run64 := by decide +kernel

private def box5674_14_gram19_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram19_run64.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062))).map Grid.toRows)
private def box5674_14_gram19_run72 : Option (Grid 12) := box5674_14_gram19_run72Rows.map Grid.ofRows
private theorem box5674_14_gram19_run72_eq : (box5674_14_gram19_run64.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062)) = box5674_14_gram19_run72 := by decide +kernel

private def box5674_14_gram19_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram19_run72.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031))).map Grid.toRows)
private def box5674_14_gram19_run80 : Option (Grid 12) := box5674_14_gram19_run80Rows.map Grid.ofRows
private theorem box5674_14_gram19_run80_eq : (box5674_14_gram19_run72.bind (run row5674Orientation.signs 8 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031)) = box5674_14_gram19_run80 := by decide +kernel

private def box5674_14_gram19_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram19_run80.bind (run row5674Orientation.signs 5 0x62b1b261b13021303210))).map Grid.toRows)
private def box5674_14_gram19_run88 : Option (Grid 12) := box5674_14_gram19_run88Rows.map Grid.ofRows
private theorem box5674_14_gram19_run88_eq : (box5674_14_gram19_run80.bind (run row5674Orientation.signs 5 0x62b1b261b13021303210)) = box5674_14_gram19_run88 := by decide +kernel

private theorem box5674_14_gram19_run : box5674_14_gram17_right.bind (run row5674Orientation.signs 93 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3ba93a2939063b932603292612130321095b8b3963296a295b293b9324091926198702130a39795b63296b2939063b932) = box5674_14_gram19_run88 :=
  run_from_eq row5674Orientation.signs 8 85 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3ba93a2939063b932603292612130321095b8b3963296a295b293b9324091926198702130a39795b63296b2939063b932 box5674_14_gram19_run0_eq (run_from_eq row5674Orientation.signs 8 77 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3ba93a2939063b932603292612130321095b8b3963296a295b293b93240919261 box5674_14_gram19_run8_eq (run_from_eq row5674Orientation.signs 8 69 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3ba93a2939063b9326032926121303210 box5674_14_gram19_run16_eq (run_from_eq row5674Orientation.signs 8 61 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3 box5674_14_gram19_run24_eq (run_from_eq row5674Orientation.signs 8 53 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261 box5674_14_gram19_run32_eq (run_from_eq row5674Orientation.signs 8 45 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194 box5674_14_gram19_run40_eq (run_from_eq row5674Orientation.signs 8 37 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b932 box5674_14_gram19_run48_eq (run_from_eq row5674Orientation.signs 8 29 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210 box5674_14_gram19_run56_eq (run_from_eq row5674Orientation.signs 8 21 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296 box5674_14_gram19_run64_eq (run_from_eq row5674Orientation.signs 8 13 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062 box5674_14_gram19_run72_eq (run_from_eq row5674Orientation.signs 8 5 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031 box5674_14_gram19_run80_eq (box5674_14_gram19_run88_eq)))))))))))

def box5674_14_gram19 : Tree 12 := .close 93 0x62b1b261b1302130321021b6b396b184b062b932b291b961b031b921b43021303210b396b184b162b062b932b291b031b43021303210b3963296b184b062b932b0919261b43021303210b396b184b2a3ba939063b162b062b9326032b43021303210b3963296a2958194a2b3b2a3ba9395a2b062b93260329261987021303210b3963296a295a2b3b2a3ba93a2939063b932603292612130321095b8b3963296a295b293b9324091926198702130a39795b63296b2939063b932
private theorem box5674_14_gram19_checked : box5674_14_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram19_run (by decide +kernel)

def box5674_14_gram17 : Tree 12 := .split 6 0x804140318194804343914091 3 9 (-149939572190111) box5674_14_gram18 box5674_14_gram19
private theorem box5674_14_gram17_checked : box5674_14_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram17_run box5674_14_gram17_left_eq box5674_14_gram17_right_eq box5674_14_gram18_checked box5674_14_gram19_checked

private theorem box5674_14_gram20_run : box5674_14_gram16_right.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram16_right :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram16_right

private def box5674_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram16_right 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5674_14_gram20_left : Option (Grid 12) := box5674_14_gram20_leftRows.map Grid.ofRows
private theorem box5674_14_gram20_left_eq : splitChild? row5674Orientation.signs box5674_14_gram16_right 0 0 3 9 (-149939572190111) false = box5674_14_gram20_left := by decide +kernel

private def box5674_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram16_right 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5674_14_gram20_right : Option (Grid 12) := box5674_14_gram20_rightRows.map Grid.ofRows
private theorem box5674_14_gram20_right_eq : splitChild? row5674Orientation.signs box5674_14_gram16_right 0 0 3 9 (-149939572190111) true = box5674_14_gram20_right := by decide +kernel

private def box5674_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram20_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram21_run0 : Option (Grid 12) := box5674_14_gram21_run0Rows.map Grid.ofRows
private theorem box5674_14_gram21_run0_eq : (box5674_14_gram20_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram21_run0 := by decide +kernel

private theorem box5674_14_gram21_run : box5674_14_gram20_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram21_run0 :=
  box5674_14_gram21_run0_eq

def box5674_14_gram21 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram21_checked : box5674_14_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram21_run (by decide +kernel)

private def box5674_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram20_right.bind (run row5674Orientation.signs 8 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a295a2b3b2a395a221303210b396a295a2b3ba93b93221303210b396b293a193b9322130a3973296))).map Grid.toRows)
private def box5674_14_gram22_run0 : Option (Grid 12) := box5674_14_gram22_run0Rows.map Grid.ofRows
private theorem box5674_14_gram22_run0_eq : (box5674_14_gram20_right.bind (run row5674Orientation.signs 8 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a295a2b3b2a395a221303210b396a295a2b3ba93b93221303210b396b293a193b9322130a3973296)) = box5674_14_gram22_run0 := by decide +kernel

private def box5674_14_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram22_run0.bind (run row5674Orientation.signs 8 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a295a2b3b2a395a221303210b396a295a2b3ba93b9322130))).map Grid.toRows)
private def box5674_14_gram22_run8 : Option (Grid 12) := box5674_14_gram22_run8Rows.map Grid.ofRows
private theorem box5674_14_gram22_run8_eq : (box5674_14_gram22_run0.bind (run row5674Orientation.signs 8 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a295a2b3b2a395a221303210b396a295a2b3ba93b9322130)) = box5674_14_gram22_run8 := by decide +kernel

private def box5674_14_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram22_run8.bind (run row5674Orientation.signs 8 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a295a2b3b2a395a2))).map Grid.toRows)
private def box5674_14_gram22_run16 : Option (Grid 12) := box5674_14_gram22_run16Rows.map Grid.ofRows
private theorem box5674_14_gram22_run16_eq : (box5674_14_gram22_run8.bind (run row5674Orientation.signs 8 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a295a2b3b2a395a2)) = box5674_14_gram22_run16 := by decide +kernel

private def box5674_14_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram22_run16.bind (run row5674Orientation.signs 8 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_14_gram22_run24 : Option (Grid 12) := box5674_14_gram22_run24Rows.map Grid.ofRows
private theorem box5674_14_gram22_run24_eq : (box5674_14_gram22_run16.bind (run row5674Orientation.signs 8 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba93)) = box5674_14_gram22_run24 := by decide +kernel

private def box5674_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram22_run24.bind (run row5674Orientation.signs 7 0xb3963210a295a2b3b2a3ba9395a2))).map Grid.toRows)
private def box5674_14_gram22_run32 : Option (Grid 12) := box5674_14_gram22_run32Rows.map Grid.ofRows
private theorem box5674_14_gram22_run32_eq : (box5674_14_gram22_run24.bind (run row5674Orientation.signs 7 0xb3963210a295a2b3b2a3ba9395a2)) = box5674_14_gram22_run32 := by decide +kernel

private theorem box5674_14_gram22_run : box5674_14_gram20_right.bind (run row5674Orientation.signs 39 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a295a2b3b2a395a221303210b396a295a2b3ba93b93221303210b396b293a193b9322130a3973296) = box5674_14_gram22_run32 :=
  run_from_eq row5674Orientation.signs 8 31 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a295a2b3b2a395a221303210b396a295a2b3ba93b93221303210b396b293a193b9322130a3973296 box5674_14_gram22_run0_eq (run_from_eq row5674Orientation.signs 8 23 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a295a2b3b2a395a221303210b396a295a2b3ba93b9322130 box5674_14_gram22_run8_eq (run_from_eq row5674Orientation.signs 8 15 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a295a2b3b2a395a2 box5674_14_gram22_run16_eq (run_from_eq row5674Orientation.signs 8 7 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba93 box5674_14_gram22_run24_eq (box5674_14_gram22_run32_eq))))

private def box5674_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram22_run32 0 0 7 9 (-130338333218346) false).map Grid.toRows)
private def box5674_14_gram22_left : Option (Grid 12) := box5674_14_gram22_leftRows.map Grid.ofRows
private theorem box5674_14_gram22_left_eq : splitChild? row5674Orientation.signs box5674_14_gram22_run32 0 0 7 9 (-130338333218346) false = box5674_14_gram22_left := by decide +kernel

private def box5674_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram22_run32 0 0 7 9 (-130338333218346) true).map Grid.toRows)
private def box5674_14_gram22_right : Option (Grid 12) := box5674_14_gram22_rightRows.map Grid.ofRows
private theorem box5674_14_gram22_right_eq : splitChild? row5674Orientation.signs box5674_14_gram22_run32 0 0 7 9 (-130338333218346) true = box5674_14_gram22_right := by decide +kernel

private def box5674_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram22_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a292b6a2b3b9a3b2a3ba93a397))).map Grid.toRows)
private def box5674_14_gram23_run0 : Option (Grid 12) := box5674_14_gram23_run0Rows.map Grid.ofRows
private theorem box5674_14_gram23_run0_eq : (box5674_14_gram22_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a292b6a2b3b9a3b2a3ba93a397)) = box5674_14_gram23_run0 := by decide +kernel

private def box5674_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram23_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba93))).map Grid.toRows)
private def box5674_14_gram23_run8 : Option (Grid 12) := box5674_14_gram23_run8Rows.map Grid.ofRows
private theorem box5674_14_gram23_run8_eq : (box5674_14_gram23_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba93)) = box5674_14_gram23_run8 := by decide +kernel

private def box5674_14_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram23_run8.bind (run row5674Orientation.signs 3 0x329692a5a2b3))).map Grid.toRows)
private def box5674_14_gram23_run16 : Option (Grid 12) := box5674_14_gram23_run16Rows.map Grid.ofRows
private theorem box5674_14_gram23_run16_eq : (box5674_14_gram23_run8.bind (run row5674Orientation.signs 3 0x329692a5a2b3)) = box5674_14_gram23_run16 := by decide +kernel

private theorem box5674_14_gram23_run : box5674_14_gram22_left.bind (run row5674Orientation.signs 19 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a292b6a2b3b9a3b2a3ba93a397) = box5674_14_gram23_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a292b6a2b3b9a3b2a3ba93a397 box5674_14_gram23_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba93 box5674_14_gram23_run8_eq (box5674_14_gram23_run16_eq))

def box5674_14_gram23 : Tree 12 := .close 19 0x329692a5a2b3b2a3b3a2ba323296a295a2b3b2a3ba9395a2b3a292b6a2b3b9a3b2a3ba93a397
private theorem box5674_14_gram23_checked : box5674_14_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram23_run (by decide +kernel)

private def box5674_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram22_right.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3b9a3b2a3ba9395a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b162b932a397b396a295a2b3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_14_gram24_run0 : Option (Grid 12) := box5674_14_gram24_run0Rows.map Grid.ofRows
private theorem box5674_14_gram24_run0_eq : (box5674_14_gram22_right.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3b9a3b2a3ba9395a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b162b932a397b396a295a2b3b2a3ba9395a2b932)) = box5674_14_gram24_run0 := by decide +kernel

private def box5674_14_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram24_run0.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3b9a3b2a3ba9395a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b162b932))).map Grid.toRows)
private def box5674_14_gram24_run8 : Option (Grid 12) := box5674_14_gram24_run8Rows.map Grid.ofRows
private theorem box5674_14_gram24_run8_eq : (box5674_14_gram24_run0.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3b9a3b2a3ba9395a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b162b932)) = box5674_14_gram24_run8 := by decide +kernel

private def box5674_14_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram24_run8.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3b9a3b2a3ba9395a2b93292b6b396a295))).map Grid.toRows)
private def box5674_14_gram24_run16 : Option (Grid 12) := box5674_14_gram24_run16Rows.map Grid.ofRows
private theorem box5674_14_gram24_run16_eq : (box5674_14_gram24_run8.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3b9a3b2a3ba9395a2b93292b6b396a295)) = box5674_14_gram24_run16 := by decide +kernel

private def box5674_14_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram24_run16.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3))).map Grid.toRows)
private def box5674_14_gram24_run24 : Option (Grid 12) := box5674_14_gram24_run24Rows.map Grid.ofRows
private theorem box5674_14_gram24_run24_eq : (box5674_14_gram24_run16.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3)) = box5674_14_gram24_run24 := by decide +kernel

private def box5674_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram24_run24.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031))).map Grid.toRows)
private def box5674_14_gram24_run32 : Option (Grid 12) := box5674_14_gram24_run32Rows.map Grid.ofRows
private theorem box5674_14_gram24_run32_eq : (box5674_14_gram24_run24.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031)) = box5674_14_gram24_run32 := by decide +kernel

private def box5674_14_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram24_run32.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063))).map Grid.toRows)
private def box5674_14_gram24_run40 : Option (Grid 12) := box5674_14_gram24_run40Rows.map Grid.ofRows
private theorem box5674_14_gram24_run40_eq : (box5674_14_gram24_run32.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063)) = box5674_14_gram24_run40 := by decide +kernel

private def box5674_14_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram24_run40.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6))).map Grid.toRows)
private def box5674_14_gram24_run48 : Option (Grid 12) := box5674_14_gram24_run48Rows.map Grid.ofRows
private theorem box5674_14_gram24_run48_eq : (box5674_14_gram24_run40.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6)) = box5674_14_gram24_run48 := by decide +kernel

private def box5674_14_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram24_run48.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2))).map Grid.toRows)
private def box5674_14_gram24_run56 : Option (Grid 12) := box5674_14_gram24_run56Rows.map Grid.ofRows
private theorem box5674_14_gram24_run56_eq : (box5674_14_gram24_run48.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2)) = box5674_14_gram24_run56 := by decide +kernel

private def box5674_14_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram24_run56.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194))).map Grid.toRows)
private def box5674_14_gram24_run64 : Option (Grid 12) := box5674_14_gram24_run64Rows.map Grid.ofRows
private theorem box5674_14_gram24_run64_eq : (box5674_14_gram24_run56.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194)) = box5674_14_gram24_run64 := by decide +kernel

private def box5674_14_gram24_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram24_run64.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130))).map Grid.toRows)
private def box5674_14_gram24_run72 : Option (Grid 12) := box5674_14_gram24_run72Rows.map Grid.ofRows
private theorem box5674_14_gram24_run72_eq : (box5674_14_gram24_run64.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130)) = box5674_14_gram24_run72 := by decide +kernel

private def box5674_14_gram24_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram24_run72.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3))).map Grid.toRows)
private def box5674_14_gram24_run80 : Option (Grid 12) := box5674_14_gram24_run80Rows.map Grid.ofRows
private theorem box5674_14_gram24_run80_eq : (box5674_14_gram24_run72.bind (run row5674Orientation.signs 8 0xba21213032103297b2a592a572a5b184a2b3)) = box5674_14_gram24_run80 := by decide +kernel

private def box5674_14_gram24_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram24_run80.bind (run row5674Orientation.signs 1 0xba21))).map Grid.toRows)
private def box5674_14_gram24_run88 : Option (Grid 12) := box5674_14_gram24_run88Rows.map Grid.ofRows
private theorem box5674_14_gram24_run88_eq : (box5674_14_gram24_run80.bind (run row5674Orientation.signs 1 0xba21)) = box5674_14_gram24_run88 := by decide +kernel

private theorem box5674_14_gram24_run : box5674_14_gram22_right.bind (run row5674Orientation.signs 89 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3b9a3b2a3ba9395a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b162b932a397b396a295a2b3b2a3ba9395a2b932) = box5674_14_gram24_run88 :=
  run_from_eq row5674Orientation.signs 8 81 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3b9a3b2a3ba9395a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b162b932a397b396a295a2b3b2a3ba9395a2b932 box5674_14_gram24_run0_eq (run_from_eq row5674Orientation.signs 8 73 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3b9a3b2a3ba9395a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b162b932 box5674_14_gram24_run8_eq (run_from_eq row5674Orientation.signs 8 65 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3b9a3b2a3ba9395a2b93292b6b396a295 box5674_14_gram24_run16_eq (run_from_eq row5674Orientation.signs 8 57 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3 box5674_14_gram24_run24_eq (run_from_eq row5674Orientation.signs 8 49 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031 box5674_14_gram24_run32_eq (run_from_eq row5674Orientation.signs 8 41 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063 box5674_14_gram24_run40_eq (run_from_eq row5674Orientation.signs 8 33 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6 box5674_14_gram24_run48_eq (run_from_eq row5674Orientation.signs 8 25 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2 box5674_14_gram24_run56_eq (run_from_eq row5674Orientation.signs 8 17 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194 box5674_14_gram24_run64_eq (run_from_eq row5674Orientation.signs 8 9 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130 box5674_14_gram24_run72_eq (run_from_eq row5674Orientation.signs 8 1 0xba21213032103297b2a592a572a5b184a2b3 box5674_14_gram24_run80_eq (box5674_14_gram24_run88_eq)))))))))))

def box5674_14_gram24 : Tree 12 := .close 89 0xba21213032103297b2a592a572a5b184a2b3a1b3b2a37293ba32a1327590b4302130321043a9329792b6b39672a5a2958194a2b3b9a3b2a3ba93a493729395a250a2b162b062b932759098702130321092b6b3963296a295a2b3b9a3b2a3ba939063804395a250a2b9326032a49180414031213043a992b6b3963296a295a2b3a1b3b9a3b2a3ba9395a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b162b932a397b396a295a2b3b2a3ba9395a2b932
private theorem box5674_14_gram24_checked : box5674_14_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram24_run (by decide +kernel)

def box5674_14_gram22 : Tree 12 := .split 39 0xb3963210a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210a295a2b3b2a395a221303210b396a295a2b3ba93b93221303210b396b293a193b9322130a3973296 7 9 (-130338333218346) box5674_14_gram23 box5674_14_gram24
private theorem box5674_14_gram22_checked : box5674_14_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram22_run box5674_14_gram22_left_eq box5674_14_gram22_right_eq box5674_14_gram23_checked box5674_14_gram24_checked

def box5674_14_gram20 : Tree 12 := .split 0 0x0 3 9 (-149939572190111) box5674_14_gram21 box5674_14_gram22
private theorem box5674_14_gram20_checked : box5674_14_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram20_run box5674_14_gram20_left_eq box5674_14_gram20_right_eq box5674_14_gram21_checked box5674_14_gram22_checked

def box5674_14_gram16 : Tree 12 := .split 4 0xa063a697a3977693 1 9 (48900859468590) box5674_14_gram17 box5674_14_gram20
private theorem box5674_14_gram16_checked : box5674_14_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram16_run box5674_14_gram16_left_eq box5674_14_gram16_right_eq box5674_14_gram17_checked box5674_14_gram20_checked

def box5674_14_gram8 : Tree 12 := .split 4 0xb396b2939063b932 7 9 (-141622774436083) box5674_14_gram9 box5674_14_gram16
private theorem box5674_14_gram8_checked : box5674_14_gram8.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram8_run box5674_14_gram8_left_eq box5674_14_gram8_right_eq box5674_14_gram9_checked box5674_14_gram16_checked

def box5674_14_gram6 : Tree 12 := .split 0 0x0 3 9 (-169736188707576) box5674_14_gram7 box5674_14_gram8
theorem box5674_14_gram6_checked : box5674_14_gram6.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram6_run box5674_14_gram6_left_eq box5674_14_gram6_right_eq box5674_14_gram7_checked box5674_14_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
