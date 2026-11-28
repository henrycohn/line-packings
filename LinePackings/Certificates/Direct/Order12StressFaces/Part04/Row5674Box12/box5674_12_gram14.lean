module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box12.Bounds

/-! # Gram checks for row 5674 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_12_gram14_run : box5674_12_gram13_left.bind (run row5674Orientation.signs 0 0x0) = box5674_12_gram13_left :=
  run_from_zero row5674Orientation.signs 0 box5674_12_gram13_left

private def box5674_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram13_left 0 0 3 9 (-169065326149349) false).map Grid.toRows)
private def box5674_12_gram14_left : Option (Grid 12) := box5674_12_gram14_leftRows.map Grid.ofRows
private theorem box5674_12_gram14_left_eq : splitChild? row5674Orientation.signs box5674_12_gram13_left 0 0 3 9 (-169065326149349) false = box5674_12_gram14_left := by decide +kernel

private def box5674_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram13_left 0 0 3 9 (-169065326149349) true).map Grid.toRows)
private def box5674_12_gram14_right : Option (Grid 12) := box5674_12_gram14_rightRows.map Grid.ofRows
private theorem box5674_12_gram14_right_eq : splitChild? row5674Orientation.signs box5674_12_gram13_left 0 0 3 9 (-169065326149349) true = box5674_12_gram14_right := by decide +kernel

private def box5674_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram14_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_12_gram15_run0 : Option (Grid 12) := box5674_12_gram15_run0Rows.map Grid.ofRows
private theorem box5674_12_gram15_run0_eq : (box5674_12_gram14_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_12_gram15_run0 := by decide +kernel

private theorem box5674_12_gram15_run : box5674_12_gram14_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_12_gram15_run0 :=
  box5674_12_gram15_run0_eq

def box5674_12_gram15 : Tree 12 := .close 1 0x9031
private theorem box5674_12_gram15_checked : box5674_12_gram15.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram15_run (by decide +kernel)

private def box5674_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram14_right.bind (run row5674Orientation.signs 4 0xb062b29372939063))).map Grid.toRows)
private def box5674_12_gram16_run0 : Option (Grid 12) := box5674_12_gram16_run0Rows.map Grid.ofRows
private theorem box5674_12_gram16_run0_eq : (box5674_12_gram14_right.bind (run row5674Orientation.signs 4 0xb062b29372939063)) = box5674_12_gram16_run0 := by decide +kernel

private theorem box5674_12_gram16_run : box5674_12_gram14_right.bind (run row5674Orientation.signs 4 0xb062b29372939063) = box5674_12_gram16_run0 :=
  box5674_12_gram16_run0_eq

private def box5674_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram16_run0 0 0 7 9 (-140339654262072) false).map Grid.toRows)
private def box5674_12_gram16_left : Option (Grid 12) := box5674_12_gram16_leftRows.map Grid.ofRows
private theorem box5674_12_gram16_left_eq : splitChild? row5674Orientation.signs box5674_12_gram16_run0 0 0 7 9 (-140339654262072) false = box5674_12_gram16_left := by decide +kernel

private def box5674_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram16_run0 0 0 7 9 (-140339654262072) true).map Grid.toRows)
private def box5674_12_gram16_right : Option (Grid 12) := box5674_12_gram16_rightRows.map Grid.ofRows
private theorem box5674_12_gram16_right_eq : splitChild? row5674Orientation.signs box5674_12_gram16_run0 0 0 7 9 (-140339654262072) true = box5674_12_gram16_right := by decide +kernel

private def box5674_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram16_left.bind (run row5674Orientation.signs 5 0xa097a063a697a3978297))).map Grid.toRows)
private def box5674_12_gram17_run0 : Option (Grid 12) := box5674_12_gram17_run0Rows.map Grid.ofRows
private theorem box5674_12_gram17_run0_eq : (box5674_12_gram16_left.bind (run row5674Orientation.signs 5 0xa097a063a697a3978297)) = box5674_12_gram17_run0 := by decide +kernel

private theorem box5674_12_gram17_run : box5674_12_gram16_left.bind (run row5674Orientation.signs 5 0xa097a063a697a3978297) = box5674_12_gram17_run0 :=
  box5674_12_gram17_run0_eq

private def box5674_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram17_run0 0 0 1 9 (47077777583876) false).map Grid.toRows)
private def box5674_12_gram17_left : Option (Grid 12) := box5674_12_gram17_leftRows.map Grid.ofRows
private theorem box5674_12_gram17_left_eq : splitChild? row5674Orientation.signs box5674_12_gram17_run0 0 0 1 9 (47077777583876) false = box5674_12_gram17_left := by decide +kernel

private def box5674_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram17_run0 0 0 1 9 (47077777583876) true).map Grid.toRows)
private def box5674_12_gram17_right : Option (Grid 12) := box5674_12_gram17_rightRows.map Grid.ofRows
private theorem box5674_12_gram17_right_eq : splitChild? row5674Orientation.signs box5674_12_gram17_run0 0 0 1 9 (47077777583876) true = box5674_12_gram17_right := by decide +kernel

private def box5674_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram17_left.bind (run row5674Orientation.signs 2 0x71949261))).map Grid.toRows)
private def box5674_12_gram18_run0 : Option (Grid 12) := box5674_12_gram18_run0Rows.map Grid.ofRows
private theorem box5674_12_gram18_run0_eq : (box5674_12_gram17_left.bind (run row5674Orientation.signs 2 0x71949261)) = box5674_12_gram18_run0 := by decide +kernel

private theorem box5674_12_gram18_run : box5674_12_gram17_left.bind (run row5674Orientation.signs 2 0x71949261) = box5674_12_gram18_run0 :=
  box5674_12_gram18_run0_eq

private def box5674_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram18_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5674_12_gram18_left : Option (Grid 12) := box5674_12_gram18_leftRows.map Grid.ofRows
private theorem box5674_12_gram18_left_eq : splitChild? row5674Orientation.signs box5674_12_gram18_run0 0 0 3 9 (-149302714259704) false = box5674_12_gram18_left := by decide +kernel

private def box5674_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram18_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5674_12_gram18_right : Option (Grid 12) := box5674_12_gram18_rightRows.map Grid.ofRows
private theorem box5674_12_gram18_right_eq : splitChild? row5674Orientation.signs box5674_12_gram18_run0 0 0 3 9 (-149302714259704) true = box5674_12_gram18_right := by decide +kernel

private def box5674_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram18_left.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210a295a693b26395a2a291809140919261326140312190a397a097b396a1768194a6937693a1939063b932439190319870))).map Grid.toRows)
private def box5674_12_gram19_run0 : Option (Grid 12) := box5674_12_gram19_run0Rows.map Grid.ofRows
private theorem box5674_12_gram19_run0_eq : (box5674_12_gram18_left.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210a295a693b26395a2a291809140919261326140312190a397a097b396a1768194a6937693a1939063b932439190319870)) = box5674_12_gram19_run0 := by decide +kernel

private def box5674_12_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram19_run0.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210a295a693b26395a2a291809140919261326140312190a397a097b396a1768194))).map Grid.toRows)
private def box5674_12_gram19_run8 : Option (Grid 12) := box5674_12_gram19_run8Rows.map Grid.ofRows
private theorem box5674_12_gram19_run8_eq : (box5674_12_gram19_run0.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210a295a693b26395a2a291809140919261326140312190a397a097b396a1768194)) = box5674_12_gram19_run8 := by decide +kernel

private def box5674_12_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram19_run8.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210a295a693b26395a2a291809140919261))).map Grid.toRows)
private def box5674_12_gram19_run16 : Option (Grid 12) := box5674_12_gram19_run16Rows.map Grid.ofRows
private theorem box5674_12_gram19_run16_eq : (box5674_12_gram19_run8.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210a295a693b26395a2a291809140919261)) = box5674_12_gram19_run16 := by decide +kernel

private def box5674_12_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram19_run16.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210))).map Grid.toRows)
private def box5674_12_gram19_run24 : Option (Grid 12) := box5674_12_gram19_run24Rows.map Grid.ofRows
private theorem box5674_12_gram19_run24_eq : (box5674_12_gram19_run16.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210)) = box5674_12_gram19_run24 := by decide +kernel

private def box5674_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram19_run24.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3))).map Grid.toRows)
private def box5674_12_gram19_run32 : Option (Grid 12) := box5674_12_gram19_run32Rows.map Grid.ofRows
private theorem box5674_12_gram19_run32_eq : (box5674_12_gram19_run24.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3)) = box5674_12_gram19_run32 := by decide +kernel

private def box5674_12_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram19_run32.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b932))).map Grid.toRows)
private def box5674_12_gram19_run40 : Option (Grid 12) := box5674_12_gram19_run40Rows.map Grid.ofRows
private theorem box5674_12_gram19_run40_eq : (box5674_12_gram19_run32.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b932)) = box5674_12_gram19_run40 := by decide +kernel

private def box5674_12_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram19_run40.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032))).map Grid.toRows)
private def box5674_12_gram19_run48 : Option (Grid 12) := box5674_12_gram19_run48Rows.map Grid.ofRows
private theorem box5674_12_gram19_run48_eq : (box5674_12_gram19_run40.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032)) = box5674_12_gram19_run48 := by decide +kernel

private def box5674_12_gram19_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram19_run48.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190))).map Grid.toRows)
private def box5674_12_gram19_run56 : Option (Grid 12) := box5674_12_gram19_run56Rows.map Grid.ofRows
private theorem box5674_12_gram19_run56_eq : (box5674_12_gram19_run48.bind (run row5674Orientation.signs 8 0x30b1b031b130b396b184b062b291b961b9212190)) = box5674_12_gram19_run56 := by decide +kernel

private def box5674_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram19_run56.bind (run row5674Orientation.signs 2 0x30b1b031))).map Grid.toRows)
private def box5674_12_gram19_run64 : Option (Grid 12) := box5674_12_gram19_run64Rows.map Grid.ofRows
private theorem box5674_12_gram19_run64_eq : (box5674_12_gram19_run56.bind (run row5674Orientation.signs 2 0x30b1b031)) = box5674_12_gram19_run64 := by decide +kernel

private theorem box5674_12_gram19_run : box5674_12_gram18_left.bind (run row5674Orientation.signs 66 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210a295a693b26395a2a291809140919261326140312190a397a097b396a1768194a6937693a1939063b932439190319870) = box5674_12_gram19_run64 :=
  run_from_eq row5674Orientation.signs 8 58 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210a295a693b26395a2a291809140919261326140312190a397a097b396a1768194a6937693a1939063b932439190319870 box5674_12_gram19_run0_eq (run_from_eq row5674Orientation.signs 8 50 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210a295a693b26395a2a291809140919261326140312190a397a097b396a1768194 box5674_12_gram19_run8_eq (run_from_eq row5674Orientation.signs 8 42 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210a295a693b26395a2a291809140919261 box5674_12_gram19_run16_eq (run_from_eq row5674Orientation.signs 8 34 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210 box5674_12_gram19_run24_eq (run_from_eq row5674Orientation.signs 8 26 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3 box5674_12_gram19_run32_eq (run_from_eq row5674Orientation.signs 8 18 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b932 box5674_12_gram19_run40_eq (run_from_eq row5674Orientation.signs 8 10 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032 box5674_12_gram19_run48_eq (run_from_eq row5674Orientation.signs 8 2 0x30b1b031b130b396b184b062b291b961b9212190 box5674_12_gram19_run56_eq (box5674_12_gram19_run64_eq))))))))

def box5674_12_gram19 : Tree 12 := .close 66 0x30b1b031b130b396b184b062b291b961b9212190b430b396b1849063b162b062b9326032b291b4303210b0a6b396b184b062b93260322190b4303210b0a6b3968194b2a3ba939063b062b9326032219098703210a295a693b26395a2a291809140919261326140312190a397a097b396a1768194a6937693a1939063b932439190319870
private theorem box5674_12_gram19_checked : box5674_12_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram19_run (by decide +kernel)

private def box5674_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram18_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a2b3b2a3ba93a1935062b93292612130a3973296))).map Grid.toRows)
private def box5674_12_gram20_run0 : Option (Grid 12) := box5674_12_gram20_run0Rows.map Grid.ofRows
private theorem box5674_12_gram20_run0_eq : (box5674_12_gram18_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a2b3b2a3ba93a1935062b93292612130a3973296)) = box5674_12_gram20_run0 := by decide +kernel

private def box5674_12_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram20_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a2b3b2a3))).map Grid.toRows)
private def box5674_12_gram20_run8 : Option (Grid 12) := box5674_12_gram20_run8Rows.map Grid.ofRows
private theorem box5674_12_gram20_run8_eq : (box5674_12_gram20_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a2b3b2a3)) = box5674_12_gram20_run8 := by decide +kernel

private def box5674_12_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram20_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295a2b351b3b2a3ba9395a2b162b932a132))).map Grid.toRows)
private def box5674_12_gram20_run16 : Option (Grid 12) := box5674_12_gram20_run16Rows.map Grid.ofRows
private theorem box5674_12_gram20_run16_eq : (box5674_12_gram20_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295a2b351b3b2a3ba9395a2b162b932a132)) = box5674_12_gram20_run16 := by decide +kernel

private def box5674_12_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram20_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295))).map Grid.toRows)
private def box5674_12_gram20_run24 : Option (Grid 12) := box5674_12_gram20_run24Rows.map Grid.ofRows
private theorem box5674_12_gram20_run24_eq : (box5674_12_gram20_run16.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295)) = box5674_12_gram20_run24 := by decide +kernel

private def box5674_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram20_run24.bind (run row5674Orientation.signs 5 0x92a5a2b3b2a3ba93b3a2))).map Grid.toRows)
private def box5674_12_gram20_run32 : Option (Grid 12) := box5674_12_gram20_run32Rows.map Grid.ofRows
private theorem box5674_12_gram20_run32_eq : (box5674_12_gram20_run24.bind (run row5674Orientation.signs 5 0x92a5a2b3b2a3ba93b3a2)) = box5674_12_gram20_run32 := by decide +kernel

private theorem box5674_12_gram20_run : box5674_12_gram18_right.bind (run row5674Orientation.signs 37 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a2b3b2a3ba93a1935062b93292612130a3973296) = box5674_12_gram20_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a2b3b2a3ba93a1935062b93292612130a3973296 box5674_12_gram20_run0_eq (run_from_eq row5674Orientation.signs 8 21 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a2b3b2a3 box5674_12_gram20_run8_eq (run_from_eq row5674Orientation.signs 8 13 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295a2b351b3b2a3ba9395a2b162b932a132 box5674_12_gram20_run16_eq (run_from_eq row5674Orientation.signs 8 5 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295 box5674_12_gram20_run24_eq (box5674_12_gram20_run32_eq))))

def box5674_12_gram20 : Tree 12 := .close 37 0x92a5a2b3b2a3ba93b3a2b93295212130321051a9b3963296a295a2b351b3b2a3ba9395a2b162b932a1329261213053203210b3963296a2b3b2a3ba93a1935062b93292612130a3973296
private theorem box5674_12_gram20_checked : box5674_12_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram20_run (by decide +kernel)

def box5674_12_gram18 : Tree 12 := .split 2 0x71949261 3 9 (-149302714259704) box5674_12_gram19 box5674_12_gram20
private theorem box5674_12_gram18_checked : box5674_12_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram18_run box5674_12_gram18_left_eq box5674_12_gram18_right_eq box5674_12_gram19_checked box5674_12_gram20_checked

private def box5674_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram17_right.bind (run row5674Orientation.signs 5 0x98708041403180434391))).map Grid.toRows)
private def box5674_12_gram21_run0 : Option (Grid 12) := box5674_12_gram21_run0Rows.map Grid.ofRows
private theorem box5674_12_gram21_run0_eq : (box5674_12_gram17_right.bind (run row5674Orientation.signs 5 0x98708041403180434391)) = box5674_12_gram21_run0 := by decide +kernel

private theorem box5674_12_gram21_run : box5674_12_gram17_right.bind (run row5674Orientation.signs 5 0x98708041403180434391) = box5674_12_gram21_run0 :=
  box5674_12_gram21_run0_eq

private def box5674_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram21_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5674_12_gram21_left : Option (Grid 12) := box5674_12_gram21_leftRows.map Grid.ofRows
private theorem box5674_12_gram21_left_eq : splitChild? row5674Orientation.signs box5674_12_gram21_run0 0 0 3 9 (-149302714259704) false = box5674_12_gram21_left := by decide +kernel

private def box5674_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram21_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5674_12_gram21_right : Option (Grid 12) := box5674_12_gram21_rightRows.map Grid.ofRows
private theorem box5674_12_gram21_right_eq : splitChild? row5674Orientation.signs box5674_12_gram21_run0 0 0 3 9 (-149302714259704) true = box5674_12_gram21_right := by decide +kernel

private def box5674_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram21_left.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b3968194b062b932b29198703210b184809282914091804121909870b430b0a6b3968194a693609390638043b932439140919031))).map Grid.toRows)
private def box5674_12_gram22_run0 : Option (Grid 12) := box5674_12_gram22_run0Rows.map Grid.ofRows
private theorem box5674_12_gram22_run0_eq : (box5674_12_gram21_left.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b3968194b062b932b29198703210b184809282914091804121909870b430b0a6b3968194a693609390638043b932439140919031)) = box5674_12_gram22_run0 := by decide +kernel

private def box5674_12_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram22_run0.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b3968194b062b932b29198703210b184809282914091804121909870b430b0a6b3968194))).map Grid.toRows)
private def box5674_12_gram22_run8 : Option (Grid 12) := box5674_12_gram22_run8Rows.map Grid.ofRows
private theorem box5674_12_gram22_run8_eq : (box5674_12_gram22_run0.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b3968194b062b932b29198703210b184809282914091804121909870b430b0a6b3968194)) = box5674_12_gram22_run8 := by decide +kernel

private def box5674_12_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram22_run8.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b3968194b062b932b29198703210b18480928291))).map Grid.toRows)
private def box5674_12_gram22_run16 : Option (Grid 12) := box5674_12_gram22_run16Rows.map Grid.ofRows
private theorem box5674_12_gram22_run16_eq : (box5674_12_gram22_run8.bind (run row5674Orientation.signs 8 0x6320321021b6b184b430b3968194b062b932b29198703210b18480928291)) = box5674_12_gram22_run16 := by decide +kernel

private def box5674_12_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram22_run16.bind (run row5674Orientation.signs 7 0x6320321021b6b184b430b3968194))).map Grid.toRows)
private def box5674_12_gram22_run24 : Option (Grid 12) := box5674_12_gram22_run24Rows.map Grid.ofRows
private theorem box5674_12_gram22_run24_eq : (box5674_12_gram22_run16.bind (run row5674Orientation.signs 7 0x6320321021b6b184b430b3968194)) = box5674_12_gram22_run24 := by decide +kernel

private theorem box5674_12_gram22_run : box5674_12_gram21_left.bind (run row5674Orientation.signs 31 0x6320321021b6b184b430b3968194b062b932b29198703210b184809282914091804121909870b430b0a6b3968194a693609390638043b932439140919031) = box5674_12_gram22_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x6320321021b6b184b430b3968194b062b932b29198703210b184809282914091804121909870b430b0a6b3968194a693609390638043b932439140919031 box5674_12_gram22_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x6320321021b6b184b430b3968194b062b932b29198703210b184809282914091804121909870b430b0a6b3968194 box5674_12_gram22_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x6320321021b6b184b430b3968194b062b932b29198703210b18480928291 box5674_12_gram22_run16_eq (box5674_12_gram22_run24_eq)))

def box5674_12_gram22 : Tree 12 := .close 31 0x6320321021b6b184b430b3968194b062b932b29198703210b184809282914091804121909870b430b0a6b3968194a693609390638043b932439140919031
private theorem box5674_12_gram22_checked : box5674_12_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram22_run (by decide +kernel)

private def box5674_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram21_right.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397b3963296b293b932))).map Grid.toRows)
private def box5674_12_gram23_run0 : Option (Grid 12) := box5674_12_gram23_run0Rows.map Grid.ofRows
private theorem box5674_12_gram23_run0_eq : (box5674_12_gram21_right.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397b3963296b293b932)) = box5674_12_gram23_run0 := by decide +kernel

private def box5674_12_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram23_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a29595b3a2b3b2a3ba93b932))).map Grid.toRows)
private def box5674_12_gram23_run8 : Option (Grid 12) := box5674_12_gram23_run8Rows.map Grid.ofRows
private theorem box5674_12_gram23_run8_eq : (box5674_12_gram23_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a29595b3a2b3b2a3ba93b932)) = box5674_12_gram23_run8 := by decide +kernel

private def box5674_12_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram23_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b93260322130))).map Grid.toRows)
private def box5674_12_gram23_run16 : Option (Grid 12) := box5674_12_gram23_run16Rows.map Grid.ofRows
private theorem box5674_12_gram23_run16_eq : (box5674_12_gram23_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b93260322130)) = box5674_12_gram23_run16 := by decide +kernel

private def box5674_12_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram23_run16.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295))).map Grid.toRows)
private def box5674_12_gram23_run24 : Option (Grid 12) := box5674_12_gram23_run24Rows.map Grid.ofRows
private theorem box5674_12_gram23_run24_eq : (box5674_12_gram23_run16.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295)) = box5674_12_gram23_run24 := by decide +kernel

private def box5674_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram23_run24.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2))).map Grid.toRows)
private def box5674_12_gram23_run32 : Option (Grid 12) := box5674_12_gram23_run32Rows.map Grid.ofRows
private theorem box5674_12_gram23_run32_eq : (box5674_12_gram23_run24.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2)) = box5674_12_gram23_run32 := by decide +kernel

private def box5674_12_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram23_run32.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b4302130))).map Grid.toRows)
private def box5674_12_gram23_run40 : Option (Grid 12) := box5674_12_gram23_run40Rows.map Grid.ofRows
private theorem box5674_12_gram23_run40_eq : (box5674_12_gram23_run32.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b4302130)) = box5674_12_gram23_run40 := by decide +kernel

private def box5674_12_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram23_run40.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3))).map Grid.toRows)
private def box5674_12_gram23_run48 : Option (Grid 12) := box5674_12_gram23_run48Rows.map Grid.ofRows
private theorem box5674_12_gram23_run48_eq : (box5674_12_gram23_run40.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3)) = box5674_12_gram23_run48 := by decide +kernel

private def box5674_12_gram23_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram23_run48.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b261))).map Grid.toRows)
private def box5674_12_gram23_run56 : Option (Grid 12) := box5674_12_gram23_run56Rows.map Grid.ofRows
private theorem box5674_12_gram23_run56_eq : (box5674_12_gram23_run48.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3a3b2b3a2ba32b261)) = box5674_12_gram23_run56 := by decide +kernel

private theorem box5674_12_gram23_run : box5674_12_gram21_right.bind (run row5674Orientation.signs 64 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397b3963296b293b932) = box5674_12_gram23_run56 :=
  run_from_eq row5674Orientation.signs 8 56 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397b3963296b293b932 box5674_12_gram23_run0_eq (run_from_eq row5674Orientation.signs 8 48 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a29595b3a2b3b2a3ba93b932 box5674_12_gram23_run8_eq (run_from_eq row5674Orientation.signs 8 40 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b93260322130 box5674_12_gram23_run16_eq (run_from_eq row5674Orientation.signs 8 32 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295 box5674_12_gram23_run24_eq (run_from_eq row5674Orientation.signs 8 24 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2 box5674_12_gram23_run32_eq (run_from_eq row5674Orientation.signs 8 16 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b4302130 box5674_12_gram23_run40_eq (run_from_eq row5674Orientation.signs 8 8 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3 box5674_12_gram23_run48_eq (box5674_12_gram23_run56_eq)))))))

def box5674_12_gram23 : Tree 12 := .close 64 0x329692a5a2b3b2a3a3b2b3a2ba32b26121303210329692a5a295b184a2b3b2a3ba9395a2b3a2b162ba52b932b43021303210a2958194a2b3b2a3ba9395a2b3a2b062b9326032987021303210b396a295a2b3b2a3ba93906395a2b932603221303210b396a29595b3a2b3b2a3ba93b932213053a995b8a397b3963296b293b932
private theorem box5674_12_gram23_checked : box5674_12_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram23_run (by decide +kernel)

def box5674_12_gram21 : Tree 12 := .split 5 0x98708041403180434391 3 9 (-149302714259704) box5674_12_gram22 box5674_12_gram23
private theorem box5674_12_gram21_checked : box5674_12_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram21_run box5674_12_gram21_left_eq box5674_12_gram21_right_eq box5674_12_gram22_checked box5674_12_gram23_checked

def box5674_12_gram17 : Tree 12 := .split 5 0xa097a063a697a3978297 1 9 (47077777583876) box5674_12_gram18 box5674_12_gram21
private theorem box5674_12_gram17_checked : box5674_12_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram17_run box5674_12_gram17_left_eq box5674_12_gram17_right_eq box5674_12_gram18_checked box5674_12_gram21_checked

private def box5674_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram16_right.bind (run row5674Orientation.signs 5 0x7163a063a697a3977693))).map Grid.toRows)
private def box5674_12_gram24_run0 : Option (Grid 12) := box5674_12_gram24_run0Rows.map Grid.ofRows
private theorem box5674_12_gram24_run0_eq : (box5674_12_gram16_right.bind (run row5674Orientation.signs 5 0x7163a063a697a3977693)) = box5674_12_gram24_run0 := by decide +kernel

private theorem box5674_12_gram24_run : box5674_12_gram16_right.bind (run row5674Orientation.signs 5 0x7163a063a697a3977693) = box5674_12_gram24_run0 :=
  box5674_12_gram24_run0_eq

private def box5674_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram24_run0 0 0 1 9 (47077777583876) false).map Grid.toRows)
private def box5674_12_gram24_left : Option (Grid 12) := box5674_12_gram24_leftRows.map Grid.ofRows
private theorem box5674_12_gram24_left_eq : splitChild? row5674Orientation.signs box5674_12_gram24_run0 0 0 1 9 (47077777583876) false = box5674_12_gram24_left := by decide +kernel

private def box5674_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram24_run0 0 0 1 9 (47077777583876) true).map Grid.toRows)
private def box5674_12_gram24_right : Option (Grid 12) := box5674_12_gram24_rightRows.map Grid.ofRows
private theorem box5674_12_gram24_right_eq : splitChild? row5674Orientation.signs box5674_12_gram24_run0 0 0 1 9 (47077777583876) true = box5674_12_gram24_right := by decide +kernel

private def box5674_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram24_left.bind (run row5674Orientation.signs 7 0x8041819440318043439140919261))).map Grid.toRows)
private def box5674_12_gram25_run0 : Option (Grid 12) := box5674_12_gram25_run0Rows.map Grid.ofRows
private theorem box5674_12_gram25_run0_eq : (box5674_12_gram24_left.bind (run row5674Orientation.signs 7 0x8041819440318043439140919261)) = box5674_12_gram25_run0 := by decide +kernel

private theorem box5674_12_gram25_run : box5674_12_gram24_left.bind (run row5674Orientation.signs 7 0x8041819440318043439140919261) = box5674_12_gram25_run0 :=
  box5674_12_gram25_run0_eq

private def box5674_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram25_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5674_12_gram25_left : Option (Grid 12) := box5674_12_gram25_leftRows.map Grid.ofRows
private theorem box5674_12_gram25_left_eq : splitChild? row5674Orientation.signs box5674_12_gram25_run0 0 0 3 9 (-149302714259704) false = box5674_12_gram25_left := by decide +kernel

private def box5674_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram25_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5674_12_gram25_right : Option (Grid 12) := box5674_12_gram25_rightRows.map Grid.ofRows
private theorem box5674_12_gram25_right_eq : splitChild? row5674Orientation.signs box5674_12_gram25_run0 0 0 3 9 (-149302714259704) true = box5674_12_gram25_right := by decide +kernel

private def box5674_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram25_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b93260323210b2638043409192613261804140312190987051a9a697a397a097b3967693a293a19390638043b93243919031))).map Grid.toRows)
private def box5674_12_gram26_run0 : Option (Grid 12) := box5674_12_gram26_run0Rows.map Grid.ofRows
private theorem box5674_12_gram26_run0_eq : (box5674_12_gram25_left.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b93260323210b2638043409192613261804140312190987051a9a697a397a097b3967693a293a19390638043b93243919031)) = box5674_12_gram26_run0 := by decide +kernel

private def box5674_12_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram26_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b93260323210b2638043409192613261804140312190987051a9a697a397a097b396))).map Grid.toRows)
private def box5674_12_gram26_run8 : Option (Grid 12) := box5674_12_gram26_run8Rows.map Grid.ofRows
private theorem box5674_12_gram26_run8_eq : (box5674_12_gram26_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b93260323210b2638043409192613261804140312190987051a9a697a397a097b396)) = box5674_12_gram26_run8 := by decide +kernel

private def box5674_12_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram26_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b93260323210b26380434091926132618041))).map Grid.toRows)
private def box5674_12_gram26_run16 : Option (Grid 12) := box5674_12_gram26_run16Rows.map Grid.ofRows
private theorem box5674_12_gram26_run16_eq : (box5674_12_gram26_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b93260323210b26380434091926132618041)) = box5674_12_gram26_run16 := by decide +kernel

private def box5674_12_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram26_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b932))).map Grid.toRows)
private def box5674_12_gram26_run24 : Option (Grid 12) := box5674_12_gram26_run24Rows.map Grid.ofRows
private theorem box5674_12_gram26_run24_eq : (box5674_12_gram26_run16.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b932)) = box5674_12_gram26_run24 := by decide +kernel

private def box5674_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram26_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430))).map Grid.toRows)
private def box5674_12_gram26_run32 : Option (Grid 12) := box5674_12_gram26_run32Rows.map Grid.ofRows
private theorem box5674_12_gram26_run32_eq : (box5674_12_gram26_run24.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430)) = box5674_12_gram26_run32 := by decide +kernel

private def box5674_12_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram26_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3))).map Grid.toRows)
private def box5674_12_gram26_run40 : Option (Grid 12) := box5674_12_gram26_run40Rows.map Grid.ofRows
private theorem box5674_12_gram26_run40_eq : (box5674_12_gram26_run32.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3)) = box5674_12_gram26_run40 := by decide +kernel

private def box5674_12_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram26_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291))).map Grid.toRows)
private def box5674_12_gram26_run48 : Option (Grid 12) := box5674_12_gram26_run48Rows.map Grid.ofRows
private theorem box5674_12_gram26_run48_eq : (box5674_12_gram26_run40.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291)) = box5674_12_gram26_run48 := by decide +kernel

private def box5674_12_gram26_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram26_run48.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320))).map Grid.toRows)
private def box5674_12_gram26_run56 : Option (Grid 12) := box5674_12_gram26_run56Rows.map Grid.ofRows
private theorem box5674_12_gram26_run56_eq : (box5674_12_gram26_run48.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320)) = box5674_12_gram26_run56 := by decide +kernel

private def box5674_12_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram26_run56.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184))).map Grid.toRows)
private def box5674_12_gram26_run64 : Option (Grid 12) := box5674_12_gram26_run64Rows.map Grid.ofRows
private theorem box5674_12_gram26_run64_eq : (box5674_12_gram26_run56.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184)) = box5674_12_gram26_run64 := by decide +kernel

private def box5674_12_gram26_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram26_run64.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b2619261))).map Grid.toRows)
private def box5674_12_gram26_run72 : Option (Grid 12) := box5674_12_gram26_run72Rows.map Grid.ofRows
private theorem box5674_12_gram26_run72_eq : (box5674_12_gram26_run64.bind (run row5674Orientation.signs 8 0x72a5a295a2b37593729353b295b1ba91b961b2619261)) = box5674_12_gram26_run72 := by decide +kernel

private def box5674_12_gram26_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram26_run72.bind (run row5674Orientation.signs 3 0x72a5a295a2b3))).map Grid.toRows)
private def box5674_12_gram26_run80 : Option (Grid 12) := box5674_12_gram26_run80Rows.map Grid.ofRows
private theorem box5674_12_gram26_run80_eq : (box5674_12_gram26_run72.bind (run row5674Orientation.signs 3 0x72a5a295a2b3)) = box5674_12_gram26_run80 := by decide +kernel

private theorem box5674_12_gram26_run : box5674_12_gram25_left.bind (run row5674Orientation.signs 83 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b93260323210b2638043409192613261804140312190987051a9a697a397a097b3967693a293a19390638043b93243919031) = box5674_12_gram26_run80 :=
  run_from_eq row5674Orientation.signs 8 75 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b93260323210b2638043409192613261804140312190987051a9a697a397a097b3967693a293a19390638043b93243919031 box5674_12_gram26_run0_eq (run_from_eq row5674Orientation.signs 8 67 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b93260323210b2638043409192613261804140312190987051a9a697a397a097b396 box5674_12_gram26_run8_eq (run_from_eq row5674Orientation.signs 8 59 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b93260323210b26380434091926132618041 box5674_12_gram26_run16_eq (run_from_eq row5674Orientation.signs 8 51 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b932 box5674_12_gram26_run24_eq (run_from_eq row5674Orientation.signs 8 43 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430 box5674_12_gram26_run32_eq (run_from_eq row5674Orientation.signs 8 35 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3 box5674_12_gram26_run40_eq (run_from_eq row5674Orientation.signs 8 27 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291 box5674_12_gram26_run48_eq (run_from_eq row5674Orientation.signs 8 19 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320 box5674_12_gram26_run56_eq (run_from_eq row5674Orientation.signs 8 11 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184 box5674_12_gram26_run64_eq (run_from_eq row5674Orientation.signs 8 3 0x72a5a295a2b37593729353b295b1ba91b961b2619261 box5674_12_gram26_run72_eq (box5674_12_gram26_run80_eq))))))))))

def box5674_12_gram26 : Tree 12 := .close 83 0x72a5a295a2b37593729353b295b1ba91b961b26192613261b231b9215320321053a921b6b184a1b351b395a2b162b291a291b4305320b396a295b184b0625062b9326032b291926132612190b43032108194b184a1b3b162b062b9329261326121909870b430b0a6b3968194b263906395a2b062b93260323210b2638043409192613261804140312190987051a9a697a397a097b3967693a293a19390638043b93243919031
private theorem box5674_12_gram26_checked : box5674_12_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram26_run (by decide +kernel)

private def box5674_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram25_right.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b3963296a2958194a693b293a293a173a06395a2b062b932603240919261903198702130a697a39732967693b293a2939063))).map Grid.toRows)
private def box5674_12_gram27_run0 : Option (Grid 12) := box5674_12_gram27_run0Rows.map Grid.ofRows
private theorem box5674_12_gram27_run0_eq : (box5674_12_gram25_right.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b3963296a2958194a693b293a293a173a06395a2b062b932603240919261903198702130a697a39732967693b293a2939063)) = box5674_12_gram27_run0 := by decide +kernel

private def box5674_12_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram27_run0.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b3963296a2958194a693b293a293a173a06395a2b062b93260324091926190319870))).map Grid.toRows)
private def box5674_12_gram27_run8 : Option (Grid 12) := box5674_12_gram27_run8Rows.map Grid.ofRows
private theorem box5674_12_gram27_run8_eq : (box5674_12_gram27_run0.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b3963296a2958194a693b293a293a173a06395a2b062b93260324091926190319870)) = box5674_12_gram27_run8 := by decide +kernel

private def box5674_12_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram27_run8.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b3963296a2958194a693b293a293a173a063))).map Grid.toRows)
private def box5674_12_gram27_run16 : Option (Grid 12) := box5674_12_gram27_run16Rows.map Grid.ofRows
private theorem box5674_12_gram27_run16_eq : (box5674_12_gram27_run8.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b3963296a2958194a693b293a293a173a063)) = box5674_12_gram27_run16 := by decide +kernel

private def box5674_12_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram27_run16.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b396))).map Grid.toRows)
private def box5674_12_gram27_run24 : Option (Grid 12) := box5674_12_gram27_run24Rows.map Grid.ofRows
private theorem box5674_12_gram27_run24_eq : (box5674_12_gram27_run16.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b396)) = box5674_12_gram27_run24 := by decide +kernel

private def box5674_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram27_run24.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932))).map Grid.toRows)
private def box5674_12_gram27_run32 : Option (Grid 12) := box5674_12_gram27_run32Rows.map Grid.ofRows
private theorem box5674_12_gram27_run32_eq : (box5674_12_gram27_run24.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932)) = box5674_12_gram27_run32 := by decide +kernel

private def box5674_12_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram27_run32.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3))).map Grid.toRows)
private def box5674_12_gram27_run40 : Option (Grid 12) := box5674_12_gram27_run40Rows.map Grid.ofRows
private theorem box5674_12_gram27_run40_eq : (box5674_12_gram27_run32.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3)) = box5674_12_gram27_run40 := by decide +kernel

private def box5674_12_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram27_run40.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b09192619870))).map Grid.toRows)
private def box5674_12_gram27_run48 : Option (Grid 12) := box5674_12_gram27_run48Rows.map Grid.ofRows
private theorem box5674_12_gram27_run48_eq : (box5674_12_gram27_run40.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b09192619870)) = box5674_12_gram27_run48 := by decide +kernel

private def box5674_12_gram27_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram27_run48.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2))).map Grid.toRows)
private def box5674_12_gram27_run56 : Option (Grid 12) := box5674_12_gram27_run56Rows.map Grid.ofRows
private theorem box5674_12_gram27_run56_eq : (box5674_12_gram27_run48.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2)) = box5674_12_gram27_run56 := by decide +kernel

private def box5674_12_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram27_run56.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430))).map Grid.toRows)
private def box5674_12_gram27_run64 : Option (Grid 12) := box5674_12_gram27_run64Rows.map Grid.ofRows
private theorem box5674_12_gram27_run64_eq : (box5674_12_gram27_run56.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430)) = box5674_12_gram27_run64 := by decide +kernel

private def box5674_12_gram27_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram27_run64.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184))).map Grid.toRows)
private def box5674_12_gram27_run72 : Option (Grid 12) := box5674_12_gram27_run72Rows.map Grid.ofRows
private theorem box5674_12_gram27_run72_eq : (box5674_12_gram27_run64.bind (run row5674Orientation.signs 8 0x62b1b291b9619231b921213092103210329721b672a5a295b184)) = box5674_12_gram27_run72 := by decide +kernel

private def box5674_12_gram27_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram27_run72.bind (run row5674Orientation.signs 5 0x62b1b291b9619231b921))).map Grid.toRows)
private def box5674_12_gram27_run80 : Option (Grid 12) := box5674_12_gram27_run80Rows.map Grid.ofRows
private theorem box5674_12_gram27_run80_eq : (box5674_12_gram27_run72.bind (run row5674Orientation.signs 5 0x62b1b291b9619231b921)) = box5674_12_gram27_run80 := by decide +kernel

private theorem box5674_12_gram27_run : box5674_12_gram25_right.bind (run row5674Orientation.signs 85 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b3963296a2958194a693b293a293a173a06395a2b062b932603240919261903198702130a697a39732967693b293a2939063) = box5674_12_gram27_run80 :=
  run_from_eq row5674Orientation.signs 8 77 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b3963296a2958194a693b293a293a173a06395a2b062b932603240919261903198702130a697a39732967693b293a2939063 box5674_12_gram27_run0_eq (run_from_eq row5674Orientation.signs 8 69 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b3963296a2958194a693b293a293a173a06395a2b062b93260324091926190319870 box5674_12_gram27_run8_eq (run_from_eq row5674Orientation.signs 8 61 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b3963296a2958194a693b293a293a173a063 box5674_12_gram27_run16_eq (run_from_eq row5674Orientation.signs 8 53 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b396 box5674_12_gram27_run24_eq (run_from_eq row5674Orientation.signs 8 45 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932 box5674_12_gram27_run32_eq (run_from_eq row5674Orientation.signs 8 37 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3 box5674_12_gram27_run40_eq (run_from_eq row5674Orientation.signs 8 29 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b09192619870 box5674_12_gram27_run48_eq (run_from_eq row5674Orientation.signs 8 21 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2 box5674_12_gram27_run56_eq (run_from_eq row5674Orientation.signs 8 13 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430 box5674_12_gram27_run64_eq (run_from_eq row5674Orientation.signs 8 5 0x62b1b291b9619231b921213092103210329721b672a5a295b184 box5674_12_gram27_run72_eq (box5674_12_gram27_run80_eq))))))))))

def box5674_12_gram27 : Tree 12 := .close 85 0x62b1b291b9619231b921213092103210329721b672a5a295b184a2b3b2a3ba937293b162b9327590b430213032108194a2b3b2a3ba93906395a2b0625062b9326032a291b0919261987021303210b0a6b3963296a295b184a1b3b2a3ba93a293906395a26592b162b932a13260329261b43021303210b0a6b3963296a2958194a693b293a293a173a06395a2b062b932603240919261903198702130a697a39732967693b293a2939063
private theorem box5674_12_gram27_checked : box5674_12_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram27_run (by decide +kernel)

def box5674_12_gram25 : Tree 12 := .split 7 0x8041819440318043439140919261 3 9 (-149302714259704) box5674_12_gram26 box5674_12_gram27
private theorem box5674_12_gram25_checked : box5674_12_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram25_run box5674_12_gram25_left_eq box5674_12_gram25_right_eq box5674_12_gram26_checked box5674_12_gram27_checked

private def box5674_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram24_right.bind (run row5674Orientation.signs 5 0x98708041403180434391))).map Grid.toRows)
private def box5674_12_gram28_run0 : Option (Grid 12) := box5674_12_gram28_run0Rows.map Grid.ofRows
private theorem box5674_12_gram28_run0_eq : (box5674_12_gram24_right.bind (run row5674Orientation.signs 5 0x98708041403180434391)) = box5674_12_gram28_run0 := by decide +kernel

private theorem box5674_12_gram28_run : box5674_12_gram24_right.bind (run row5674Orientation.signs 5 0x98708041403180434391) = box5674_12_gram28_run0 :=
  box5674_12_gram28_run0_eq

private def box5674_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram28_run0 0 0 3 9 (-149302714259704) false).map Grid.toRows)
private def box5674_12_gram28_left : Option (Grid 12) := box5674_12_gram28_leftRows.map Grid.ofRows
private theorem box5674_12_gram28_left_eq : splitChild? row5674Orientation.signs box5674_12_gram28_run0 0 0 3 9 (-149302714259704) false = box5674_12_gram28_left := by decide +kernel

private def box5674_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram28_run0 0 0 3 9 (-149302714259704) true).map Grid.toRows)
private def box5674_12_gram28_right : Option (Grid 12) := box5674_12_gram28_rightRows.map Grid.ofRows
private theorem box5674_12_gram28_right_eq : splitChild? row5674Orientation.signs box5674_12_gram28_run0 0 0 3 9 (-149302714259704) true = box5674_12_gram28_right := by decide +kernel

private def box5674_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram28_left.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b184619391737163804395a25062a29180412190b430a697a397a097b0a6b396a1768194a6937693a1937193609391739063b932439140919031))).map Grid.toRows)
private def box5674_12_gram29_run0 : Option (Grid 12) := box5674_12_gram29_run0Rows.map Grid.ofRows
private theorem box5674_12_gram29_run0_eq : (box5674_12_gram28_left.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b184619391737163804395a25062a29180412190b430a697a397a097b0a6b396a1768194a6937693a1937193609391739063b932439140919031)) = box5674_12_gram29_run0 := by decide +kernel

private def box5674_12_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram29_run0.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b184619391737163804395a25062a29180412190b430a697a397a097b0a6b396a1768194a6937693a193))).map Grid.toRows)
private def box5674_12_gram29_run8 : Option (Grid 12) := box5674_12_gram29_run8Rows.map Grid.ofRows
private theorem box5674_12_gram29_run8_eq : (box5674_12_gram29_run0.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b184619391737163804395a25062a29180412190b430a697a397a097b0a6b396a1768194a6937693a193)) = box5674_12_gram29_run8 := by decide +kernel

private def box5674_12_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram29_run8.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b184619391737163804395a25062a29180412190b430a697a397))).map Grid.toRows)
private def box5674_12_gram29_run16 : Option (Grid 12) := box5674_12_gram29_run16Rows.map Grid.ofRows
private theorem box5674_12_gram29_run16_eq : (box5674_12_gram29_run8.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b184619391737163804395a25062a29180412190b430a697a397)) = box5674_12_gram29_run16 := by decide +kernel

private def box5674_12_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram29_run16.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b1846193917371638043))).map Grid.toRows)
private def box5674_12_gram29_run24 : Option (Grid 12) := box5674_12_gram29_run24Rows.map Grid.ofRows
private theorem box5674_12_gram29_run24_eq : (box5674_12_gram29_run16.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b1846193917371638043)) = box5674_12_gram29_run24 := by decide +kernel

private def box5674_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram29_run24.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a2914291409132619031429021909870))).map Grid.toRows)
private def box5674_12_gram29_run32 : Option (Grid 12) := box5674_12_gram29_run32Rows.map Grid.ofRows
private theorem box5674_12_gram29_run32_eq : (box5674_12_gram29_run24.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a2914291409132619031429021909870)) = box5674_12_gram29_run32 := by decide +kernel

private def box5674_12_gram29_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram29_run32.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291))).map Grid.toRows)
private def box5674_12_gram29_run40 : Option (Grid 12) := box5674_12_gram29_run40Rows.map Grid.ofRows
private theorem box5674_12_gram29_run40_eq : (box5674_12_gram29_run32.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291)) = box5674_12_gram29_run40 := by decide +kernel

private def box5674_12_gram29_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram29_run40.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093))).map Grid.toRows)
private def box5674_12_gram29_run48 : Option (Grid 12) := box5674_12_gram29_run48Rows.map Grid.ofRows
private theorem box5674_12_gram29_run48_eq : (box5674_12_gram29_run40.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093)) = box5674_12_gram29_run48 := by decide +kernel

private def box5674_12_gram29_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram29_run48.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190))).map Grid.toRows)
private def box5674_12_gram29_run56 : Option (Grid 12) := box5674_12_gram29_run56Rows.map Grid.ofRows
private theorem box5674_12_gram29_run56_eq : (box5674_12_gram29_run48.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190)) = box5674_12_gram29_run56 := by decide +kernel

private def box5674_12_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram29_run56.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b3))).map Grid.toRows)
private def box5674_12_gram29_run64 : Option (Grid 12) := box5674_12_gram29_run64Rows.map Grid.ofRows
private theorem box5674_12_gram29_run64_eq : (box5674_12_gram29_run56.bind (run row5674Orientation.signs 8 0xba91ba21b921b23021303210329721b672a5a295b184a1b3)) = box5674_12_gram29_run64 := by decide +kernel

private def box5674_12_gram29_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram29_run64.bind (run row5674Orientation.signs 4 0xba91ba21b921b230))).map Grid.toRows)
private def box5674_12_gram29_run72 : Option (Grid 12) := box5674_12_gram29_run72Rows.map Grid.ofRows
private theorem box5674_12_gram29_run72_eq : (box5674_12_gram29_run64.bind (run row5674Orientation.signs 4 0xba91ba21b921b230)) = box5674_12_gram29_run72 := by decide +kernel

private theorem box5674_12_gram29_run : box5674_12_gram28_left.bind (run row5674Orientation.signs 76 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b184619391737163804395a25062a29180412190b430a697a397a097b0a6b396a1768194a6937693a1937193609391739063b932439140919031) = box5674_12_gram29_run72 :=
  run_from_eq row5674Orientation.signs 8 68 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b184619391737163804395a25062a29180412190b430a697a397a097b0a6b396a1768194a6937693a1937193609391739063b932439140919031 box5674_12_gram29_run0_eq (run_from_eq row5674Orientation.signs 8 60 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b184619391737163804395a25062a29180412190b430a697a397a097b0a6b396a1768194a6937693a193 box5674_12_gram29_run8_eq (run_from_eq row5674Orientation.signs 8 52 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b184619391737163804395a25062a29180412190b430a697a397 box5674_12_gram29_run16_eq (run_from_eq row5674Orientation.signs 8 44 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b1846193917371638043 box5674_12_gram29_run24_eq (run_from_eq row5674Orientation.signs 8 36 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a2914291409132619031429021909870 box5674_12_gram29_run32_eq (run_from_eq row5674Orientation.signs 8 28 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291 box5674_12_gram29_run40_eq (run_from_eq row5674Orientation.signs 8 20 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093 box5674_12_gram29_run48_eq (run_from_eq row5674Orientation.signs 8 12 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190 box5674_12_gram29_run56_eq (run_from_eq row5674Orientation.signs 8 4 0xba91ba21b921b23021303210329721b672a5a295b184a1b3 box5674_12_gram29_run64_eq (box5674_12_gram29_run72_eq)))))))))

def box5674_12_gram29 : Tree 12 := .close 76 0xba91ba21b921b23021303210329721b672a5a295b184a1b37293b04395a2b162b062a29175902190b4303210b0a6b396a2958194a1b36093b24395a2b162b062b932a6914391b291a29142914091326190314290219098703210a176a295b184619391737163804395a25062a29180412190b430a697a397a097b0a6b396a1768194a6937693a1937193609391739063b932439140919031
private theorem box5674_12_gram29_checked : box5674_12_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram28_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram29_run (by decide +kernel)

private def box5674_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram28_right.bind (run row5674Orientation.signs 8 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3ba93b29395a2b9322130a397b3963296a293b932))).map Grid.toRows)
private def box5674_12_gram30_run0 : Option (Grid 12) := box5674_12_gram30_run0Rows.map Grid.ofRows
private theorem box5674_12_gram30_run0_eq : (box5674_12_gram28_right.bind (run row5674Orientation.signs 8 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3ba93b29395a2b9322130a397b3963296a293b932)) = box5674_12_gram30_run0 := by decide +kernel

private def box5674_12_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram30_run0.bind (run row5674Orientation.signs 8 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3ba93b293))).map Grid.toRows)
private def box5674_12_gram30_run8 : Option (Grid 12) := box5674_12_gram30_run8Rows.map Grid.ofRows
private theorem box5674_12_gram30_run8_eq : (box5674_12_gram30_run0.bind (run row5674Orientation.signs 8 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3ba93b293)) = box5674_12_gram30_run8 := by decide +kernel

private def box5674_12_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram30_run8.bind (run row5674Orientation.signs 8 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2))).map Grid.toRows)
private def box5674_12_gram30_run16 : Option (Grid 12) := box5674_12_gram30_run16Rows.map Grid.ofRows
private theorem box5674_12_gram30_run16_eq : (box5674_12_gram30_run8.bind (run row5674Orientation.signs 8 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2)) = box5674_12_gram30_run16 := by decide +kernel

private def box5674_12_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram30_run16.bind (run row5674Orientation.signs 8 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_12_gram30_run24 : Option (Grid 12) := box5674_12_gram30_run24Rows.map Grid.ofRows
private theorem box5674_12_gram30_run24_eq : (box5674_12_gram30_run16.bind (run row5674Orientation.signs 8 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b932)) = box5674_12_gram30_run24 := by decide +kernel

private def box5674_12_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram30_run24.bind (run row5674Orientation.signs 8 0xa295a2b3b2a3ba93906395a2b9326032))).map Grid.toRows)
private def box5674_12_gram30_run32 : Option (Grid 12) := box5674_12_gram30_run32Rows.map Grid.ofRows
private theorem box5674_12_gram30_run32_eq : (box5674_12_gram30_run24.bind (run row5674Orientation.signs 8 0xa295a2b3b2a3ba93906395a2b9326032)) = box5674_12_gram30_run32 := by decide +kernel

private theorem box5674_12_gram30_run : box5674_12_gram28_right.bind (run row5674Orientation.signs 40 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3ba93b29395a2b9322130a397b3963296a293b932) = box5674_12_gram30_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3ba93b29395a2b9322130a397b3963296a293b932 box5674_12_gram30_run0_eq (run_from_eq row5674Orientation.signs 8 24 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3ba93b293 box5674_12_gram30_run8_eq (run_from_eq row5674Orientation.signs 8 16 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2 box5674_12_gram30_run16_eq (run_from_eq row5674Orientation.signs 8 8 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b932 box5674_12_gram30_run24_eq (box5674_12_gram30_run32_eq))))

private def box5674_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram30_run32 0 0 7 9 (-128964504984311) false).map Grid.toRows)
private def box5674_12_gram30_left : Option (Grid 12) := box5674_12_gram30_leftRows.map Grid.ofRows
private theorem box5674_12_gram30_left_eq : splitChild? row5674Orientation.signs box5674_12_gram30_run32 0 0 7 9 (-128964504984311) false = box5674_12_gram30_left := by decide +kernel

private def box5674_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_12_gram30_run32 0 0 7 9 (-128964504984311) true).map Grid.toRows)
private def box5674_12_gram30_right : Option (Grid 12) := box5674_12_gram30_rightRows.map Grid.ofRows
private theorem box5674_12_gram30_right_eq : splitChild? row5674Orientation.signs box5674_12_gram30_run32 0 0 7 9 (-128964504984311) true = box5674_12_gram30_right := by decide +kernel

private def box5674_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram30_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3b2a3ba9395a2b3a2ba52a2b3b2a3a397))).map Grid.toRows)
private def box5674_12_gram31_run0 : Option (Grid 12) := box5674_12_gram31_run0Rows.map Grid.ofRows
private theorem box5674_12_gram31_run0_eq : (box5674_12_gram30_left.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3b2a3ba9395a2b3a2ba52a2b3b2a3a397)) = box5674_12_gram31_run0 := by decide +kernel

private def box5674_12_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram31_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3))).map Grid.toRows)
private def box5674_12_gram31_run8 : Option (Grid 12) := box5674_12_gram31_run8Rows.map Grid.ofRows
private theorem box5674_12_gram31_run8_eq : (box5674_12_gram31_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3)) = box5674_12_gram31_run8 := by decide +kernel

private def box5674_12_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram31_run8.bind (run row5674Orientation.signs 2 0x329692a5))).map Grid.toRows)
private def box5674_12_gram31_run16 : Option (Grid 12) := box5674_12_gram31_run16Rows.map Grid.ofRows
private theorem box5674_12_gram31_run16_eq : (box5674_12_gram31_run8.bind (run row5674Orientation.signs 2 0x329692a5)) = box5674_12_gram31_run16 := by decide +kernel

private theorem box5674_12_gram31_run : box5674_12_gram30_left.bind (run row5674Orientation.signs 18 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3b2a3ba9395a2b3a2ba52a2b3b2a3a397) = box5674_12_gram31_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3b2a3ba9395a2b3a2ba52a2b3b2a3a397 box5674_12_gram31_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3 box5674_12_gram31_run8_eq (box5674_12_gram31_run16_eq))

def box5674_12_gram31 : Tree 12 := .close 18 0x329692a5a2b3b2a3b3a2ba32329692a5a295a2b3b2a3ba9395a2b3a2ba52a2b3b2a3a397
private theorem box5674_12_gram31_checked : box5674_12_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box5674_12_gram31_run (by decide +kernel)

private def box5674_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram30_right.bind (run row5674Orientation.signs 8 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3b9a3b2a3ba9395a250a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b932a397b396a295a2b3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_12_gram32_run0 : Option (Grid 12) := box5674_12_gram32_run0Rows.map Grid.ofRows
private theorem box5674_12_gram32_run0_eq : (box5674_12_gram30_right.bind (run row5674Orientation.signs 8 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3b9a3b2a3ba9395a250a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b932a397b396a295a2b3b2a3ba9395a2b932)) = box5674_12_gram32_run0 := by decide +kernel

private def box5674_12_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram32_run0.bind (run row5674Orientation.signs 8 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3b9a3b2a3ba9395a250a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b932))).map Grid.toRows)
private def box5674_12_gram32_run8 : Option (Grid 12) := box5674_12_gram32_run8Rows.map Grid.ofRows
private theorem box5674_12_gram32_run8_eq : (box5674_12_gram32_run0.bind (run row5674Orientation.signs 8 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3b9a3b2a3ba9395a250a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b932)) = box5674_12_gram32_run8 := by decide +kernel

private def box5674_12_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram32_run8.bind (run row5674Orientation.signs 8 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3b9a3b2a3ba9395a250a2b93292b6b396))).map Grid.toRows)
private def box5674_12_gram32_run16 : Option (Grid 12) := box5674_12_gram32_run16Rows.map Grid.ofRows
private theorem box5674_12_gram32_run16_eq : (box5674_12_gram32_run8.bind (run row5674Orientation.signs 8 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3b9a3b2a3ba9395a250a2b93292b6b396)) = box5674_12_gram32_run16 := by decide +kernel

private def box5674_12_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram32_run16.bind (run row5674Orientation.signs 8 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3))).map Grid.toRows)
private def box5674_12_gram32_run24 : Option (Grid 12) := box5674_12_gram32_run24Rows.map Grid.ofRows
private theorem box5674_12_gram32_run24_eq : (box5674_12_gram32_run16.bind (run row5674Orientation.signs 8 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3)) = box5674_12_gram32_run24 := by decide +kernel

private def box5674_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram32_run24.bind (run row5674Orientation.signs 8 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2))).map Grid.toRows)
private def box5674_12_gram32_run32 : Option (Grid 12) := box5674_12_gram32_run32Rows.map Grid.ofRows
private theorem box5674_12_gram32_run32_eq : (box5674_12_gram32_run24.bind (run row5674Orientation.signs 8 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2)) = box5674_12_gram32_run32 := by decide +kernel

private def box5674_12_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram32_run32.bind (run row5674Orientation.signs 8 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5))).map Grid.toRows)
private def box5674_12_gram32_run40 : Option (Grid 12) := box5674_12_gram32_run40Rows.map Grid.ofRows
private theorem box5674_12_gram32_run40_eq : (box5674_12_gram32_run32.bind (run row5674Orientation.signs 8 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5)) = box5674_12_gram32_run40 := by decide +kernel

private def box5674_12_gram32_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_12_gram32_run40.bind (run row5674Orientation.signs 5 0x3120329792a572a5a2b3))).map Grid.toRows)
private def box5674_12_gram32_run48 : Option (Grid 12) := box5674_12_gram32_run48Rows.map Grid.ofRows
private theorem box5674_12_gram32_run48_eq : (box5674_12_gram32_run40.bind (run row5674Orientation.signs 5 0x3120329792a572a5a2b3)) = box5674_12_gram32_run48 := by decide +kernel

private theorem box5674_12_gram32_run : box5674_12_gram30_right.bind (run row5674Orientation.signs 53 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3b9a3b2a3ba9395a250a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b932a397b396a295a2b3b2a3ba9395a2b932) = box5674_12_gram32_run48 :=
  run_from_eq row5674Orientation.signs 8 45 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3b9a3b2a3ba9395a250a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b932a397b396a295a2b3b2a3ba9395a2b932 box5674_12_gram32_run0_eq (run_from_eq row5674Orientation.signs 8 37 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3b9a3b2a3ba9395a250a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b932 box5674_12_gram32_run8_eq (run_from_eq row5674Orientation.signs 8 29 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3b9a3b2a3ba9395a250a2b93292b6b396 box5674_12_gram32_run16_eq (run_from_eq row5674Orientation.signs 8 21 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3 box5674_12_gram32_run24_eq (run_from_eq row5674Orientation.signs 8 13 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2 box5674_12_gram32_run32_eq (run_from_eq row5674Orientation.signs 8 5 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5 box5674_12_gram32_run40_eq (box5674_12_gram32_run48_eq))))))

def box5674_12_gram32 : Tree 12 := .close 53 0x3120329792a572a5a2b3ba3275903210a297329792b6b39672a5a295a2b3b9a3b2a3ba93729395a250a2b9327590213092b6b3963296a295a2b3b9a3b2a3ba9395a250a2b93292b6b396a295a2b3b9a3b2a3ba93a06395a2b932a397b396a295a2b3b2a3ba9395a2b932
private theorem box5674_12_gram32_checked : box5674_12_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box5674_12_gram32_run (by decide +kernel)

def box5674_12_gram30 : Tree 12 := .split 40 0xa295a2b3b2a3ba93906395a2b93260323210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3ba93b29395a2b9322130a397b3963296a293b932 7 9 (-128964504984311) box5674_12_gram31 box5674_12_gram32
private theorem box5674_12_gram30_checked : box5674_12_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram28_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram30_run box5674_12_gram30_left_eq box5674_12_gram30_right_eq box5674_12_gram31_checked box5674_12_gram32_checked

def box5674_12_gram28 : Tree 12 := .split 5 0x98708041403180434391 3 9 (-149302714259704) box5674_12_gram29 box5674_12_gram30
private theorem box5674_12_gram28_checked : box5674_12_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram28_run box5674_12_gram28_left_eq box5674_12_gram28_right_eq box5674_12_gram29_checked box5674_12_gram30_checked

def box5674_12_gram24 : Tree 12 := .split 5 0x7163a063a697a3977693 1 9 (47077777583876) box5674_12_gram25 box5674_12_gram28
private theorem box5674_12_gram24_checked : box5674_12_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram24_run box5674_12_gram24_left_eq box5674_12_gram24_right_eq box5674_12_gram25_checked box5674_12_gram28_checked

def box5674_12_gram16 : Tree 12 := .split 4 0xb062b29372939063 7 9 (-140339654262072) box5674_12_gram17 box5674_12_gram24
private theorem box5674_12_gram16_checked : box5674_12_gram16.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box5674_12_gram16_run box5674_12_gram16_left_eq box5674_12_gram16_right_eq box5674_12_gram17_checked box5674_12_gram24_checked

def box5674_12_gram14 : Tree 12 := .split 0 0x0 3 9 (-169065326149349) box5674_12_gram15 box5674_12_gram16
theorem box5674_12_gram14_checked : box5674_12_gram14.checkToFrom row5674Orientation.signs (fun _ => false) box5674_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box5674_12_gram14_run box5674_12_gram14_left_eq box5674_12_gram14_right_eq box5674_12_gram15_checked box5674_12_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
