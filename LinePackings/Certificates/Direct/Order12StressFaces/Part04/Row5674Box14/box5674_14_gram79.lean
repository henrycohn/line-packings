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
private theorem box5674_14_gram79_run : box5674_14_gram53_right.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram53_right :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram53_right

private def box5674_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram53_right 0 0 7 9 (-96485009565134) false).map Grid.toRows)
private def box5674_14_gram79_left : Option (Grid 12) := box5674_14_gram79_leftRows.map Grid.ofRows
private theorem box5674_14_gram79_left_eq : splitChild? row5674Orientation.signs box5674_14_gram53_right 0 0 7 9 (-96485009565134) false = box5674_14_gram79_left := by decide +kernel

private def box5674_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram53_right 0 0 7 9 (-96485009565134) true).map Grid.toRows)
private def box5674_14_gram79_right : Option (Grid 12) := box5674_14_gram79_rightRows.map Grid.ofRows
private theorem box5674_14_gram79_right_eq : splitChild? row5674Orientation.signs box5674_14_gram53_right 0 0 7 9 (-96485009565134) true = box5674_14_gram79_right := by decide +kernel

private theorem box5674_14_gram80_run : box5674_14_gram79_left.bind (run row5674Orientation.signs 0 0x0) = box5674_14_gram79_left :=
  run_from_zero row5674Orientation.signs 0 box5674_14_gram79_left

private def box5674_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram79_left 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5674_14_gram80_left : Option (Grid 12) := box5674_14_gram80_leftRows.map Grid.ofRows
private theorem box5674_14_gram80_left_eq : splitChild? row5674Orientation.signs box5674_14_gram79_left 0 0 3 9 (-149939572190111) false = box5674_14_gram80_left := by decide +kernel

private def box5674_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram79_left 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5674_14_gram80_right : Option (Grid 12) := box5674_14_gram80_rightRows.map Grid.ofRows
private theorem box5674_14_gram80_right_eq : splitChild? row5674Orientation.signs box5674_14_gram79_left 0 0 3 9 (-149939572190111) true = box5674_14_gram80_right := by decide +kernel

private def box5674_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram80_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram81_run0 : Option (Grid 12) := box5674_14_gram81_run0Rows.map Grid.ofRows
private theorem box5674_14_gram81_run0_eq : (box5674_14_gram80_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram81_run0 := by decide +kernel

private theorem box5674_14_gram81_run : box5674_14_gram80_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram81_run0 :=
  box5674_14_gram81_run0_eq

def box5674_14_gram81 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram81_checked : box5674_14_gram81.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram81_run (by decide +kernel)

private def box5674_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram80_right.bind (run row5674Orientation.signs 8 0x60323210b2935062603243914091903121303210917371632130329676939063))).map Grid.toRows)
private def box5674_14_gram82_run0 : Option (Grid 12) := box5674_14_gram82_run0Rows.map Grid.ofRows
private theorem box5674_14_gram82_run0_eq : (box5674_14_gram80_right.bind (run row5674Orientation.signs 8 0x60323210b2935062603243914091903121303210917371632130329676939063)) = box5674_14_gram82_run0 := by decide +kernel

private def box5674_14_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram82_run0.bind (run row5674Orientation.signs 8 0x60323210b29350626032439140919031))).map Grid.toRows)
private def box5674_14_gram82_run8 : Option (Grid 12) := box5674_14_gram82_run8Rows.map Grid.ofRows
private theorem box5674_14_gram82_run8_eq : (box5674_14_gram82_run0.bind (run row5674Orientation.signs 8 0x60323210b29350626032439140919031)) = box5674_14_gram82_run8 := by decide +kernel

private theorem box5674_14_gram82_run : box5674_14_gram80_right.bind (run row5674Orientation.signs 16 0x60323210b2935062603243914091903121303210917371632130329676939063) = box5674_14_gram82_run8 :=
  run_from_eq row5674Orientation.signs 8 8 0x60323210b2935062603243914091903121303210917371632130329676939063 box5674_14_gram82_run0_eq (box5674_14_gram82_run8_eq)

private def box5674_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram82_run8 0 0 7 9 (-107769450782871) false).map Grid.toRows)
private def box5674_14_gram82_left : Option (Grid 12) := box5674_14_gram82_leftRows.map Grid.ofRows
private theorem box5674_14_gram82_left_eq : splitChild? row5674Orientation.signs box5674_14_gram82_run8 0 0 7 9 (-107769450782871) false = box5674_14_gram82_left := by decide +kernel

private def box5674_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram82_run8 0 0 7 9 (-107769450782871) true).map Grid.toRows)
private def box5674_14_gram82_right : Option (Grid 12) := box5674_14_gram82_rightRows.map Grid.ofRows
private theorem box5674_14_gram82_right_eq : splitChild? row5674Orientation.signs box5674_14_gram82_run8 0 0 7 9 (-107769450782871) true = box5674_14_gram82_right := by decide +kernel

private def box5674_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram82_left.bind (run row5674Orientation.signs 8 0xb2a3ba93b396a295b9a3b0a6b396a293a063b062b932a697a397))).map Grid.toRows)
private def box5674_14_gram83_run0 : Option (Grid 12) := box5674_14_gram83_run0Rows.map Grid.ofRows
private theorem box5674_14_gram83_run0_eq : (box5674_14_gram82_left.bind (run row5674Orientation.signs 8 0xb2a3ba93b396a295b9a3b0a6b396a293a063b062b932a697a397)) = box5674_14_gram83_run0 := by decide +kernel

private def box5674_14_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram83_run0.bind (run row5674Orientation.signs 5 0xb2a3ba93b396a295b9a3))).map Grid.toRows)
private def box5674_14_gram83_run8 : Option (Grid 12) := box5674_14_gram83_run8Rows.map Grid.ofRows
private theorem box5674_14_gram83_run8_eq : (box5674_14_gram83_run0.bind (run row5674Orientation.signs 5 0xb2a3ba93b396a295b9a3)) = box5674_14_gram83_run8 := by decide +kernel

private theorem box5674_14_gram83_run : box5674_14_gram82_left.bind (run row5674Orientation.signs 13 0xb2a3ba93b396a295b9a3b0a6b396a293a063b062b932a697a397) = box5674_14_gram83_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0xb2a3ba93b396a295b9a3b0a6b396a293a063b062b932a697a397 box5674_14_gram83_run0_eq (box5674_14_gram83_run8_eq)

private def box5674_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram83_run8 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5674_14_gram83_left : Option (Grid 12) := box5674_14_gram83_leftRows.map Grid.ofRows
private theorem box5674_14_gram83_left_eq : splitChild? row5674Orientation.signs box5674_14_gram83_run8 0 0 3 9 (-140041263931378) false = box5674_14_gram83_left := by decide +kernel

private def box5674_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram83_run8 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5674_14_gram83_right : Option (Grid 12) := box5674_14_gram83_rightRows.map Grid.ofRows
private theorem box5674_14_gram83_right_eq : splitChild? row5674Orientation.signs box5674_14_gram83_run8 0 0 3 9 (-140041263931378) true = box5674_14_gram83_right := by decide +kernel

private def box5674_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram83_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram84_run0 : Option (Grid 12) := box5674_14_gram84_run0Rows.map Grid.ofRows
private theorem box5674_14_gram84_run0_eq : (box5674_14_gram83_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram84_run0 := by decide +kernel

private theorem box5674_14_gram84_run : box5674_14_gram83_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram84_run0 :=
  box5674_14_gram84_run0_eq

def box5674_14_gram84 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram84_checked : box5674_14_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram84_run (by decide +kernel)

private def box5674_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram83_right.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b932603243914091b43021305320321053a974b8a39792b6b0a6b796b3963296b9a3a6937693b2939173906395a2b062b932b4302130))).map Grid.toRows)
private def box5674_14_gram85_run0 : Option (Grid 12) := box5674_14_gram85_run0Rows.map Grid.ofRows
private theorem box5674_14_gram85_run0_eq : (box5674_14_gram83_right.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b932603243914091b43021305320321053a974b8a39792b6b0a6b796b3963296b9a3a6937693b2939173906395a2b062b932b4302130)) = box5674_14_gram85_run0 := by decide +kernel

private def box5674_14_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram85_run0.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b932603243914091b43021305320321053a974b8a39792b6b0a6b796b3963296b9a3a6937693))).map Grid.toRows)
private def box5674_14_gram85_run8 : Option (Grid 12) := box5674_14_gram85_run8Rows.map Grid.ofRows
private theorem box5674_14_gram85_run8_eq : (box5674_14_gram85_run0.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b932603243914091b43021305320321053a974b8a39792b6b0a6b796b3963296b9a3a6937693)) = box5674_14_gram85_run8 := by decide +kernel

private def box5674_14_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram85_run8.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b932603243914091b43021305320321053a974b8a397))).map Grid.toRows)
private def box5674_14_gram85_run16 : Option (Grid 12) := box5674_14_gram85_run16Rows.map Grid.ofRows
private theorem box5674_14_gram85_run16_eq : (box5674_14_gram85_run8.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b932603243914091b43021305320321053a974b8a397)) = box5674_14_gram85_run16 := by decide +kernel

private def box5674_14_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram85_run16.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b93260324391))).map Grid.toRows)
private def box5674_14_gram85_run24 : Option (Grid 12) := box5674_14_gram85_run24Rows.map Grid.ofRows
private theorem box5674_14_gram85_run24_eq : (box5674_14_gram85_run16.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b93260324391)) = box5674_14_gram85_run24 := by decide +kernel

private def box5674_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram85_run24.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3))).map Grid.toRows)
private def box5674_14_gram85_run32 : Option (Grid 12) := box5674_14_gram85_run32Rows.map Grid.ofRows
private theorem box5674_14_gram85_run32_eq : (box5674_14_gram85_run24.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3)) = box5674_14_gram85_run32 := by decide +kernel

private def box5674_14_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram85_run32.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796))).map Grid.toRows)
private def box5674_14_gram85_run40 : Option (Grid 12) := box5674_14_gram85_run40Rows.map Grid.ofRows
private theorem box5674_14_gram85_run40_eq : (box5674_14_gram85_run32.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796)) = box5674_14_gram85_run40 := by decide +kernel

private def box5674_14_gram85_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram85_run40.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2))).map Grid.toRows)
private def box5674_14_gram85_run48 : Option (Grid 12) := box5674_14_gram85_run48Rows.map Grid.ofRows
private theorem box5674_14_gram85_run48_eq : (box5674_14_gram85_run40.bind (run row5674Orientation.signs 8 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2)) = box5674_14_gram85_run48 := by decide +kernel

private def box5674_14_gram85_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram85_run48.bind (run row5674Orientation.signs 6 0x3210329721b6b2a592a572a5))).map Grid.toRows)
private def box5674_14_gram85_run56 : Option (Grid 12) := box5674_14_gram85_run56Rows.map Grid.ofRows
private theorem box5674_14_gram85_run56_eq : (box5674_14_gram85_run48.bind (run row5674Orientation.signs 6 0x3210329721b6b2a592a572a5)) = box5674_14_gram85_run56 := by decide +kernel

private theorem box5674_14_gram85_run : box5674_14_gram83_right.bind (run row5674Orientation.signs 62 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b932603243914091b43021305320321053a974b8a39792b6b0a6b796b3963296b9a3a6937693b2939173906395a2b062b932b4302130) = box5674_14_gram85_run56 :=
  run_from_eq row5674Orientation.signs 8 54 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b932603243914091b43021305320321053a974b8a39792b6b0a6b796b3963296b9a3a6937693b2939173906395a2b062b932b4302130 box5674_14_gram85_run0_eq (run_from_eq row5674Orientation.signs 8 46 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b932603243914091b43021305320321053a974b8a39792b6b0a6b796b3963296b9a3a6937693 box5674_14_gram85_run8_eq (run_from_eq row5674Orientation.signs 8 38 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b932603243914091b43021305320321053a974b8a397 box5674_14_gram85_run16_eq (run_from_eq row5674Orientation.signs 8 30 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b93260324391 box5674_14_gram85_run24_eq (run_from_eq row5674Orientation.signs 8 22 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3 box5674_14_gram85_run32_eq (run_from_eq row5674Orientation.signs 8 14 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796 box5674_14_gram85_run40_eq (run_from_eq row5674Orientation.signs 8 6 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2 box5674_14_gram85_run48_eq (box5674_14_gram85_run56_eq)))))))

def box5674_14_gram85 : Tree 12 := .close 62 0x3210329721b6b2a592a572a5a295b1848174a2b3b2a3a293729395a2ba327590b4302130321074b892b6b796b3963296a295b07495b3a2b3b9a3b2a3ba93b7937163b0625062b932603243914091b43021305320321053a974b8a39792b6b0a6b796b3963296b9a3a6937693b2939173906395a2b062b932b4302130
private theorem box5674_14_gram85_checked : box5674_14_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram85_run (by decide +kernel)

def box5674_14_gram83 : Tree 12 := .split 13 0xb2a3ba93b396a295b9a3b0a6b396a293a063b062b932a697a397 3 9 (-140041263931378) box5674_14_gram84 box5674_14_gram85
private theorem box5674_14_gram83_checked : box5674_14_gram83.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram83_run box5674_14_gram83_left_eq box5674_14_gram83_right_eq box5674_14_gram84_checked box5674_14_gram85_checked

private def box5674_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram82_right.bind (run row5674Orientation.signs 8 0xb430a097b396b0737163a063b062439140919031a397b79676939173b932))).map Grid.toRows)
private def box5674_14_gram86_run0 : Option (Grid 12) := box5674_14_gram86_run0Rows.map Grid.ofRows
private theorem box5674_14_gram86_run0_eq : (box5674_14_gram82_right.bind (run row5674Orientation.signs 8 0xb430a097b396b0737163a063b062439140919031a397b79676939173b932)) = box5674_14_gram86_run0 := by decide +kernel

private def box5674_14_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram86_run0.bind (run row5674Orientation.signs 7 0xb430a097b396b0737163a063b062))).map Grid.toRows)
private def box5674_14_gram86_run8 : Option (Grid 12) := box5674_14_gram86_run8Rows.map Grid.ofRows
private theorem box5674_14_gram86_run8_eq : (box5674_14_gram86_run0.bind (run row5674Orientation.signs 7 0xb430a097b396b0737163a063b062)) = box5674_14_gram86_run8 := by decide +kernel

private theorem box5674_14_gram86_run : box5674_14_gram82_right.bind (run row5674Orientation.signs 15 0xb430a097b396b0737163a063b062439140919031a397b79676939173b932) = box5674_14_gram86_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0xb430a097b396b0737163a063b062439140919031a397b79676939173b932 box5674_14_gram86_run0_eq (box5674_14_gram86_run8_eq)

private def box5674_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram86_run8 0 0 3 9 (-140041263931378) false).map Grid.toRows)
private def box5674_14_gram86_left : Option (Grid 12) := box5674_14_gram86_leftRows.map Grid.ofRows
private theorem box5674_14_gram86_left_eq : splitChild? row5674Orientation.signs box5674_14_gram86_run8 0 0 3 9 (-140041263931378) false = box5674_14_gram86_left := by decide +kernel

private def box5674_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram86_run8 0 0 3 9 (-140041263931378) true).map Grid.toRows)
private def box5674_14_gram86_right : Option (Grid 12) := box5674_14_gram86_rightRows.map Grid.ofRows
private theorem box5674_14_gram86_right_eq : splitChild? row5674Orientation.signs box5674_14_gram86_run8 0 0 3 9 (-140041263931378) true = box5674_14_gram86_right := by decide +kernel

private def box5674_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram86_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram87_run0 : Option (Grid 12) := box5674_14_gram87_run0Rows.map Grid.ofRows
private theorem box5674_14_gram87_run0_eq : (box5674_14_gram86_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram87_run0 := by decide +kernel

private theorem box5674_14_gram87_run : box5674_14_gram86_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram87_run0 :=
  box5674_14_gram87_run0_eq

def box5674_14_gram87 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram87_checked : box5674_14_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram87_run (by decide +kernel)

private def box5674_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram86_right.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062b93260324391409190317590b430213095ba74b865a7a697a397b0a6b796b3963296ba93a6937693b29391739063b932))).map Grid.toRows)
private def box5674_14_gram88_run0 : Option (Grid 12) := box5674_14_gram88_run0Rows.map Grid.ofRows
private theorem box5674_14_gram88_run0_eq : (box5674_14_gram86_right.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062b93260324391409190317590b430213095ba74b865a7a697a397b0a6b796b3963296ba93a6937693b29391739063b932)) = box5674_14_gram88_run0 := by decide +kernel

private def box5674_14_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram88_run0.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062b93260324391409190317590b430213095ba74b865a7a697a397b0a6b796b396))).map Grid.toRows)
private def box5674_14_gram88_run8 : Option (Grid 12) := box5674_14_gram88_run8Rows.map Grid.ofRows
private theorem box5674_14_gram88_run8_eq : (box5674_14_gram88_run0.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062b93260324391409190317590b430213095ba74b865a7a697a397b0a6b796b396)) = box5674_14_gram88_run8 := by decide +kernel

private def box5674_14_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram88_run8.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062b93260324391409190317590b4302130))).map Grid.toRows)
private def box5674_14_gram88_run16 : Option (Grid 12) := box5674_14_gram88_run16Rows.map Grid.ofRows
private theorem box5674_14_gram88_run16_eq : (box5674_14_gram88_run8.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062b93260324391409190317590b4302130)) = box5674_14_gram88_run16 := by decide +kernel

private def box5674_14_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram88_run16.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062))).map Grid.toRows)
private def box5674_14_gram88_run24 : Option (Grid 12) := box5674_14_gram88_run24Rows.map Grid.ofRows
private theorem box5674_14_gram88_run24_eq : (box5674_14_gram88_run16.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062)) = box5674_14_gram88_run24 := by decide +kernel

private def box5674_14_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram88_run24.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396))).map Grid.toRows)
private def box5674_14_gram88_run32 : Option (Grid 12) := box5674_14_gram88_run32Rows.map Grid.ofRows
private theorem box5674_14_gram88_run32_eq : (box5674_14_gram88_run24.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396)) = box5674_14_gram88_run32 := by decide +kernel

private def box5674_14_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram88_run32.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320))).map Grid.toRows)
private def box5674_14_gram88_run40 : Option (Grid 12) := box5674_14_gram88_run40Rows.map Grid.ofRows
private theorem box5674_14_gram88_run40_eq : (box5674_14_gram88_run32.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320)) = box5674_14_gram88_run40 := by decide +kernel

private def box5674_14_gram88_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram88_run40.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3))).map Grid.toRows)
private def box5674_14_gram88_run48 : Option (Grid 12) := box5674_14_gram88_run48Rows.map Grid.ofRows
private theorem box5674_14_gram88_run48_eq : (box5674_14_gram88_run40.bind (run row5674Orientation.signs 8 0x3210329792b621b672a5a295b184817495b3a2b3b9a3)) = box5674_14_gram88_run48 := by decide +kernel

private def box5674_14_gram88_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram88_run48.bind (run row5674Orientation.signs 3 0x3210329792b6))).map Grid.toRows)
private def box5674_14_gram88_run56 : Option (Grid 12) := box5674_14_gram88_run56Rows.map Grid.ofRows
private theorem box5674_14_gram88_run56_eq : (box5674_14_gram88_run48.bind (run row5674Orientation.signs 3 0x3210329792b6)) = box5674_14_gram88_run56 := by decide +kernel

private theorem box5674_14_gram88_run : box5674_14_gram86_right.bind (run row5674Orientation.signs 59 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062b93260324391409190317590b430213095ba74b865a7a697a397b0a6b796b3963296ba93a6937693b29391739063b932) = box5674_14_gram88_run56 :=
  run_from_eq row5674Orientation.signs 8 51 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062b93260324391409190317590b430213095ba74b865a7a697a397b0a6b796b3963296ba93a6937693b29391739063b932 box5674_14_gram88_run0_eq (run_from_eq row5674Orientation.signs 8 43 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062b93260324391409190317590b430213095ba74b865a7a697a397b0a6b796b396 box5674_14_gram88_run8_eq (run_from_eq row5674Orientation.signs 8 35 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062b93260324391409190317590b4302130 box5674_14_gram88_run16_eq (run_from_eq row5674Orientation.signs 8 27 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062 box5674_14_gram88_run24_eq (run_from_eq row5674Orientation.signs 8 19 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396 box5674_14_gram88_run32_eq (run_from_eq row5674Orientation.signs 8 11 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320 box5674_14_gram88_run40_eq (run_from_eq row5674Orientation.signs 8 3 0x3210329792b621b672a5a295b184817495b3a2b3b9a3 box5674_14_gram88_run48_eq (box5674_14_gram88_run56_eq)))))))

def box5674_14_gram88 : Tree 12 := .close 59 0x3210329792b621b672a5a295b184817495b3a2b3b9a3ba937293b932b2917590b43021305320321095ba74b853a792b6b0a6b796b396b1848174b9a3ba937163a063b0625062b93260324391409190317590b430213095ba74b865a7a697a397b0a6b796b3963296ba93a6937693b29391739063b932
private theorem box5674_14_gram88_checked : box5674_14_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram88_run (by decide +kernel)

def box5674_14_gram86 : Tree 12 := .split 15 0xb430a097b396b0737163a063b062439140919031a397b79676939173b932 3 9 (-140041263931378) box5674_14_gram87 box5674_14_gram88
private theorem box5674_14_gram86_checked : box5674_14_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram82_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram86_run box5674_14_gram86_left_eq box5674_14_gram86_right_eq box5674_14_gram87_checked box5674_14_gram88_checked

def box5674_14_gram82 : Tree 12 := .split 16 0x60323210b2935062603243914091903121303210917371632130329676939063 7 9 (-107769450782871) box5674_14_gram83 box5674_14_gram86
private theorem box5674_14_gram82_checked : box5674_14_gram82.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram80_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram82_run box5674_14_gram82_left_eq box5674_14_gram82_right_eq box5674_14_gram83_checked box5674_14_gram86_checked

def box5674_14_gram80 : Tree 12 := .split 0 0x0 3 9 (-149939572190111) box5674_14_gram81 box5674_14_gram82
private theorem box5674_14_gram80_checked : box5674_14_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box5674_14_gram80_run box5674_14_gram80_left_eq box5674_14_gram80_right_eq box5674_14_gram81_checked box5674_14_gram82_checked

private def box5674_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram79_right.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5674_14_gram89_run0 : Option (Grid 12) := box5674_14_gram89_run0Rows.map Grid.ofRows
private theorem box5674_14_gram89_run0_eq : (box5674_14_gram79_right.bind (run row5674Orientation.signs 1 0x9073)) = box5674_14_gram89_run0 := by decide +kernel

private theorem box5674_14_gram89_run : box5674_14_gram79_right.bind (run row5674Orientation.signs 1 0x9073) = box5674_14_gram89_run0 :=
  box5674_14_gram89_run0_eq

private def box5674_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram89_run0 0 0 3 9 (-149939572190111) false).map Grid.toRows)
private def box5674_14_gram89_left : Option (Grid 12) := box5674_14_gram89_leftRows.map Grid.ofRows
private theorem box5674_14_gram89_left_eq : splitChild? row5674Orientation.signs box5674_14_gram89_run0 0 0 3 9 (-149939572190111) false = box5674_14_gram89_left := by decide +kernel

private def box5674_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_14_gram89_run0 0 0 3 9 (-149939572190111) true).map Grid.toRows)
private def box5674_14_gram89_right : Option (Grid 12) := box5674_14_gram89_rightRows.map Grid.ofRows
private theorem box5674_14_gram89_right_eq : splitChild? row5674Orientation.signs box5674_14_gram89_run0 0 0 3 9 (-149939572190111) true = box5674_14_gram89_right := by decide +kernel

private def box5674_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram89_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_14_gram90_run0 : Option (Grid 12) := box5674_14_gram90_run0Rows.map Grid.ofRows
private theorem box5674_14_gram90_run0_eq : (box5674_14_gram89_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_14_gram90_run0 := by decide +kernel

private theorem box5674_14_gram90_run : box5674_14_gram89_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_14_gram90_run0 :=
  box5674_14_gram90_run0_eq

def box5674_14_gram90 : Tree 12 := .close 1 0x9031
private theorem box5674_14_gram90_checked : box5674_14_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram90_run (by decide +kernel)

private def box5674_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram89_right.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b4302130321074b8b396b293b430b073b062b93221303210b796b396b293b93221303210b29371634391409121303296769391739063))).map Grid.toRows)
private def box5674_14_gram91_run0 : Option (Grid 12) := box5674_14_gram91_run0Rows.map Grid.ofRows
private theorem box5674_14_gram91_run0_eq : (box5674_14_gram89_right.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b4302130321074b8b396b293b430b073b062b93221303210b796b396b293b93221303210b29371634391409121303296769391739063)) = box5674_14_gram91_run0 := by decide +kernel

private def box5674_14_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram91_run0.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b4302130321074b8b396b293b430b073b062b93221303210b796b396b293b93221303210b293))).map Grid.toRows)
private def box5674_14_gram91_run8 : Option (Grid 12) := box5674_14_gram91_run8Rows.map Grid.ofRows
private theorem box5674_14_gram91_run8_eq : (box5674_14_gram91_run0.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b4302130321074b8b396b293b430b073b062b93221303210b796b396b293b93221303210b293)) = box5674_14_gram91_run8 := by decide +kernel

private def box5674_14_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram91_run8.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b4302130321074b8b396b293b430b073b062b9322130))).map Grid.toRows)
private def box5674_14_gram91_run16 : Option (Grid 12) := box5674_14_gram91_run16Rows.map Grid.ofRows
private theorem box5674_14_gram91_run16_eq : (box5674_14_gram91_run8.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b4302130321074b8b396b293b430b073b062b9322130)) = box5674_14_gram91_run16 := by decide +kernel

private def box5674_14_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram91_run16.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b43021303210))).map Grid.toRows)
private def box5674_14_gram91_run24 : Option (Grid 12) := box5674_14_gram91_run24Rows.map Grid.ofRows
private theorem box5674_14_gram91_run24_eq : (box5674_14_gram91_run16.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b43021303210)) = box5674_14_gram91_run24 := by decide +kernel

private def box5674_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram91_run24.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b062b291b430b031))).map Grid.toRows)
private def box5674_14_gram91_run32 : Option (Grid 12) := box5674_14_gram91_run32Rows.map Grid.ofRows
private theorem box5674_14_gram91_run32_eq : (box5674_14_gram91_run24.bind (run row5674Orientation.signs 8 0x312021b6b1848174b43074b8b062b291b430b031)) = box5674_14_gram91_run32 := by decide +kernel

private def box5674_14_gram91_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram91_run32.bind (run row5674Orientation.signs 2 0x312021b6))).map Grid.toRows)
private def box5674_14_gram91_run40 : Option (Grid 12) := box5674_14_gram91_run40Rows.map Grid.ofRows
private theorem box5674_14_gram91_run40_eq : (box5674_14_gram91_run32.bind (run row5674Orientation.signs 2 0x312021b6)) = box5674_14_gram91_run40 := by decide +kernel

private theorem box5674_14_gram91_run : box5674_14_gram89_right.bind (run row5674Orientation.signs 42 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b4302130321074b8b396b293b430b073b062b93221303210b796b396b293b93221303210b29371634391409121303296769391739063) = box5674_14_gram91_run40 :=
  run_from_eq row5674Orientation.signs 8 34 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b4302130321074b8b396b293b430b073b062b93221303210b796b396b293b93221303210b29371634391409121303296769391739063 box5674_14_gram91_run0_eq (run_from_eq row5674Orientation.signs 8 26 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b4302130321074b8b396b293b430b073b062b93221303210b796b396b293b93221303210b293 box5674_14_gram91_run8_eq (run_from_eq row5674Orientation.signs 8 18 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b4302130321074b8b396b293b430b073b062b9322130 box5674_14_gram91_run16_eq (run_from_eq row5674Orientation.signs 8 10 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b43021303210 box5674_14_gram91_run24_eq (run_from_eq row5674Orientation.signs 8 2 0x312021b6b1848174b43074b8b062b291b430b031 box5674_14_gram91_run32_eq (box5674_14_gram91_run40_eq)))))

def box5674_14_gram91 : Tree 12 := .close 42 0x312021b6b1848174b43074b8b062b291b430b031b396b1848174b162b932b4302130321074b8b396b293b430b073b062b93221303210b796b396b293b93221303210b29371634391409121303296769391739063
private theorem box5674_14_gram91_checked : box5674_14_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box5674_14_gram91_run (by decide +kernel)

def box5674_14_gram89 : Tree 12 := .split 1 0x9073 3 9 (-149939572190111) box5674_14_gram90 box5674_14_gram91
private theorem box5674_14_gram89_checked : box5674_14_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram89_run box5674_14_gram89_left_eq box5674_14_gram89_right_eq box5674_14_gram90_checked box5674_14_gram91_checked

def box5674_14_gram79 : Tree 12 := .split 0 0x0 7 9 (-96485009565134) box5674_14_gram80 box5674_14_gram89
theorem box5674_14_gram79_checked : box5674_14_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box5674_14_gram79_run box5674_14_gram79_left_eq box5674_14_gram79_right_eq box5674_14_gram80_checked box5674_14_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
