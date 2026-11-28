module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram553_right.bind (run row12112Orientation.signs 18 0x927142103210728321303210213032102130321021303210213061203210425372302130))).map Grid.toRows)
private def box12112_14_gram613_run0 : Option (Grid 12) := box12112_14_gram613_run0Rows.map Grid.ofRows
private theorem box12112_14_gram613_run0_eq : (box12112_14_gram553_right.bind (run row12112Orientation.signs 18 0x927142103210728321303210213032102130321021303210213061203210425372302130)) = box12112_14_gram613_run0 := by decide +kernel

private theorem box12112_14_gram613_run : box12112_14_gram553_right.bind (run row12112Orientation.signs 18 0x927142103210728321303210213032102130321021303210213061203210425372302130) = box12112_14_gram613_run0 :=
  box12112_14_gram613_run0_eq

private def box12112_14_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram613_run0 0 0 3 6 (62969043803326) false).map Grid.toRows)
private def box12112_14_gram613_left : Option (Grid 12) := box12112_14_gram613_leftRows.map Grid.ofRows
private theorem box12112_14_gram613_left_eq : splitChild? row12112Orientation.signs box12112_14_gram613_run0 0 0 3 6 (62969043803326) false = box12112_14_gram613_left := by decide +kernel

private def box12112_14_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram613_run0 0 0 3 6 (62969043803326) true).map Grid.toRows)
private def box12112_14_gram613_right : Option (Grid 12) := box12112_14_gram613_rightRows.map Grid.ofRows
private theorem box12112_14_gram613_right_eq : splitChild? row12112Orientation.signs box12112_14_gram613_run0 0 0 3 6 (62969043803326) true = box12112_14_gram613_right := by decide +kernel

private def box12112_14_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram613_left.bind (run row12112Orientation.signs 6 0x513251205063936265326032))).map Grid.toRows)
private def box12112_14_gram614_run0 : Option (Grid 12) := box12112_14_gram614_run0Rows.map Grid.ofRows
private theorem box12112_14_gram614_run0_eq : (box12112_14_gram613_left.bind (run row12112Orientation.signs 6 0x513251205063936265326032)) = box12112_14_gram614_run0 := by decide +kernel

private theorem box12112_14_gram614_run : box12112_14_gram613_left.bind (run row12112Orientation.signs 6 0x513251205063936265326032) = box12112_14_gram614_run0 :=
  box12112_14_gram614_run0_eq

private def box12112_14_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram614_run0 0 0 2 8 (-67499614214713) false).map Grid.toRows)
private def box12112_14_gram614_left : Option (Grid 12) := box12112_14_gram614_leftRows.map Grid.ofRows
private theorem box12112_14_gram614_left_eq : splitChild? row12112Orientation.signs box12112_14_gram614_run0 0 0 2 8 (-67499614214713) false = box12112_14_gram614_left := by decide +kernel

private def box12112_14_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram614_run0 0 0 2 8 (-67499614214713) true).map Grid.toRows)
private def box12112_14_gram614_right : Option (Grid 12) := box12112_14_gram614_rightRows.map Grid.ofRows
private theorem box12112_14_gram614_right_eq : splitChild? row12112Orientation.signs box12112_14_gram614_run0 0 0 2 8 (-67499614214713) true = box12112_14_gram614_right := by decide +kernel

private def box12112_14_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram614_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_14_gram615_run0 : Option (Grid 12) := box12112_14_gram615_run0Rows.map Grid.ofRows
private theorem box12112_14_gram615_run0_eq : (box12112_14_gram614_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_14_gram615_run0 := by decide +kernel

private theorem box12112_14_gram615_run : box12112_14_gram614_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_14_gram615_run0 :=
  box12112_14_gram615_run0_eq

private def box12112_14_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram615_run0 0 0 3 6 (39037442363796) false).map Grid.toRows)
private def box12112_14_gram615_left : Option (Grid 12) := box12112_14_gram615_leftRows.map Grid.ofRows
private theorem box12112_14_gram615_left_eq : splitChild? row12112Orientation.signs box12112_14_gram615_run0 0 0 3 6 (39037442363796) false = box12112_14_gram615_left := by decide +kernel

private def box12112_14_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram615_run0 0 0 3 6 (39037442363796) true).map Grid.toRows)
private def box12112_14_gram615_right : Option (Grid 12) := box12112_14_gram615_rightRows.map Grid.ofRows
private theorem box12112_14_gram615_right_eq : splitChild? row12112Orientation.signs box12112_14_gram615_run0 0 0 3 6 (39037442363796) true = box12112_14_gram615_right := by decide +kernel

private def box12112_14_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram615_left.bind (run row12112Orientation.signs 2 0xb1626130))).map Grid.toRows)
private def box12112_14_gram616_run0 : Option (Grid 12) := box12112_14_gram616_run0Rows.map Grid.ofRows
private theorem box12112_14_gram616_run0_eq : (box12112_14_gram615_left.bind (run row12112Orientation.signs 2 0xb1626130)) = box12112_14_gram616_run0 := by decide +kernel

private theorem box12112_14_gram616_run : box12112_14_gram615_left.bind (run row12112Orientation.signs 2 0xb1626130) = box12112_14_gram616_run0 :=
  box12112_14_gram616_run0_eq

private def box12112_14_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram616_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram616_left : Option (Grid 12) := box12112_14_gram616_leftRows.map Grid.ofRows
private theorem box12112_14_gram616_left_eq : splitChild? row12112Orientation.signs box12112_14_gram616_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram616_left := by decide +kernel

private def box12112_14_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram616_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram616_right : Option (Grid 12) := box12112_14_gram616_rightRows.map Grid.ofRows
private theorem box12112_14_gram616_right_eq : splitChild? row12112Orientation.signs box12112_14_gram616_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram616_right := by decide +kernel

private def box12112_14_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram616_left.bind (run row12112Orientation.signs 3 0x927172838132))).map Grid.toRows)
private def box12112_14_gram617_run0 : Option (Grid 12) := box12112_14_gram617_run0Rows.map Grid.ofRows
private theorem box12112_14_gram617_run0_eq : (box12112_14_gram616_left.bind (run row12112Orientation.signs 3 0x927172838132)) = box12112_14_gram617_run0 := by decide +kernel

private theorem box12112_14_gram617_run : box12112_14_gram616_left.bind (run row12112Orientation.signs 3 0x927172838132) = box12112_14_gram617_run0 :=
  box12112_14_gram617_run0_eq

private def box12112_14_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram617_run0 0 0 3 6 (27071641644031) false).map Grid.toRows)
private def box12112_14_gram617_left : Option (Grid 12) := box12112_14_gram617_leftRows.map Grid.ofRows
private theorem box12112_14_gram617_left_eq : splitChild? row12112Orientation.signs box12112_14_gram617_run0 0 0 3 6 (27071641644031) false = box12112_14_gram617_left := by decide +kernel

private def box12112_14_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram617_run0 0 0 3 6 (27071641644031) true).map Grid.toRows)
private def box12112_14_gram617_right : Option (Grid 12) := box12112_14_gram617_rightRows.map Grid.ofRows
private theorem box12112_14_gram617_right_eq : splitChild? row12112Orientation.signs box12112_14_gram617_run0 0 0 3 6 (27071641644031) true = box12112_14_gram617_right := by decide +kernel

private def box12112_14_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram617_left.bind (run row12112Orientation.signs 13 0x7683806386909071706376839183867393629062863261326032))).map Grid.toRows)
private def box12112_14_gram618_run0 : Option (Grid 12) := box12112_14_gram618_run0Rows.map Grid.ofRows
private theorem box12112_14_gram618_run0_eq : (box12112_14_gram617_left.bind (run row12112Orientation.signs 13 0x7683806386909071706376839183867393629062863261326032)) = box12112_14_gram618_run0 := by decide +kernel

private theorem box12112_14_gram618_run : box12112_14_gram617_left.bind (run row12112Orientation.signs 13 0x7683806386909071706376839183867393629062863261326032) = box12112_14_gram618_run0 :=
  box12112_14_gram618_run0_eq

private def box12112_14_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram618_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram618_left : Option (Grid 12) := box12112_14_gram618_leftRows.map Grid.ofRows
private theorem box12112_14_gram618_left_eq : splitChild? row12112Orientation.signs box12112_14_gram618_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram618_left := by decide +kernel

private def box12112_14_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram618_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram618_right : Option (Grid 12) := box12112_14_gram618_rightRows.map Grid.ofRows
private theorem box12112_14_gram618_right_eq : splitChild? row12112Orientation.signs box12112_14_gram618_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram618_right := by decide +kernel

private def box12112_14_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram618_left.bind (run row12112Orientation.signs 16 0x2198819692868193918381638692938293629271928672839183863281328690))).map Grid.toRows)
private def box12112_14_gram619_run0 : Option (Grid 12) := box12112_14_gram619_run0Rows.map Grid.ofRows
private theorem box12112_14_gram619_run0_eq : (box12112_14_gram618_left.bind (run row12112Orientation.signs 16 0x2198819692868193918381638692938293629271928672839183863281328690)) = box12112_14_gram619_run0 := by decide +kernel

private theorem box12112_14_gram619_run : box12112_14_gram618_left.bind (run row12112Orientation.signs 16 0x2198819692868193918381638692938293629271928672839183863281328690) = box12112_14_gram619_run0 :=
  box12112_14_gram619_run0_eq

def box12112_14_gram619 : Tree 12 := .close 16 0x2198819692868193918381638692938293629271928672839183863281328690
private theorem box12112_14_gram619_checked : box12112_14_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram618_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram619_run (by decide +kernel)

private def box12112_14_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram618_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b3728173b263b37271327283b2637263))).map Grid.toRows)
private def box12112_14_gram620_run0 : Option (Grid 12) := box12112_14_gram620_run0Rows.map Grid.ofRows
private theorem box12112_14_gram620_run0_eq : (box12112_14_gram618_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b3728173b263b37271327283b2637263)) = box12112_14_gram620_run0 := by decide +kernel

private theorem box12112_14_gram620_run : box12112_14_gram618_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b3728173b263b37271327283b2637263) = box12112_14_gram620_run0 :=
  box12112_14_gram620_run0_eq

private def box12112_14_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram620_run0 0 0 2 3 (93156080200034) false).map Grid.toRows)
private def box12112_14_gram620_left : Option (Grid 12) := box12112_14_gram620_leftRows.map Grid.ofRows
private theorem box12112_14_gram620_left_eq : splitChild? row12112Orientation.signs box12112_14_gram620_run0 0 0 2 3 (93156080200034) false = box12112_14_gram620_left := by decide +kernel

private def box12112_14_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram620_run0 0 0 2 3 (93156080200034) true).map Grid.toRows)
private def box12112_14_gram620_right : Option (Grid 12) := box12112_14_gram620_rightRows.map Grid.ofRows
private theorem box12112_14_gram620_right_eq : splitChild? row12112Orientation.signs box12112_14_gram620_run0 0 0 2 3 (93156080200034) true = box12112_14_gram620_right := by decide +kernel

private def box12112_14_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram620_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5636582538291825182b372b1728632653281327132))).map Grid.toRows)
private def box12112_14_gram621_run0 : Option (Grid 12) := box12112_14_gram621_run0Rows.map Grid.ofRows
private theorem box12112_14_gram621_run0_eq : (box12112_14_gram620_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5636582538291825182b372b1728632653281327132)) = box12112_14_gram621_run0 := by decide +kernel

private theorem box12112_14_gram621_run : box12112_14_gram620_left.bind (run row12112Orientation.signs 13 0xb1a5a194b5636582538291825182b372b1728632653281327132) = box12112_14_gram621_run0 :=
  box12112_14_gram621_run0_eq

def box12112_14_gram621 : Tree 12 := .close 13 0xb1a5a194b5636582538291825182b372b1728632653281327132
private theorem box12112_14_gram621_checked : box12112_14_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram620_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram621_run (by decide +kernel)

private def box12112_14_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram620_right.bind (run row12112Orientation.signs 30 0xb1a4b4535382b372b172a152b432a2b1439132105496b1a5a194728391837183b563b26365825182b372b17295629362863265328132513292712130))).map Grid.toRows)
private def box12112_14_gram622_run0 : Option (Grid 12) := box12112_14_gram622_run0Rows.map Grid.ofRows
private theorem box12112_14_gram622_run0_eq : (box12112_14_gram620_right.bind (run row12112Orientation.signs 30 0xb1a4b4535382b372b172a152b432a2b1439132105496b1a5a194728391837183b563b26365825182b372b17295629362863265328132513292712130)) = box12112_14_gram622_run0 := by decide +kernel

private theorem box12112_14_gram622_run : box12112_14_gram620_right.bind (run row12112Orientation.signs 30 0xb1a4b4535382b372b172a152b432a2b1439132105496b1a5a194728391837183b563b26365825182b372b17295629362863265328132513292712130) = box12112_14_gram622_run0 :=
  box12112_14_gram622_run0_eq

def box12112_14_gram622 : Tree 12 := .close 30 0xb1a4b4535382b372b172a152b432a2b1439132105496b1a5a194728391837183b563b26365825182b372b17295629362863265328132513292712130
private theorem box12112_14_gram622_checked : box12112_14_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram620_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram622_run (by decide +kernel)

def box12112_14_gram620 : Tree 12 := .split 13 0xb263b372b263b372b263b3728173b263b37271327283b2637263 2 3 (93156080200034) box12112_14_gram621 box12112_14_gram622
private theorem box12112_14_gram620_checked : box12112_14_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram618_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram620_run box12112_14_gram620_left_eq box12112_14_gram620_right_eq box12112_14_gram621_checked box12112_14_gram622_checked

def box12112_14_gram618 : Tree 12 := .split 13 0x7683806386909071706376839183867393629062863261326032 2 8 (-102264373771162) box12112_14_gram619 box12112_14_gram620
private theorem box12112_14_gram618_checked : box12112_14_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram617_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram618_run box12112_14_gram618_left_eq box12112_14_gram618_right_eq box12112_14_gram619_checked box12112_14_gram620_checked

private def box12112_14_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram617_right.bind (run row12112Orientation.signs 17 0x80638690806386908063869090717063936292717683918393629062865261326032))).map Grid.toRows)
private def box12112_14_gram623_run0 : Option (Grid 12) := box12112_14_gram623_run0Rows.map Grid.ofRows
private theorem box12112_14_gram623_run0_eq : (box12112_14_gram617_right.bind (run row12112Orientation.signs 17 0x80638690806386908063869090717063936292717683918393629062865261326032)) = box12112_14_gram623_run0 := by decide +kernel

private theorem box12112_14_gram623_run : box12112_14_gram617_right.bind (run row12112Orientation.signs 17 0x80638690806386908063869090717063936292717683918393629062865261326032) = box12112_14_gram623_run0 :=
  box12112_14_gram623_run0_eq

private def box12112_14_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram623_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram623_left : Option (Grid 12) := box12112_14_gram623_leftRows.map Grid.ofRows
private theorem box12112_14_gram623_left_eq : splitChild? row12112Orientation.signs box12112_14_gram623_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram623_left := by decide +kernel

private def box12112_14_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram623_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram623_right : Option (Grid 12) := box12112_14_gram623_rightRows.map Grid.ofRows
private theorem box12112_14_gram623_right_eq : splitChild? row12112Orientation.signs box12112_14_gram623_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram623_right := by decide +kernel

private def box12112_14_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram623_left.bind (run row12112Orientation.signs 14 0x61946430439140319183936243919271928672839183863281328690))).map Grid.toRows)
private def box12112_14_gram624_run0 : Option (Grid 12) := box12112_14_gram624_run0Rows.map Grid.ofRows
private theorem box12112_14_gram624_run0_eq : (box12112_14_gram623_left.bind (run row12112Orientation.signs 14 0x61946430439140319183936243919271928672839183863281328690)) = box12112_14_gram624_run0 := by decide +kernel

private theorem box12112_14_gram624_run : box12112_14_gram623_left.bind (run row12112Orientation.signs 14 0x61946430439140319183936243919271928672839183863281328690) = box12112_14_gram624_run0 :=
  box12112_14_gram624_run0_eq

def box12112_14_gram624 : Tree 12 := .close 14 0x61946430439140319183936243919271928672839183863281328690
private theorem box12112_14_gram624_checked : box12112_14_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram623_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram624_run (by decide +kernel)

private def box12112_14_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram623_right.bind (run row12112Orientation.signs 23 0xb263b3724031b263b372b263b3727183b2635182b37281324391a19491838173b263713272837280806386328132))).map Grid.toRows)
private def box12112_14_gram625_run0 : Option (Grid 12) := box12112_14_gram625_run0Rows.map Grid.ofRows
private theorem box12112_14_gram625_run0_eq : (box12112_14_gram623_right.bind (run row12112Orientation.signs 23 0xb263b3724031b263b372b263b3727183b2635182b37281324391a19491838173b263713272837280806386328132)) = box12112_14_gram625_run0 := by decide +kernel

private theorem box12112_14_gram625_run : box12112_14_gram623_right.bind (run row12112Orientation.signs 23 0xb263b3724031b263b372b263b3727183b2635182b37281324391a19491838173b263713272837280806386328132) = box12112_14_gram625_run0 :=
  box12112_14_gram625_run0_eq

private def box12112_14_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram625_run0 0 0 2 3 (93156080200034) false).map Grid.toRows)
private def box12112_14_gram625_left : Option (Grid 12) := box12112_14_gram625_leftRows.map Grid.ofRows
private theorem box12112_14_gram625_left_eq : splitChild? row12112Orientation.signs box12112_14_gram625_run0 0 0 2 3 (93156080200034) false = box12112_14_gram625_left := by decide +kernel

private def box12112_14_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram625_run0 0 0 2 3 (93156080200034) true).map Grid.toRows)
private def box12112_14_gram625_right : Option (Grid 12) := box12112_14_gram625_rightRows.map Grid.ofRows
private theorem box12112_14_gram625_right_eq : splitChild? row12112Orientation.signs box12112_14_gram625_run0 0 0 2 3 (93156080200034) true = box12112_14_gram625_right := by decide +kernel

private def box12112_14_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram625_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563538291825182b372b17265328132))).map Grid.toRows)
private def box12112_14_gram626_run0 : Option (Grid 12) := box12112_14_gram626_run0Rows.map Grid.ofRows
private theorem box12112_14_gram626_run0_eq : (box12112_14_gram625_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563538291825182b372b17265328132)) = box12112_14_gram626_run0 := by decide +kernel

private theorem box12112_14_gram626_run : box12112_14_gram625_left.bind (run row12112Orientation.signs 10 0xb1a5a194b563538291825182b372b17265328132) = box12112_14_gram626_run0 :=
  box12112_14_gram626_run0_eq

def box12112_14_gram626 : Tree 12 := .close 10 0xb1a5a194b563538291825182b372b17265328132
private theorem box12112_14_gram626_checked : box12112_14_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram625_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram626_run (by decide +kernel)

private def box12112_14_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram625_right.bind (run row12112Orientation.signs 31 0xb142b43242b14391b271425121304210321051bab1a5a194728391837183b563b263a98265825182b372b172936286326532813251329271a25153212130))).map Grid.toRows)
private def box12112_14_gram627_run0 : Option (Grid 12) := box12112_14_gram627_run0Rows.map Grid.ofRows
private theorem box12112_14_gram627_run0_eq : (box12112_14_gram625_right.bind (run row12112Orientation.signs 31 0xb142b43242b14391b271425121304210321051bab1a5a194728391837183b563b263a98265825182b372b172936286326532813251329271a25153212130)) = box12112_14_gram627_run0 := by decide +kernel

private theorem box12112_14_gram627_run : box12112_14_gram625_right.bind (run row12112Orientation.signs 31 0xb142b43242b14391b271425121304210321051bab1a5a194728391837183b563b263a98265825182b372b172936286326532813251329271a25153212130) = box12112_14_gram627_run0 :=
  box12112_14_gram627_run0_eq

def box12112_14_gram627 : Tree 12 := .close 31 0xb142b43242b14391b271425121304210321051bab1a5a194728391837183b563b263a98265825182b372b172936286326532813251329271a25153212130
private theorem box12112_14_gram627_checked : box12112_14_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram625_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram627_run (by decide +kernel)

def box12112_14_gram625 : Tree 12 := .split 23 0xb263b3724031b263b372b263b3727183b2635182b37281324391a19491838173b263713272837280806386328132 2 3 (93156080200034) box12112_14_gram626 box12112_14_gram627
private theorem box12112_14_gram625_checked : box12112_14_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram623_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram625_run box12112_14_gram625_left_eq box12112_14_gram625_right_eq box12112_14_gram626_checked box12112_14_gram627_checked

def box12112_14_gram623 : Tree 12 := .split 17 0x80638690806386908063869090717063936292717683918393629062865261326032 2 8 (-102264373771162) box12112_14_gram624 box12112_14_gram625
private theorem box12112_14_gram623_checked : box12112_14_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram617_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram623_run box12112_14_gram623_left_eq box12112_14_gram623_right_eq box12112_14_gram624_checked box12112_14_gram625_checked

def box12112_14_gram617 : Tree 12 := .split 3 0x927172838132 3 6 (27071641644031) box12112_14_gram618 box12112_14_gram623
private theorem box12112_14_gram617_checked : box12112_14_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram616_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram617_run box12112_14_gram617_left_eq box12112_14_gram617_right_eq box12112_14_gram618_checked box12112_14_gram623_checked

private def box12112_14_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram616_right.bind (run row12112Orientation.signs 12 0xb263b37286328673b263b37276327283b263728142858132))).map Grid.toRows)
private def box12112_14_gram628_run0 : Option (Grid 12) := box12112_14_gram628_run0Rows.map Grid.ofRows
private theorem box12112_14_gram628_run0_eq : (box12112_14_gram616_right.bind (run row12112Orientation.signs 12 0xb263b37286328673b263b37276327283b263728142858132)) = box12112_14_gram628_run0 := by decide +kernel

private theorem box12112_14_gram628_run : box12112_14_gram616_right.bind (run row12112Orientation.signs 12 0xb263b37286328673b263b37276327283b263728142858132) = box12112_14_gram628_run0 :=
  box12112_14_gram628_run0_eq

private def box12112_14_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram628_run0 0 0 3 6 (27071641644031) false).map Grid.toRows)
private def box12112_14_gram628_left : Option (Grid 12) := box12112_14_gram628_leftRows.map Grid.ofRows
private theorem box12112_14_gram628_left_eq : splitChild? row12112Orientation.signs box12112_14_gram628_run0 0 0 3 6 (27071641644031) false = box12112_14_gram628_left := by decide +kernel

private def box12112_14_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram628_run0 0 0 3 6 (27071641644031) true).map Grid.toRows)
private def box12112_14_gram628_right : Option (Grid 12) := box12112_14_gram628_rightRows.map Grid.ofRows
private theorem box12112_14_gram628_right_eq : splitChild? row12112Orientation.signs box12112_14_gram628_run0 0 0 3 6 (27071641644031) true = box12112_14_gram628_right := by decide +kernel

private def box12112_14_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram628_left.bind (run row12112Orientation.signs 15 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863))).map Grid.toRows)
private def box12112_14_gram629_run0 : Option (Grid 12) := box12112_14_gram629_run0Rows.map Grid.ofRows
private theorem box12112_14_gram629_run0_eq : (box12112_14_gram628_left.bind (run row12112Orientation.signs 15 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863)) = box12112_14_gram629_run0 := by decide +kernel

private theorem box12112_14_gram629_run : box12112_14_gram628_left.bind (run row12112Orientation.signs 15 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863) = box12112_14_gram629_run0 :=
  box12112_14_gram629_run0_eq

private def box12112_14_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram629_run0 0 0 2 8 (-79087867400196) false).map Grid.toRows)
private def box12112_14_gram629_left : Option (Grid 12) := box12112_14_gram629_leftRows.map Grid.ofRows
private theorem box12112_14_gram629_left_eq : splitChild? row12112Orientation.signs box12112_14_gram629_run0 0 0 2 8 (-79087867400196) false = box12112_14_gram629_left := by decide +kernel

private def box12112_14_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram629_run0 0 0 2 8 (-79087867400196) true).map Grid.toRows)
private def box12112_14_gram629_right : Option (Grid 12) := box12112_14_gram629_rightRows.map Grid.ofRows
private theorem box12112_14_gram629_right_eq : splitChild? row12112Orientation.signs box12112_14_gram629_run0 0 0 2 8 (-79087867400196) true = box12112_14_gram629_right := by decide +kernel

private def box12112_14_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram629_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b56365825382918251828132))).map Grid.toRows)
private def box12112_14_gram630_run0 : Option (Grid 12) := box12112_14_gram630_run0Rows.map Grid.ofRows
private theorem box12112_14_gram630_run0_eq : (box12112_14_gram629_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b56365825382918251828132)) = box12112_14_gram630_run0 := by decide +kernel

private theorem box12112_14_gram630_run : box12112_14_gram629_left.bind (run row12112Orientation.signs 11 0x21b7b1a5a19472837183b56365825382918251828132) = box12112_14_gram630_run0 :=
  box12112_14_gram630_run0_eq

def box12112_14_gram630 : Tree 12 := .close 11 0x21b7b1a5a19472837183b56365825382918251828132
private theorem box12112_14_gram630_checked : box12112_14_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram629_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram630_run (by decide +kernel)

private def box12112_14_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram629_right.bind (run row12112Orientation.signs 15 0xb231b387b1a5a194b873b863b563b26365825382918251828632b1328132))).map Grid.toRows)
private def box12112_14_gram631_run0 : Option (Grid 12) := box12112_14_gram631_run0Rows.map Grid.ofRows
private theorem box12112_14_gram631_run0_eq : (box12112_14_gram629_right.bind (run row12112Orientation.signs 15 0xb231b387b1a5a194b873b863b563b26365825382918251828632b1328132)) = box12112_14_gram631_run0 := by decide +kernel

private theorem box12112_14_gram631_run : box12112_14_gram629_right.bind (run row12112Orientation.signs 15 0xb231b387b1a5a194b873b863b563b26365825382918251828632b1328132) = box12112_14_gram631_run0 :=
  box12112_14_gram631_run0_eq

def box12112_14_gram631 : Tree 12 := .close 15 0xb231b387b1a5a194b873b863b563b26365825382918251828632b1328132
private theorem box12112_14_gram631_checked : box12112_14_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram629_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram631_run (by decide +kernel)

def box12112_14_gram629 : Tree 12 := .split 15 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863 2 8 (-79087867400196) box12112_14_gram630 box12112_14_gram631
private theorem box12112_14_gram629_checked : box12112_14_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram628_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram629_run box12112_14_gram629_left_eq box12112_14_gram629_right_eq box12112_14_gram630_checked box12112_14_gram631_checked

private def box12112_14_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram628_right.bind (run row12112Orientation.signs 32 0x324142a543b24210a2b8b387a8b542a5b873b863b563b2634031a2b8b387a8b5b873b863b563b26343b26532b3875386b873b863b2636532b3875386b873b8636532b3875386b873b863b3728632))).map Grid.toRows)
private def box12112_14_gram632_run0 : Option (Grid 12) := box12112_14_gram632_run0Rows.map Grid.ofRows
private theorem box12112_14_gram632_run0_eq : (box12112_14_gram628_right.bind (run row12112Orientation.signs 32 0x324142a543b24210a2b8b387a8b542a5b873b863b563b2634031a2b8b387a8b5b873b863b563b26343b26532b3875386b873b863b2636532b3875386b873b8636532b3875386b873b863b3728632)) = box12112_14_gram632_run0 := by decide +kernel

private def box12112_14_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram632_run0.bind (run row12112Orientation.signs 7 0x324142a543b24210a2b8b387a8b5))).map Grid.toRows)
private def box12112_14_gram632_run32 : Option (Grid 12) := box12112_14_gram632_run32Rows.map Grid.ofRows
private theorem box12112_14_gram632_run32_eq : (box12112_14_gram632_run0.bind (run row12112Orientation.signs 7 0x324142a543b24210a2b8b387a8b5)) = box12112_14_gram632_run32 := by decide +kernel

private theorem box12112_14_gram632_run : box12112_14_gram628_right.bind (run row12112Orientation.signs 39 0x324142a543b24210a2b8b387a8b542a5b873b863b563b2634031a2b8b387a8b5b873b863b563b26343b26532b3875386b873b863b2636532b3875386b873b8636532b3875386b873b863b3728632) = box12112_14_gram632_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x324142a543b24210a2b8b387a8b542a5b873b863b563b2634031a2b8b387a8b5b873b863b563b26343b26532b3875386b873b863b2636532b3875386b873b8636532b3875386b873b863b3728632 box12112_14_gram632_run0_eq (box12112_14_gram632_run32_eq)

def box12112_14_gram632 : Tree 12 := .close 39 0x324142a543b24210a2b8b387a8b542a5b873b863b563b2634031a2b8b387a8b5b873b863b563b26343b26532b3875386b873b863b2636532b3875386b873b8636532b3875386b873b863b3728632
private theorem box12112_14_gram632_checked : box12112_14_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram628_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram632_run (by decide +kernel)

def box12112_14_gram628 : Tree 12 := .split 12 0xb263b37286328673b263b37276327283b263728142858132 3 6 (27071641644031) box12112_14_gram629 box12112_14_gram632
private theorem box12112_14_gram628_checked : box12112_14_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram616_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram628_run box12112_14_gram628_left_eq box12112_14_gram628_right_eq box12112_14_gram629_checked box12112_14_gram632_checked

def box12112_14_gram616 : Tree 12 := .split 2 0xb1626130 2 8 (-90676120585679) box12112_14_gram617 box12112_14_gram628
private theorem box12112_14_gram616_checked : box12112_14_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram615_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram616_run box12112_14_gram616_left_eq box12112_14_gram616_right_eq box12112_14_gram617_checked box12112_14_gram628_checked

private def box12112_14_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram615_right.bind (run row12112Orientation.signs 8 0xb160b2639163b0639362865261326130))).map Grid.toRows)
private def box12112_14_gram633_run0 : Option (Grid 12) := box12112_14_gram633_run0Rows.map Grid.ofRows
private theorem box12112_14_gram633_run0_eq : (box12112_14_gram615_right.bind (run row12112Orientation.signs 8 0xb160b2639163b0639362865261326130)) = box12112_14_gram633_run0 := by decide +kernel

private theorem box12112_14_gram633_run : box12112_14_gram615_right.bind (run row12112Orientation.signs 8 0xb160b2639163b0639362865261326130) = box12112_14_gram633_run0 :=
  box12112_14_gram633_run0_eq

private def box12112_14_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram633_run0 0 0 2 8 (-90676120585679) false).map Grid.toRows)
private def box12112_14_gram633_left : Option (Grid 12) := box12112_14_gram633_leftRows.map Grid.ofRows
private theorem box12112_14_gram633_left_eq : splitChild? row12112Orientation.signs box12112_14_gram633_run0 0 0 2 8 (-90676120585679) false = box12112_14_gram633_left := by decide +kernel

private def box12112_14_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram633_run0 0 0 2 8 (-90676120585679) true).map Grid.toRows)
private def box12112_14_gram633_right : Option (Grid 12) := box12112_14_gram633_rightRows.map Grid.ofRows
private theorem box12112_14_gram633_right_eq : splitChild? row12112Orientation.signs box12112_14_gram633_run0 0 0 2 8 (-90676120585679) true = box12112_14_gram633_right := by decide +kernel

private def box12112_14_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram633_left.bind (run row12112Orientation.signs 2 0x72839271))).map Grid.toRows)
private def box12112_14_gram634_run0 : Option (Grid 12) := box12112_14_gram634_run0Rows.map Grid.ofRows
private theorem box12112_14_gram634_run0_eq : (box12112_14_gram633_left.bind (run row12112Orientation.signs 2 0x72839271)) = box12112_14_gram634_run0 := by decide +kernel

private theorem box12112_14_gram634_run : box12112_14_gram633_left.bind (run row12112Orientation.signs 2 0x72839271) = box12112_14_gram634_run0 :=
  box12112_14_gram634_run0_eq

private def box12112_14_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram634_run0 0 0 3 6 (51003243083561) false).map Grid.toRows)
private def box12112_14_gram634_left : Option (Grid 12) := box12112_14_gram634_leftRows.map Grid.ofRows
private theorem box12112_14_gram634_left_eq : splitChild? row12112Orientation.signs box12112_14_gram634_run0 0 0 3 6 (51003243083561) false = box12112_14_gram634_left := by decide +kernel

private def box12112_14_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram634_run0 0 0 3 6 (51003243083561) true).map Grid.toRows)
private def box12112_14_gram634_right : Option (Grid 12) := box12112_14_gram634_rightRows.map Grid.ofRows
private theorem box12112_14_gram634_right_eq : splitChild? row12112Orientation.signs box12112_14_gram634_run0 0 0 3 6 (51003243083561) true = box12112_14_gram634_right := by decide +kernel

private def box12112_14_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram634_left.bind (run row12112Orientation.signs 5 0x70639362768390626032))).map Grid.toRows)
private def box12112_14_gram635_run0 : Option (Grid 12) := box12112_14_gram635_run0Rows.map Grid.ofRows
private theorem box12112_14_gram635_run0_eq : (box12112_14_gram634_left.bind (run row12112Orientation.signs 5 0x70639362768390626032)) = box12112_14_gram635_run0 := by decide +kernel

private theorem box12112_14_gram635_run : box12112_14_gram634_left.bind (run row12112Orientation.signs 5 0x70639362768390626032) = box12112_14_gram635_run0 :=
  box12112_14_gram635_run0_eq

private def box12112_14_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram635_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram635_left : Option (Grid 12) := box12112_14_gram635_leftRows.map Grid.ofRows
private theorem box12112_14_gram635_left_eq : splitChild? row12112Orientation.signs box12112_14_gram635_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram635_left := by decide +kernel

private def box12112_14_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram635_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram635_right : Option (Grid 12) := box12112_14_gram635_rightRows.map Grid.ofRows
private theorem box12112_14_gram635_right_eq : splitChild? row12112Orientation.signs box12112_14_gram635_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram635_right := by decide +kernel

private def box12112_14_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram635_left.bind (run row12112Orientation.signs 10 0x6194643040314321439193629271728391838132))).map Grid.toRows)
private def box12112_14_gram636_run0 : Option (Grid 12) := box12112_14_gram636_run0Rows.map Grid.ofRows
private theorem box12112_14_gram636_run0_eq : (box12112_14_gram635_left.bind (run row12112Orientation.signs 10 0x6194643040314321439193629271728391838132)) = box12112_14_gram636_run0 := by decide +kernel

private theorem box12112_14_gram636_run : box12112_14_gram635_left.bind (run row12112Orientation.signs 10 0x6194643040314321439193629271728391838132) = box12112_14_gram636_run0 :=
  box12112_14_gram636_run0_eq

def box12112_14_gram636 : Tree 12 := .close 10 0x6194643040314321439193629271728391838132
private theorem box12112_14_gram636_checked : box12112_14_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram635_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram636_run (by decide +kernel)

private def box12112_14_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram635_right.bind (run row12112Orientation.signs 2 0x86909071))).map Grid.toRows)
private def box12112_14_gram637_run0 : Option (Grid 12) := box12112_14_gram637_run0Rows.map Grid.ofRows
private theorem box12112_14_gram637_run0_eq : (box12112_14_gram635_right.bind (run row12112Orientation.signs 2 0x86909071)) = box12112_14_gram637_run0 := by decide +kernel

private theorem box12112_14_gram637_run : box12112_14_gram635_right.bind (run row12112Orientation.signs 2 0x86909071) = box12112_14_gram637_run0 :=
  box12112_14_gram637_run0_eq

private def box12112_14_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram637_run0 0 0 2 3 (93156080200034) false).map Grid.toRows)
private def box12112_14_gram637_left : Option (Grid 12) := box12112_14_gram637_leftRows.map Grid.ofRows
private theorem box12112_14_gram637_left_eq : splitChild? row12112Orientation.signs box12112_14_gram637_run0 0 0 2 3 (93156080200034) false = box12112_14_gram637_left := by decide +kernel

private def box12112_14_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram637_run0 0 0 2 3 (93156080200034) true).map Grid.toRows)
private def box12112_14_gram637_right : Option (Grid 12) := box12112_14_gram637_rightRows.map Grid.ofRows
private theorem box12112_14_gram637_right_eq : splitChild? row12112Orientation.signs box12112_14_gram637_run0 0 0 2 3 (93156080200034) true = box12112_14_gram637_right := by decide +kernel

private def box12112_14_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram637_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b172653272837183b26353825182916281326132))).map Grid.toRows)
private def box12112_14_gram638_run0 : Option (Grid 12) := box12112_14_gram638_run0Rows.map Grid.ofRows
private theorem box12112_14_gram638_run0_eq : (box12112_14_gram637_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b172653272837183b26353825182916281326132)) = box12112_14_gram638_run0 := by decide +kernel

private theorem box12112_14_gram638_run : box12112_14_gram637_left.bind (run row12112Orientation.signs 14 0xb1a5a194b563b372b172653272837183b26353825182916281326132) = box12112_14_gram638_run0 :=
  box12112_14_gram638_run0_eq

def box12112_14_gram638 : Tree 12 := .close 14 0xb1a5a194b563b372b172653272837183b26353825182916281326132
private theorem box12112_14_gram638_checked : box12112_14_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram637_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram638_run (by decide +kernel)

private def box12112_14_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram637_right.bind (run row12112Orientation.signs 16 0x6194648164308132613260324391321091838163936286328132613292712130))).map Grid.toRows)
private def box12112_14_gram639_run0 : Option (Grid 12) := box12112_14_gram639_run0Rows.map Grid.ofRows
private theorem box12112_14_gram639_run0_eq : (box12112_14_gram637_right.bind (run row12112Orientation.signs 16 0x6194648164308132613260324391321091838163936286328132613292712130)) = box12112_14_gram639_run0 := by decide +kernel

private theorem box12112_14_gram639_run : box12112_14_gram637_right.bind (run row12112Orientation.signs 16 0x6194648164308132613260324391321091838163936286328132613292712130) = box12112_14_gram639_run0 :=
  box12112_14_gram639_run0_eq

def box12112_14_gram639 : Tree 12 := .close 16 0x6194648164308132613260324391321091838163936286328132613292712130
private theorem box12112_14_gram639_checked : box12112_14_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram637_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram639_run (by decide +kernel)

def box12112_14_gram637 : Tree 12 := .split 2 0x86909071 2 3 (93156080200034) box12112_14_gram638 box12112_14_gram639
private theorem box12112_14_gram637_checked : box12112_14_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram635_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram637_run box12112_14_gram637_left_eq box12112_14_gram637_right_eq box12112_14_gram638_checked box12112_14_gram639_checked

def box12112_14_gram635 : Tree 12 := .split 5 0x70639362768390626032 2 8 (-102264373771162) box12112_14_gram636 box12112_14_gram637
private theorem box12112_14_gram635_checked : box12112_14_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram634_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram635_run box12112_14_gram635_left_eq box12112_14_gram635_right_eq box12112_14_gram636_checked box12112_14_gram637_checked

private def box12112_14_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram634_right.bind (run row12112Orientation.signs 13 0x4210403186904391907170639362927176839162906261326032))).map Grid.toRows)
private def box12112_14_gram640_run0 : Option (Grid 12) := box12112_14_gram640_run0Rows.map Grid.ofRows
private theorem box12112_14_gram640_run0_eq : (box12112_14_gram634_right.bind (run row12112Orientation.signs 13 0x4210403186904391907170639362927176839162906261326032)) = box12112_14_gram640_run0 := by decide +kernel

private theorem box12112_14_gram640_run : box12112_14_gram634_right.bind (run row12112Orientation.signs 13 0x4210403186904391907170639362927176839162906261326032) = box12112_14_gram640_run0 :=
  box12112_14_gram640_run0_eq

private def box12112_14_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram640_run0 0 0 2 8 (-102264373771162) false).map Grid.toRows)
private def box12112_14_gram640_left : Option (Grid 12) := box12112_14_gram640_leftRows.map Grid.ofRows
private theorem box12112_14_gram640_left_eq : splitChild? row12112Orientation.signs box12112_14_gram640_run0 0 0 2 8 (-102264373771162) false = box12112_14_gram640_left := by decide +kernel

private def box12112_14_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram640_run0 0 0 2 8 (-102264373771162) true).map Grid.toRows)
private def box12112_14_gram640_right : Option (Grid 12) := box12112_14_gram640_rightRows.map Grid.ofRows
private theorem box12112_14_gram640_right_eq : splitChild? row12112Orientation.signs box12112_14_gram640_run0 0 0 2 8 (-102264373771162) true = box12112_14_gram640_right := by decide +kernel

private def box12112_14_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram640_left.bind (run row12112Orientation.signs 7 0x6194643040634321439191838132))).map Grid.toRows)
private def box12112_14_gram641_run0 : Option (Grid 12) := box12112_14_gram641_run0Rows.map Grid.ofRows
private theorem box12112_14_gram641_run0_eq : (box12112_14_gram640_left.bind (run row12112Orientation.signs 7 0x6194643040634321439191838132)) = box12112_14_gram641_run0 := by decide +kernel

private theorem box12112_14_gram641_run : box12112_14_gram640_left.bind (run row12112Orientation.signs 7 0x6194643040634321439191838132) = box12112_14_gram641_run0 :=
  box12112_14_gram641_run0_eq

def box12112_14_gram641 : Tree 12 := .close 7 0x6194643040634321439191838132
private theorem box12112_14_gram641_checked : box12112_14_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram640_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram641_run (by decide +kernel)

private def box12112_14_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram640_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_14_gram642_run0 : Option (Grid 12) := box12112_14_gram642_run0Rows.map Grid.ofRows
private theorem box12112_14_gram642_run0_eq : (box12112_14_gram640_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_14_gram642_run0 := by decide +kernel

private theorem box12112_14_gram642_run : box12112_14_gram640_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_14_gram642_run0 :=
  box12112_14_gram642_run0_eq

private def box12112_14_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram642_run0 0 0 2 3 (93156080200034) false).map Grid.toRows)
private def box12112_14_gram642_left : Option (Grid 12) := box12112_14_gram642_leftRows.map Grid.ofRows
private theorem box12112_14_gram642_left_eq : splitChild? row12112Orientation.signs box12112_14_gram642_run0 0 0 2 3 (93156080200034) false = box12112_14_gram642_left := by decide +kernel

private def box12112_14_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram642_run0 0 0 2 3 (93156080200034) true).map Grid.toRows)
private def box12112_14_gram642_right : Option (Grid 12) := box12112_14_gram642_rightRows.map Grid.ofRows
private theorem box12112_14_gram642_right_eq : splitChild? row12112Orientation.signs box12112_14_gram642_run0 0 0 2 3 (93156080200034) true = box12112_14_gram642_right := by decide +kernel

private def box12112_14_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram642_left.bind (run row12112Orientation.signs 8 0x61946483845353828632613243212130))).map Grid.toRows)
private def box12112_14_gram643_run0 : Option (Grid 12) := box12112_14_gram643_run0Rows.map Grid.ofRows
private theorem box12112_14_gram643_run0_eq : (box12112_14_gram642_left.bind (run row12112Orientation.signs 8 0x61946483845353828632613243212130)) = box12112_14_gram643_run0 := by decide +kernel

private theorem box12112_14_gram643_run : box12112_14_gram642_left.bind (run row12112Orientation.signs 8 0x61946483845353828632613243212130) = box12112_14_gram643_run0 :=
  box12112_14_gram643_run0_eq

def box12112_14_gram643 : Tree 12 := .close 8 0x61946483845353828632613243212130
private theorem box12112_14_gram643_checked : box12112_14_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram642_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram643_run (by decide +kernel)

private def box12112_14_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram642_right.bind (run row12112Orientation.signs 20 0x40614031432164304230421061946483406384535382863261326032403143214210321042532130))).map Grid.toRows)
private def box12112_14_gram644_run0 : Option (Grid 12) := box12112_14_gram644_run0Rows.map Grid.ofRows
private theorem box12112_14_gram644_run0_eq : (box12112_14_gram642_right.bind (run row12112Orientation.signs 20 0x40614031432164304230421061946483406384535382863261326032403143214210321042532130)) = box12112_14_gram644_run0 := by decide +kernel

private theorem box12112_14_gram644_run : box12112_14_gram642_right.bind (run row12112Orientation.signs 20 0x40614031432164304230421061946483406384535382863261326032403143214210321042532130) = box12112_14_gram644_run0 :=
  box12112_14_gram644_run0_eq

def box12112_14_gram644 : Tree 12 := .close 20 0x40614031432164304230421061946483406384535382863261326032403143214210321042532130
private theorem box12112_14_gram644_checked : box12112_14_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram642_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram644_run (by decide +kernel)

def box12112_14_gram642 : Tree 12 := .split 1 0x4285 2 3 (93156080200034) box12112_14_gram643 box12112_14_gram644
private theorem box12112_14_gram642_checked : box12112_14_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram640_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram642_run box12112_14_gram642_left_eq box12112_14_gram642_right_eq box12112_14_gram643_checked box12112_14_gram644_checked

def box12112_14_gram640 : Tree 12 := .split 13 0x4210403186904391907170639362927176839162906261326032 2 8 (-102264373771162) box12112_14_gram641 box12112_14_gram642
private theorem box12112_14_gram640_checked : box12112_14_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram634_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram640_run box12112_14_gram640_left_eq box12112_14_gram640_right_eq box12112_14_gram641_checked box12112_14_gram642_checked

def box12112_14_gram634 : Tree 12 := .split 2 0x72839271 3 6 (51003243083561) box12112_14_gram635 box12112_14_gram640
private theorem box12112_14_gram634_checked : box12112_14_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram633_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram634_run box12112_14_gram634_left_eq box12112_14_gram634_right_eq box12112_14_gram635_checked box12112_14_gram640_checked

private def box12112_14_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram633_right.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b263b832b387b873b263b8326532b3875386b873b263a052b8326532b3875386b873b263b8326532b387b873b263b3875386b873b8326532b3875386b873b263b387b873b863b387b873b387b873b863b372928676837283b263b372863265327281862165825382518286528132))).map Grid.toRows)
private def box12112_14_gram645_run0 : Option (Grid 12) := box12112_14_gram645_run0Rows.map Grid.ofRows
private theorem box12112_14_gram645_run0_eq : (box12112_14_gram633_right.bind (run row12112Orientation.signs 32 0xa2b8b387a8b5b873b563b263b832b387b873b263b8326532b3875386b873b263a052b8326532b3875386b873b263b8326532b387b873b263b3875386b873b8326532b3875386b873b263b387b873b863b387b873b387b873b863b372928676837283b263b372863265327281862165825382518286528132)) = box12112_14_gram645_run0 := by decide +kernel

private def box12112_14_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram645_run0.bind (run row12112Orientation.signs 28 0xa2b8b387a8b5b873b563b263b832b387b873b263b8326532b3875386b873b263a052b8326532b3875386b873b263b8326532b387b873b263))).map Grid.toRows)
private def box12112_14_gram645_run32 : Option (Grid 12) := box12112_14_gram645_run32Rows.map Grid.ofRows
private theorem box12112_14_gram645_run32_eq : (box12112_14_gram645_run0.bind (run row12112Orientation.signs 28 0xa2b8b387a8b5b873b563b263b832b387b873b263b8326532b3875386b873b263a052b8326532b3875386b873b263b8326532b387b873b263)) = box12112_14_gram645_run32 := by decide +kernel

private theorem box12112_14_gram645_run : box12112_14_gram633_right.bind (run row12112Orientation.signs 60 0xa2b8b387a8b5b873b563b263b832b387b873b263b8326532b3875386b873b263a052b8326532b3875386b873b263b8326532b387b873b263b3875386b873b8326532b3875386b873b263b387b873b863b387b873b387b873b863b372928676837283b263b372863265327281862165825382518286528132) = box12112_14_gram645_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0xa2b8b387a8b5b873b563b263b832b387b873b263b8326532b3875386b873b263a052b8326532b3875386b873b263b8326532b387b873b263b3875386b873b8326532b3875386b873b263b387b873b863b387b873b387b873b863b372928676837283b263b372863265327281862165825382518286528132 box12112_14_gram645_run0_eq (box12112_14_gram645_run32_eq)

private def box12112_14_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram645_run32 0 0 3 6 (51003243083561) false).map Grid.toRows)
private def box12112_14_gram645_left : Option (Grid 12) := box12112_14_gram645_leftRows.map Grid.ofRows
private theorem box12112_14_gram645_left_eq : splitChild? row12112Orientation.signs box12112_14_gram645_run32 0 0 3 6 (51003243083561) false = box12112_14_gram645_left := by decide +kernel

private def box12112_14_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram645_run32 0 0 3 6 (51003243083561) true).map Grid.toRows)
private def box12112_14_gram645_right : Option (Grid 12) := box12112_14_gram645_rightRows.map Grid.ofRows
private theorem box12112_14_gram645_right_eq : splitChild? row12112Orientation.signs box12112_14_gram645_run32 0 0 3 6 (51003243083561) true = box12112_14_gram645_right := by decide +kernel

private def box12112_14_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram645_left.bind (run row12112Orientation.signs 32 0x521051ba50baa0b8a086a8b5b1a5b873b863b563b063a1526532b1325132503251baa2b8b3875386a8b5b1a5a194b873b863b563b26380639162a1526532b13261326032))).map Grid.toRows)
private def box12112_14_gram646_run0 : Option (Grid 12) := box12112_14_gram646_run0Rows.map Grid.ofRows
private theorem box12112_14_gram646_run0_eq : (box12112_14_gram645_left.bind (run row12112Orientation.signs 32 0x521051ba50baa0b8a086a8b5b1a5b873b863b563b063a1526532b1325132503251baa2b8b3875386a8b5b1a5a194b873b863b563b26380639162a1526532b13261326032)) = box12112_14_gram646_run0 := by decide +kernel

private def box12112_14_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram646_run0.bind (run row12112Orientation.signs 2 0x521051ba))).map Grid.toRows)
private def box12112_14_gram646_run32 : Option (Grid 12) := box12112_14_gram646_run32Rows.map Grid.ofRows
private theorem box12112_14_gram646_run32_eq : (box12112_14_gram646_run0.bind (run row12112Orientation.signs 2 0x521051ba)) = box12112_14_gram646_run32 := by decide +kernel

private theorem box12112_14_gram646_run : box12112_14_gram645_left.bind (run row12112Orientation.signs 34 0x521051ba50baa0b8a086a8b5b1a5b873b863b563b063a1526532b1325132503251baa2b8b3875386a8b5b1a5a194b873b863b563b26380639162a1526532b13261326032) = box12112_14_gram646_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x521051ba50baa0b8a086a8b5b1a5b873b863b563b063a1526532b1325132503251baa2b8b3875386a8b5b1a5a194b873b863b563b26380639162a1526532b13261326032 box12112_14_gram646_run0_eq (box12112_14_gram646_run32_eq)

def box12112_14_gram646 : Tree 12 := .close 34 0x521051ba50baa0b8a086a8b5b1a5b873b863b563b063a1526532b1325132503251baa2b8b3875386a8b5b1a5a194b873b863b563b26380639162a1526532b13261326032
private theorem box12112_14_gram646_checked : box12112_14_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram645_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram646_run (by decide +kernel)

private def box12112_14_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram645_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947183b56372638163916265326132))).map Grid.toRows)
private def box12112_14_gram647_run0 : Option (Grid 12) := box12112_14_gram647_run0Rows.map Grid.ofRows
private theorem box12112_14_gram647_run0_eq : (box12112_14_gram645_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947183b56372638163916265326132)) = box12112_14_gram647_run0 := by decide +kernel

private theorem box12112_14_gram647_run : box12112_14_gram645_right.bind (run row12112Orientation.signs 10 0x21b7b1a5a1947183b56372638163916265326132) = box12112_14_gram647_run0 :=
  box12112_14_gram647_run0_eq

def box12112_14_gram647 : Tree 12 := .close 10 0x21b7b1a5a1947183b56372638163916265326132
private theorem box12112_14_gram647_checked : box12112_14_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram645_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram647_run (by decide +kernel)

def box12112_14_gram645 : Tree 12 := .split 60 0xa2b8b387a8b5b873b563b263b832b387b873b263b8326532b3875386b873b263a052b8326532b3875386b873b263b8326532b387b873b263b3875386b873b8326532b3875386b873b263b387b873b863b387b873b387b873b863b372928676837283b263b372863265327281862165825382518286528132 3 6 (51003243083561) box12112_14_gram646 box12112_14_gram647
private theorem box12112_14_gram645_checked : box12112_14_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram633_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram645_run box12112_14_gram645_left_eq box12112_14_gram645_right_eq box12112_14_gram646_checked box12112_14_gram647_checked

def box12112_14_gram633 : Tree 12 := .split 8 0xb160b2639163b0639362865261326130 2 8 (-90676120585679) box12112_14_gram634 box12112_14_gram645
private theorem box12112_14_gram633_checked : box12112_14_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram615_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram633_run box12112_14_gram633_left_eq box12112_14_gram633_right_eq box12112_14_gram634_checked box12112_14_gram645_checked

def box12112_14_gram615 : Tree 12 := .split 2 0x92717283 3 6 (39037442363796) box12112_14_gram616 box12112_14_gram633
private theorem box12112_14_gram615_checked : box12112_14_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram614_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram615_run box12112_14_gram615_left_eq box12112_14_gram615_right_eq box12112_14_gram616_checked box12112_14_gram633_checked

private def box12112_14_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram614_right.bind (run row12112Orientation.signs 13 0x6194918464834381862184214285618391638163618286528132))).map Grid.toRows)
private def box12112_14_gram648_run0 : Option (Grid 12) := box12112_14_gram648_run0Rows.map Grid.ofRows
private theorem box12112_14_gram648_run0_eq : (box12112_14_gram614_right.bind (run row12112Orientation.signs 13 0x6194918464834381862184214285618391638163618286528132)) = box12112_14_gram648_run0 := by decide +kernel

private theorem box12112_14_gram648_run : box12112_14_gram614_right.bind (run row12112Orientation.signs 13 0x6194918464834381862184214285618391638163618286528132) = box12112_14_gram648_run0 :=
  box12112_14_gram648_run0_eq

def box12112_14_gram648 : Tree 12 := .close 13 0x6194918464834381862184214285618391638163618286528132
private theorem box12112_14_gram648_checked : box12112_14_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram614_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram648_run (by decide +kernel)

def box12112_14_gram614 : Tree 12 := .split 6 0x513251205063936265326032 2 8 (-67499614214713) box12112_14_gram615 box12112_14_gram648
private theorem box12112_14_gram614_checked : box12112_14_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram613_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram614_run box12112_14_gram614_left_eq box12112_14_gram614_right_eq box12112_14_gram615_checked box12112_14_gram648_checked

private def box12112_14_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram613_right.bind (run row12112Orientation.signs 2 0x86736132))).map Grid.toRows)
private def box12112_14_gram649_run0 : Option (Grid 12) := box12112_14_gram649_run0Rows.map Grid.ofRows
private theorem box12112_14_gram649_run0_eq : (box12112_14_gram613_right.bind (run row12112Orientation.signs 2 0x86736132)) = box12112_14_gram649_run0 := by decide +kernel

private theorem box12112_14_gram649_run : box12112_14_gram613_right.bind (run row12112Orientation.signs 2 0x86736132) = box12112_14_gram649_run0 :=
  box12112_14_gram649_run0_eq

private def box12112_14_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram649_run0 0 0 2 8 (-67499614214713) false).map Grid.toRows)
private def box12112_14_gram649_left : Option (Grid 12) := box12112_14_gram649_leftRows.map Grid.ofRows
private theorem box12112_14_gram649_left_eq : splitChild? row12112Orientation.signs box12112_14_gram649_run0 0 0 2 8 (-67499614214713) false = box12112_14_gram649_left := by decide +kernel

private def box12112_14_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram649_run0 0 0 2 8 (-67499614214713) true).map Grid.toRows)
private def box12112_14_gram649_right : Option (Grid 12) := box12112_14_gram649_rightRows.map Grid.ofRows
private theorem box12112_14_gram649_right_eq : splitChild? row12112Orientation.signs box12112_14_gram649_run0 0 0 2 8 (-67499614214713) true = box12112_14_gram649_right := by decide +kernel

private def box12112_14_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram649_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_14_gram650_run0 : Option (Grid 12) := box12112_14_gram650_run0Rows.map Grid.ofRows
private theorem box12112_14_gram650_run0_eq : (box12112_14_gram649_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_14_gram650_run0 := by decide +kernel

private theorem box12112_14_gram650_run : box12112_14_gram649_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_14_gram650_run0 :=
  box12112_14_gram650_run0_eq

private def box12112_14_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram650_run0 0 0 3 6 (86900645242856) false).map Grid.toRows)
private def box12112_14_gram650_left : Option (Grid 12) := box12112_14_gram650_leftRows.map Grid.ofRows
private theorem box12112_14_gram650_left_eq : splitChild? row12112Orientation.signs box12112_14_gram650_run0 0 0 3 6 (86900645242856) false = box12112_14_gram650_left := by decide +kernel

private def box12112_14_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram650_run0 0 0 3 6 (86900645242856) true).map Grid.toRows)
private def box12112_14_gram650_right : Option (Grid 12) := box12112_14_gram650_rightRows.map Grid.ofRows
private theorem box12112_14_gram650_right_eq : splitChild? row12112Orientation.signs box12112_14_gram650_run0 0 0 3 6 (86900645242856) true = box12112_14_gram650_right := by decide +kernel

private def box12112_14_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram650_left.bind (run row12112Orientation.signs 25 0x3061619464324321423042964031432164304230403143214210439140319362439192717263916276839163936261326032))).map Grid.toRows)
private def box12112_14_gram651_run0 : Option (Grid 12) := box12112_14_gram651_run0Rows.map Grid.ofRows
private theorem box12112_14_gram651_run0_eq : (box12112_14_gram650_left.bind (run row12112Orientation.signs 25 0x3061619464324321423042964031432164304230403143214210439140319362439192717263916276839163936261326032)) = box12112_14_gram651_run0 := by decide +kernel

private theorem box12112_14_gram651_run : box12112_14_gram650_left.bind (run row12112Orientation.signs 25 0x3061619464324321423042964031432164304230403143214210439140319362439192717263916276839163936261326032) = box12112_14_gram651_run0 :=
  box12112_14_gram651_run0_eq

def box12112_14_gram651 : Tree 12 := .close 25 0x3061619464324321423042964031432164304230403143214210439140319362439192717263916276839163936261326032
private theorem box12112_14_gram651_checked : box12112_14_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram650_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram651_run (by decide +kernel)

private def box12112_14_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram650_right.bind (run row12112Orientation.signs 32 0x61b771b6619476b3b342b142b4326432b26143214230b3874296b1a46194b873b172b342a142b4326432403143214230b3874296b863b26340314321643042304031432142104391403172639362763243919271b120a1947683b0639362916261326032))).map Grid.toRows)
private def box12112_14_gram652_run0 : Option (Grid 12) := box12112_14_gram652_run0Rows.map Grid.ofRows
private theorem box12112_14_gram652_run0_eq : (box12112_14_gram650_right.bind (run row12112Orientation.signs 32 0x61b771b6619476b3b342b142b4326432b26143214230b3874296b1a46194b873b172b342a142b4326432403143214230b3874296b863b26340314321643042304031432142104391403172639362763243919271b120a1947683b0639362916261326032)) = box12112_14_gram652_run0 := by decide +kernel

private def box12112_14_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram652_run0.bind (run row12112Orientation.signs 18 0x61b771b6619476b3b342b142b4326432b26143214230b3874296b1a46194b873b172b342))).map Grid.toRows)
private def box12112_14_gram652_run32 : Option (Grid 12) := box12112_14_gram652_run32Rows.map Grid.ofRows
private theorem box12112_14_gram652_run32_eq : (box12112_14_gram652_run0.bind (run row12112Orientation.signs 18 0x61b771b6619476b3b342b142b4326432b26143214230b3874296b1a46194b873b172b342)) = box12112_14_gram652_run32 := by decide +kernel

private theorem box12112_14_gram652_run : box12112_14_gram650_right.bind (run row12112Orientation.signs 50 0x61b771b6619476b3b342b142b4326432b26143214230b3874296b1a46194b873b172b342a142b4326432403143214230b3874296b863b26340314321643042304031432142104391403172639362763243919271b120a1947683b0639362916261326032) = box12112_14_gram652_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x61b771b6619476b3b342b142b4326432b26143214230b3874296b1a46194b873b172b342a142b4326432403143214230b3874296b863b26340314321643042304031432142104391403172639362763243919271b120a1947683b0639362916261326032 box12112_14_gram652_run0_eq (box12112_14_gram652_run32_eq)

def box12112_14_gram652 : Tree 12 := .close 50 0x61b771b6619476b3b342b142b4326432b26143214230b3874296b1a46194b873b172b342a142b4326432403143214230b3874296b863b26340314321643042304031432142104391403172639362763243919271b120a1947683b0639362916261326032
private theorem box12112_14_gram652_checked : box12112_14_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram650_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram652_run (by decide +kernel)

def box12112_14_gram650 : Tree 12 := .split 2 0x92717283 3 6 (86900645242856) box12112_14_gram651 box12112_14_gram652
private theorem box12112_14_gram650_checked : box12112_14_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram649_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram650_run box12112_14_gram650_left_eq box12112_14_gram650_right_eq box12112_14_gram651_checked box12112_14_gram652_checked

private def box12112_14_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram649_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_14_gram653_run0 : Option (Grid 12) := box12112_14_gram653_run0Rows.map Grid.ofRows
private theorem box12112_14_gram653_run0_eq : (box12112_14_gram649_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_14_gram653_run0 := by decide +kernel

private theorem box12112_14_gram653_run : box12112_14_gram649_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_14_gram653_run0 :=
  box12112_14_gram653_run0_eq

def box12112_14_gram653 : Tree 12 := .close 3 0x816286328132
private theorem box12112_14_gram653_checked : box12112_14_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram649_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram653_run (by decide +kernel)

def box12112_14_gram649 : Tree 12 := .split 2 0x86736132 2 8 (-67499614214713) box12112_14_gram650 box12112_14_gram653
private theorem box12112_14_gram649_checked : box12112_14_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram613_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram649_run box12112_14_gram649_left_eq box12112_14_gram649_right_eq box12112_14_gram650_checked box12112_14_gram653_checked

def box12112_14_gram613 : Tree 12 := .split 18 0x927142103210728321303210213032102130321021303210213061203210425372302130 3 6 (62969043803326) box12112_14_gram614 box12112_14_gram649
theorem box12112_14_gram613_checked : box12112_14_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram553_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram613_run box12112_14_gram613_left_eq box12112_14_gram613_right_eq box12112_14_gram614_checked box12112_14_gram649_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
