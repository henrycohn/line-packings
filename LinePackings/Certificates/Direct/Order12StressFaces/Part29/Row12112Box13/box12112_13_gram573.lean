module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_13_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram517_right.bind (run row12112Orientation.signs 22 0x3210213042103210213032102130321021303210213032102130321021303210213061203210425372302130))).map Grid.toRows)
private def box12112_13_gram573_run0 : Option (Grid 12) := box12112_13_gram573_run0Rows.map Grid.ofRows
private theorem box12112_13_gram573_run0_eq : (box12112_13_gram517_right.bind (run row12112Orientation.signs 22 0x3210213042103210213032102130321021303210213032102130321021303210213061203210425372302130)) = box12112_13_gram573_run0 := by decide +kernel

private theorem box12112_13_gram573_run : box12112_13_gram517_right.bind (run row12112Orientation.signs 22 0x3210213042103210213032102130321021303210213032102130321021303210213061203210425372302130) = box12112_13_gram573_run0 :=
  box12112_13_gram573_run0_eq

private def box12112_13_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram573_run0 0 0 3 6 (62615499902883) false).map Grid.toRows)
private def box12112_13_gram573_left : Option (Grid 12) := box12112_13_gram573_leftRows.map Grid.ofRows
private theorem box12112_13_gram573_left_eq : splitChild? row12112Orientation.signs box12112_13_gram573_run0 0 0 3 6 (62615499902883) false = box12112_13_gram573_left := by decide +kernel

private def box12112_13_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram573_run0 0 0 3 6 (62615499902883) true).map Grid.toRows)
private def box12112_13_gram573_right : Option (Grid 12) := box12112_13_gram573_rightRows.map Grid.ofRows
private theorem box12112_13_gram573_right_eq : splitChild? row12112Orientation.signs box12112_13_gram573_run0 0 0 3 6 (62615499902883) true = box12112_13_gram573_right := by decide +kernel

private def box12112_13_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram573_left.bind (run row12112Orientation.signs 5 0x51325120506265326032))).map Grid.toRows)
private def box12112_13_gram574_run0 : Option (Grid 12) := box12112_13_gram574_run0Rows.map Grid.ofRows
private theorem box12112_13_gram574_run0_eq : (box12112_13_gram573_left.bind (run row12112Orientation.signs 5 0x51325120506265326032)) = box12112_13_gram574_run0 := by decide +kernel

private theorem box12112_13_gram574_run : box12112_13_gram573_left.bind (run row12112Orientation.signs 5 0x51325120506265326032) = box12112_13_gram574_run0 :=
  box12112_13_gram574_run0_eq

private def box12112_13_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram574_run0 0 0 2 8 (-67047317874558) false).map Grid.toRows)
private def box12112_13_gram574_left : Option (Grid 12) := box12112_13_gram574_leftRows.map Grid.ofRows
private theorem box12112_13_gram574_left_eq : splitChild? row12112Orientation.signs box12112_13_gram574_run0 0 0 2 8 (-67047317874558) false = box12112_13_gram574_left := by decide +kernel

private def box12112_13_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram574_run0 0 0 2 8 (-67047317874558) true).map Grid.toRows)
private def box12112_13_gram574_right : Option (Grid 12) := box12112_13_gram574_rightRows.map Grid.ofRows
private theorem box12112_13_gram574_right_eq : splitChild? row12112Orientation.signs box12112_13_gram574_run0 0 0 2 8 (-67047317874558) true = box12112_13_gram574_right := by decide +kernel

private def box12112_13_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram574_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_13_gram575_run0 : Option (Grid 12) := box12112_13_gram575_run0Rows.map Grid.ofRows
private theorem box12112_13_gram575_run0_eq : (box12112_13_gram574_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_13_gram575_run0 := by decide +kernel

private theorem box12112_13_gram575_run : box12112_13_gram574_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_13_gram575_run0 :=
  box12112_13_gram575_run0_eq

private def box12112_13_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram575_run0 0 0 3 6 (38655760805523) false).map Grid.toRows)
private def box12112_13_gram575_left : Option (Grid 12) := box12112_13_gram575_leftRows.map Grid.ofRows
private theorem box12112_13_gram575_left_eq : splitChild? row12112Orientation.signs box12112_13_gram575_run0 0 0 3 6 (38655760805523) false = box12112_13_gram575_left := by decide +kernel

private def box12112_13_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram575_run0 0 0 3 6 (38655760805523) true).map Grid.toRows)
private def box12112_13_gram575_right : Option (Grid 12) := box12112_13_gram575_rightRows.map Grid.ofRows
private theorem box12112_13_gram575_right_eq : splitChild? row12112Orientation.signs box12112_13_gram575_run0 0 0 3 6 (38655760805523) true = box12112_13_gram575_right := by decide +kernel

private def box12112_13_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram575_left.bind (run row12112Orientation.signs 3 0xb162b2636130))).map Grid.toRows)
private def box12112_13_gram576_run0 : Option (Grid 12) := box12112_13_gram576_run0Rows.map Grid.ofRows
private theorem box12112_13_gram576_run0_eq : (box12112_13_gram575_left.bind (run row12112Orientation.signs 3 0xb162b2636130)) = box12112_13_gram576_run0 := by decide +kernel

private theorem box12112_13_gram576_run : box12112_13_gram575_left.bind (run row12112Orientation.signs 3 0xb162b2636130) = box12112_13_gram576_run0 :=
  box12112_13_gram576_run0_eq

private def box12112_13_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram576_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram576_left : Option (Grid 12) := box12112_13_gram576_leftRows.map Grid.ofRows
private theorem box12112_13_gram576_left_eq : splitChild? row12112Orientation.signs box12112_13_gram576_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram576_left := by decide +kernel

private def box12112_13_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram576_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram576_right : Option (Grid 12) := box12112_13_gram576_rightRows.map Grid.ofRows
private theorem box12112_13_gram576_right_eq : splitChild? row12112Orientation.signs box12112_13_gram576_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram576_right := by decide +kernel

private def box12112_13_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram576_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_13_gram577_run0 : Option (Grid 12) := box12112_13_gram577_run0Rows.map Grid.ofRows
private theorem box12112_13_gram577_run0_eq : (box12112_13_gram576_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_13_gram577_run0 := by decide +kernel

private theorem box12112_13_gram577_run : box12112_13_gram576_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_13_gram577_run0 :=
  box12112_13_gram577_run0_eq

private def box12112_13_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram577_run0 0 0 3 6 (26675891256843) false).map Grid.toRows)
private def box12112_13_gram577_left : Option (Grid 12) := box12112_13_gram577_leftRows.map Grid.ofRows
private theorem box12112_13_gram577_left_eq : splitChild? row12112Orientation.signs box12112_13_gram577_run0 0 0 3 6 (26675891256843) false = box12112_13_gram577_left := by decide +kernel

private def box12112_13_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram577_run0 0 0 3 6 (26675891256843) true).map Grid.toRows)
private def box12112_13_gram577_right : Option (Grid 12) := box12112_13_gram577_rightRows.map Grid.ofRows
private theorem box12112_13_gram577_right_eq : splitChild? row12112Orientation.signs box12112_13_gram577_run0 0 0 3 6 (26675891256843) true = box12112_13_gram577_right := by decide +kernel

private def box12112_13_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram577_left.bind (run row12112Orientation.signs 24 0x806386908063869076838063869080638690806390718690706390717683918386737063936290628632763261326032))).map Grid.toRows)
private def box12112_13_gram578_run0 : Option (Grid 12) := box12112_13_gram578_run0Rows.map Grid.ofRows
private theorem box12112_13_gram578_run0_eq : (box12112_13_gram577_left.bind (run row12112Orientation.signs 24 0x806386908063869076838063869080638690806390718690706390717683918386737063936290628632763261326032)) = box12112_13_gram578_run0 := by decide +kernel

private theorem box12112_13_gram578_run : box12112_13_gram577_left.bind (run row12112Orientation.signs 24 0x806386908063869076838063869080638690806390718690706390717683918386737063936290628632763261326032) = box12112_13_gram578_run0 :=
  box12112_13_gram578_run0_eq

private def box12112_13_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram578_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram578_left : Option (Grid 12) := box12112_13_gram578_leftRows.map Grid.ofRows
private theorem box12112_13_gram578_left_eq : splitChild? row12112Orientation.signs box12112_13_gram578_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram578_left := by decide +kernel

private def box12112_13_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram578_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram578_right : Option (Grid 12) := box12112_13_gram578_rightRows.map Grid.ofRows
private theorem box12112_13_gram578_right_eq : splitChild? row12112Orientation.signs box12112_13_gram578_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram578_right := by decide +kernel

private def box12112_13_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram578_left.bind (run row12112Orientation.signs 17 0x32616198819391838163869293829362927192867283918393628632813292718690))).map Grid.toRows)
private def box12112_13_gram579_run0 : Option (Grid 12) := box12112_13_gram579_run0Rows.map Grid.ofRows
private theorem box12112_13_gram579_run0_eq : (box12112_13_gram578_left.bind (run row12112Orientation.signs 17 0x32616198819391838163869293829362927192867283918393628632813292718690)) = box12112_13_gram579_run0 := by decide +kernel

private theorem box12112_13_gram579_run : box12112_13_gram578_left.bind (run row12112Orientation.signs 17 0x32616198819391838163869293829362927192867283918393628632813292718690) = box12112_13_gram579_run0 :=
  box12112_13_gram579_run0_eq

def box12112_13_gram579 : Tree 12 := .close 17 0x32616198819391838163869293829362927192867283918393628632813292718690
private theorem box12112_13_gram579_checked : box12112_13_gram579.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram578_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram579_run (by decide +kernel)

private def box12112_13_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram578_right.bind (run row12112Orientation.signs 14 0xb2635182b3728132a19491838173b263b37271327283b26372638132))).map Grid.toRows)
private def box12112_13_gram580_run0 : Option (Grid 12) := box12112_13_gram580_run0Rows.map Grid.ofRows
private theorem box12112_13_gram580_run0_eq : (box12112_13_gram578_right.bind (run row12112Orientation.signs 14 0xb2635182b3728132a19491838173b263b37271327283b26372638132)) = box12112_13_gram580_run0 := by decide +kernel

private theorem box12112_13_gram580_run : box12112_13_gram578_right.bind (run row12112Orientation.signs 14 0xb2635182b3728132a19491838173b263b37271327283b26372638132) = box12112_13_gram580_run0 :=
  box12112_13_gram580_run0_eq

private def box12112_13_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram580_run0 0 0 2 3 (92778559996478) false).map Grid.toRows)
private def box12112_13_gram580_left : Option (Grid 12) := box12112_13_gram580_leftRows.map Grid.ofRows
private theorem box12112_13_gram580_left_eq : splitChild? row12112Orientation.signs box12112_13_gram580_run0 0 0 2 3 (92778559996478) false = box12112_13_gram580_left := by decide +kernel

private def box12112_13_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram580_run0 0 0 2 3 (92778559996478) true).map Grid.toRows)
private def box12112_13_gram580_right : Option (Grid 12) := box12112_13_gram580_rightRows.map Grid.ofRows
private theorem box12112_13_gram580_right_eq : splitChild? row12112Orientation.signs box12112_13_gram580_run0 0 0 2 3 (92778559996478) true = box12112_13_gram580_right := by decide +kernel

private def box12112_13_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram580_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582538291825182b372b172863281327132))).map Grid.toRows)
private def box12112_13_gram581_run0 : Option (Grid 12) := box12112_13_gram581_run0Rows.map Grid.ofRows
private theorem box12112_13_gram581_run0_eq : (box12112_13_gram580_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582538291825182b372b172863281327132)) = box12112_13_gram581_run0 := by decide +kernel

private theorem box12112_13_gram581_run : box12112_13_gram580_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582538291825182b372b172863281327132) = box12112_13_gram581_run0 :=
  box12112_13_gram581_run0_eq

def box12112_13_gram581 : Tree 12 := .close 12 0xb1a5a194b5636582538291825182b372b172863281327132
private theorem box12112_13_gram581_checked : box12112_13_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram580_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram581_run (by decide +kernel)

private def box12112_13_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram580_right.bind (run row12112Orientation.signs 21 0x21b7b1a5a194728391837183b563b263a982658253825182b37286326532813251329271a25153212130))).map Grid.toRows)
private def box12112_13_gram582_run0 : Option (Grid 12) := box12112_13_gram582_run0Rows.map Grid.ofRows
private theorem box12112_13_gram582_run0_eq : (box12112_13_gram580_right.bind (run row12112Orientation.signs 21 0x21b7b1a5a194728391837183b563b263a982658253825182b37286326532813251329271a25153212130)) = box12112_13_gram582_run0 := by decide +kernel

private theorem box12112_13_gram582_run : box12112_13_gram580_right.bind (run row12112Orientation.signs 21 0x21b7b1a5a194728391837183b563b263a982658253825182b37286326532813251329271a25153212130) = box12112_13_gram582_run0 :=
  box12112_13_gram582_run0_eq

def box12112_13_gram582 : Tree 12 := .close 21 0x21b7b1a5a194728391837183b563b263a982658253825182b37286326532813251329271a25153212130
private theorem box12112_13_gram582_checked : box12112_13_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram580_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram582_run (by decide +kernel)

def box12112_13_gram580 : Tree 12 := .split 14 0xb2635182b3728132a19491838173b263b37271327283b26372638132 2 3 (92778559996478) box12112_13_gram581 box12112_13_gram582
private theorem box12112_13_gram580_checked : box12112_13_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram578_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram580_run box12112_13_gram580_left_eq box12112_13_gram580_right_eq box12112_13_gram581_checked box12112_13_gram582_checked

def box12112_13_gram578 : Tree 12 := .split 24 0x806386908063869076838063869080638690806390718690706390717683918386737063936290628632763261326032 2 8 (-101878972027680) box12112_13_gram579 box12112_13_gram580
private theorem box12112_13_gram578_checked : box12112_13_gram578.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram577_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram578_run box12112_13_gram578_left_eq box12112_13_gram578_right_eq box12112_13_gram579_checked box12112_13_gram580_checked

private def box12112_13_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram577_right.bind (run row12112Orientation.signs 20 0x76838063869080638690806386908063869090717063936292717683918393629062865265326032))).map Grid.toRows)
private def box12112_13_gram583_run0 : Option (Grid 12) := box12112_13_gram583_run0Rows.map Grid.ofRows
private theorem box12112_13_gram583_run0_eq : (box12112_13_gram577_right.bind (run row12112Orientation.signs 20 0x76838063869080638690806386908063869090717063936292717683918393629062865265326032)) = box12112_13_gram583_run0 := by decide +kernel

private theorem box12112_13_gram583_run : box12112_13_gram577_right.bind (run row12112Orientation.signs 20 0x76838063869080638690806386908063869090717063936292717683918393629062865265326032) = box12112_13_gram583_run0 :=
  box12112_13_gram583_run0_eq

private def box12112_13_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram583_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram583_left : Option (Grid 12) := box12112_13_gram583_leftRows.map Grid.ofRows
private theorem box12112_13_gram583_left_eq : splitChild? row12112Orientation.signs box12112_13_gram583_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram583_left := by decide +kernel

private def box12112_13_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram583_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram583_right : Option (Grid 12) := box12112_13_gram583_rightRows.map Grid.ofRows
private theorem box12112_13_gram583_right_eq : splitChild? row12112Orientation.signs box12112_13_gram583_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram583_right := by decide +kernel

private def box12112_13_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram583_left.bind (run row12112Orientation.signs 15 0x632161946430439140319183936243919271928672839183863281328690))).map Grid.toRows)
private def box12112_13_gram584_run0 : Option (Grid 12) := box12112_13_gram584_run0Rows.map Grid.ofRows
private theorem box12112_13_gram584_run0_eq : (box12112_13_gram583_left.bind (run row12112Orientation.signs 15 0x632161946430439140319183936243919271928672839183863281328690)) = box12112_13_gram584_run0 := by decide +kernel

private theorem box12112_13_gram584_run : box12112_13_gram583_left.bind (run row12112Orientation.signs 15 0x632161946430439140319183936243919271928672839183863281328690) = box12112_13_gram584_run0 :=
  box12112_13_gram584_run0_eq

def box12112_13_gram584 : Tree 12 := .close 15 0x632161946430439140319183936243919271928672839183863281328690
private theorem box12112_13_gram584_checked : box12112_13_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram583_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram584_run (by decide +kernel)

private def box12112_13_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram583_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a19491838152a94151baa152a2b1a152a2b1a152a2b1b1a5b563b263b372b172b263b372b263b3727183b2635182b3728132a19491838173b263b37271327283b2637263658286328132))).map Grid.toRows)
private def box12112_13_gram585_run0 : Option (Grid 12) := box12112_13_gram585_run0Rows.map Grid.ofRows
private theorem box12112_13_gram585_run0_eq : (box12112_13_gram583_right.bind (run row12112Orientation.signs 32 0x21b7b1a5a19491838152a94151baa152a2b1a152a2b1a152a2b1b1a5b563b263b372b172b263b372b263b3727183b2635182b3728132a19491838173b263b37271327283b2637263658286328132)) = box12112_13_gram585_run0 := by decide +kernel

private def box12112_13_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram585_run0.bind (run row12112Orientation.signs 7 0x21b7b1a5a19491838152a94151ba))).map Grid.toRows)
private def box12112_13_gram585_run32 : Option (Grid 12) := box12112_13_gram585_run32Rows.map Grid.ofRows
private theorem box12112_13_gram585_run32_eq : (box12112_13_gram585_run0.bind (run row12112Orientation.signs 7 0x21b7b1a5a19491838152a94151ba)) = box12112_13_gram585_run32 := by decide +kernel

private theorem box12112_13_gram585_run : box12112_13_gram583_right.bind (run row12112Orientation.signs 39 0x21b7b1a5a19491838152a94151baa152a2b1a152a2b1a152a2b1b1a5b563b263b372b172b263b372b263b3727183b2635182b3728132a19491838173b263b37271327283b2637263658286328132) = box12112_13_gram585_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x21b7b1a5a19491838152a94151baa152a2b1a152a2b1a152a2b1b1a5b563b263b372b172b263b372b263b3727183b2635182b3728132a19491838173b263b37271327283b2637263658286328132 box12112_13_gram585_run0_eq (box12112_13_gram585_run32_eq)

def box12112_13_gram585 : Tree 12 := .close 39 0x21b7b1a5a19491838152a94151baa152a2b1a152a2b1a152a2b1b1a5b563b263b372b172b263b372b263b3727183b2635182b3728132a19491838173b263b37271327283b2637263658286328132
private theorem box12112_13_gram585_checked : box12112_13_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram583_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram585_run (by decide +kernel)

def box12112_13_gram583 : Tree 12 := .split 20 0x76838063869080638690806386908063869090717063936292717683918393629062865265326032 2 8 (-101878972027680) box12112_13_gram584 box12112_13_gram585
private theorem box12112_13_gram583_checked : box12112_13_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram577_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram583_run box12112_13_gram583_left_eq box12112_13_gram583_right_eq box12112_13_gram584_checked box12112_13_gram585_checked

def box12112_13_gram577 : Tree 12 := .split 2 0x72838132 3 6 (26675891256843) box12112_13_gram578 box12112_13_gram583
private theorem box12112_13_gram577_checked : box12112_13_gram577.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram576_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram577_run box12112_13_gram577_left_eq box12112_13_gram577_right_eq box12112_13_gram578_checked box12112_13_gram583_checked

private def box12112_13_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram576_right.bind (run row12112Orientation.signs 32 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b37286327283b263b37286526532728142855382918251828132))).map Grid.toRows)
private def box12112_13_gram586_run0 : Option (Grid 12) := box12112_13_gram586_run0Rows.map Grid.ofRows
private theorem box12112_13_gram586_run0_eq : (box12112_13_gram576_right.bind (run row12112Orientation.signs 32 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b37286327283b263b37286526532728142855382918251828132)) = box12112_13_gram586_run0 := by decide +kernel

private def box12112_13_gram586_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram586_run0.bind (run row12112Orientation.signs 10 0xb387b873b863b387b873b863b387b873b863b387))).map Grid.toRows)
private def box12112_13_gram586_run32 : Option (Grid 12) := box12112_13_gram586_run32Rows.map Grid.ofRows
private theorem box12112_13_gram586_run32_eq : (box12112_13_gram586_run0.bind (run row12112Orientation.signs 10 0xb387b873b863b387b873b863b387b873b863b387)) = box12112_13_gram586_run32 := by decide +kernel

private theorem box12112_13_gram586_run : box12112_13_gram576_right.bind (run row12112Orientation.signs 42 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b37286327283b263b37286526532728142855382918251828132) = box12112_13_gram586_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b37286327283b263b37286526532728142855382918251828132 box12112_13_gram586_run0_eq (box12112_13_gram586_run32_eq)

private def box12112_13_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram586_run32 0 0 3 6 (26675891256843) false).map Grid.toRows)
private def box12112_13_gram586_left : Option (Grid 12) := box12112_13_gram586_leftRows.map Grid.ofRows
private theorem box12112_13_gram586_left_eq : splitChild? row12112Orientation.signs box12112_13_gram586_run32 0 0 3 6 (26675891256843) false = box12112_13_gram586_left := by decide +kernel

private def box12112_13_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram586_run32 0 0 3 6 (26675891256843) true).map Grid.toRows)
private def box12112_13_gram586_right : Option (Grid 12) := box12112_13_gram586_rightRows.map Grid.ofRows
private theorem box12112_13_gram586_right_eq : splitChild? row12112Orientation.signs box12112_13_gram586_run32 0 0 3 6 (26675891256843) true = box12112_13_gram586_right := by decide +kernel

private def box12112_13_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram586_left.bind (run row12112Orientation.signs 22 0x91849162846161946480403143b2b387b873b863b263b387b873b863b387b873b863b387b863806361326032))).map Grid.toRows)
private def box12112_13_gram587_run0 : Option (Grid 12) := box12112_13_gram587_run0Rows.map Grid.ofRows
private theorem box12112_13_gram587_run0_eq : (box12112_13_gram586_left.bind (run row12112Orientation.signs 22 0x91849162846161946480403143b2b387b873b863b263b387b873b863b387b873b863b387b863806361326032)) = box12112_13_gram587_run0 := by decide +kernel

private theorem box12112_13_gram587_run : box12112_13_gram586_left.bind (run row12112Orientation.signs 22 0x91849162846161946480403143b2b387b873b863b263b387b873b863b387b873b863b387b863806361326032) = box12112_13_gram587_run0 :=
  box12112_13_gram587_run0_eq

def box12112_13_gram587 : Tree 12 := .close 22 0x91849162846161946480403143b2b387b873b863b263b387b873b863b387b873b863b387b863806361326032
private theorem box12112_13_gram587_checked : box12112_13_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram586_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram587_run (by decide +kernel)

private def box12112_13_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram586_right.bind (run row12112Orientation.signs 32 0x521051ba50ba21b7a086a8b5b1a551a4a6b3b873b5637263b063a352a1526532b13271325461a320512050baa2b8a0b8b387a3865386a8b576b3b873b863b563b2637263b063a6536532b387a3b65386a19476b3b873b8639162a052653250329271a251b387538692867183b873b86380638632653261326032))).map Grid.toRows)
private def box12112_13_gram588_run0 : Option (Grid 12) := box12112_13_gram588_run0Rows.map Grid.ofRows
private theorem box12112_13_gram588_run0_eq : (box12112_13_gram586_right.bind (run row12112Orientation.signs 32 0x521051ba50ba21b7a086a8b5b1a551a4a6b3b873b5637263b063a352a1526532b13271325461a320512050baa2b8a0b8b387a3865386a8b576b3b873b863b563b2637263b063a6536532b387a3b65386a19476b3b873b8639162a052653250329271a251b387538692867183b873b86380638632653261326032)) = box12112_13_gram588_run0 := by decide +kernel

private def box12112_13_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram588_run0.bind (run row12112Orientation.signs 29 0x521051ba50ba21b7a086a8b5b1a551a4a6b3b873b5637263b063a352a1526532b13271325461a320512050baa2b8a0b8b387a3865386a8b576b3))).map Grid.toRows)
private def box12112_13_gram588_run32 : Option (Grid 12) := box12112_13_gram588_run32Rows.map Grid.ofRows
private theorem box12112_13_gram588_run32_eq : (box12112_13_gram588_run0.bind (run row12112Orientation.signs 29 0x521051ba50ba21b7a086a8b5b1a551a4a6b3b873b5637263b063a352a1526532b13271325461a320512050baa2b8a0b8b387a3865386a8b576b3)) = box12112_13_gram588_run32 := by decide +kernel

private theorem box12112_13_gram588_run : box12112_13_gram586_right.bind (run row12112Orientation.signs 61 0x521051ba50ba21b7a086a8b5b1a551a4a6b3b873b5637263b063a352a1526532b13271325461a320512050baa2b8a0b8b387a3865386a8b576b3b873b863b563b2637263b063a6536532b387a3b65386a19476b3b873b8639162a052653250329271a251b387538692867183b873b86380638632653261326032) = box12112_13_gram588_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0x521051ba50ba21b7a086a8b5b1a551a4a6b3b873b5637263b063a352a1526532b13271325461a320512050baa2b8a0b8b387a3865386a8b576b3b873b863b563b2637263b063a6536532b387a3b65386a19476b3b873b8639162a052653250329271a251b387538692867183b873b86380638632653261326032 box12112_13_gram588_run0_eq (box12112_13_gram588_run32_eq)

def box12112_13_gram588 : Tree 12 := .close 61 0x521051ba50ba21b7a086a8b5b1a551a4a6b3b873b5637263b063a352a1526532b13271325461a320512050baa2b8a0b8b387a3865386a8b576b3b873b863b563b2637263b063a6536532b387a3b65386a19476b3b873b8639162a052653250329271a251b387538692867183b873b86380638632653261326032
private theorem box12112_13_gram588_checked : box12112_13_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram586_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram588_run (by decide +kernel)

def box12112_13_gram586 : Tree 12 := .split 42 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b263b37286327283b263b37286526532728142855382918251828132 3 6 (26675891256843) box12112_13_gram587 box12112_13_gram588
private theorem box12112_13_gram586_checked : box12112_13_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram576_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram586_run box12112_13_gram586_left_eq box12112_13_gram586_right_eq box12112_13_gram587_checked box12112_13_gram588_checked

def box12112_13_gram576 : Tree 12 := .split 3 0xb162b2636130 2 8 (-90268420643306) box12112_13_gram577 box12112_13_gram586
private theorem box12112_13_gram576_checked : box12112_13_gram576.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram575_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram576_run box12112_13_gram576_left_eq box12112_13_gram576_right_eq box12112_13_gram577_checked box12112_13_gram586_checked

private def box12112_13_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram575_right.bind (run row12112Orientation.signs 7 0xb26391639362b162865261326130))).map Grid.toRows)
private def box12112_13_gram589_run0 : Option (Grid 12) := box12112_13_gram589_run0Rows.map Grid.ofRows
private theorem box12112_13_gram589_run0_eq : (box12112_13_gram575_right.bind (run row12112Orientation.signs 7 0xb26391639362b162865261326130)) = box12112_13_gram589_run0 := by decide +kernel

private theorem box12112_13_gram589_run : box12112_13_gram575_right.bind (run row12112Orientation.signs 7 0xb26391639362b162865261326130) = box12112_13_gram589_run0 :=
  box12112_13_gram589_run0_eq

private def box12112_13_gram589_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram589_run0 0 0 2 8 (-90268420643306) false).map Grid.toRows)
private def box12112_13_gram589_left : Option (Grid 12) := box12112_13_gram589_leftRows.map Grid.ofRows
private theorem box12112_13_gram589_left_eq : splitChild? row12112Orientation.signs box12112_13_gram589_run0 0 0 2 8 (-90268420643306) false = box12112_13_gram589_left := by decide +kernel

private def box12112_13_gram589_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram589_run0 0 0 2 8 (-90268420643306) true).map Grid.toRows)
private def box12112_13_gram589_right : Option (Grid 12) := box12112_13_gram589_rightRows.map Grid.ofRows
private theorem box12112_13_gram589_right_eq : splitChild? row12112Orientation.signs box12112_13_gram589_run0 0 0 2 8 (-90268420643306) true = box12112_13_gram589_right := by decide +kernel

private def box12112_13_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram589_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_13_gram590_run0 : Option (Grid 12) := box12112_13_gram590_run0Rows.map Grid.ofRows
private theorem box12112_13_gram590_run0_eq : (box12112_13_gram589_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_13_gram590_run0 := by decide +kernel

private theorem box12112_13_gram590_run : box12112_13_gram589_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_13_gram590_run0 :=
  box12112_13_gram590_run0_eq

private def box12112_13_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram590_run0 0 0 3 6 (50635630354203) false).map Grid.toRows)
private def box12112_13_gram590_left : Option (Grid 12) := box12112_13_gram590_leftRows.map Grid.ofRows
private theorem box12112_13_gram590_left_eq : splitChild? row12112Orientation.signs box12112_13_gram590_run0 0 0 3 6 (50635630354203) false = box12112_13_gram590_left := by decide +kernel

private def box12112_13_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram590_run0 0 0 3 6 (50635630354203) true).map Grid.toRows)
private def box12112_13_gram590_right : Option (Grid 12) := box12112_13_gram590_rightRows.map Grid.ofRows
private theorem box12112_13_gram590_right_eq : splitChild? row12112Orientation.signs box12112_13_gram590_run0 0 0 3 6 (50635630354203) true = box12112_13_gram590_right := by decide +kernel

private def box12112_13_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram590_left.bind (run row12112Orientation.signs 9 0x907170637683936291629062653261326032))).map Grid.toRows)
private def box12112_13_gram591_run0 : Option (Grid 12) := box12112_13_gram591_run0Rows.map Grid.ofRows
private theorem box12112_13_gram591_run0_eq : (box12112_13_gram590_left.bind (run row12112Orientation.signs 9 0x907170637683936291629062653261326032)) = box12112_13_gram591_run0 := by decide +kernel

private theorem box12112_13_gram591_run : box12112_13_gram590_left.bind (run row12112Orientation.signs 9 0x907170637683936291629062653261326032) = box12112_13_gram591_run0 :=
  box12112_13_gram591_run0_eq

private def box12112_13_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram591_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram591_left : Option (Grid 12) := box12112_13_gram591_leftRows.map Grid.ofRows
private theorem box12112_13_gram591_left_eq : splitChild? row12112Orientation.signs box12112_13_gram591_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram591_left := by decide +kernel

private def box12112_13_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram591_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram591_right : Option (Grid 12) := box12112_13_gram591_rightRows.map Grid.ofRows
private theorem box12112_13_gram591_right_eq : splitChild? row12112Orientation.signs box12112_13_gram591_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram591_right := by decide +kernel

private def box12112_13_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram591_left.bind (run row12112Orientation.signs 11 0x61946430432143914031936243919271728391838132))).map Grid.toRows)
private def box12112_13_gram592_run0 : Option (Grid 12) := box12112_13_gram592_run0Rows.map Grid.ofRows
private theorem box12112_13_gram592_run0_eq : (box12112_13_gram591_left.bind (run row12112Orientation.signs 11 0x61946430432143914031936243919271728391838132)) = box12112_13_gram592_run0 := by decide +kernel

private theorem box12112_13_gram592_run : box12112_13_gram591_left.bind (run row12112Orientation.signs 11 0x61946430432143914031936243919271728391838132) = box12112_13_gram592_run0 :=
  box12112_13_gram592_run0_eq

def box12112_13_gram592 : Tree 12 := .close 11 0x61946430432143914031936243919271728391838132
private theorem box12112_13_gram592_checked : box12112_13_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram591_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram592_run (by decide +kernel)

private def box12112_13_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram591_right.bind (run row12112Orientation.signs 32 0x42b342a3426343b2a3526432a2b1a251a3214321421051ba42a5b1a5a352a152a2b15461a251403151bab1a5b563b263b372b172a152a2b14391b1a5a1947183b563b26391825182b372b1729362813292718173b263b37271327283b2637280b37676838063658286328690))).map Grid.toRows)
private def box12112_13_gram593_run0 : Option (Grid 12) := box12112_13_gram593_run0Rows.map Grid.ofRows
private theorem box12112_13_gram593_run0_eq : (box12112_13_gram591_right.bind (run row12112Orientation.signs 32 0x42b342a3426343b2a3526432a2b1a251a3214321421051ba42a5b1a5a352a152a2b15461a251403151bab1a5b563b263b372b172a152a2b14391b1a5a1947183b563b26391825182b372b1729362813292718173b263b37271327283b2637280b37676838063658286328690)) = box12112_13_gram593_run0 := by decide +kernel

private def box12112_13_gram593_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram593_run0.bind (run row12112Orientation.signs 22 0x42b342a3426343b2a3526432a2b1a251a3214321421051ba42a5b1a5a352a152a2b15461a251403151bab1a5))).map Grid.toRows)
private def box12112_13_gram593_run32 : Option (Grid 12) := box12112_13_gram593_run32Rows.map Grid.ofRows
private theorem box12112_13_gram593_run32_eq : (box12112_13_gram593_run0.bind (run row12112Orientation.signs 22 0x42b342a3426343b2a3526432a2b1a251a3214321421051ba42a5b1a5a352a152a2b15461a251403151bab1a5)) = box12112_13_gram593_run32 := by decide +kernel

private theorem box12112_13_gram593_run : box12112_13_gram591_right.bind (run row12112Orientation.signs 54 0x42b342a3426343b2a3526432a2b1a251a3214321421051ba42a5b1a5a352a152a2b15461a251403151bab1a5b563b263b372b172a152a2b14391b1a5a1947183b563b26391825182b372b1729362813292718173b263b37271327283b2637280b37676838063658286328690) = box12112_13_gram593_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x42b342a3426343b2a3526432a2b1a251a3214321421051ba42a5b1a5a352a152a2b15461a251403151bab1a5b563b263b372b172a152a2b14391b1a5a1947183b563b26391825182b372b1729362813292718173b263b37271327283b2637280b37676838063658286328690 box12112_13_gram593_run0_eq (box12112_13_gram593_run32_eq)

def box12112_13_gram593 : Tree 12 := .close 54 0x42b342a3426343b2a3526432a2b1a251a3214321421051ba42a5b1a5a352a152a2b15461a251403151bab1a5b563b263b372b172a152a2b14391b1a5a1947183b563b26391825182b372b1729362813292718173b263b37271327283b2637280b37676838063658286328690
private theorem box12112_13_gram593_checked : box12112_13_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram591_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram593_run (by decide +kernel)

def box12112_13_gram591 : Tree 12 := .split 9 0x907170637683936291629062653261326032 2 8 (-101878972027680) box12112_13_gram592 box12112_13_gram593
private theorem box12112_13_gram591_checked : box12112_13_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram590_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram591_run box12112_13_gram591_left_eq box12112_13_gram591_right_eq box12112_13_gram592_checked box12112_13_gram593_checked

private def box12112_13_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram590_right.bind (run row12112Orientation.signs 15 0x869042104391907140317063936243919271768393629162906261326032))).map Grid.toRows)
private def box12112_13_gram594_run0 : Option (Grid 12) := box12112_13_gram594_run0Rows.map Grid.ofRows
private theorem box12112_13_gram594_run0_eq : (box12112_13_gram590_right.bind (run row12112Orientation.signs 15 0x869042104391907140317063936243919271768393629162906261326032)) = box12112_13_gram594_run0 := by decide +kernel

private theorem box12112_13_gram594_run : box12112_13_gram590_right.bind (run row12112Orientation.signs 15 0x869042104391907140317063936243919271768393629162906261326032) = box12112_13_gram594_run0 :=
  box12112_13_gram594_run0_eq

private def box12112_13_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram594_run0 0 0 2 8 (-101878972027680) false).map Grid.toRows)
private def box12112_13_gram594_left : Option (Grid 12) := box12112_13_gram594_leftRows.map Grid.ofRows
private theorem box12112_13_gram594_left_eq : splitChild? row12112Orientation.signs box12112_13_gram594_run0 0 0 2 8 (-101878972027680) false = box12112_13_gram594_left := by decide +kernel

private def box12112_13_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram594_run0 0 0 2 8 (-101878972027680) true).map Grid.toRows)
private def box12112_13_gram594_right : Option (Grid 12) := box12112_13_gram594_rightRows.map Grid.ofRows
private theorem box12112_13_gram594_right_eq : splitChild? row12112Orientation.signs box12112_13_gram594_run0 0 0 2 8 (-101878972027680) true = box12112_13_gram594_right := by decide +kernel

private def box12112_13_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram594_left.bind (run row12112Orientation.signs 11 0x61946430432142104391403193629271728391838132))).map Grid.toRows)
private def box12112_13_gram595_run0 : Option (Grid 12) := box12112_13_gram595_run0Rows.map Grid.ofRows
private theorem box12112_13_gram595_run0_eq : (box12112_13_gram594_left.bind (run row12112Orientation.signs 11 0x61946430432142104391403193629271728391838132)) = box12112_13_gram595_run0 := by decide +kernel

private theorem box12112_13_gram595_run : box12112_13_gram594_left.bind (run row12112Orientation.signs 11 0x61946430432142104391403193629271728391838132) = box12112_13_gram595_run0 :=
  box12112_13_gram595_run0_eq

def box12112_13_gram595 : Tree 12 := .close 11 0x61946430432142104391403193629271728391838132
private theorem box12112_13_gram595_checked : box12112_13_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram594_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram595_run (by decide +kernel)

private def box12112_13_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram594_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_13_gram596_run0 : Option (Grid 12) := box12112_13_gram596_run0Rows.map Grid.ofRows
private theorem box12112_13_gram596_run0_eq : (box12112_13_gram594_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_13_gram596_run0 := by decide +kernel

private theorem box12112_13_gram596_run : box12112_13_gram594_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_13_gram596_run0 :=
  box12112_13_gram596_run0_eq

private def box12112_13_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram596_run0 0 0 2 3 (92778559996478) false).map Grid.toRows)
private def box12112_13_gram596_left : Option (Grid 12) := box12112_13_gram596_leftRows.map Grid.ofRows
private theorem box12112_13_gram596_left_eq : splitChild? row12112Orientation.signs box12112_13_gram596_run0 0 0 2 3 (92778559996478) false = box12112_13_gram596_left := by decide +kernel

private def box12112_13_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram596_run0 0 0 2 3 (92778559996478) true).map Grid.toRows)
private def box12112_13_gram596_right : Option (Grid 12) := box12112_13_gram596_rightRows.map Grid.ofRows
private theorem box12112_13_gram596_right_eq : splitChild? row12112Orientation.signs box12112_13_gram596_run0 0 0 2 3 (92778559996478) true = box12112_13_gram596_right := by decide +kernel

private def box12112_13_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram596_left.bind (run row12112Orientation.signs 8 0x61946483845353828632613243212130))).map Grid.toRows)
private def box12112_13_gram597_run0 : Option (Grid 12) := box12112_13_gram597_run0Rows.map Grid.ofRows
private theorem box12112_13_gram597_run0_eq : (box12112_13_gram596_left.bind (run row12112Orientation.signs 8 0x61946483845353828632613243212130)) = box12112_13_gram597_run0 := by decide +kernel

private theorem box12112_13_gram597_run : box12112_13_gram596_left.bind (run row12112Orientation.signs 8 0x61946483845353828632613243212130) = box12112_13_gram597_run0 :=
  box12112_13_gram597_run0_eq

def box12112_13_gram597 : Tree 12 := .close 8 0x61946483845353828632613243212130
private theorem box12112_13_gram597_checked : box12112_13_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram596_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram597_run (by decide +kernel)

private def box12112_13_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram596_right.bind (run row12112Orientation.signs 16 0x6194648384535382863261325461432142103210425365828632613251322130))).map Grid.toRows)
private def box12112_13_gram598_run0 : Option (Grid 12) := box12112_13_gram598_run0Rows.map Grid.ofRows
private theorem box12112_13_gram598_run0_eq : (box12112_13_gram596_right.bind (run row12112Orientation.signs 16 0x6194648384535382863261325461432142103210425365828632613251322130)) = box12112_13_gram598_run0 := by decide +kernel

private theorem box12112_13_gram598_run : box12112_13_gram596_right.bind (run row12112Orientation.signs 16 0x6194648384535382863261325461432142103210425365828632613251322130) = box12112_13_gram598_run0 :=
  box12112_13_gram598_run0_eq

def box12112_13_gram598 : Tree 12 := .close 16 0x6194648384535382863261325461432142103210425365828632613251322130
private theorem box12112_13_gram598_checked : box12112_13_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram596_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram598_run (by decide +kernel)

def box12112_13_gram596 : Tree 12 := .split 1 0x4285 2 3 (92778559996478) box12112_13_gram597 box12112_13_gram598
private theorem box12112_13_gram596_checked : box12112_13_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram594_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram596_run box12112_13_gram596_left_eq box12112_13_gram596_right_eq box12112_13_gram597_checked box12112_13_gram598_checked

def box12112_13_gram594 : Tree 12 := .split 15 0x869042104391907140317063936243919271768393629162906261326032 2 8 (-101878972027680) box12112_13_gram595 box12112_13_gram596
private theorem box12112_13_gram594_checked : box12112_13_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram590_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram594_run box12112_13_gram594_left_eq box12112_13_gram594_right_eq box12112_13_gram595_checked box12112_13_gram596_checked

def box12112_13_gram590 : Tree 12 := .split 1 0x7283 3 6 (50635630354203) box12112_13_gram591 box12112_13_gram594
private theorem box12112_13_gram590_checked : box12112_13_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram589_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram590_run box12112_13_gram590_left_eq box12112_13_gram590_right_eq box12112_13_gram591_checked box12112_13_gram594_checked

private def box12112_13_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram589_right.bind (run row12112Orientation.signs 32 0x6194648164804081403143b2b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b37291627283b26381636182b372863272818621428586528132))).map Grid.toRows)
private def box12112_13_gram599_run0 : Option (Grid 12) := box12112_13_gram599_run0Rows.map Grid.ofRows
private theorem box12112_13_gram599_run0_eq : (box12112_13_gram589_right.bind (run row12112Orientation.signs 32 0x6194648164804081403143b2b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b37291627283b26381636182b372863272818621428586528132)) = box12112_13_gram599_run0 := by decide +kernel

private def box12112_13_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram599_run0.bind (run row12112Orientation.signs 5 0x61946481648040814031))).map Grid.toRows)
private def box12112_13_gram599_run32 : Option (Grid 12) := box12112_13_gram599_run32Rows.map Grid.ofRows
private theorem box12112_13_gram599_run32_eq : (box12112_13_gram599_run0.bind (run row12112Orientation.signs 5 0x61946481648040814031)) = box12112_13_gram599_run32 := by decide +kernel

private theorem box12112_13_gram599_run : box12112_13_gram589_right.bind (run row12112Orientation.signs 37 0x6194648164804081403143b2b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b37291627283b26381636182b372863272818621428586528132) = box12112_13_gram599_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x6194648164804081403143b2b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b37291627283b26381636182b372863272818621428586528132 box12112_13_gram599_run0_eq (box12112_13_gram599_run32_eq)

def box12112_13_gram599 : Tree 12 := .close 37 0x6194648164804081403143b2b387b873b263b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b37291627283b26381636182b372863272818621428586528132
private theorem box12112_13_gram599_checked : box12112_13_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram589_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram599_run (by decide +kernel)

def box12112_13_gram589 : Tree 12 := .split 7 0xb26391639362b162865261326130 2 8 (-90268420643306) box12112_13_gram590 box12112_13_gram599
private theorem box12112_13_gram589_checked : box12112_13_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram575_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram589_run box12112_13_gram589_left_eq box12112_13_gram589_right_eq box12112_13_gram590_checked box12112_13_gram599_checked

def box12112_13_gram575 : Tree 12 := .split 2 0x92717283 3 6 (38655760805523) box12112_13_gram576 box12112_13_gram589
private theorem box12112_13_gram575_checked : box12112_13_gram575.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram574_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram575_run box12112_13_gram575_left_eq box12112_13_gram575_right_eq box12112_13_gram576_checked box12112_13_gram589_checked

private def box12112_13_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram574_right.bind (run row12112Orientation.signs 13 0x9184816391826182842192864285826381636382618286528132))).map Grid.toRows)
private def box12112_13_gram600_run0 : Option (Grid 12) := box12112_13_gram600_run0Rows.map Grid.ofRows
private theorem box12112_13_gram600_run0_eq : (box12112_13_gram574_right.bind (run row12112Orientation.signs 13 0x9184816391826182842192864285826381636382618286528132)) = box12112_13_gram600_run0 := by decide +kernel

private theorem box12112_13_gram600_run : box12112_13_gram574_right.bind (run row12112Orientation.signs 13 0x9184816391826182842192864285826381636382618286528132) = box12112_13_gram600_run0 :=
  box12112_13_gram600_run0_eq

def box12112_13_gram600 : Tree 12 := .close 13 0x9184816391826182842192864285826381636382618286528132
private theorem box12112_13_gram600_checked : box12112_13_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram574_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram600_run (by decide +kernel)

def box12112_13_gram574 : Tree 12 := .split 5 0x51325120506265326032 2 8 (-67047317874558) box12112_13_gram575 box12112_13_gram600
private theorem box12112_13_gram574_checked : box12112_13_gram574.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram573_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram574_run box12112_13_gram574_left_eq box12112_13_gram574_right_eq box12112_13_gram575_checked box12112_13_gram600_checked

private def box12112_13_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram573_right.bind (run row12112Orientation.signs 4 0x8673706361326032))).map Grid.toRows)
private def box12112_13_gram601_run0 : Option (Grid 12) := box12112_13_gram601_run0Rows.map Grid.ofRows
private theorem box12112_13_gram601_run0_eq : (box12112_13_gram573_right.bind (run row12112Orientation.signs 4 0x8673706361326032)) = box12112_13_gram601_run0 := by decide +kernel

private theorem box12112_13_gram601_run : box12112_13_gram573_right.bind (run row12112Orientation.signs 4 0x8673706361326032) = box12112_13_gram601_run0 :=
  box12112_13_gram601_run0_eq

private def box12112_13_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram601_run0 0 0 2 8 (-67047317874558) false).map Grid.toRows)
private def box12112_13_gram601_left : Option (Grid 12) := box12112_13_gram601_leftRows.map Grid.ofRows
private theorem box12112_13_gram601_left_eq : splitChild? row12112Orientation.signs box12112_13_gram601_run0 0 0 2 8 (-67047317874558) false = box12112_13_gram601_left := by decide +kernel

private def box12112_13_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram601_run0 0 0 2 8 (-67047317874558) true).map Grid.toRows)
private def box12112_13_gram601_right : Option (Grid 12) := box12112_13_gram601_rightRows.map Grid.ofRows
private theorem box12112_13_gram601_right_eq : splitChild? row12112Orientation.signs box12112_13_gram601_run0 0 0 2 8 (-67047317874558) true = box12112_13_gram601_right := by decide +kernel

private def box12112_13_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram601_left.bind (run row12112Orientation.signs 6 0x927191709062902192717283))).map Grid.toRows)
private def box12112_13_gram602_run0 : Option (Grid 12) := box12112_13_gram602_run0Rows.map Grid.ofRows
private theorem box12112_13_gram602_run0_eq : (box12112_13_gram601_left.bind (run row12112Orientation.signs 6 0x927191709062902192717283)) = box12112_13_gram602_run0 := by decide +kernel

private theorem box12112_13_gram602_run : box12112_13_gram601_left.bind (run row12112Orientation.signs 6 0x927191709062902192717283) = box12112_13_gram602_run0 :=
  box12112_13_gram602_run0_eq

private def box12112_13_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram602_run0 0 0 3 6 (86575239000243) false).map Grid.toRows)
private def box12112_13_gram602_left : Option (Grid 12) := box12112_13_gram602_leftRows.map Grid.ofRows
private theorem box12112_13_gram602_left_eq : splitChild? row12112Orientation.signs box12112_13_gram602_run0 0 0 3 6 (86575239000243) false = box12112_13_gram602_left := by decide +kernel

private def box12112_13_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram602_run0 0 0 3 6 (86575239000243) true).map Grid.toRows)
private def box12112_13_gram602_right : Option (Grid 12) := box12112_13_gram602_rightRows.map Grid.ofRows
private theorem box12112_13_gram602_right_eq : splitChild? row12112Orientation.signs box12112_13_gram602_run0 0 0 3 6 (86575239000243) true = box12112_13_gram602_right := by decide +kernel

private def box12112_13_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram602_left.bind (run row12112Orientation.signs 31 0x6321619464324261642143214230429640966194403143216430423040314321421043914031936243919271907172637063916276839163936261326032))).map Grid.toRows)
private def box12112_13_gram603_run0 : Option (Grid 12) := box12112_13_gram603_run0Rows.map Grid.ofRows
private theorem box12112_13_gram603_run0_eq : (box12112_13_gram602_left.bind (run row12112Orientation.signs 31 0x6321619464324261642143214230429640966194403143216430423040314321421043914031936243919271907172637063916276839163936261326032)) = box12112_13_gram603_run0 := by decide +kernel

private theorem box12112_13_gram603_run : box12112_13_gram602_left.bind (run row12112Orientation.signs 31 0x6321619464324261642143214230429640966194403143216430423040314321421043914031936243919271907172637063916276839163936261326032) = box12112_13_gram603_run0 :=
  box12112_13_gram603_run0_eq

def box12112_13_gram603 : Tree 12 := .close 31 0x6321619464324261642143214230429640966194403143216430423040314321421043914031936243919271907172637063916276839163936261326032
private theorem box12112_13_gram603_checked : box12112_13_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram602_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram603_run (by decide +kernel)

private def box12112_13_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram602_right.bind (run row12112Orientation.signs 32 0xb172b142b432b261b387b1a46194b8734263b172b342a142b432642143214230b38742966194b863b263403143216430423042964031432164304230421092714031432172634391b120a1947683b063936291626132))).map Grid.toRows)
private def box12112_13_gram604_run0 : Option (Grid 12) := box12112_13_gram604_run0Rows.map Grid.ofRows
private theorem box12112_13_gram604_run0_eq : (box12112_13_gram602_right.bind (run row12112Orientation.signs 32 0xb172b142b432b261b387b1a46194b8734263b172b342a142b432642143214230b38742966194b863b263403143216430423042964031432164304230421092714031432172634391b120a1947683b063936291626132)) = box12112_13_gram604_run0 := by decide +kernel

private def box12112_13_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram604_run0.bind (run row12112Orientation.signs 11 0xb172b142b432b261b387b1a46194b8734263b172b342))).map Grid.toRows)
private def box12112_13_gram604_run32 : Option (Grid 12) := box12112_13_gram604_run32Rows.map Grid.ofRows
private theorem box12112_13_gram604_run32_eq : (box12112_13_gram604_run0.bind (run row12112Orientation.signs 11 0xb172b142b432b261b387b1a46194b8734263b172b342)) = box12112_13_gram604_run32 := by decide +kernel

private theorem box12112_13_gram604_run : box12112_13_gram602_right.bind (run row12112Orientation.signs 43 0xb172b142b432b261b387b1a46194b8734263b172b342a142b432642143214230b38742966194b863b263403143216430423042964031432164304230421092714031432172634391b120a1947683b063936291626132) = box12112_13_gram604_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb172b142b432b261b387b1a46194b8734263b172b342a142b432642143214230b38742966194b863b263403143216430423042964031432164304230421092714031432172634391b120a1947683b063936291626132 box12112_13_gram604_run0_eq (box12112_13_gram604_run32_eq)

def box12112_13_gram604 : Tree 12 := .close 43 0xb172b142b432b261b387b1a46194b8734263b172b342a142b432642143214230b38742966194b863b263403143216430423042964031432164304230421092714031432172634391b120a1947683b063936291626132
private theorem box12112_13_gram604_checked : box12112_13_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram602_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram604_run (by decide +kernel)

def box12112_13_gram602 : Tree 12 := .split 6 0x927191709062902192717283 3 6 (86575239000243) box12112_13_gram603 box12112_13_gram604
private theorem box12112_13_gram602_checked : box12112_13_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram601_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram602_run box12112_13_gram602_left_eq box12112_13_gram602_right_eq box12112_13_gram603_checked box12112_13_gram604_checked

private def box12112_13_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram601_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_13_gram605_run0 : Option (Grid 12) := box12112_13_gram605_run0Rows.map Grid.ofRows
private theorem box12112_13_gram605_run0_eq : (box12112_13_gram601_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_13_gram605_run0 := by decide +kernel

private theorem box12112_13_gram605_run : box12112_13_gram601_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_13_gram605_run0 :=
  box12112_13_gram605_run0_eq

def box12112_13_gram605 : Tree 12 := .close 3 0x816286328132
private theorem box12112_13_gram605_checked : box12112_13_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram601_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram605_run (by decide +kernel)

def box12112_13_gram601 : Tree 12 := .split 4 0x8673706361326032 2 8 (-67047317874558) box12112_13_gram602 box12112_13_gram605
private theorem box12112_13_gram601_checked : box12112_13_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram573_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram601_run box12112_13_gram601_left_eq box12112_13_gram601_right_eq box12112_13_gram602_checked box12112_13_gram605_checked

def box12112_13_gram573 : Tree 12 := .split 22 0x3210213042103210213032102130321021303210213032102130321021303210213061203210425372302130 3 6 (62615499902883) box12112_13_gram574 box12112_13_gram601
theorem box12112_13_gram573_checked : box12112_13_gram573.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram517_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram573_run box12112_13_gram573_left_eq box12112_13_gram573_right_eq box12112_13_gram574_checked box12112_13_gram601_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
