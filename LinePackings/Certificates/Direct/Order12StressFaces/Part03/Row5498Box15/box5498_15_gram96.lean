module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Box15.Bounds

/-! # Gram checks for row 5498 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5498_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram0_right.bind (run row5498Orientation.signs 8 0x21303210603232612130321032612130321032612130321032612130321032612130321042857263326121303210))).map Grid.toRows)
private def box5498_15_gram96_run0 : Option (Grid 12) := box5498_15_gram96_run0Rows.map Grid.ofRows
private theorem box5498_15_gram96_run0_eq : (box5498_15_gram0_right.bind (run row5498Orientation.signs 8 0x21303210603232612130321032612130321032612130321032612130321032612130321042857263326121303210)) = box5498_15_gram96_run0 := by decide +kernel

private def box5498_15_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram96_run0.bind (run row5498Orientation.signs 8 0x213032106032326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5498_15_gram96_run8 : Option (Grid 12) := box5498_15_gram96_run8Rows.map Grid.ofRows
private theorem box5498_15_gram96_run8_eq : (box5498_15_gram96_run0.bind (run row5498Orientation.signs 8 0x213032106032326121303210326121303210326121303210326121303210)) = box5498_15_gram96_run8 := by decide +kernel

private def box5498_15_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram96_run8.bind (run row5498Orientation.signs 7 0x2130321060323261213032103261))).map Grid.toRows)
private def box5498_15_gram96_run16 : Option (Grid 12) := box5498_15_gram96_run16Rows.map Grid.ofRows
private theorem box5498_15_gram96_run16_eq : (box5498_15_gram96_run8.bind (run row5498Orientation.signs 7 0x2130321060323261213032103261)) = box5498_15_gram96_run16 := by decide +kernel

private theorem box5498_15_gram96_run : box5498_15_gram0_right.bind (run row5498Orientation.signs 23 0x21303210603232612130321032612130321032612130321032612130321032612130321042857263326121303210) = box5498_15_gram96_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0x21303210603232612130321032612130321032612130321032612130321032612130321042857263326121303210 box5498_15_gram96_run0_eq (run_from_eq row5498Orientation.signs 8 7 0x213032106032326121303210326121303210326121303210326121303210 box5498_15_gram96_run8_eq (box5498_15_gram96_run16_eq))

private def box5498_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram96_run16 0 0 3 8 (115344141586572) false).map Grid.toRows)
private def box5498_15_gram96_left : Option (Grid 12) := box5498_15_gram96_leftRows.map Grid.ofRows
private theorem box5498_15_gram96_left_eq : splitChild? row5498Orientation.signs box5498_15_gram96_run16 0 0 3 8 (115344141586572) false = box5498_15_gram96_left := by decide +kernel

private def box5498_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram96_run16 0 0 3 8 (115344141586572) true).map Grid.toRows)
private def box5498_15_gram96_right : Option (Grid 12) := box5498_15_gram96_rightRows.map Grid.ofRows
private theorem box5498_15_gram96_right_eq : splitChild? row5498Orientation.signs box5498_15_gram96_run16 0 0 3 8 (115344141586572) true = box5498_15_gram96_right := by decide +kernel

private def box5498_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram96_left.bind (run row5498Orientation.signs 1 0x8073))).map Grid.toRows)
private def box5498_15_gram97_run0 : Option (Grid 12) := box5498_15_gram97_run0Rows.map Grid.ofRows
private theorem box5498_15_gram97_run0_eq : (box5498_15_gram96_left.bind (run row5498Orientation.signs 1 0x8073)) = box5498_15_gram97_run0 := by decide +kernel

private theorem box5498_15_gram97_run : box5498_15_gram96_left.bind (run row5498Orientation.signs 1 0x8073) = box5498_15_gram97_run0 :=
  box5498_15_gram97_run0_eq

private def box5498_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram97_run0 0 0 2 8 (-74831993377562) false).map Grid.toRows)
private def box5498_15_gram97_left : Option (Grid 12) := box5498_15_gram97_leftRows.map Grid.ofRows
private theorem box5498_15_gram97_left_eq : splitChild? row5498Orientation.signs box5498_15_gram97_run0 0 0 2 8 (-74831993377562) false = box5498_15_gram97_left := by decide +kernel

private def box5498_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram97_run0 0 0 2 8 (-74831993377562) true).map Grid.toRows)
private def box5498_15_gram97_right : Option (Grid 12) := box5498_15_gram97_rightRows.map Grid.ofRows
private theorem box5498_15_gram97_right_eq : splitChild? row5498Orientation.signs box5498_15_gram97_run0 0 0 2 8 (-74831993377562) true = box5498_15_gram97_right := by decide +kernel

private def box5498_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram97_left.bind (run row5498Orientation.signs 1 0x8062))).map Grid.toRows)
private def box5498_15_gram98_run0 : Option (Grid 12) := box5498_15_gram98_run0Rows.map Grid.ofRows
private theorem box5498_15_gram98_run0_eq : (box5498_15_gram97_left.bind (run row5498Orientation.signs 1 0x8062)) = box5498_15_gram98_run0 := by decide +kernel

private theorem box5498_15_gram98_run : box5498_15_gram97_left.bind (run row5498Orientation.signs 1 0x8062) = box5498_15_gram98_run0 :=
  box5498_15_gram98_run0_eq

private def box5498_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram98_run0 0 0 3 8 (72610256770087) false).map Grid.toRows)
private def box5498_15_gram98_left : Option (Grid 12) := box5498_15_gram98_leftRows.map Grid.ofRows
private theorem box5498_15_gram98_left_eq : splitChild? row5498Orientation.signs box5498_15_gram98_run0 0 0 3 8 (72610256770087) false = box5498_15_gram98_left := by decide +kernel

private def box5498_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram98_run0 0 0 3 8 (72610256770087) true).map Grid.toRows)
private def box5498_15_gram98_right : Option (Grid 12) := box5498_15_gram98_rightRows.map Grid.ofRows
private theorem box5498_15_gram98_right_eq : splitChild? row5498Orientation.signs box5498_15_gram98_run0 0 0 3 8 (72610256770087) true = box5498_15_gram98_right := by decide +kernel

private def box5498_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram98_left.bind (run row5498Orientation.signs 8 0x3120217332613280728575a474837183806281324321328021304210867280627231403132802130728575a4748371838672806281324381326172312130867272313280728575a47483718380738132))).map Grid.toRows)
private def box5498_15_gram99_run0 : Option (Grid 12) := box5498_15_gram99_run0Rows.map Grid.ofRows
private theorem box5498_15_gram99_run0_eq : (box5498_15_gram98_left.bind (run row5498Orientation.signs 8 0x3120217332613280728575a474837183806281324321328021304210867280627231403132802130728575a4748371838672806281324381326172312130867272313280728575a47483718380738132)) = box5498_15_gram99_run0 := by decide +kernel

private def box5498_15_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram99_run0.bind (run row5498Orientation.signs 8 0x3120217332613280728575a474837183806281324321328021304210867280627231403132802130728575a47483718386728062813243813261723121308672))).map Grid.toRows)
private def box5498_15_gram99_run8 : Option (Grid 12) := box5498_15_gram99_run8Rows.map Grid.ofRows
private theorem box5498_15_gram99_run8_eq : (box5498_15_gram99_run0.bind (run row5498Orientation.signs 8 0x3120217332613280728575a474837183806281324321328021304210867280627231403132802130728575a47483718386728062813243813261723121308672)) = box5498_15_gram99_run8 := by decide +kernel

private def box5498_15_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram99_run8.bind (run row5498Orientation.signs 8 0x3120217332613280728575a474837183806281324321328021304210867280627231403132802130728575a474837183))).map Grid.toRows)
private def box5498_15_gram99_run16 : Option (Grid 12) := box5498_15_gram99_run16Rows.map Grid.ofRows
private theorem box5498_15_gram99_run16_eq : (box5498_15_gram99_run8.bind (run row5498Orientation.signs 8 0x3120217332613280728575a474837183806281324321328021304210867280627231403132802130728575a474837183)) = box5498_15_gram99_run16 := by decide +kernel

private def box5498_15_gram99_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram99_run16.bind (run row5498Orientation.signs 8 0x3120217332613280728575a47483718380628132432132802130421086728062))).map Grid.toRows)
private def box5498_15_gram99_run24 : Option (Grid 12) := box5498_15_gram99_run24Rows.map Grid.ofRows
private theorem box5498_15_gram99_run24_eq : (box5498_15_gram99_run16.bind (run row5498Orientation.signs 8 0x3120217332613280728575a47483718380628132432132802130421086728062)) = box5498_15_gram99_run24 := by decide +kernel

private def box5498_15_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram99_run24.bind (run row5498Orientation.signs 8 0x3120217332613280728575a474837183))).map Grid.toRows)
private def box5498_15_gram99_run32 : Option (Grid 12) := box5498_15_gram99_run32Rows.map Grid.ofRows
private theorem box5498_15_gram99_run32_eq : (box5498_15_gram99_run24.bind (run row5498Orientation.signs 8 0x3120217332613280728575a474837183)) = box5498_15_gram99_run32 := by decide +kernel

private theorem box5498_15_gram99_run : box5498_15_gram98_left.bind (run row5498Orientation.signs 40 0x3120217332613280728575a474837183806281324321328021304210867280627231403132802130728575a4748371838672806281324381326172312130867272313280728575a47483718380738132) = box5498_15_gram99_run32 :=
  run_from_eq row5498Orientation.signs 8 32 0x3120217332613280728575a474837183806281324321328021304210867280627231403132802130728575a4748371838672806281324381326172312130867272313280728575a47483718380738132 box5498_15_gram99_run0_eq (run_from_eq row5498Orientation.signs 8 24 0x3120217332613280728575a474837183806281324321328021304210867280627231403132802130728575a47483718386728062813243813261723121308672 box5498_15_gram99_run8_eq (run_from_eq row5498Orientation.signs 8 16 0x3120217332613280728575a474837183806281324321328021304210867280627231403132802130728575a474837183 box5498_15_gram99_run16_eq (run_from_eq row5498Orientation.signs 8 8 0x3120217332613280728575a47483718380628132432132802130421086728062 box5498_15_gram99_run24_eq (box5498_15_gram99_run32_eq))))

def box5498_15_gram99 : Tree 12 := .close 40 0x3120217332613280728575a474837183806281324321328021304210867280627231403132802130728575a4748371838672806281324381326172312130867272313280728575a47483718380738132
private theorem box5498_15_gram99_checked : box5498_15_gram99.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram98_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram99_run (by decide +kernel)

private theorem box5498_15_gram100_run : box5498_15_gram98_right.bind (run row5498Orientation.signs 0 0x0) = box5498_15_gram98_right :=
  run_from_zero row5498Orientation.signs 0 box5498_15_gram98_right

private def box5498_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram98_right 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5498_15_gram100_left : Option (Grid 12) := box5498_15_gram100_leftRows.map Grid.ofRows
private theorem box5498_15_gram100_left_eq : splitChild? row5498Orientation.signs box5498_15_gram98_right 0 0 2 3 (88202709844687) false = box5498_15_gram100_left := by decide +kernel

private def box5498_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram98_right 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5498_15_gram100_right : Option (Grid 12) := box5498_15_gram100_rightRows.map Grid.ofRows
private theorem box5498_15_gram100_right_eq : splitChild? row5498Orientation.signs box5498_15_gram98_right 0 0 2 3 (88202709844687) true = box5498_15_gram100_right := by decide +kernel

private def box5498_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram100_left.bind (run row5498Orientation.signs 8 0x324121303287728572834283438182317231832121638132))).map Grid.toRows)
private def box5498_15_gram101_run0 : Option (Grid 12) := box5498_15_gram101_run0Rows.map Grid.ofRows
private theorem box5498_15_gram101_run0_eq : (box5498_15_gram100_left.bind (run row5498Orientation.signs 8 0x324121303287728572834283438182317231832121638132)) = box5498_15_gram101_run0 := by decide +kernel

private def box5498_15_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram101_run0.bind (run row5498Orientation.signs 4 0x3241213032877285))).map Grid.toRows)
private def box5498_15_gram101_run8 : Option (Grid 12) := box5498_15_gram101_run8Rows.map Grid.ofRows
private theorem box5498_15_gram101_run8_eq : (box5498_15_gram101_run0.bind (run row5498Orientation.signs 4 0x3241213032877285)) = box5498_15_gram101_run8 := by decide +kernel

private theorem box5498_15_gram101_run : box5498_15_gram100_left.bind (run row5498Orientation.signs 12 0x324121303287728572834283438182317231832121638132) = box5498_15_gram101_run8 :=
  run_from_eq row5498Orientation.signs 8 4 0x324121303287728572834283438182317231832121638132 box5498_15_gram101_run0_eq (box5498_15_gram101_run8_eq)

def box5498_15_gram101 : Tree 12 := .close 12 0x324121303287728572834283438182317231832121638132
private theorem box5498_15_gram101_checked : box5498_15_gram101.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram101_run (by decide +kernel)

private def box5498_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram100_right.bind (run row5498Orientation.signs 8 0x328182318321213032108132213032102130))).map Grid.toRows)
private def box5498_15_gram102_run0 : Option (Grid 12) := box5498_15_gram102_run0Rows.map Grid.ofRows
private theorem box5498_15_gram102_run0_eq : (box5498_15_gram100_right.bind (run row5498Orientation.signs 8 0x328182318321213032108132213032102130)) = box5498_15_gram102_run0 := by decide +kernel

private def box5498_15_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram102_run0.bind (run row5498Orientation.signs 1 0x3281))).map Grid.toRows)
private def box5498_15_gram102_run8 : Option (Grid 12) := box5498_15_gram102_run8Rows.map Grid.ofRows
private theorem box5498_15_gram102_run8_eq : (box5498_15_gram102_run0.bind (run row5498Orientation.signs 1 0x3281)) = box5498_15_gram102_run8 := by decide +kernel

private theorem box5498_15_gram102_run : box5498_15_gram100_right.bind (run row5498Orientation.signs 9 0x328182318321213032108132213032102130) = box5498_15_gram102_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x328182318321213032108132213032102130 box5498_15_gram102_run0_eq (box5498_15_gram102_run8_eq)

def box5498_15_gram102 : Tree 12 := .close 9 0x328182318321213032108132213032102130
private theorem box5498_15_gram102_checked : box5498_15_gram102.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram102_run (by decide +kernel)

def box5498_15_gram100 : Tree 12 := .split 0 0x0 2 3 (88202709844687) box5498_15_gram101 box5498_15_gram102
private theorem box5498_15_gram100_checked : box5498_15_gram100.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram98_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram100_run box5498_15_gram100_left_eq box5498_15_gram100_right_eq box5498_15_gram101_checked box5498_15_gram102_checked

def box5498_15_gram98 : Tree 12 := .split 1 0x8062 3 8 (72610256770087) box5498_15_gram99 box5498_15_gram100
private theorem box5498_15_gram98_checked : box5498_15_gram98.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram98_run box5498_15_gram98_left_eq box5498_15_gram98_right_eq box5498_15_gram99_checked box5498_15_gram100_checked

private def box5498_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram97_right.bind (run row5498Orientation.signs 8 0x4283807332613241832143218130213042104283326132414031432121304210428332414031432142104283403143218370421080524031432142105062403143214210658240318621813043818370813080528370506280526582506286214285658281328621))).map Grid.toRows)
private def box5498_15_gram103_run0 : Option (Grid 12) := box5498_15_gram103_run0Rows.map Grid.ofRows
private theorem box5498_15_gram103_run0_eq : (box5498_15_gram97_right.bind (run row5498Orientation.signs 8 0x4283807332613241832143218130213042104283326132414031432121304210428332414031432142104283403143218370421080524031432142105062403143214210658240318621813043818370813080528370506280526582506286214285658281328621)) = box5498_15_gram103_run0 := by decide +kernel

private def box5498_15_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram103_run0.bind (run row5498Orientation.signs 8 0x42838073326132418321432181302130421042833261324140314321213042104283324140314321421042834031432183704210805240314321421050624031432142106582403186218130438183708130805283705062))).map Grid.toRows)
private def box5498_15_gram103_run8 : Option (Grid 12) := box5498_15_gram103_run8Rows.map Grid.ofRows
private theorem box5498_15_gram103_run8_eq : (box5498_15_gram103_run0.bind (run row5498Orientation.signs 8 0x42838073326132418321432181302130421042833261324140314321213042104283324140314321421042834031432183704210805240314321421050624031432142106582403186218130438183708130805283705062)) = box5498_15_gram103_run8 := by decide +kernel

private def box5498_15_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram103_run8.bind (run row5498Orientation.signs 8 0x428380733261324183214321813021304210428332613241403143212130421042833241403143214210428340314321837042108052403143214210506240314321421065824031))).map Grid.toRows)
private def box5498_15_gram103_run16 : Option (Grid 12) := box5498_15_gram103_run16Rows.map Grid.ofRows
private theorem box5498_15_gram103_run16_eq : (box5498_15_gram103_run8.bind (run row5498Orientation.signs 8 0x428380733261324183214321813021304210428332613241403143212130421042833241403143214210428340314321837042108052403143214210506240314321421065824031)) = box5498_15_gram103_run16 := by decide +kernel

private def box5498_15_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram103_run16.bind (run row5498Orientation.signs 8 0x4283807332613241832143218130213042104283326132414031432121304210428332414031432142104283403143218370421080524031))).map Grid.toRows)
private def box5498_15_gram103_run24 : Option (Grid 12) := box5498_15_gram103_run24Rows.map Grid.ofRows
private theorem box5498_15_gram103_run24_eq : (box5498_15_gram103_run16.bind (run row5498Orientation.signs 8 0x4283807332613241832143218130213042104283326132414031432121304210428332414031432142104283403143218370421080524031)) = box5498_15_gram103_run24 := by decide +kernel

private def box5498_15_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram103_run24.bind (run row5498Orientation.signs 8 0x42838073326132418321432181302130421042833261324140314321213042104283324140314321))).map Grid.toRows)
private def box5498_15_gram103_run32 : Option (Grid 12) := box5498_15_gram103_run32Rows.map Grid.ofRows
private theorem box5498_15_gram103_run32_eq : (box5498_15_gram103_run24.bind (run row5498Orientation.signs 8 0x42838073326132418321432181302130421042833261324140314321213042104283324140314321)) = box5498_15_gram103_run32 := by decide +kernel

private def box5498_15_gram103_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram103_run32.bind (run row5498Orientation.signs 8 0x428380733261324183214321813021304210428332613241))).map Grid.toRows)
private def box5498_15_gram103_run40 : Option (Grid 12) := box5498_15_gram103_run40Rows.map Grid.ofRows
private theorem box5498_15_gram103_run40_eq : (box5498_15_gram103_run32.bind (run row5498Orientation.signs 8 0x428380733261324183214321813021304210428332613241)) = box5498_15_gram103_run40 := by decide +kernel

private def box5498_15_gram103_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram103_run40.bind (run row5498Orientation.signs 4 0x4283807332613241))).map Grid.toRows)
private def box5498_15_gram103_run48 : Option (Grid 12) := box5498_15_gram103_run48Rows.map Grid.ofRows
private theorem box5498_15_gram103_run48_eq : (box5498_15_gram103_run40.bind (run row5498Orientation.signs 4 0x4283807332613241)) = box5498_15_gram103_run48 := by decide +kernel

private theorem box5498_15_gram103_run : box5498_15_gram97_right.bind (run row5498Orientation.signs 52 0x4283807332613241832143218130213042104283326132414031432121304210428332414031432142104283403143218370421080524031432142105062403143214210658240318621813043818370813080528370506280526582506286214285658281328621) = box5498_15_gram103_run48 :=
  run_from_eq row5498Orientation.signs 8 44 0x4283807332613241832143218130213042104283326132414031432121304210428332414031432142104283403143218370421080524031432142105062403143214210658240318621813043818370813080528370506280526582506286214285658281328621 box5498_15_gram103_run0_eq (run_from_eq row5498Orientation.signs 8 36 0x42838073326132418321432181302130421042833261324140314321213042104283324140314321421042834031432183704210805240314321421050624031432142106582403186218130438183708130805283705062 box5498_15_gram103_run8_eq (run_from_eq row5498Orientation.signs 8 28 0x428380733261324183214321813021304210428332613241403143212130421042833241403143214210428340314321837042108052403143214210506240314321421065824031 box5498_15_gram103_run16_eq (run_from_eq row5498Orientation.signs 8 20 0x4283807332613241832143218130213042104283326132414031432121304210428332414031432142104283403143218370421080524031 box5498_15_gram103_run24_eq (run_from_eq row5498Orientation.signs 8 12 0x42838073326132418321432181302130421042833261324140314321213042104283324140314321 box5498_15_gram103_run32_eq (run_from_eq row5498Orientation.signs 8 4 0x428380733261324183214321813021304210428332613241 box5498_15_gram103_run40_eq (box5498_15_gram103_run48_eq))))))

private def box5498_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram103_run48 0 0 2 3 (85191116726432) false).map Grid.toRows)
private def box5498_15_gram103_left : Option (Grid 12) := box5498_15_gram103_leftRows.map Grid.ofRows
private theorem box5498_15_gram103_left_eq : splitChild? row5498Orientation.signs box5498_15_gram103_run48 0 0 2 3 (85191116726432) false = box5498_15_gram103_left := by decide +kernel

private def box5498_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram103_run48 0 0 2 3 (85191116726432) true).map Grid.toRows)
private def box5498_15_gram103_right : Option (Grid 12) := box5498_15_gram103_rightRows.map Grid.ofRows
private theorem box5498_15_gram103_right_eq : splitChild? row5498Orientation.signs box5498_15_gram103_run48 0 0 2 3 (85191116726432) true = box5498_15_gram103_right := by decide +kernel

private def box5498_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram103_left.bind (run row5498Orientation.signs 8 0x807380628632326132418321837081302130))).map Grid.toRows)
private def box5498_15_gram104_run0 : Option (Grid 12) := box5498_15_gram104_run0Rows.map Grid.ofRows
private theorem box5498_15_gram104_run0_eq : (box5498_15_gram103_left.bind (run row5498Orientation.signs 8 0x807380628632326132418321837081302130)) = box5498_15_gram104_run0 := by decide +kernel

private def box5498_15_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram104_run0.bind (run row5498Orientation.signs 1 0x8073))).map Grid.toRows)
private def box5498_15_gram104_run8 : Option (Grid 12) := box5498_15_gram104_run8Rows.map Grid.ofRows
private theorem box5498_15_gram104_run8_eq : (box5498_15_gram104_run0.bind (run row5498Orientation.signs 1 0x8073)) = box5498_15_gram104_run8 := by decide +kernel

private theorem box5498_15_gram104_run : box5498_15_gram103_left.bind (run row5498Orientation.signs 9 0x807380628632326132418321837081302130) = box5498_15_gram104_run8 :=
  run_from_eq row5498Orientation.signs 8 1 0x807380628632326132418321837081302130 box5498_15_gram104_run0_eq (box5498_15_gram104_run8_eq)

def box5498_15_gram104 : Tree 12 := .close 9 0x807380628632326132418321837081302130
private theorem box5498_15_gram104_checked : box5498_15_gram104.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram103_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram104_run (by decide +kernel)

private def box5498_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram103_right.bind (run row5498Orientation.signs 1 0x8320))).map Grid.toRows)
private def box5498_15_gram105_run0 : Option (Grid 12) := box5498_15_gram105_run0Rows.map Grid.ofRows
private theorem box5498_15_gram105_run0_eq : (box5498_15_gram103_right.bind (run row5498Orientation.signs 1 0x8320)) = box5498_15_gram105_run0 := by decide +kernel

private theorem box5498_15_gram105_run : box5498_15_gram103_right.bind (run row5498Orientation.signs 1 0x8320) = box5498_15_gram105_run0 :=
  box5498_15_gram105_run0_eq

def box5498_15_gram105 : Tree 12 := .close 1 0x8320
private theorem box5498_15_gram105_checked : box5498_15_gram105.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram103_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram105_run (by decide +kernel)

def box5498_15_gram103 : Tree 12 := .split 52 0x4283807332613241832143218130213042104283326132414031432121304210428332414031432142104283403143218370421080524031432142105062403143214210658240318621813043818370813080528370506280526582506286214285658281328621 2 3 (85191116726432) box5498_15_gram104 box5498_15_gram105
private theorem box5498_15_gram103_checked : box5498_15_gram103.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram97_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram103_run box5498_15_gram103_left_eq box5498_15_gram103_right_eq box5498_15_gram104_checked box5498_15_gram105_checked

def box5498_15_gram97 : Tree 12 := .split 1 0x8073 2 8 (-74831993377562) box5498_15_gram98 box5498_15_gram103
private theorem box5498_15_gram97_checked : box5498_15_gram97.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram97_run box5498_15_gram97_left_eq box5498_15_gram97_right_eq box5498_15_gram98_checked box5498_15_gram103_checked

private theorem box5498_15_gram106_run : box5498_15_gram96_right.bind (run row5498Orientation.signs 0 0x0) = box5498_15_gram96_right :=
  run_from_zero row5498Orientation.signs 0 box5498_15_gram96_right

private def box5498_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram96_right 0 0 2 8 (-74831993377562) false).map Grid.toRows)
private def box5498_15_gram106_left : Option (Grid 12) := box5498_15_gram106_leftRows.map Grid.ofRows
private theorem box5498_15_gram106_left_eq : splitChild? row5498Orientation.signs box5498_15_gram96_right 0 0 2 8 (-74831993377562) false = box5498_15_gram106_left := by decide +kernel

private def box5498_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram96_right 0 0 2 8 (-74831993377562) true).map Grid.toRows)
private def box5498_15_gram106_right : Option (Grid 12) := box5498_15_gram106_rightRows.map Grid.ofRows
private theorem box5498_15_gram106_right_eq : splitChild? row5498Orientation.signs box5498_15_gram96_right 0 0 2 8 (-74831993377562) true = box5498_15_gram106_right := by decide +kernel

private def box5498_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram106_left.bind (run row5498Orientation.signs 1 0x7285))).map Grid.toRows)
private def box5498_15_gram107_run0 : Option (Grid 12) := box5498_15_gram107_run0Rows.map Grid.ofRows
private theorem box5498_15_gram107_run0_eq : (box5498_15_gram106_left.bind (run row5498Orientation.signs 1 0x7285)) = box5498_15_gram107_run0 := by decide +kernel

private theorem box5498_15_gram107_run : box5498_15_gram106_left.bind (run row5498Orientation.signs 1 0x7285) = box5498_15_gram107_run0 :=
  box5498_15_gram107_run0_eq

private def box5498_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram107_run0 0 0 3 8 (158078026403057) false).map Grid.toRows)
private def box5498_15_gram107_left : Option (Grid 12) := box5498_15_gram107_leftRows.map Grid.ofRows
private theorem box5498_15_gram107_left_eq : splitChild? row5498Orientation.signs box5498_15_gram107_run0 0 0 3 8 (158078026403057) false = box5498_15_gram107_left := by decide +kernel

private def box5498_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram107_run0 0 0 3 8 (158078026403057) true).map Grid.toRows)
private def box5498_15_gram107_right : Option (Grid 12) := box5498_15_gram107_rightRows.map Grid.ofRows
private theorem box5498_15_gram107_right_eq : splitChild? row5498Orientation.signs box5498_15_gram107_run0 0 0 3 8 (158078026403057) true = box5498_15_gram107_right := by decide +kernel

private def box5498_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram107_left.bind (run row5498Orientation.signs 1 0x7183))).map Grid.toRows)
private def box5498_15_gram108_run0 : Option (Grid 12) := box5498_15_gram108_run0Rows.map Grid.ofRows
private theorem box5498_15_gram108_run0_eq : (box5498_15_gram107_left.bind (run row5498Orientation.signs 1 0x7183)) = box5498_15_gram108_run0 := by decide +kernel

private theorem box5498_15_gram108_run : box5498_15_gram107_left.bind (run row5498Orientation.signs 1 0x7183) = box5498_15_gram108_run0 :=
  box5498_15_gram108_run0_eq

private def box5498_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram108_run0 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5498_15_gram108_left : Option (Grid 12) := box5498_15_gram108_leftRows.map Grid.ofRows
private theorem box5498_15_gram108_left_eq : splitChild? row5498Orientation.signs box5498_15_gram108_run0 0 0 2 3 (88202709844687) false = box5498_15_gram108_left := by decide +kernel

private def box5498_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram108_run0 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5498_15_gram108_right : Option (Grid 12) := box5498_15_gram108_rightRows.map Grid.ofRows
private theorem box5498_15_gram108_right_eq : splitChild? row5498Orientation.signs box5498_15_gram108_run0 0 0 2 3 (88202709844687) true = box5498_15_gram108_right := by decide +kernel

private def box5498_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram108_left.bind (run row5498Orientation.signs 8 0x8231832121303287728381628632326172312130))).map Grid.toRows)
private def box5498_15_gram109_run0 : Option (Grid 12) := box5498_15_gram109_run0Rows.map Grid.ofRows
private theorem box5498_15_gram109_run0_eq : (box5498_15_gram108_left.bind (run row5498Orientation.signs 8 0x8231832121303287728381628632326172312130)) = box5498_15_gram109_run0 := by decide +kernel

private def box5498_15_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram109_run0.bind (run row5498Orientation.signs 2 0x82318321))).map Grid.toRows)
private def box5498_15_gram109_run8 : Option (Grid 12) := box5498_15_gram109_run8Rows.map Grid.ofRows
private theorem box5498_15_gram109_run8_eq : (box5498_15_gram109_run0.bind (run row5498Orientation.signs 2 0x82318321)) = box5498_15_gram109_run8 := by decide +kernel

private theorem box5498_15_gram109_run : box5498_15_gram108_left.bind (run row5498Orientation.signs 10 0x8231832121303287728381628632326172312130) = box5498_15_gram109_run8 :=
  run_from_eq row5498Orientation.signs 8 2 0x8231832121303287728381628632326172312130 box5498_15_gram109_run0_eq (box5498_15_gram109_run8_eq)

def box5498_15_gram109 : Tree 12 := .close 10 0x8231832121303287728381628632326172312130
private theorem box5498_15_gram109_checked : box5498_15_gram109.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram108_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram109_run (by decide +kernel)

private def box5498_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram108_right.bind (run row5498Orientation.signs 8 0x863282318621832121303210816286328231832121303210816286322130))).map Grid.toRows)
private def box5498_15_gram110_run0 : Option (Grid 12) := box5498_15_gram110_run0Rows.map Grid.ofRows
private theorem box5498_15_gram110_run0_eq : (box5498_15_gram108_right.bind (run row5498Orientation.signs 8 0x863282318621832121303210816286328231832121303210816286322130)) = box5498_15_gram110_run0 := by decide +kernel

private def box5498_15_gram110_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram110_run0.bind (run row5498Orientation.signs 7 0x8632823186218321213032108162))).map Grid.toRows)
private def box5498_15_gram110_run8 : Option (Grid 12) := box5498_15_gram110_run8Rows.map Grid.ofRows
private theorem box5498_15_gram110_run8_eq : (box5498_15_gram110_run0.bind (run row5498Orientation.signs 7 0x8632823186218321213032108162)) = box5498_15_gram110_run8 := by decide +kernel

private theorem box5498_15_gram110_run : box5498_15_gram108_right.bind (run row5498Orientation.signs 15 0x863282318621832121303210816286328231832121303210816286322130) = box5498_15_gram110_run8 :=
  run_from_eq row5498Orientation.signs 8 7 0x863282318621832121303210816286328231832121303210816286322130 box5498_15_gram110_run0_eq (box5498_15_gram110_run8_eq)

def box5498_15_gram110 : Tree 12 := .close 15 0x863282318621832121303210816286328231832121303210816286322130
private theorem box5498_15_gram110_checked : box5498_15_gram110.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram108_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram110_run (by decide +kernel)

def box5498_15_gram108 : Tree 12 := .split 1 0x7183 2 3 (88202709844687) box5498_15_gram109 box5498_15_gram110
private theorem box5498_15_gram108_checked : box5498_15_gram108.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram108_run box5498_15_gram108_left_eq box5498_15_gram108_right_eq box5498_15_gram109_checked box5498_15_gram110_checked

private def box5498_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram107_right.bind (run row5498Orientation.signs 8 0x704370424031432174804270421042b87285758440317480b470b0628062748143818631803140314387b28371838163))).map Grid.toRows)
private def box5498_15_gram111_run0 : Option (Grid 12) := box5498_15_gram111_run0Rows.map Grid.ofRows
private theorem box5498_15_gram111_run0_eq : (box5498_15_gram107_right.bind (run row5498Orientation.signs 8 0x704370424031432174804270421042b87285758440317480b470b0628062748143818631803140314387b28371838163)) = box5498_15_gram111_run0 := by decide +kernel

private def box5498_15_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram111_run0.bind (run row5498Orientation.signs 8 0x704370424031432174804270421042b87285758440317480b470b06280627481))).map Grid.toRows)
private def box5498_15_gram111_run8 : Option (Grid 12) := box5498_15_gram111_run8Rows.map Grid.ofRows
private theorem box5498_15_gram111_run8_eq : (box5498_15_gram111_run0.bind (run row5498Orientation.signs 8 0x704370424031432174804270421042b87285758440317480b470b06280627481)) = box5498_15_gram111_run8 := by decide +kernel

private def box5498_15_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram111_run8.bind (run row5498Orientation.signs 8 0x704370424031432174804270421042b8))).map Grid.toRows)
private def box5498_15_gram111_run16 : Option (Grid 12) := box5498_15_gram111_run16Rows.map Grid.ofRows
private theorem box5498_15_gram111_run16_eq : (box5498_15_gram111_run8.bind (run row5498Orientation.signs 8 0x704370424031432174804270421042b8)) = box5498_15_gram111_run16 := by decide +kernel

private theorem box5498_15_gram111_run : box5498_15_gram107_right.bind (run row5498Orientation.signs 24 0x704370424031432174804270421042b87285758440317480b470b0628062748143818631803140314387b28371838163) = box5498_15_gram111_run16 :=
  run_from_eq row5498Orientation.signs 8 16 0x704370424031432174804270421042b87285758440317480b470b0628062748143818631803140314387b28371838163 box5498_15_gram111_run0_eq (run_from_eq row5498Orientation.signs 8 8 0x704370424031432174804270421042b87285758440317480b470b06280627481 box5498_15_gram111_run8_eq (box5498_15_gram111_run16_eq))

def box5498_15_gram111 : Tree 12 := .close 24 0x704370424031432174804270421042b87285758440317480b470b0628062748143818631803140314387b28371838163
private theorem box5498_15_gram111_checked : box5498_15_gram111.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram107_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram111_run (by decide +kernel)

def box5498_15_gram107 : Tree 12 := .split 1 0x7285 3 8 (158078026403057) box5498_15_gram108 box5498_15_gram111
private theorem box5498_15_gram107_checked : box5498_15_gram107.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram106_left = true :=
  Tree.checkToFrom_split_eq box5498_15_gram107_run box5498_15_gram107_left_eq box5498_15_gram107_right_eq box5498_15_gram108_checked box5498_15_gram111_checked

private def box5498_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram106_right.bind (run row5498Orientation.signs 3 0x862181628632))).map Grid.toRows)
private def box5498_15_gram112_run0 : Option (Grid 12) := box5498_15_gram112_run0Rows.map Grid.ofRows
private theorem box5498_15_gram112_run0_eq : (box5498_15_gram106_right.bind (run row5498Orientation.signs 3 0x862181628632)) = box5498_15_gram112_run0 := by decide +kernel

private theorem box5498_15_gram112_run : box5498_15_gram106_right.bind (run row5498Orientation.signs 3 0x862181628632) = box5498_15_gram112_run0 :=
  box5498_15_gram112_run0_eq

private def box5498_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram112_run0 0 0 3 8 (154179164527452) false).map Grid.toRows)
private def box5498_15_gram112_left : Option (Grid 12) := box5498_15_gram112_leftRows.map Grid.ofRows
private theorem box5498_15_gram112_left_eq : splitChild? row5498Orientation.signs box5498_15_gram112_run0 0 0 3 8 (154179164527452) false = box5498_15_gram112_left := by decide +kernel

private def box5498_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_15_gram112_run0 0 0 3 8 (154179164527452) true).map Grid.toRows)
private def box5498_15_gram112_right : Option (Grid 12) := box5498_15_gram112_rightRows.map Grid.ofRows
private theorem box5498_15_gram112_right_eq : splitChild? row5498Orientation.signs box5498_15_gram112_run0 0 0 3 8 (154179164527452) true = box5498_15_gram112_right := by decide +kernel

private def box5498_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram112_left.bind (run row5498Orientation.signs 8 0x83213280218380628632813232818231803183218132))).map Grid.toRows)
private def box5498_15_gram113_run0 : Option (Grid 12) := box5498_15_gram113_run0Rows.map Grid.ofRows
private theorem box5498_15_gram113_run0_eq : (box5498_15_gram112_left.bind (run row5498Orientation.signs 8 0x83213280218380628632813232818231803183218132)) = box5498_15_gram113_run0 := by decide +kernel

private def box5498_15_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram113_run0.bind (run row5498Orientation.signs 3 0x832132802183))).map Grid.toRows)
private def box5498_15_gram113_run8 : Option (Grid 12) := box5498_15_gram113_run8Rows.map Grid.ofRows
private theorem box5498_15_gram113_run8_eq : (box5498_15_gram113_run0.bind (run row5498Orientation.signs 3 0x832132802183)) = box5498_15_gram113_run8 := by decide +kernel

private theorem box5498_15_gram113_run : box5498_15_gram112_left.bind (run row5498Orientation.signs 11 0x83213280218380628632813232818231803183218132) = box5498_15_gram113_run8 :=
  run_from_eq row5498Orientation.signs 8 3 0x83213280218380628632813232818231803183218132 box5498_15_gram113_run0_eq (box5498_15_gram113_run8_eq)

def box5498_15_gram113 : Tree 12 := .close 11 0x83213280218380628632813232818231803183218132
private theorem box5498_15_gram113_checked : box5498_15_gram113.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box5498_15_gram113_run (by decide +kernel)

private def box5498_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_15_gram112_right.bind (run row5498Orientation.signs 1 0x8063))).map Grid.toRows)
private def box5498_15_gram114_run0 : Option (Grid 12) := box5498_15_gram114_run0Rows.map Grid.ofRows
private theorem box5498_15_gram114_run0_eq : (box5498_15_gram112_right.bind (run row5498Orientation.signs 1 0x8063)) = box5498_15_gram114_run0 := by decide +kernel

private theorem box5498_15_gram114_run : box5498_15_gram112_right.bind (run row5498Orientation.signs 1 0x8063) = box5498_15_gram114_run0 :=
  box5498_15_gram114_run0_eq

def box5498_15_gram114 : Tree 12 := .close 1 0x8063
private theorem box5498_15_gram114_checked : box5498_15_gram114.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram112_right = true :=
  Tree.checkToFrom_close_eq box5498_15_gram114_run (by decide +kernel)

def box5498_15_gram112 : Tree 12 := .split 3 0x862181628632 3 8 (154179164527452) box5498_15_gram113 box5498_15_gram114
private theorem box5498_15_gram112_checked : box5498_15_gram112.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram106_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram112_run box5498_15_gram112_left_eq box5498_15_gram112_right_eq box5498_15_gram113_checked box5498_15_gram114_checked

def box5498_15_gram106 : Tree 12 := .split 0 0x0 2 8 (-74831993377562) box5498_15_gram107 box5498_15_gram112
private theorem box5498_15_gram106_checked : box5498_15_gram106.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram96_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram106_run box5498_15_gram106_left_eq box5498_15_gram106_right_eq box5498_15_gram107_checked box5498_15_gram112_checked

def box5498_15_gram96 : Tree 12 := .split 23 0x21303210603232612130321032612130321032612130321032612130321032612130321042857263326121303210 3 8 (115344141586572) box5498_15_gram97 box5498_15_gram106
theorem box5498_15_gram96_checked : box5498_15_gram96.checkToFrom row5498Orientation.signs (fun _ => false) box5498_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box5498_15_gram96_run box5498_15_gram96_left_eq box5498_15_gram96_right_eq box5498_15_gram97_checked box5498_15_gram106_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
