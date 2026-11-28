module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram639_right.bind (run row12112Orientation.signs 13 0x4210321021303210213032102130321021303210425372302130))).map Grid.toRows)
private def box12112_17_gram707_run0 : Option (Grid 12) := box12112_17_gram707_run0Rows.map Grid.ofRows
private theorem box12112_17_gram707_run0_eq : (box12112_17_gram639_right.bind (run row12112Orientation.signs 13 0x4210321021303210213032102130321021303210425372302130)) = box12112_17_gram707_run0 := by decide +kernel

private theorem box12112_17_gram707_run : box12112_17_gram639_right.bind (run row12112Orientation.signs 13 0x4210321021303210213032102130321021303210425372302130) = box12112_17_gram707_run0 :=
  box12112_17_gram707_run0_eq

private def box12112_17_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram707_run0 0 0 3 6 (64034474783213) false).map Grid.toRows)
private def box12112_17_gram707_left : Option (Grid 12) := box12112_17_gram707_leftRows.map Grid.ofRows
private theorem box12112_17_gram707_left_eq : splitChild? row12112Orientation.signs box12112_17_gram707_run0 0 0 3 6 (64034474783213) false = box12112_17_gram707_left := by decide +kernel

private def box12112_17_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram707_run0 0 0 3 6 (64034474783213) true).map Grid.toRows)
private def box12112_17_gram707_right : Option (Grid 12) := box12112_17_gram707_rightRows.map Grid.ofRows
private theorem box12112_17_gram707_right_eq : splitChild? row12112Orientation.signs box12112_17_gram707_run0 0 0 3 6 (64034474783213) true = box12112_17_gram707_right := by decide +kernel

private def box12112_17_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram707_left.bind (run row12112Orientation.signs 5 0x51325120506265326032))).map Grid.toRows)
private def box12112_17_gram708_run0 : Option (Grid 12) := box12112_17_gram708_run0Rows.map Grid.ofRows
private theorem box12112_17_gram708_run0_eq : (box12112_17_gram707_left.bind (run row12112Orientation.signs 5 0x51325120506265326032)) = box12112_17_gram708_run0 := by decide +kernel

private theorem box12112_17_gram708_run : box12112_17_gram707_left.bind (run row12112Orientation.signs 5 0x51325120506265326032) = box12112_17_gram708_run0 :=
  box12112_17_gram708_run0_eq

private def box12112_17_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram708_run0 0 0 2 8 (-68858685215995) false).map Grid.toRows)
private def box12112_17_gram708_left : Option (Grid 12) := box12112_17_gram708_leftRows.map Grid.ofRows
private theorem box12112_17_gram708_left_eq : splitChild? row12112Orientation.signs box12112_17_gram708_run0 0 0 2 8 (-68858685215995) false = box12112_17_gram708_left := by decide +kernel

private def box12112_17_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram708_run0 0 0 2 8 (-68858685215995) true).map Grid.toRows)
private def box12112_17_gram708_right : Option (Grid 12) := box12112_17_gram708_rightRows.map Grid.ofRows
private theorem box12112_17_gram708_right_eq : splitChild? row12112Orientation.signs box12112_17_gram708_run0 0 0 2 8 (-68858685215995) true = box12112_17_gram708_right := by decide +kernel

private def box12112_17_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram708_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_17_gram709_run0 : Option (Grid 12) := box12112_17_gram709_run0Rows.map Grid.ofRows
private theorem box12112_17_gram709_run0_eq : (box12112_17_gram708_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_17_gram709_run0 := by decide +kernel

private theorem box12112_17_gram709_run : box12112_17_gram708_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_17_gram709_run0 :=
  box12112_17_gram709_run0_eq

private def box12112_17_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram709_run0 0 0 3 6 (40188086196931) false).map Grid.toRows)
private def box12112_17_gram709_left : Option (Grid 12) := box12112_17_gram709_leftRows.map Grid.ofRows
private theorem box12112_17_gram709_left_eq : splitChild? row12112Orientation.signs box12112_17_gram709_run0 0 0 3 6 (40188086196931) false = box12112_17_gram709_left := by decide +kernel

private def box12112_17_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram709_run0 0 0 3 6 (40188086196931) true).map Grid.toRows)
private def box12112_17_gram709_right : Option (Grid 12) := box12112_17_gram709_rightRows.map Grid.ofRows
private theorem box12112_17_gram709_right_eq : splitChild? row12112Orientation.signs box12112_17_gram709_run0 0 0 3 6 (40188086196931) true = box12112_17_gram709_right := by decide +kernel

private def box12112_17_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram709_left.bind (run row12112Orientation.signs 2 0xb1626130))).map Grid.toRows)
private def box12112_17_gram710_run0 : Option (Grid 12) := box12112_17_gram710_run0Rows.map Grid.ofRows
private theorem box12112_17_gram710_run0_eq : (box12112_17_gram709_left.bind (run row12112Orientation.signs 2 0xb1626130)) = box12112_17_gram710_run0 := by decide +kernel

private theorem box12112_17_gram710_run : box12112_17_gram709_left.bind (run row12112Orientation.signs 2 0xb1626130) = box12112_17_gram710_run0 :=
  box12112_17_gram710_run0_eq

private def box12112_17_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram710_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram710_left : Option (Grid 12) := box12112_17_gram710_leftRows.map Grid.ofRows
private theorem box12112_17_gram710_left_eq : splitChild? row12112Orientation.signs box12112_17_gram710_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram710_left := by decide +kernel

private def box12112_17_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram710_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram710_right : Option (Grid 12) := box12112_17_gram710_rightRows.map Grid.ofRows
private theorem box12112_17_gram710_right_eq : splitChild? row12112Orientation.signs box12112_17_gram710_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram710_right := by decide +kernel

private def box12112_17_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram710_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_17_gram711_run0 : Option (Grid 12) := box12112_17_gram711_run0Rows.map Grid.ofRows
private theorem box12112_17_gram711_run0_eq : (box12112_17_gram710_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_17_gram711_run0 := by decide +kernel

private theorem box12112_17_gram711_run : box12112_17_gram710_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_17_gram711_run0 :=
  box12112_17_gram711_run0_eq

private def box12112_17_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram711_run0 0 0 3 6 (28264891903790) false).map Grid.toRows)
private def box12112_17_gram711_left : Option (Grid 12) := box12112_17_gram711_leftRows.map Grid.ofRows
private theorem box12112_17_gram711_left_eq : splitChild? row12112Orientation.signs box12112_17_gram711_run0 0 0 3 6 (28264891903790) false = box12112_17_gram711_left := by decide +kernel

private def box12112_17_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram711_run0 0 0 3 6 (28264891903790) true).map Grid.toRows)
private def box12112_17_gram711_right : Option (Grid 12) := box12112_17_gram711_rightRows.map Grid.ofRows
private theorem box12112_17_gram711_right_eq : splitChild? row12112Orientation.signs box12112_17_gram711_run0 0 0 3 6 (28264891903790) true = box12112_17_gram711_right := by decide +kernel

private def box12112_17_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram711_left.bind (run row12112Orientation.signs 13 0x8690706390717683918386737063936290628632763261326032))).map Grid.toRows)
private def box12112_17_gram712_run0 : Option (Grid 12) := box12112_17_gram712_run0Rows.map Grid.ofRows
private theorem box12112_17_gram712_run0_eq : (box12112_17_gram711_left.bind (run row12112Orientation.signs 13 0x8690706390717683918386737063936290628632763261326032)) = box12112_17_gram712_run0 := by decide +kernel

private theorem box12112_17_gram712_run : box12112_17_gram711_left.bind (run row12112Orientation.signs 13 0x8690706390717683918386737063936290628632763261326032) = box12112_17_gram712_run0 :=
  box12112_17_gram712_run0_eq

private def box12112_17_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram712_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram712_left : Option (Grid 12) := box12112_17_gram712_leftRows.map Grid.ofRows
private theorem box12112_17_gram712_left_eq : splitChild? row12112Orientation.signs box12112_17_gram712_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram712_left := by decide +kernel

private def box12112_17_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram712_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram712_right : Option (Grid 12) := box12112_17_gram712_rightRows.map Grid.ofRows
private theorem box12112_17_gram712_right_eq : splitChild? row12112Orientation.signs box12112_17_gram712_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram712_right := by decide +kernel

private def box12112_17_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram712_left.bind (run row12112Orientation.signs 11 0x81968193918381638692936292719286728386328132))).map Grid.toRows)
private def box12112_17_gram713_run0 : Option (Grid 12) := box12112_17_gram713_run0Rows.map Grid.ofRows
private theorem box12112_17_gram713_run0_eq : (box12112_17_gram712_left.bind (run row12112Orientation.signs 11 0x81968193918381638692936292719286728386328132)) = box12112_17_gram713_run0 := by decide +kernel

private theorem box12112_17_gram713_run : box12112_17_gram712_left.bind (run row12112Orientation.signs 11 0x81968193918381638692936292719286728386328132) = box12112_17_gram713_run0 :=
  box12112_17_gram713_run0_eq

def box12112_17_gram713 : Tree 12 := .close 11 0x81968193918381638692936292719286728386328132
private theorem box12112_17_gram713_checked : box12112_17_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram712_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram713_run (by decide +kernel)

private def box12112_17_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram712_right.bind (run row12112Orientation.signs 3 0x768386909071))).map Grid.toRows)
private def box12112_17_gram714_run0 : Option (Grid 12) := box12112_17_gram714_run0Rows.map Grid.ofRows
private theorem box12112_17_gram714_run0_eq : (box12112_17_gram712_right.bind (run row12112Orientation.signs 3 0x768386909071)) = box12112_17_gram714_run0 := by decide +kernel

private theorem box12112_17_gram714_run : box12112_17_gram712_right.bind (run row12112Orientation.signs 3 0x768386909071) = box12112_17_gram714_run0 :=
  box12112_17_gram714_run0_eq

private def box12112_17_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram714_run0 0 0 2 3 (94291211469519) false).map Grid.toRows)
private def box12112_17_gram714_left : Option (Grid 12) := box12112_17_gram714_leftRows.map Grid.ofRows
private theorem box12112_17_gram714_left_eq : splitChild? row12112Orientation.signs box12112_17_gram714_run0 0 0 2 3 (94291211469519) false = box12112_17_gram714_left := by decide +kernel

private def box12112_17_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram714_run0 0 0 2 3 (94291211469519) true).map Grid.toRows)
private def box12112_17_gram714_right : Option (Grid 12) := box12112_17_gram714_rightRows.map Grid.ofRows
private theorem box12112_17_gram714_right_eq : splitChild? row12112Orientation.signs box12112_17_gram714_run0 0 0 2 3 (94291211469519) true = box12112_17_gram714_right := by decide +kernel

private def box12112_17_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram714_left.bind (run row12112Orientation.signs 20 0x21b7b1a57183b563b2635182b37265328132b276a194768372839183726381635382936286326132))).map Grid.toRows)
private def box12112_17_gram715_run0 : Option (Grid 12) := box12112_17_gram715_run0Rows.map Grid.ofRows
private theorem box12112_17_gram715_run0_eq : (box12112_17_gram714_left.bind (run row12112Orientation.signs 20 0x21b7b1a57183b563b2635182b37265328132b276a194768372839183726381635382936286326132)) = box12112_17_gram715_run0 := by decide +kernel

private theorem box12112_17_gram715_run : box12112_17_gram714_left.bind (run row12112Orientation.signs 20 0x21b7b1a57183b563b2635182b37265328132b276a194768372839183726381635382936286326132) = box12112_17_gram715_run0 :=
  box12112_17_gram715_run0_eq

def box12112_17_gram715 : Tree 12 := .close 20 0x21b7b1a57183b563b2635182b37265328132b276a194768372839183726381635382936286326132
private theorem box12112_17_gram715_checked : box12112_17_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram714_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram715_run (by decide +kernel)

private def box12112_17_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram714_right.bind (run row12112Orientation.signs 32 0x916464838463645365826132849143218690813042103210539854968096918381638063956293629062863260324391927190714251869021303210928672839183706393629062863276326532813261325132603292712130))).map Grid.toRows)
private def box12112_17_gram716_run0 : Option (Grid 12) := box12112_17_gram716_run0Rows.map Grid.ofRows
private theorem box12112_17_gram716_run0_eq : (box12112_17_gram714_right.bind (run row12112Orientation.signs 32 0x916464838463645365826132849143218690813042103210539854968096918381638063956293629062863260324391927190714251869021303210928672839183706393629062863276326532813261325132603292712130)) = box12112_17_gram716_run0 := by decide +kernel

private def box12112_17_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram716_run0.bind (run row12112Orientation.signs 13 0x9164648384636453658261328491432186908130421032105398))).map Grid.toRows)
private def box12112_17_gram716_run32 : Option (Grid 12) := box12112_17_gram716_run32Rows.map Grid.ofRows
private theorem box12112_17_gram716_run32_eq : (box12112_17_gram716_run0.bind (run row12112Orientation.signs 13 0x9164648384636453658261328491432186908130421032105398)) = box12112_17_gram716_run32 := by decide +kernel

private theorem box12112_17_gram716_run : box12112_17_gram714_right.bind (run row12112Orientation.signs 45 0x916464838463645365826132849143218690813042103210539854968096918381638063956293629062863260324391927190714251869021303210928672839183706393629062863276326532813261325132603292712130) = box12112_17_gram716_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x916464838463645365826132849143218690813042103210539854968096918381638063956293629062863260324391927190714251869021303210928672839183706393629062863276326532813261325132603292712130 box12112_17_gram716_run0_eq (box12112_17_gram716_run32_eq)

def box12112_17_gram716 : Tree 12 := .close 45 0x916464838463645365826132849143218690813042103210539854968096918381638063956293629062863260324391927190714251869021303210928672839183706393629062863276326532813261325132603292712130
private theorem box12112_17_gram716_checked : box12112_17_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram714_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram716_run (by decide +kernel)

def box12112_17_gram714 : Tree 12 := .split 3 0x768386909071 2 3 (94291211469519) box12112_17_gram715 box12112_17_gram716
private theorem box12112_17_gram714_checked : box12112_17_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram712_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram714_run box12112_17_gram714_left_eq box12112_17_gram714_right_eq box12112_17_gram715_checked box12112_17_gram716_checked

def box12112_17_gram712 : Tree 12 := .split 13 0x8690706390717683918386737063936290628632763261326032 2 8 (-103422215487223) box12112_17_gram713 box12112_17_gram714
private theorem box12112_17_gram712_checked : box12112_17_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram711_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram712_run box12112_17_gram712_left_eq box12112_17_gram712_right_eq box12112_17_gram713_checked box12112_17_gram714_checked

private def box12112_17_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram711_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032))).map Grid.toRows)
private def box12112_17_gram717_run0 : Option (Grid 12) := box12112_17_gram717_run0Rows.map Grid.ofRows
private theorem box12112_17_gram717_run0_eq : (box12112_17_gram711_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032)) = box12112_17_gram717_run0 := by decide +kernel

private theorem box12112_17_gram717_run : box12112_17_gram711_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032) = box12112_17_gram717_run0 :=
  box12112_17_gram717_run0_eq

private def box12112_17_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram717_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram717_left : Option (Grid 12) := box12112_17_gram717_leftRows.map Grid.ofRows
private theorem box12112_17_gram717_left_eq : splitChild? row12112Orientation.signs box12112_17_gram717_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram717_left := by decide +kernel

private def box12112_17_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram717_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram717_right : Option (Grid 12) := box12112_17_gram717_rightRows.map Grid.ofRows
private theorem box12112_17_gram717_right_eq : splitChild? row12112Orientation.signs box12112_17_gram717_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram717_right := by decide +kernel

private def box12112_17_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram717_left.bind (run row12112Orientation.signs 12 0x619464304391403191839362439192719286918386328132))).map Grid.toRows)
private def box12112_17_gram718_run0 : Option (Grid 12) := box12112_17_gram718_run0Rows.map Grid.ofRows
private theorem box12112_17_gram718_run0_eq : (box12112_17_gram717_left.bind (run row12112Orientation.signs 12 0x619464304391403191839362439192719286918386328132)) = box12112_17_gram718_run0 := by decide +kernel

private theorem box12112_17_gram718_run : box12112_17_gram717_left.bind (run row12112Orientation.signs 12 0x619464304391403191839362439192719286918386328132) = box12112_17_gram718_run0 :=
  box12112_17_gram718_run0_eq

def box12112_17_gram718 : Tree 12 := .close 12 0x619464304391403191839362439192719286918386328132
private theorem box12112_17_gram718_checked : box12112_17_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram717_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram718_run (by decide +kernel)

private def box12112_17_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram717_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_17_gram719_run0 : Option (Grid 12) := box12112_17_gram719_run0Rows.map Grid.ofRows
private theorem box12112_17_gram719_run0_eq : (box12112_17_gram717_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_17_gram719_run0 := by decide +kernel

private theorem box12112_17_gram719_run : box12112_17_gram717_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_17_gram719_run0 :=
  box12112_17_gram719_run0_eq

private def box12112_17_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram719_run0 0 0 2 3 (94291211469519) false).map Grid.toRows)
private def box12112_17_gram719_left : Option (Grid 12) := box12112_17_gram719_leftRows.map Grid.ofRows
private theorem box12112_17_gram719_left_eq : splitChild? row12112Orientation.signs box12112_17_gram719_run0 0 0 2 3 (94291211469519) false = box12112_17_gram719_left := by decide +kernel

private def box12112_17_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram719_run0 0 0 2 3 (94291211469519) true).map Grid.toRows)
private def box12112_17_gram719_right : Option (Grid 12) := box12112_17_gram719_rightRows.map Grid.ofRows
private theorem box12112_17_gram719_right_eq : splitChild? row12112Orientation.signs box12112_17_gram719_run0 0 0 2 3 (94291211469519) true = box12112_17_gram719_right := by decide +kernel

private def box12112_17_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram719_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a1947183b563b2635182b3726532813272839183b263726353829362816286326132))).map Grid.toRows)
private def box12112_17_gram720_run0 : Option (Grid 12) := box12112_17_gram720_run0Rows.map Grid.ofRows
private theorem box12112_17_gram720_run0_eq : (box12112_17_gram719_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a1947183b563b2635182b3726532813272839183b263726353829362816286326132)) = box12112_17_gram720_run0 := by decide +kernel

private theorem box12112_17_gram720_run : box12112_17_gram719_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a1947183b563b2635182b3726532813272839183b263726353829362816286326132) = box12112_17_gram720_run0 :=
  box12112_17_gram720_run0_eq

def box12112_17_gram720 : Tree 12 := .close 19 0x21b7b1a5a1947183b563b2635182b3726532813272839183b263726353829362816286326132
private theorem box12112_17_gram720_checked : box12112_17_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram719_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram720_run (by decide +kernel)

private def box12112_17_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram719_right.bind (run row12112Orientation.signs 23 0x96416430619491834063936264328132613260324031432143914251213042103210918393628132513292712130))).map Grid.toRows)
private def box12112_17_gram721_run0 : Option (Grid 12) := box12112_17_gram721_run0Rows.map Grid.ofRows
private theorem box12112_17_gram721_run0_eq : (box12112_17_gram719_right.bind (run row12112Orientation.signs 23 0x96416430619491834063936264328132613260324031432143914251213042103210918393628132513292712130)) = box12112_17_gram721_run0 := by decide +kernel

private theorem box12112_17_gram721_run : box12112_17_gram719_right.bind (run row12112Orientation.signs 23 0x96416430619491834063936264328132613260324031432143914251213042103210918393628132513292712130) = box12112_17_gram721_run0 :=
  box12112_17_gram721_run0_eq

def box12112_17_gram721 : Tree 12 := .close 23 0x96416430619491834063936264328132613260324031432143914251213042103210918393628132513292712130
private theorem box12112_17_gram721_checked : box12112_17_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram719_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram721_run (by decide +kernel)

def box12112_17_gram719 : Tree 12 := .split 1 0x7683 2 3 (94291211469519) box12112_17_gram720 box12112_17_gram721
private theorem box12112_17_gram719_checked : box12112_17_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram717_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram719_run box12112_17_gram719_left_eq box12112_17_gram719_right_eq box12112_17_gram720_checked box12112_17_gram721_checked

def box12112_17_gram717 : Tree 12 := .split 10 0x8690907170637683918386739362906261326032 2 8 (-103422215487223) box12112_17_gram718 box12112_17_gram719
private theorem box12112_17_gram717_checked : box12112_17_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram711_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram717_run box12112_17_gram717_left_eq box12112_17_gram717_right_eq box12112_17_gram718_checked box12112_17_gram719_checked

def box12112_17_gram711 : Tree 12 := .split 2 0x72838132 3 6 (28264891903790) box12112_17_gram712 box12112_17_gram717
private theorem box12112_17_gram711_checked : box12112_17_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram710_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram711_run box12112_17_gram711_left_eq box12112_17_gram711_right_eq box12112_17_gram712_checked box12112_17_gram717_checked

private def box12112_17_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram710_right.bind (run row12112Orientation.signs 7 0x86328673b2637632728372818132))).map Grid.toRows)
private def box12112_17_gram722_run0 : Option (Grid 12) := box12112_17_gram722_run0Rows.map Grid.ofRows
private theorem box12112_17_gram722_run0_eq : (box12112_17_gram710_right.bind (run row12112Orientation.signs 7 0x86328673b2637632728372818132)) = box12112_17_gram722_run0 := by decide +kernel

private theorem box12112_17_gram722_run : box12112_17_gram710_right.bind (run row12112Orientation.signs 7 0x86328673b2637632728372818132) = box12112_17_gram722_run0 :=
  box12112_17_gram722_run0_eq

private def box12112_17_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram722_run0 0 0 3 6 (28264891903790) false).map Grid.toRows)
private def box12112_17_gram722_left : Option (Grid 12) := box12112_17_gram722_leftRows.map Grid.ofRows
private theorem box12112_17_gram722_left_eq : splitChild? row12112Orientation.signs box12112_17_gram722_run0 0 0 3 6 (28264891903790) false = box12112_17_gram722_left := by decide +kernel

private def box12112_17_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram722_run0 0 0 3 6 (28264891903790) true).map Grid.toRows)
private def box12112_17_gram722_right : Option (Grid 12) := box12112_17_gram722_rightRows.map Grid.ofRows
private theorem box12112_17_gram722_right_eq : splitChild? row12112Orientation.signs box12112_17_gram722_run0 0 0 3 6 (28264891903790) true = box12112_17_gram722_right := by decide +kernel

private def box12112_17_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram722_left.bind (run row12112Orientation.signs 8 0xb372b263b372b263b372653261326032))).map Grid.toRows)
private def box12112_17_gram723_run0 : Option (Grid 12) := box12112_17_gram723_run0Rows.map Grid.ofRows
private theorem box12112_17_gram723_run0_eq : (box12112_17_gram722_left.bind (run row12112Orientation.signs 8 0xb372b263b372b263b372653261326032)) = box12112_17_gram723_run0 := by decide +kernel

private theorem box12112_17_gram723_run : box12112_17_gram722_left.bind (run row12112Orientation.signs 8 0xb372b263b372b263b372653261326032) = box12112_17_gram723_run0 :=
  box12112_17_gram723_run0_eq

private def box12112_17_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram723_run0 0 0 2 8 (-80379861973071) false).map Grid.toRows)
private def box12112_17_gram723_left : Option (Grid 12) := box12112_17_gram723_leftRows.map Grid.ofRows
private theorem box12112_17_gram723_left_eq : splitChild? row12112Orientation.signs box12112_17_gram723_run0 0 0 2 8 (-80379861973071) false = box12112_17_gram723_left := by decide +kernel

private def box12112_17_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram723_run0 0 0 2 8 (-80379861973071) true).map Grid.toRows)
private def box12112_17_gram723_right : Option (Grid 12) := box12112_17_gram723_rightRows.map Grid.ofRows
private theorem box12112_17_gram723_right_eq : splitChild? row12112Orientation.signs box12112_17_gram723_run0 0 0 2 8 (-80379861973071) true = box12112_17_gram723_right := by decide +kernel

private def box12112_17_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram723_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5a194b563b2639182b372a152815251bab1a5a285b563b263a182b372b172a251a8b5a285b873b863b563b263b372a8b5b873b863b563b263b372a19472837183b26365825382918251828132))).map Grid.toRows)
private def box12112_17_gram724_run0 : Option (Grid 12) := box12112_17_gram724_run0Rows.map Grid.ofRows
private theorem box12112_17_gram724_run0_eq : (box12112_17_gram723_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5a194b563b2639182b372a152815251bab1a5a285b563b263a182b372b172a251a8b5a285b873b863b563b263b372a8b5b873b863b563b263b372a19472837183b26365825382918251828132)) = box12112_17_gram724_run0 := by decide +kernel

private def box12112_17_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram724_run0.bind (run row12112Orientation.signs 14 0x51a4a1b2a152a2b15461a25151bab1a5a194b563b2639182b372a152))).map Grid.toRows)
private def box12112_17_gram724_run32 : Option (Grid 12) := box12112_17_gram724_run32Rows.map Grid.ofRows
private theorem box12112_17_gram724_run32_eq : (box12112_17_gram724_run0.bind (run row12112Orientation.signs 14 0x51a4a1b2a152a2b15461a25151bab1a5a194b563b2639182b372a152)) = box12112_17_gram724_run32 := by decide +kernel

private theorem box12112_17_gram724_run : box12112_17_gram723_left.bind (run row12112Orientation.signs 46 0x51a4a1b2a152a2b15461a25151bab1a5a194b563b2639182b372a152815251bab1a5a285b563b263a182b372b172a251a8b5a285b873b863b563b263b372a8b5b873b863b563b263b372a19472837183b26365825382918251828132) = box12112_17_gram724_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0x51a4a1b2a152a2b15461a25151bab1a5a194b563b2639182b372a152815251bab1a5a285b563b263a182b372b172a251a8b5a285b873b863b563b263b372a8b5b873b863b563b263b372a19472837183b26365825382918251828132 box12112_17_gram724_run0_eq (box12112_17_gram724_run32_eq)

def box12112_17_gram724 : Tree 12 := .close 46 0x51a4a1b2a152a2b15461a25151bab1a5a194b563b2639182b372a152815251bab1a5a285b563b263a182b372b172a251a8b5a285b873b863b563b263b372a8b5b873b863b563b263b372a19472837183b26365825382918251828132
private theorem box12112_17_gram724_checked : box12112_17_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram723_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram724_run (by decide +kernel)

private def box12112_17_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram723_right.bind (run row12112Orientation.signs 8 0x61949184918284616480806386328132))).map Grid.toRows)
private def box12112_17_gram725_run0 : Option (Grid 12) := box12112_17_gram725_run0Rows.map Grid.ofRows
private theorem box12112_17_gram725_run0_eq : (box12112_17_gram723_right.bind (run row12112Orientation.signs 8 0x61949184918284616480806386328132)) = box12112_17_gram725_run0 := by decide +kernel

private theorem box12112_17_gram725_run : box12112_17_gram723_right.bind (run row12112Orientation.signs 8 0x61949184918284616480806386328132) = box12112_17_gram725_run0 :=
  box12112_17_gram725_run0_eq

def box12112_17_gram725 : Tree 12 := .close 8 0x61949184918284616480806386328132
private theorem box12112_17_gram725_checked : box12112_17_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram723_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram725_run (by decide +kernel)

def box12112_17_gram723 : Tree 12 := .split 8 0xb372b263b372b263b372653261326032 2 8 (-80379861973071) box12112_17_gram724 box12112_17_gram725
private theorem box12112_17_gram723_checked : box12112_17_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram722_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram723_run box12112_17_gram723_left_eq box12112_17_gram723_right_eq box12112_17_gram724_checked box12112_17_gram725_checked

private def box12112_17_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram722_right.bind (run row12112Orientation.signs 27 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b863b387b873b863b387b873b863b3879286b873b863b37286326132))).map Grid.toRows)
private def box12112_17_gram726_run0 : Option (Grid 12) := box12112_17_gram726_run0Rows.map Grid.ofRows
private theorem box12112_17_gram726_run0_eq : (box12112_17_gram722_right.bind (run row12112Orientation.signs 27 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b863b387b873b863b387b873b863b3879286b873b863b37286326132)) = box12112_17_gram726_run0 := by decide +kernel

private theorem box12112_17_gram726_run : box12112_17_gram722_right.bind (run row12112Orientation.signs 27 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b863b387b873b863b387b873b863b3879286b873b863b37286326132) = box12112_17_gram726_run0 :=
  box12112_17_gram726_run0_eq

private def box12112_17_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram726_run0 0 0 2 8 (-80379861973071) false).map Grid.toRows)
private def box12112_17_gram726_left : Option (Grid 12) := box12112_17_gram726_leftRows.map Grid.ofRows
private theorem box12112_17_gram726_left_eq : splitChild? row12112Orientation.signs box12112_17_gram726_run0 0 0 2 8 (-80379861973071) false = box12112_17_gram726_left := by decide +kernel

private def box12112_17_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram726_run0 0 0 2 8 (-80379861973071) true).map Grid.toRows)
private def box12112_17_gram726_right : Option (Grid 12) := box12112_17_gram726_rightRows.map Grid.ofRows
private theorem box12112_17_gram726_right_eq : splitChild? row12112Orientation.signs box12112_17_gram726_run0 0 0 2 8 (-80379861973071) true = box12112_17_gram726_right := by decide +kernel

private def box12112_17_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram726_left.bind (run row12112Orientation.signs 30 0xb1a5a154b563b372b172546151ba5496b1a5b563b263a182b372b1729571a2517521a8b5a19472837183b873b563b263658253829182518265328132))).map Grid.toRows)
private def box12112_17_gram727_run0 : Option (Grid 12) := box12112_17_gram727_run0Rows.map Grid.ofRows
private theorem box12112_17_gram727_run0_eq : (box12112_17_gram726_left.bind (run row12112Orientation.signs 30 0xb1a5a154b563b372b172546151ba5496b1a5b563b263a182b372b1729571a2517521a8b5a19472837183b873b563b263658253829182518265328132)) = box12112_17_gram727_run0 := by decide +kernel

private theorem box12112_17_gram727_run : box12112_17_gram726_left.bind (run row12112Orientation.signs 30 0xb1a5a154b563b372b172546151ba5496b1a5b563b263a182b372b1729571a2517521a8b5a19472837183b873b563b263658253829182518265328132) = box12112_17_gram727_run0 :=
  box12112_17_gram727_run0_eq

def box12112_17_gram727 : Tree 12 := .close 30 0xb1a5a154b563b372b172546151ba5496b1a5b563b263a182b372b1729571a2517521a8b5a19472837183b873b563b263658253829182518265328132
private theorem box12112_17_gram727_checked : box12112_17_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram726_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram727_run (by decide +kernel)

private def box12112_17_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram726_right.bind (run row12112Orientation.signs 12 0x814242818461425154969586428584656582518286328132))).map Grid.toRows)
private def box12112_17_gram728_run0 : Option (Grid 12) := box12112_17_gram728_run0Rows.map Grid.ofRows
private theorem box12112_17_gram728_run0_eq : (box12112_17_gram726_right.bind (run row12112Orientation.signs 12 0x814242818461425154969586428584656582518286328132)) = box12112_17_gram728_run0 := by decide +kernel

private theorem box12112_17_gram728_run : box12112_17_gram726_right.bind (run row12112Orientation.signs 12 0x814242818461425154969586428584656582518286328132) = box12112_17_gram728_run0 :=
  box12112_17_gram728_run0_eq

def box12112_17_gram728 : Tree 12 := .close 12 0x814242818461425154969586428584656582518286328132
private theorem box12112_17_gram728_checked : box12112_17_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram726_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram728_run (by decide +kernel)

def box12112_17_gram726 : Tree 12 := .split 27 0xb387b873b863b387b873b863b387b873b863b387b873b863b387b863b387b873b863b387b873b863b3879286b873b863b37286326132 2 8 (-80379861973071) box12112_17_gram727 box12112_17_gram728
private theorem box12112_17_gram726_checked : box12112_17_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram722_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram726_run box12112_17_gram726_left_eq box12112_17_gram726_right_eq box12112_17_gram727_checked box12112_17_gram728_checked

def box12112_17_gram722 : Tree 12 := .split 7 0x86328673b2637632728372818132 3 6 (28264891903790) box12112_17_gram723 box12112_17_gram726
private theorem box12112_17_gram722_checked : box12112_17_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram710_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram722_run box12112_17_gram722_left_eq box12112_17_gram722_right_eq box12112_17_gram723_checked box12112_17_gram726_checked

def box12112_17_gram710 : Tree 12 := .split 2 0xb1626130 2 8 (-91901038730147) box12112_17_gram711 box12112_17_gram722
private theorem box12112_17_gram710_checked : box12112_17_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram709_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram710_run box12112_17_gram710_left_eq box12112_17_gram710_right_eq box12112_17_gram711_checked box12112_17_gram722_checked

private def box12112_17_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram709_right.bind (run row12112Orientation.signs 6 0x91639362b162865261326130))).map Grid.toRows)
private def box12112_17_gram729_run0 : Option (Grid 12) := box12112_17_gram729_run0Rows.map Grid.ofRows
private theorem box12112_17_gram729_run0_eq : (box12112_17_gram709_right.bind (run row12112Orientation.signs 6 0x91639362b162865261326130)) = box12112_17_gram729_run0 := by decide +kernel

private theorem box12112_17_gram729_run : box12112_17_gram709_right.bind (run row12112Orientation.signs 6 0x91639362b162865261326130) = box12112_17_gram729_run0 :=
  box12112_17_gram729_run0_eq

private def box12112_17_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram729_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram729_left : Option (Grid 12) := box12112_17_gram729_leftRows.map Grid.ofRows
private theorem box12112_17_gram729_left_eq : splitChild? row12112Orientation.signs box12112_17_gram729_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram729_left := by decide +kernel

private def box12112_17_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram729_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram729_right : Option (Grid 12) := box12112_17_gram729_rightRows.map Grid.ofRows
private theorem box12112_17_gram729_right_eq : splitChild? row12112Orientation.signs box12112_17_gram729_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram729_right := by decide +kernel

private def box12112_17_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram729_left.bind (run row12112Orientation.signs 2 0x72839271))).map Grid.toRows)
private def box12112_17_gram730_run0 : Option (Grid 12) := box12112_17_gram730_run0Rows.map Grid.ofRows
private theorem box12112_17_gram730_run0_eq : (box12112_17_gram729_left.bind (run row12112Orientation.signs 2 0x72839271)) = box12112_17_gram730_run0 := by decide +kernel

private theorem box12112_17_gram730_run : box12112_17_gram729_left.bind (run row12112Orientation.signs 2 0x72839271) = box12112_17_gram730_run0 :=
  box12112_17_gram730_run0_eq

private def box12112_17_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram730_run0 0 0 3 6 (52111280490072) false).map Grid.toRows)
private def box12112_17_gram730_left : Option (Grid 12) := box12112_17_gram730_leftRows.map Grid.ofRows
private theorem box12112_17_gram730_left_eq : splitChild? row12112Orientation.signs box12112_17_gram730_run0 0 0 3 6 (52111280490072) false = box12112_17_gram730_left := by decide +kernel

private def box12112_17_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram730_run0 0 0 3 6 (52111280490072) true).map Grid.toRows)
private def box12112_17_gram730_right : Option (Grid 12) := box12112_17_gram730_rightRows.map Grid.ofRows
private theorem box12112_17_gram730_right_eq : splitChild? row12112Orientation.signs box12112_17_gram730_run0 0 0 3 6 (52111280490072) true = box12112_17_gram730_right := by decide +kernel

private def box12112_17_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram730_left.bind (run row12112Orientation.signs 6 0x706393629271768390626032))).map Grid.toRows)
private def box12112_17_gram731_run0 : Option (Grid 12) := box12112_17_gram731_run0Rows.map Grid.ofRows
private theorem box12112_17_gram731_run0_eq : (box12112_17_gram730_left.bind (run row12112Orientation.signs 6 0x706393629271768390626032)) = box12112_17_gram731_run0 := by decide +kernel

private theorem box12112_17_gram731_run : box12112_17_gram730_left.bind (run row12112Orientation.signs 6 0x706393629271768390626032) = box12112_17_gram731_run0 :=
  box12112_17_gram731_run0_eq

private def box12112_17_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram731_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram731_left : Option (Grid 12) := box12112_17_gram731_leftRows.map Grid.ofRows
private theorem box12112_17_gram731_left_eq : splitChild? row12112Orientation.signs box12112_17_gram731_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram731_left := by decide +kernel

private def box12112_17_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram731_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram731_right : Option (Grid 12) := box12112_17_gram731_rightRows.map Grid.ofRows
private theorem box12112_17_gram731_right_eq : splitChild? row12112Orientation.signs box12112_17_gram731_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram731_right := by decide +kernel

private def box12112_17_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram731_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_17_gram732_run0 : Option (Grid 12) := box12112_17_gram732_run0Rows.map Grid.ofRows
private theorem box12112_17_gram732_run0_eq : (box12112_17_gram731_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_17_gram732_run0 := by decide +kernel

private theorem box12112_17_gram732_run : box12112_17_gram731_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_17_gram732_run0 :=
  box12112_17_gram732_run0_eq

def box12112_17_gram732 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_17_gram732_checked : box12112_17_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram731_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram732_run (by decide +kernel)

private def box12112_17_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram731_right.bind (run row12112Orientation.signs 5 0x86909071918381327280))).map Grid.toRows)
private def box12112_17_gram733_run0 : Option (Grid 12) := box12112_17_gram733_run0Rows.map Grid.ofRows
private theorem box12112_17_gram733_run0_eq : (box12112_17_gram731_right.bind (run row12112Orientation.signs 5 0x86909071918381327280)) = box12112_17_gram733_run0 := by decide +kernel

private theorem box12112_17_gram733_run : box12112_17_gram731_right.bind (run row12112Orientation.signs 5 0x86909071918381327280) = box12112_17_gram733_run0 :=
  box12112_17_gram733_run0_eq

private def box12112_17_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram733_run0 0 0 2 3 (94291211469519) false).map Grid.toRows)
private def box12112_17_gram733_left : Option (Grid 12) := box12112_17_gram733_leftRows.map Grid.ofRows
private theorem box12112_17_gram733_left_eq : splitChild? row12112Orientation.signs box12112_17_gram733_run0 0 0 2 3 (94291211469519) false = box12112_17_gram733_left := by decide +kernel

private def box12112_17_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram733_run0 0 0 2 3 (94291211469519) true).map Grid.toRows)
private def box12112_17_gram733_right : Option (Grid 12) := box12112_17_gram733_rightRows.map Grid.ofRows
private theorem box12112_17_gram733_right_eq : splitChild? row12112Orientation.signs box12112_17_gram733_run0 0 0 2 3 (94291211469519) true = box12112_17_gram733_right := by decide +kernel

private def box12112_17_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram733_left.bind (run row12112Orientation.signs 27 0xb1a5a194b563a9825182b372b17265328132713251329261a2515120b276a19476837283918353825082936281628632613280322130))).map Grid.toRows)
private def box12112_17_gram734_run0 : Option (Grid 12) := box12112_17_gram734_run0Rows.map Grid.ofRows
private theorem box12112_17_gram734_run0_eq : (box12112_17_gram733_left.bind (run row12112Orientation.signs 27 0xb1a5a194b563a9825182b372b17265328132713251329261a2515120b276a19476837283918353825082936281628632613280322130)) = box12112_17_gram734_run0 := by decide +kernel

private theorem box12112_17_gram734_run : box12112_17_gram733_left.bind (run row12112Orientation.signs 27 0xb1a5a194b563a9825182b372b17265328132713251329261a2515120b276a19476837283918353825082936281628632613280322130) = box12112_17_gram734_run0 :=
  box12112_17_gram734_run0_eq

def box12112_17_gram734 : Tree 12 := .close 27 0xb1a5a194b563a9825182b372b17265328132713251329261a2515120b276a19476837283918353825082936281628632613280322130
private theorem box12112_17_gram734_checked : box12112_17_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram733_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram734_run (by decide +kernel)

private def box12112_17_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram733_right.bind (run row12112Orientation.signs 32 0xb172b142b4324261432164304230213043104210b3767683b2637263406386326132403143213210b376768386327632439142518690213042103210b1a4a1947283916290626132513260322130))).map Grid.toRows)
private def box12112_17_gram735_run0 : Option (Grid 12) := box12112_17_gram735_run0Rows.map Grid.ofRows
private theorem box12112_17_gram735_run0_eq : (box12112_17_gram733_right.bind (run row12112Orientation.signs 32 0xb172b142b4324261432164304230213043104210b3767683b2637263406386326132403143213210b376768386327632439142518690213042103210b1a4a1947283916290626132513260322130)) = box12112_17_gram735_run0 := by decide +kernel

private def box12112_17_gram735_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram735_run0.bind (run row12112Orientation.signs 7 0xb172b142b4324261432164304230))).map Grid.toRows)
private def box12112_17_gram735_run32 : Option (Grid 12) := box12112_17_gram735_run32Rows.map Grid.ofRows
private theorem box12112_17_gram735_run32_eq : (box12112_17_gram735_run0.bind (run row12112Orientation.signs 7 0xb172b142b4324261432164304230)) = box12112_17_gram735_run32 := by decide +kernel

private theorem box12112_17_gram735_run : box12112_17_gram733_right.bind (run row12112Orientation.signs 39 0xb172b142b4324261432164304230213043104210b3767683b2637263406386326132403143213210b376768386327632439142518690213042103210b1a4a1947283916290626132513260322130) = box12112_17_gram735_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb172b142b4324261432164304230213043104210b3767683b2637263406386326132403143213210b376768386327632439142518690213042103210b1a4a1947283916290626132513260322130 box12112_17_gram735_run0_eq (box12112_17_gram735_run32_eq)

def box12112_17_gram735 : Tree 12 := .close 39 0xb172b142b4324261432164304230213043104210b3767683b2637263406386326132403143213210b376768386327632439142518690213042103210b1a4a1947283916290626132513260322130
private theorem box12112_17_gram735_checked : box12112_17_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram733_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram735_run (by decide +kernel)

def box12112_17_gram733 : Tree 12 := .split 5 0x86909071918381327280 2 3 (94291211469519) box12112_17_gram734 box12112_17_gram735
private theorem box12112_17_gram733_checked : box12112_17_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram731_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram733_run box12112_17_gram733_left_eq box12112_17_gram733_right_eq box12112_17_gram734_checked box12112_17_gram735_checked

def box12112_17_gram731 : Tree 12 := .split 6 0x706393629271768390626032 2 8 (-103422215487223) box12112_17_gram732 box12112_17_gram733
private theorem box12112_17_gram731_checked : box12112_17_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram730_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram731_run box12112_17_gram731_left_eq box12112_17_gram731_right_eq box12112_17_gram732_checked box12112_17_gram733_checked

private def box12112_17_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram730_right.bind (run row12112Orientation.signs 11 0x43914031706393624391927176839362916261326032))).map Grid.toRows)
private def box12112_17_gram736_run0 : Option (Grid 12) := box12112_17_gram736_run0Rows.map Grid.ofRows
private theorem box12112_17_gram736_run0_eq : (box12112_17_gram730_right.bind (run row12112Orientation.signs 11 0x43914031706393624391927176839362916261326032)) = box12112_17_gram736_run0 := by decide +kernel

private theorem box12112_17_gram736_run : box12112_17_gram730_right.bind (run row12112Orientation.signs 11 0x43914031706393624391927176839362916261326032) = box12112_17_gram736_run0 :=
  box12112_17_gram736_run0_eq

private def box12112_17_gram736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram736_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram736_left : Option (Grid 12) := box12112_17_gram736_leftRows.map Grid.ofRows
private theorem box12112_17_gram736_left_eq : splitChild? row12112Orientation.signs box12112_17_gram736_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram736_left := by decide +kernel

private def box12112_17_gram736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram736_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram736_right : Option (Grid 12) := box12112_17_gram736_rightRows.map Grid.ofRows
private theorem box12112_17_gram736_right_eq : splitChild? row12112Orientation.signs box12112_17_gram736_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram736_right := by decide +kernel

private def box12112_17_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram736_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_17_gram737_run0 : Option (Grid 12) := box12112_17_gram737_run0Rows.map Grid.ofRows
private theorem box12112_17_gram737_run0_eq : (box12112_17_gram736_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_17_gram737_run0 := by decide +kernel

private theorem box12112_17_gram737_run : box12112_17_gram736_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_17_gram737_run0 :=
  box12112_17_gram737_run0_eq

def box12112_17_gram737 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_17_gram737_checked : box12112_17_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram736_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram737_run (by decide +kernel)

private def box12112_17_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram736_right.bind (run row12112Orientation.signs 1 0x7280))).map Grid.toRows)
private def box12112_17_gram738_run0 : Option (Grid 12) := box12112_17_gram738_run0Rows.map Grid.ofRows
private theorem box12112_17_gram738_run0_eq : (box12112_17_gram736_right.bind (run row12112Orientation.signs 1 0x7280)) = box12112_17_gram738_run0 := by decide +kernel

private theorem box12112_17_gram738_run : box12112_17_gram736_right.bind (run row12112Orientation.signs 1 0x7280) = box12112_17_gram738_run0 :=
  box12112_17_gram738_run0_eq

private def box12112_17_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram738_run0 0 0 2 3 (94291211469519) false).map Grid.toRows)
private def box12112_17_gram738_left : Option (Grid 12) := box12112_17_gram738_leftRows.map Grid.ofRows
private theorem box12112_17_gram738_left_eq : splitChild? row12112Orientation.signs box12112_17_gram738_run0 0 0 2 3 (94291211469519) false = box12112_17_gram738_left := by decide +kernel

private def box12112_17_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram738_run0 0 0 2 3 (94291211469519) true).map Grid.toRows)
private def box12112_17_gram738_right : Option (Grid 12) := box12112_17_gram738_rightRows.map Grid.ofRows
private theorem box12112_17_gram738_right_eq : splitChild? row12112Orientation.signs box12112_17_gram738_run0 0 0 2 3 (94291211469519) true = box12112_17_gram738_right := by decide +kernel

private def box12112_17_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram738_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a9825182b372b1726532813271329261a25181305120a1947283b263538250829162613280322130))).map Grid.toRows)
private def box12112_17_gram739_run0 : Option (Grid 12) := box12112_17_gram739_run0Rows.map Grid.ofRows
private theorem box12112_17_gram739_run0_eq : (box12112_17_gram738_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a9825182b372b1726532813271329261a25181305120a1947283b263538250829162613280322130)) = box12112_17_gram739_run0 := by decide +kernel

private theorem box12112_17_gram739_run : box12112_17_gram738_left.bind (run row12112Orientation.signs 23 0xb1a5a194b563a9825182b372b1726532813271329261a25181305120a1947283b263538250829162613280322130) = box12112_17_gram739_run0 :=
  box12112_17_gram739_run0_eq

def box12112_17_gram739 : Tree 12 := .close 23 0xb1a5a194b563a9825182b372b1726532813271329261a25181305120a1947283b263538250829162613280322130
private theorem box12112_17_gram739_checked : box12112_17_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram738_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram739_run (by decide +kernel)

private def box12112_17_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram738_right.bind (run row12112Orientation.signs 22 0x9164643242614321643042304310421061944063643261324251403143212130421032104253513260322130))).map Grid.toRows)
private def box12112_17_gram740_run0 : Option (Grid 12) := box12112_17_gram740_run0Rows.map Grid.ofRows
private theorem box12112_17_gram740_run0_eq : (box12112_17_gram738_right.bind (run row12112Orientation.signs 22 0x9164643242614321643042304310421061944063643261324251403143212130421032104253513260322130)) = box12112_17_gram740_run0 := by decide +kernel

private theorem box12112_17_gram740_run : box12112_17_gram738_right.bind (run row12112Orientation.signs 22 0x9164643242614321643042304310421061944063643261324251403143212130421032104253513260322130) = box12112_17_gram740_run0 :=
  box12112_17_gram740_run0_eq

def box12112_17_gram740 : Tree 12 := .close 22 0x9164643242614321643042304310421061944063643261324251403143212130421032104253513260322130
private theorem box12112_17_gram740_checked : box12112_17_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram738_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram740_run (by decide +kernel)

def box12112_17_gram738 : Tree 12 := .split 1 0x7280 2 3 (94291211469519) box12112_17_gram739 box12112_17_gram740
private theorem box12112_17_gram738_checked : box12112_17_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram736_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram738_run box12112_17_gram738_left_eq box12112_17_gram738_right_eq box12112_17_gram739_checked box12112_17_gram740_checked

def box12112_17_gram736 : Tree 12 := .split 11 0x43914031706393624391927176839362916261326032 2 8 (-103422215487223) box12112_17_gram737 box12112_17_gram738
private theorem box12112_17_gram736_checked : box12112_17_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram730_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram736_run box12112_17_gram736_left_eq box12112_17_gram736_right_eq box12112_17_gram737_checked box12112_17_gram738_checked

def box12112_17_gram730 : Tree 12 := .split 2 0x72839271 3 6 (52111280490072) box12112_17_gram731 box12112_17_gram736
private theorem box12112_17_gram730_checked : box12112_17_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram729_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram730_run box12112_17_gram730_left_eq box12112_17_gram730_right_eq box12112_17_gram731_checked box12112_17_gram736_checked

private def box12112_17_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram729_right.bind (run row12112Orientation.signs 14 0x53825386928676837283b2636582b372863272818621b26386528132))).map Grid.toRows)
private def box12112_17_gram741_run0 : Option (Grid 12) := box12112_17_gram741_run0Rows.map Grid.ofRows
private theorem box12112_17_gram741_run0_eq : (box12112_17_gram729_right.bind (run row12112Orientation.signs 14 0x53825386928676837283b2636582b372863272818621b26386528132)) = box12112_17_gram741_run0 := by decide +kernel

private theorem box12112_17_gram741_run : box12112_17_gram729_right.bind (run row12112Orientation.signs 14 0x53825386928676837283b2636582b372863272818621b26386528132) = box12112_17_gram741_run0 :=
  box12112_17_gram741_run0_eq

private def box12112_17_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram741_run0 0 0 3 6 (52111280490072) false).map Grid.toRows)
private def box12112_17_gram741_left : Option (Grid 12) := box12112_17_gram741_leftRows.map Grid.ofRows
private theorem box12112_17_gram741_left_eq : splitChild? row12112Orientation.signs box12112_17_gram741_run0 0 0 3 6 (52111280490072) false = box12112_17_gram741_left := by decide +kernel

private def box12112_17_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram741_run0 0 0 3 6 (52111280490072) true).map Grid.toRows)
private def box12112_17_gram741_right : Option (Grid 12) := box12112_17_gram741_rightRows.map Grid.ofRows
private theorem box12112_17_gram741_right_eq : splitChild? row12112Orientation.signs box12112_17_gram741_run0 0 0 3 6 (52111280490072) true = box12112_17_gram741_right := by decide +kernel

private def box12112_17_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram741_left.bind (run row12112Orientation.signs 29 0xb387b863b263b387a285b873b387a8b5b873b863b56365325132b3875386b873b863b372936265325386b26372636532b38753867683b873b863))).map Grid.toRows)
private def box12112_17_gram742_run0 : Option (Grid 12) := box12112_17_gram742_run0Rows.map Grid.ofRows
private theorem box12112_17_gram742_run0_eq : (box12112_17_gram741_left.bind (run row12112Orientation.signs 29 0xb387b863b263b387a285b873b387a8b5b873b863b56365325132b3875386b873b863b372936265325386b26372636532b38753867683b873b863)) = box12112_17_gram742_run0 := by decide +kernel

private theorem box12112_17_gram742_run : box12112_17_gram741_left.bind (run row12112Orientation.signs 29 0xb387b863b263b387a285b873b387a8b5b873b863b56365325132b3875386b873b863b372936265325386b26372636532b38753867683b873b863) = box12112_17_gram742_run0 :=
  box12112_17_gram742_run0_eq

private def box12112_17_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram742_run0 0 0 2 8 (-80379861973071) false).map Grid.toRows)
private def box12112_17_gram742_left : Option (Grid 12) := box12112_17_gram742_leftRows.map Grid.ofRows
private theorem box12112_17_gram742_left_eq : splitChild? row12112Orientation.signs box12112_17_gram742_run0 0 0 2 8 (-80379861973071) false = box12112_17_gram742_left := by decide +kernel

private def box12112_17_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram742_run0 0 0 2 8 (-80379861973071) true).map Grid.toRows)
private def box12112_17_gram742_right : Option (Grid 12) := box12112_17_gram742_rightRows.map Grid.ofRows
private theorem box12112_17_gram742_right_eq : splitChild? row12112Orientation.signs box12112_17_gram742_run0 0 0 2 8 (-80379861973071) true = box12112_17_gram742_right := by decide +kernel

private def box12112_17_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram742_left.bind (run row12112Orientation.signs 18 0xb1a2b172a152a2b1a25151bab1a5a1947183b563b2636582538291825182a152b1328132))).map Grid.toRows)
private def box12112_17_gram743_run0 : Option (Grid 12) := box12112_17_gram743_run0Rows.map Grid.ofRows
private theorem box12112_17_gram743_run0_eq : (box12112_17_gram742_left.bind (run row12112Orientation.signs 18 0xb1a2b172a152a2b1a25151bab1a5a1947183b563b2636582538291825182a152b1328132)) = box12112_17_gram743_run0 := by decide +kernel

private theorem box12112_17_gram743_run : box12112_17_gram742_left.bind (run row12112Orientation.signs 18 0xb1a2b172a152a2b1a25151bab1a5a1947183b563b2636582538291825182a152b1328132) = box12112_17_gram743_run0 :=
  box12112_17_gram743_run0_eq

def box12112_17_gram743 : Tree 12 := .close 18 0xb1a2b172a152a2b1a25151bab1a5a1947183b563b2636582538291825182a152b1328132
private theorem box12112_17_gram743_checked : box12112_17_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram742_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram743_run (by decide +kernel)

private def box12112_17_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram742_right.bind (run row12112Orientation.signs 19 0x31b6b376b176b1a5a194768371836183b56391638163658263825382618251828632b1328132))).map Grid.toRows)
private def box12112_17_gram744_run0 : Option (Grid 12) := box12112_17_gram744_run0Rows.map Grid.ofRows
private theorem box12112_17_gram744_run0_eq : (box12112_17_gram742_right.bind (run row12112Orientation.signs 19 0x31b6b376b176b1a5a194768371836183b56391638163658263825382618251828632b1328132)) = box12112_17_gram744_run0 := by decide +kernel

private theorem box12112_17_gram744_run : box12112_17_gram742_right.bind (run row12112Orientation.signs 19 0x31b6b376b176b1a5a194768371836183b56391638163658263825382618251828632b1328132) = box12112_17_gram744_run0 :=
  box12112_17_gram744_run0_eq

def box12112_17_gram744 : Tree 12 := .close 19 0x31b6b376b176b1a5a194768371836183b56391638163658263825382618251828632b1328132
private theorem box12112_17_gram744_checked : box12112_17_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram742_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram744_run (by decide +kernel)

def box12112_17_gram742 : Tree 12 := .split 29 0xb387b863b263b387a285b873b387a8b5b873b863b56365325132b3875386b873b863b372936265325386b26372636532b38753867683b873b863 2 8 (-80379861973071) box12112_17_gram743 box12112_17_gram744
private theorem box12112_17_gram742_checked : box12112_17_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram741_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram742_run box12112_17_gram742_left_eq box12112_17_gram742_right_eq box12112_17_gram743_checked box12112_17_gram744_checked

private def box12112_17_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram741_right.bind (run row12112Orientation.signs 30 0xb142b43242b14351425151ba54969586b1a5b563b2636582b372b17265325132439193865386a1947183b263826372638163b3729162863265326132))).map Grid.toRows)
private def box12112_17_gram745_run0 : Option (Grid 12) := box12112_17_gram745_run0Rows.map Grid.ofRows
private theorem box12112_17_gram745_run0_eq : (box12112_17_gram741_right.bind (run row12112Orientation.signs 30 0xb142b43242b14351425151ba54969586b1a5b563b2636582b372b17265325132439193865386a1947183b263826372638163b3729162863265326132)) = box12112_17_gram745_run0 := by decide +kernel

private theorem box12112_17_gram745_run : box12112_17_gram741_right.bind (run row12112Orientation.signs 30 0xb142b43242b14351425151ba54969586b1a5b563b2636582b372b17265325132439193865386a1947183b263826372638163b3729162863265326132) = box12112_17_gram745_run0 :=
  box12112_17_gram745_run0_eq

def box12112_17_gram745 : Tree 12 := .close 30 0xb142b43242b14351425151ba54969586b1a5b563b2636582b372b17265325132439193865386a1947183b263826372638163b3729162863265326132
private theorem box12112_17_gram745_checked : box12112_17_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram741_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram745_run (by decide +kernel)

def box12112_17_gram741 : Tree 12 := .split 14 0x53825386928676837283b2636582b372863272818621b26386528132 3 6 (52111280490072) box12112_17_gram742 box12112_17_gram745
private theorem box12112_17_gram741_checked : box12112_17_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram729_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram741_run box12112_17_gram741_left_eq box12112_17_gram741_right_eq box12112_17_gram742_checked box12112_17_gram745_checked

def box12112_17_gram729 : Tree 12 := .split 6 0x91639362b162865261326130 2 8 (-91901038730147) box12112_17_gram730 box12112_17_gram741
private theorem box12112_17_gram729_checked : box12112_17_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram709_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram729_run box12112_17_gram729_left_eq box12112_17_gram729_right_eq box12112_17_gram730_checked box12112_17_gram741_checked

def box12112_17_gram709 : Tree 12 := .split 2 0x92717283 3 6 (40188086196931) box12112_17_gram710 box12112_17_gram729
private theorem box12112_17_gram709_checked : box12112_17_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram708_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram709_run box12112_17_gram709_left_eq box12112_17_gram709_right_eq box12112_17_gram710_checked box12112_17_gram729_checked

private def box12112_17_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram708_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132))).map Grid.toRows)
private def box12112_17_gram746_run0 : Option (Grid 12) := box12112_17_gram746_run0Rows.map Grid.ofRows
private theorem box12112_17_gram746_run0_eq : (box12112_17_gram708_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132)) = box12112_17_gram746_run0 := by decide +kernel

private theorem box12112_17_gram746_run : box12112_17_gram708_right.bind (run row12112Orientation.signs 11 0x43204398428593629271842192864285728386528132) = box12112_17_gram746_run0 :=
  box12112_17_gram746_run0_eq

def box12112_17_gram746 : Tree 12 := .close 11 0x43204398428593629271842192864285728386528132
private theorem box12112_17_gram746_checked : box12112_17_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram708_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram746_run (by decide +kernel)

def box12112_17_gram708 : Tree 12 := .split 5 0x51325120506265326032 2 8 (-68858685215995) box12112_17_gram709 box12112_17_gram746
private theorem box12112_17_gram708_checked : box12112_17_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram707_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram708_run box12112_17_gram708_left_eq box12112_17_gram708_right_eq box12112_17_gram709_checked box12112_17_gram746_checked

private def box12112_17_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram707_right.bind (run row12112Orientation.signs 3 0x867361326130))).map Grid.toRows)
private def box12112_17_gram747_run0 : Option (Grid 12) := box12112_17_gram747_run0Rows.map Grid.ofRows
private theorem box12112_17_gram747_run0_eq : (box12112_17_gram707_right.bind (run row12112Orientation.signs 3 0x867361326130)) = box12112_17_gram747_run0 := by decide +kernel

private theorem box12112_17_gram747_run : box12112_17_gram707_right.bind (run row12112Orientation.signs 3 0x867361326130) = box12112_17_gram747_run0 :=
  box12112_17_gram747_run0_eq

private def box12112_17_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram747_run0 0 0 2 8 (-68858685215995) false).map Grid.toRows)
private def box12112_17_gram747_left : Option (Grid 12) := box12112_17_gram747_leftRows.map Grid.ofRows
private theorem box12112_17_gram747_left_eq : splitChild? row12112Orientation.signs box12112_17_gram747_run0 0 0 2 8 (-68858685215995) false = box12112_17_gram747_left := by decide +kernel

private def box12112_17_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram747_run0 0 0 2 8 (-68858685215995) true).map Grid.toRows)
private def box12112_17_gram747_right : Option (Grid 12) := box12112_17_gram747_rightRows.map Grid.ofRows
private theorem box12112_17_gram747_right_eq : splitChild? row12112Orientation.signs box12112_17_gram747_run0 0 0 2 8 (-68858685215995) true = box12112_17_gram747_right := by decide +kernel

private def box12112_17_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram747_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_17_gram748_run0 : Option (Grid 12) := box12112_17_gram748_run0Rows.map Grid.ofRows
private theorem box12112_17_gram748_run0_eq : (box12112_17_gram747_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_17_gram748_run0 := by decide +kernel

private theorem box12112_17_gram748_run : box12112_17_gram747_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_17_gram748_run0 :=
  box12112_17_gram748_run0_eq

private def box12112_17_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram748_run0 0 0 3 6 (87880863369495) false).map Grid.toRows)
private def box12112_17_gram748_left : Option (Grid 12) := box12112_17_gram748_leftRows.map Grid.ofRows
private theorem box12112_17_gram748_left_eq : splitChild? row12112Orientation.signs box12112_17_gram748_run0 0 0 3 6 (87880863369495) false = box12112_17_gram748_left := by decide +kernel

private def box12112_17_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram748_run0 0 0 3 6 (87880863369495) true).map Grid.toRows)
private def box12112_17_gram748_right : Option (Grid 12) := box12112_17_gram748_rightRows.map Grid.ofRows
private theorem box12112_17_gram748_right_eq : splitChild? row12112Orientation.signs box12112_17_gram748_run0 0 0 3 6 (87880863369495) true = box12112_17_gram748_right := by decide +kernel

private def box12112_17_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram748_left.bind (run row12112Orientation.signs 16 0x4210403143919362916292719162b132b120b2639163b0639362653261326032))).map Grid.toRows)
private def box12112_17_gram749_run0 : Option (Grid 12) := box12112_17_gram749_run0Rows.map Grid.ofRows
private theorem box12112_17_gram749_run0_eq : (box12112_17_gram748_left.bind (run row12112Orientation.signs 16 0x4210403143919362916292719162b132b120b2639163b0639362653261326032)) = box12112_17_gram749_run0 := by decide +kernel

private theorem box12112_17_gram749_run : box12112_17_gram748_left.bind (run row12112Orientation.signs 16 0x4210403143919362916292719162b132b120b2639163b0639362653261326032) = box12112_17_gram749_run0 :=
  box12112_17_gram749_run0_eq

private def box12112_17_gram749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram749_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram749_left : Option (Grid 12) := box12112_17_gram749_leftRows.map Grid.ofRows
private theorem box12112_17_gram749_left_eq : splitChild? row12112Orientation.signs box12112_17_gram749_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram749_left := by decide +kernel

private def box12112_17_gram749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram749_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram749_right : Option (Grid 12) := box12112_17_gram749_rightRows.map Grid.ofRows
private theorem box12112_17_gram749_right_eq : splitChild? row12112Orientation.signs box12112_17_gram749_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram749_right := by decide +kernel

private def box12112_17_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram749_left.bind (run row12112Orientation.signs 25 0xb172b142b432b2614261b1a4a1946194a142b4326432432142304296403143216430423040314321b1724391936292717283))).map Grid.toRows)
private def box12112_17_gram750_run0 : Option (Grid 12) := box12112_17_gram750_run0Rows.map Grid.ofRows
private theorem box12112_17_gram750_run0_eq : (box12112_17_gram749_left.bind (run row12112Orientation.signs 25 0xb172b142b432b2614261b1a4a1946194a142b4326432432142304296403143216430423040314321b1724391936292717283)) = box12112_17_gram750_run0 := by decide +kernel

private theorem box12112_17_gram750_run : box12112_17_gram749_left.bind (run row12112Orientation.signs 25 0xb172b142b432b2614261b1a4a1946194a142b4326432432142304296403143216430423040314321b1724391936292717283) = box12112_17_gram750_run0 :=
  box12112_17_gram750_run0_eq

def box12112_17_gram750 : Tree 12 := .close 25 0xb172b142b432b2614261b1a4a1946194a142b4326432432142304296403143216430423040314321b1724391936292717283
private theorem box12112_17_gram750_checked : box12112_17_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram749_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram750_run (by decide +kernel)

private def box12112_17_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram749_right.bind (run row12112Orientation.signs 13 0x6184846284526481428184318621432142858163618286528132))).map Grid.toRows)
private def box12112_17_gram751_run0 : Option (Grid 12) := box12112_17_gram751_run0Rows.map Grid.ofRows
private theorem box12112_17_gram751_run0_eq : (box12112_17_gram749_right.bind (run row12112Orientation.signs 13 0x6184846284526481428184318621432142858163618286528132)) = box12112_17_gram751_run0 := by decide +kernel

private theorem box12112_17_gram751_run : box12112_17_gram749_right.bind (run row12112Orientation.signs 13 0x6184846284526481428184318621432142858163618286528132) = box12112_17_gram751_run0 :=
  box12112_17_gram751_run0_eq

def box12112_17_gram751 : Tree 12 := .close 13 0x6184846284526481428184318621432142858163618286528132
private theorem box12112_17_gram751_checked : box12112_17_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram749_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram751_run (by decide +kernel)

def box12112_17_gram749 : Tree 12 := .split 16 0x4210403143919362916292719162b132b120b2639163b0639362653261326032 2 8 (-91901038730147) box12112_17_gram750 box12112_17_gram751
private theorem box12112_17_gram749_checked : box12112_17_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram748_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram749_run box12112_17_gram749_left_eq box12112_17_gram749_right_eq box12112_17_gram750_checked box12112_17_gram751_checked

private def box12112_17_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram748_right.bind (run row12112Orientation.signs 32 0xb172b142b241b421b1a44263b172a142b261432142304296b1a46194a142b43264324031432142304296b1724031432164304230b263403143214210b387439140317263936243919271b120a1947683b8637263b0639362916261326032))).map Grid.toRows)
private def box12112_17_gram752_run0 : Option (Grid 12) := box12112_17_gram752_run0Rows.map Grid.ofRows
private theorem box12112_17_gram752_run0_eq : (box12112_17_gram748_right.bind (run row12112Orientation.signs 32 0xb172b142b241b421b1a44263b172a142b261432142304296b1a46194a142b43264324031432142304296b1724031432164304230b263403143214210b387439140317263936243919271b120a1947683b8637263b0639362916261326032)) = box12112_17_gram752_run0 := by decide +kernel

private def box12112_17_gram752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram752_run0.bind (run row12112Orientation.signs 15 0xb172b142b241b421b1a44263b172a142b261432142304296b1a46194a142))).map Grid.toRows)
private def box12112_17_gram752_run32 : Option (Grid 12) := box12112_17_gram752_run32Rows.map Grid.ofRows
private theorem box12112_17_gram752_run32_eq : (box12112_17_gram752_run0.bind (run row12112Orientation.signs 15 0xb172b142b241b421b1a44263b172a142b261432142304296b1a46194a142)) = box12112_17_gram752_run32 := by decide +kernel

private theorem box12112_17_gram752_run : box12112_17_gram748_right.bind (run row12112Orientation.signs 47 0xb172b142b241b421b1a44263b172a142b261432142304296b1a46194a142b43264324031432142304296b1724031432164304230b263403143214210b387439140317263936243919271b120a1947683b8637263b0639362916261326032) = box12112_17_gram752_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb172b142b241b421b1a44263b172a142b261432142304296b1a46194a142b43264324031432142304296b1724031432164304230b263403143214210b387439140317263936243919271b120a1947683b8637263b0639362916261326032 box12112_17_gram752_run0_eq (box12112_17_gram752_run32_eq)

def box12112_17_gram752 : Tree 12 := .close 47 0xb172b142b241b421b1a44263b172a142b261432142304296b1a46194a142b43264324031432142304296b1724031432164304230b263403143214210b387439140317263936243919271b120a1947683b8637263b0639362916261326032
private theorem box12112_17_gram752_checked : box12112_17_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram748_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram752_run (by decide +kernel)

def box12112_17_gram748 : Tree 12 := .split 2 0x92717283 3 6 (87880863369495) box12112_17_gram749 box12112_17_gram752
private theorem box12112_17_gram748_checked : box12112_17_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram747_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram748_run box12112_17_gram748_left_eq box12112_17_gram748_right_eq box12112_17_gram749_checked box12112_17_gram752_checked

private def box12112_17_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram747_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_17_gram753_run0 : Option (Grid 12) := box12112_17_gram753_run0Rows.map Grid.ofRows
private theorem box12112_17_gram753_run0_eq : (box12112_17_gram747_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_17_gram753_run0 := by decide +kernel

private theorem box12112_17_gram753_run : box12112_17_gram747_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_17_gram753_run0 :=
  box12112_17_gram753_run0_eq

def box12112_17_gram753 : Tree 12 := .close 3 0x816286328132
private theorem box12112_17_gram753_checked : box12112_17_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram747_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram753_run (by decide +kernel)

def box12112_17_gram747 : Tree 12 := .split 3 0x867361326130 2 8 (-68858685215995) box12112_17_gram748 box12112_17_gram753
private theorem box12112_17_gram747_checked : box12112_17_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram707_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram747_run box12112_17_gram747_left_eq box12112_17_gram747_right_eq box12112_17_gram748_checked box12112_17_gram753_checked

def box12112_17_gram707 : Tree 12 := .split 13 0x4210321021303210213032102130321021303210425372302130 3 6 (64034474783213) box12112_17_gram708 box12112_17_gram747
theorem box12112_17_gram707_checked : box12112_17_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram639_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram707_run box12112_17_gram707_left_eq box12112_17_gram707_right_eq box12112_17_gram708_checked box12112_17_gram747_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
